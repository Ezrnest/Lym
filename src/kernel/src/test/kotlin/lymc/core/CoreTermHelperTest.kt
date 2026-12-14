package lymc.core

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class CoreTermHelperTest {
    @Test
    fun dependentBindingVisitsReuseTheExactPrefixAndReportIndicesInTheFinalScope() {
        val outer = CoreContext.empty.extend("P", prop())
        val inner = outer.extend("h", bound(0))
        val scope = inner.extend("x", bound(1))
        val expected = listOf(inner, outer, CoreContext.empty)
        val kernel = LymKernel.create()
        val indices = mutableListOf<Int>()
        scope.forEachBinding { index, prefix, binding ->
            indices.add(index)
            assertTrue(prefix === expected[index])
            assertTrue(scope.lookup(index) === binding)
            assertEquals(kernel.infer(scope, bound(index)), binding.type.weaken(index + 1))
            assertTrue(kernel.infer(prefix, binding.type) is LymTerm.Sort)
        }
        assertEquals(listOf(0, 1, 2), indices)
        CoreContext.empty.forEachBinding { _, _, _ -> error("empty context has no binders") }
    }

    @Test
    fun scopedTransformsReuseStorageAfterFailureAndNestedShift() {
        val open = LymTerm.App(LymTerm.BVar(0), LymTerm.BVar(1))
        assertFailsWith<CoreKernelException> { open.shift(-1) }
        assertTrue(open.usesOuterBinder(0))

        val domain = LymTerm.Sort(CoreLevel.Fixed(0))
        val body = LymTerm.App(LymTerm.BVar(0), LymTerm.BVar(1))
        val lambda = LymTerm.Lam("x", domain, body)
        val shifted = LymTerm.App(LymTerm.BVar(1), LymTerm.BVar(2))
        assertEquals(LymTerm.Lam("x", domain, LymTerm.App(LymTerm.BVar(0), shifted)), instantiate(lambda, open))
        assertEquals(LymTerm.App(LymTerm.BVar(1), LymTerm.BVar(2)), open.shift(1))
    }

    @Test
    fun applicationSpineRebuildsOriginalTerm() {
        val head = lccTerm { const("f") }
        val arguments = listOf(lccTerm { const("a") }, lccTerm { const("b") })
        val term = lccTerm { head(*arguments.toTypedArray()) }

        val spine = term.applicationSpine()

        assertEquals(head, spine.head)
        assertEquals(arguments, spine.arguments)
        assertEquals(term, spine.rebuild())
    }

    @Test
    fun telescopeAndFoldHelpersRoundTripWithNameHints() {
        val term = lccTerm {
            pi("x", nat) {
                pi("y", nat) {
                    "x".v("y".v)
                }
            }
        }

        val telescope = term.telescope()
        val rebuilt = telescope.parameters.foldPi(telescope.result)

        assertEquals(term, rebuilt)
        assertEquals(term.render(), rebuilt.render())

        val lambda = telescope.parameters.foldLam(lccTerm { bound(1, "x")(bound(0, "y")) })
        assertEquals("(lambda x : lym.core.Nat. (lambda y : lym.core.Nat. (x#1 y#0)))", lambda.render())
    }

    @Test
    fun childrenAndMapChildrenOnlyOperateOnDirectChildren() {
        val f = lccTerm { const("f") }
        val a = lccTerm { const("a") }
        val b = lccTerm { const("b") }
        val replacement = lccTerm { const("replacement") }
        val term = lccTerm { f(a)(b) }

        assertEquals(listOf(lccTerm { f(a) }, b), term.children())

        val mapped = term.mapChildren {
            if (it is LymTerm.Const) replacement else it
        }

        assertEquals(lccTerm { f(a)(replacement) }, mapped)
    }

    @Test
    fun lowLevelChildIteratorAndFoldTraverseTermStructure() {
        val f = lccTerm { const("f") }
        val a = lccTerm { const("a") }
        val b = lccTerm { const("b") }
        val term = lccTerm { f(a, b) }
        val directChildren = mutableListOf<LymTerm>()
        val indexedChildren = mutableListOf<String>()

        term.forEachChild { child -> directChildren += child }
        term.forEachChildIndexed { index, role, child ->
            indexedChildren += "$index:$role:${child.render()}"
        }
        val constNames = term.fold(emptyList<LName>()) { names, subterm ->
            if (subterm is LymTerm.Const) names + subterm.name else names
        }
        val postOrder = term.foldPostOrder(emptyList<String>()) { labels, subterm ->
            labels + when (subterm) {
                is LymTerm.Const -> subterm.name.value
                is LymTerm.App -> "app"
                else -> subterm::class.simpleName.orEmpty()
            }
        }

        assertEquals(2, term.childCount)
        assertEquals(lccTerm { f(a) }, term.childAt(0))
        assertEquals(b, term.childAt(1))
        assertNull(term.childAt(2))
        assertEquals(listOf(lccTerm { f(a) }, b), directChildren)
        assertEquals(listOf("0:function:(f a)", "1:argument:b"), indexedChildren)
        assertEquals(listOf(LName("f"), LName("a"), LName("b")), constNames)
        assertEquals(listOf("f", "a", "app", "b", "app"), postOrder)
    }

    @Test
    fun treeStringPrintsStructuralRoles() {
        val term = lccTerm {
            pi("x", nat) {
                const("P")("x".v)
            }
        }

        assertEquals(
            """
            Pi x
              domain:
                Const lym.core.Nat
              codomain:
                App
                  function:
                    Const P
                  argument:
                    BVar x#0
            """.trimIndent() + "\n",
            term.treeString(),
        )
    }

    @Test
    fun lccContextUsesDeBruijnLookupOrderAcrossPersistentExtends() {
        val context = lccContext {
            bind("A", type(0))
            bind("x", nat)
            bind("y", bool)
        }

        assertEquals(3, context.size)
        assertEquals(lccTerm { bool }, context.lookup(0)?.type)
        assertEquals(lccTerm { nat }, context.lookup(1)?.type)
        assertEquals(type(0), context.lookup(2)?.type)
        assertEquals(null, context.lookup(3))
    }

    @Test
    fun recursiveQueriesFindConstantsAcrossCoreNodes() {
        val needle = LName("Needle")
        val head = LName("Head")
        val term = lccTerm {
            proj(
                structureName = "Pair",
                fieldName = "first",
                target = let_("z", nat, zero) {
                    lam("x", const(needle)) {
                        pi("p", nat) {
                            const(head)("x".v, "p".v)
                        }
                    }
                },
            )
        }

        assertTrue(term.anySubterm { it is LymTerm.Proj && it.fieldName == "first" })
        assertTrue(term.containsConst(needle))
        assertTrue(term.containsConst(head))
        assertFalse(term.containsConst(LName("Missing")))
        assertEquals(head, lccTerm { const(head)(zero, zero) }.headConst())
        assertNull(term.headConst())
    }

    @Test
    fun constantSearchKeepsPreorderAndVisitsASharedSubtermOnce() {
        val left = LName("Left")
        val right = LName("Right")
        var term: LymTerm = LymTerm.App(LymTerm.Const(left), LymTerm.Const(right))
        repeat(24) { term = LymTerm.App(term, term) }
        assertEquals(left, term.firstConstIn(setOf(right, left)))
        var visits = 0
        assertFalse(term.anySubterm {
            visits++
            check(visits <= 27) { "visited a shared term more than once" }
            false
        })
        assertEquals(27, visits)
    }

    @Test
    fun bindingOperationsPreserveHintsAndRespectBinderDepth() {
        val lambda = lccTerm {
            lam("x", nat) {
                bound(1, "outer")("x".v)
            }
        }

        assertEquals("(lambda x : lym.core.Nat. (outer#2 x#0))", lambda.shift(1).render())

        val substituted = lambda.substitute(0, lccTerm { const("a") })
        assertEquals("(lambda x : lym.core.Nat. (a x#0))", substituted.render())

        val instantiated = lccTerm { bound(0, "x")(bound(1, "outer")) }
            .let { instantiate(it, lccTerm { const("a") }) }
        assertEquals("(a outer#0)", instantiated.render())

        val openBody = lccTerm {
            lam("inner", nat) { bound(1, "replaced")("inner".v, bound(2, "outside")) }
        }
        assertEquals("(lambda inner : lym.core.Nat. ((argument#1 inner#0) outside#1))",
            instantiate(openBody, lccTerm { bound(0, "argument") }).render())
    }
}
