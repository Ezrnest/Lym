package lymc.reference

import java.math.BigInteger
import java.nio.file.Path
import kotlin.io.path.writeText
import lymc.core.CoreLevel
import lymc.core.CoreKernelException
import lymc.core.CorePrelude
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.UncheckedConstructor
import lymc.core.UncheckedDeclaration
import lymc.core.UncheckedRecordClass
import lymc.core.bound
import lymc.core.lccInductive
import lymc.core.lccTerm
import lymc.core.level
import lymc.core.type
import lymc.installation.ModuleInstallation
import lymc.installation.CheckedModule
import lymc.sir.SirFunction
import lymc.sir.SirValue
import lymc.toolchain.CompilationSession
import org.junit.jupiter.api.io.TempDir
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith

class PureReferenceTest {
    @TempDir lateinit var root: Path

    private val function = LName("reference.chooseSecond")
    private val data = LymTerm.Const(LName("reference.Choice"))
    private val left = LymTerm.Const(data.name.child("left"))
    private val right = LymTerm.Const(data.name.child("right"))
    private val level = level(1)

    @Test
    fun executeTheCheckedBodyAtEachSuppliedInvocation() {
        val entry = checkNotNull(install().programOf(function)).specialize(listOf(level), listOf(data))

        for ((first, second) in listOf(left to right, right to left)) {
            val proof = CorePrelude.eqRefl(data, first, level)
            val receipt = certifyPureCall(entry, listOf(first, proof, second))
            val application = lccTerm { const(function, level)(data, first, proof, second) }

            assertEquals(second, receipt.result)
            assertEquals(listOf(data, first, proof, second), receipt.invocation.arguments)
            assertEquals(CorePrelude.eqType(data, application, second, level), receipt.proposition)
            assertEquals(emptySet(), receipt.axioms)
            assertFailsWith<CoreKernelException> { entry.bind(listOf(first, CorePrelude.eqRefl(data, second, level), second)) }
        }
    }

    @Test
    fun evaluateClosedCallerThroughItsCheckedCallee() {
        val source = root.resolve("Wrappers.lym")
        source.writeText("""
            package reference
            import lym.core.*
            public fun <A: Type> identity(x: A): A #total #ensures { result == x } = x
            public fun seven(): Nat #total #ensures { result == 7 } = identity(7)
            public fun off(): Bool #total #ensures { result == false } = identity(false)
        """.trimIndent())
        val compilation = CompilationSession().use { it.check(listOf(source)) }
        val cases = listOf(
            Triple("reference.seven", CorePrelude.NAT, CorePrelude.natLiteral(BigInteger.valueOf(7))),
            Triple("reference.off", CorePrelude.BOOL, LymTerm.Const(CorePrelude.BOOL.child("false"))),
        )
        for ((name, classifier, expected) in cases) {
            val receipt = certifyPureCall(compilation.program(name).prepare(), emptyList())
            assertEquals(expected, receipt.result)
            assertEquals(CorePrelude.eqType(LymTerm.Const(classifier), LymTerm.Const(LName(name)), expected, level), receipt.proposition)
            assertEquals(emptyList(), receipt.invocation.arguments)
            assertEquals(emptySet(), receipt.axioms)
        }
    }

    @Test fun certifyTheActualResultOfAnOpaqueResultType() {
        val alias = LymTerm.Const(LName("reference.Result"))
        val entryName = LName("reference.opaqueResult")
        val installed = ModuleInstallation().install("reference") {
            inductive(lccInductive(data.name.value, type(0)) {
                constructor(left.name.value, data)
                constructor(right.name.value, data)
            })
            inductive(equality(CoreLevel.Param(3)))
            define(UncheckedDeclaration(alias.name, type(0), data))
            program(
                SirFunction(entryName, emptyList(), emptyList(), alias, SirValue.Constructor(data.name, right.name), 0),
                UncheckedDeclaration(entryName, alias, right),
            )
        }

        val entry = checkNotNull(installed.programOf(entryName)).prepare()
        val receipt = certifyPureCall(entry, emptyList())
        assertEquals(right, receipt.result)
        assertEquals(CorePrelude.eqType(alias, LymTerm.Const(entryName), right, level), receipt.proposition)
        assertEquals(emptySet(), receipt.axioms)
        assertFailsWith<CoreKernelException> { entry.bind(emptyList()).certify(left) }
    }

    @Test fun certifyProjectionOfACheckedDependentRecord() {
        val selected = LName("reference.selected")
        val read = LName("reference.read")
        val refinement = LName("reference.Refinement")
        val intro = refinement.child("intro")
        val field = refinement.child("value")
        val constructorType = lccTerm {
            pi("index", data) {
                pi("value", data) {
                    pi("evidence", const(CorePrelude.EQ, level)(data, "value".v, "index".v)) {
                        const(refinement)("index".v)
                    }
                }
            }
        }
        val evidence = CorePrelude.eqRefl(data, right, level)
        val receiver = SirValue.Constructor(refinement, intro, genericArguments = listOf(right),
            fields = listOf(SirValue.Constructor(data.name, right.name), SirValue.Proof(evidence)))
        val store = ModuleInstallation()
        val installed = store.install("refined") {
            inductive(lccInductive(data.name.value, type(0)) {
                constructor(left.name.value, data)
                constructor(right.name.value, data)
            })
            inductive(equality(CoreLevel.Param(3)))
            inductive(UncheckedRecordClass(refinement, LymTerm.Pi(data, type(0)),
                listOf(UncheckedConstructor(intro, constructorType)), listOf("value", "evidence"), parameterCount = 1))
            val accessor = checkNotNull(queryRecordAccessor(field))
            val projection = SirValue.Projection(accessor, emptyList(), listOf(right), receiver)
            val actual = lccTerm { const(accessor.accessor)(right, const(intro)(right, right, evidence)) }
            program(SirFunction(selected, emptyList(), emptyList(), data, projection, 0), UncheckedDeclaration(selected, data, actual))

            val domains = listOf(data, LymTerm.App(LymTerm.Const(refinement), bound(0)))
            val body = lccTerm { const(accessor.accessor)(bound(1), bound(0)) }
            val observation = SirValue.Projection(accessor, emptyList(), listOf(bound(1)), SirValue.Local(1))
            val function = UncheckedDeclaration(read, domains.foldRight(data as LymTerm, LymTerm::Pi), domains.foldRight(body, LymTerm::Lam))
            program(SirFunction(read, emptyList(), domains, data, observation, 0), function)
        }
        val entry = checkNotNull(installed.programOf(selected)).specialize(emptyList(), emptyList())
        val certificate = certifyPureCall(entry, emptyList())
        assertEquals(right, certificate.result)
        assertEquals(CorePrelude.eqType(data, LymTerm.Const(selected), right, level), certificate.proposition)
        assertEquals(emptySet(), certificate.axioms)

        val reader = checkNotNull(installed.programOf(read)).specialize(emptyList(), emptyList())
        val record = lccTerm { const(intro)(right, right, evidence) }
        assertEquals(right, certifyPureCall(reader, listOf(right, record)).result)
        assertFailsWith<CoreKernelException> { reader.bind(listOf(left, record)) }
    }

    private fun install(): CheckedModule {
        val universe = CoreLevel.Param(3)
        val premise = CorePrelude.eqType(bound(1), bound(0), bound(0), universe)
        val domains = listOf(LymTerm.Sort(universe), bound(0), premise, bound(2))
        val resultType = bound(3)
        val levels = listOf(universe.id)
        val sir = SirFunction(function, levels, domains, resultType, SirValue.Local(3), genericParameterCount = 1)
        val definition = UncheckedDeclaration(
            function,
            domains.foldRight(resultType, LymTerm::Pi),
            domains.foldRight(bound(0), LymTerm::Lam),
            universeParameters = levels,
        )
        return ModuleInstallation().install("reference") {
            inductive(lccInductive(data.name.value, type(0)) {
                constructor(left.name.value, data)
                constructor(right.name.value, data)
            })
            inductive(equality(universe))
            program(sir, definition)
        }
    }

}

internal fun equality(universe: CoreLevel.Param) =
    lccInductive(
        CorePrelude.EQ.value,
        lccTerm { pi("A", LymTerm.Sort(universe)) { pi("x", "A".v) { pi("y", "A".v) { prop } } } },
        parameterCount = 1,
        universeParameters = listOf(universe.id),
    ) {
        constructor(CorePrelude.EQ_REFL.value, lccTerm {
            pi("A", LymTerm.Sort(universe)) {
                pi("x", "A".v) { const(CorePrelude.EQ, universe)("A".v, "x".v, "x".v) }
            }
        })
    }
