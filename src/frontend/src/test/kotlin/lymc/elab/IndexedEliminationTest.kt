package lymc.elab

import lymc.core.CoreContext
import lymc.core.CoreKernelException
import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.core.level
import lymc.core.universeParam
import lymc.frontend.SourceFile
import lymc.frontend.ast.Expr
import lymc.frontend.ast.FunDecl
import lymc.frontend.ast.render
import lymc.installation.ModuleInstallation
import lymc.signature.CallableSignature
import lymc.sir.SirValue
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue

class IndexedEliminationTest {
    @Test fun anIndexSharingAParameterKeepsLaterValuesAtTheirWrittenCarrier() {
        val family = """
            package lym.core
            universe u
            public inductive class False: Prop {}
            public inductive class Eq<A: Sort u, left: A, right: A>: Prop {
                case refl(value: A): Eq<A,value,value>
            }
            public inductive class Tag: Type { case off: Tag; case on: Tag }
            public inductive class Same<A: Sort u, x: A, B: Sort u, y: B>: Prop {
                case witness: Same<A, x, A, x>
            }
        """.trimIndent()
        check(family + "\n" + """
            public theorem equal<A: Sort u>(x: A, y: A, h: Same<A, x, A, y>): x == y by proof {
                when (h) { case Same.witness => @assumption() }
            }
            public theorem concrete(x: Tag, y: Tag, h: Same<Tag, x, Tag, y>): x == y by proof {
                @induct(h) { case Same.witness => @assumption() }
            }
            public theorem variable<A: Sort u, B: Sort u>(x: A, y: B, h: Same<A, x, B, y>): A == B by proof {
                when (h) { case Same.witness => @exact(refl) }
            }
        """.trimIndent())
        val bad = family + "\n" + """
            public theorem other<A: Sort u>(x: A, y: A, z: A, h: Same<A, x, A, y>): x == z by proof {
                when (h) { case Same.witness => @assumption() }
            }
        """.trimIndent()
        assertFailsWith<LogicDiagnostic> { check(bad) }
    }

    @Test
    fun explicitStructuralUniversesMatchTheFinalDeclarationUniverseOrder() {
        fun install(recursiveCall: String): List<Int> {
            val source = parseLogic(SourceFile("RecursiveUniverses.lymx", """
                package example
                universe spare, u, v
                public inductive class Length: Type {
                    case zero: Length
                    case succ(rest: Length): Length
                }
                public fun keep<T: Type v>(value: Length): Length = value
                public fun copy<T: Type u>(value: Length): Length = when (value) {
                    case Length.zero => Length.zero
                    case Length.succ(rest) => {
                        val copied = $recursiveCall
                        keep.{v}<Length>(copied)
                    }
                }
            """.trimIndent()))
            val elaborator = SourceElaborator(source)
            val module = ModuleInstallation().install("example") {
                for (declaration in source.declarations) {
                    when (val item = elaborator.elaborate(declaration, queryKernel(), ::queryCallable, ::queryRecordAccessor)) {
                        is DeclarationCandidate.Inductive -> inductive(item.inductive, item.exported, item.hiddenMembers, item.ghostParameters)
                        is DeclarationCandidate.Program -> program(item.sir, item.definition, item.certificate, item.exported)
                        else -> error("unexpected declaration in recursive universe test")
                    }
                }
            }
            return checkNotNull(module.programOf(module.exports.callableName("example.copy"))).sir.universeParameters
        }

        assertEquals(listOf(1, 2), install("copy.{u,v}<T>(rest)"))
        assertEquals(listOf(1, 2), install("copy.{max(u,u),v}<T>(rest)"))
        assertEquals(listOf(1, 2), install("copy<T>(rest)"))
        for (invalid in listOf("copy.{v,u}<T>(rest)", "copy.{u}<T>(rest)", "copy.{u,v,spare}<T>(rest)")) {
            val diagnostic = assertFailsWith<LogicDiagnostic> { install(invalid) }
            assertContains(diagnostic.message.orEmpty(), "structural recursive call must keep its universe arguments")
        }
    }

    @Test
    fun nestedDataMatchDoesNotForwardTheOuterInductionHypothesis() {
        val source = parseLogic(SourceFile("NestedCases.lymx", """
            package example
            public inductive class Tag: Type { case missing: Tag }
            public inductive class Chain: Type {
                case empty: Chain
                case link(value: Tag, tail: Chain): Chain
            }
            public fun secondOr(xs: Chain): Tag = when (xs) {
                case Chain.empty => Tag.missing
                case Chain.link(_, tail) => when (tail) {
                    case Chain.empty => Tag.missing
                    case Chain.link(second, _) => second
                }
            }
        """.trimIndent()))
        val elaborator = SourceElaborator(source)
        val module = ModuleInstallation().install("example") {
            for (declaration in source.declarations) {
                when (val item = elaborator.elaborate(declaration, queryKernel(), ::queryCallable, ::queryRecordAccessor)) {
                    is DeclarationCandidate.Inductive -> inductive(item.inductive, item.exported, item.hiddenMembers, item.ghostParameters)
                    is DeclarationCandidate.Program -> program(item.sir, item.definition, item.certificate, item.exported)
                    else -> error("unexpected declaration in nested match test")
                }
            }
        }
        val function = checkNotNull(module.programOf(module.exports.callableName("example.secondOr")))
        val outer = assertIs<SirValue.Match>(function.sir.returned)
        val node = LName("example.Chain.link")
        val inner = assertIs<SirValue.Match>(outer.cases.single { it.constructor == node }.body)
        assertEquals(SirValue.Local(2), inner.subject)
        assertEquals(SirValue.Local(4), inner.cases.single { it.constructor == node }.body)
    }

    @Test
    fun nestedMatchForwardsTheDependentCallbackButNotTheStructuralHypothesis() {
        val source = """
            package lym.core
            public inductive class Length: Type {
                case zero: Length
                case next(k: Length): Length
            }
            public inductive class Chain<n: Length>: Type {
                case empty: Chain<Length.zero>
                case link<k: Length>(tail: Chain<k>): Chain<Length.next(k)>
            }
            public fun build<W: Length -> Type>(n: Length, w: W(n),
                call: (k: Length, W(n)) -> Chain<k>): Chain<n> = when (n) {
                case Length.zero => Chain.empty
                case Length.next(m) => when (m) {
                    case Length.zero => Chain.link<Length.zero>(Chain.empty)
                    case Length.next(k) => Chain.link<Length.next(k)>(Chain.link<k>(call(k, w)))
                }
            }
        """
        installMatches("Build.lymx", source)
        val error = assertFailsWith<LogicDiagnostic> {
            installMatches("Build.lymx", source.replace("call(k, w)", "build<W>(k, w, call)"))
        }
        assertContains(error.message.orEmpty(), "recursive call needs a direct smaller constructor field")
    }

    @Test
    fun explicitLevelsAndTypeArgumentsDescribeTheSameApplication() {
        val source = parseLogic(SourceFile("Levels.lymx", """
            universe u
            public inductive class Box<A: Type u>(value: A): Type u
            public fun box<A: Type u>(a: A): Box.{u}<A> = Box.{u}<A>(a)
        """.trimIndent()))
        val call = assertIs<Expr.Call>(assertIs<FunDecl>(source.declarations[1]).body)
        val callee = assertIs<Expr.TypeApply>(call.callee)
        assertEquals("Box.{u}<A>", callee.render())
        val kernel = LymKernel.create()
        val elaborator = SourceElaborator(source)
        val inductive = assertIs<DeclarationCandidate.Inductive>(elaborator.elaborate(source.declarations[0], kernel, { null }, { null }))
        kernel.checkInductive(inductive.inductive)
        val function = assertIs<DeclarationCandidate.Program>(elaborator.elaborate(source.declarations[1], kernel, { null }, { null }))
        kernel.checkDeclaration(function.definition)
        val constructor = assertIs<SirValue.Constructor>(function.sir.returned)
        assertEquals(listOf(universeParam(0)), constructor.universes)
        assertEquals(listOf(bound(1)), constructor.genericArguments)
    }

    @Test
    fun typePositionCallInfersItsUniverseFromTheFirstValueArgumentGroup() {
        val source = """
            universe u,v
            public inductive class Code(value: Type u): Type (u + 1)
            public ghost fun picked<Key: Type>(table: Key -> Code.{u}, key: Key): Code.{u} #transparent = table(key)
            public type Image(Key: Type, image: Key -> Code.{u}) = Key
            public type Pick(Key: Type, table: Key -> Code.{v}) = Image<Key,picked<Key>(table)>
            public type Explicit(Key: Type, table: Key -> Code.{v}) = Image<Key,picked.{v}<Key>(table)>
        """
        val environment = check(source).environment
        assertEquals(listOf(1), environment.lookup(LName("Pick"))?.universeParameters)
        assertEquals(listOf(1), environment.lookup(LName("Explicit"))?.universeParameters)
        assertFailsWith<LogicDiagnostic> { check(source.replace("picked.{v}", "picked.{u}")) }
    }

    @Test
    fun familyMaximumUsesTheOtherArgumentRegardlessOfOrder() {
        val declarations = """
            universe u, v
            public inductive class Tag: Type { case mark: Tag }
            public inductive class Box(value: Type u): Type (u + 1)
            public ghost fun take(wide: Box.{max(u,v)}, left: Box.{u}): Tag = Tag.mark
            public ghost fun other(left: Box.{u}, wide: Box.{max(v,u)}): Tag = Tag.mark
            public ghost fun single(wide: Box.{max(u,v)}): Tag = Tag.mark
            public ghost fun produce(): Box.{max(u,v)} = Box.{max(u,v)}(Tag)
        """
        val environment = check(declarations + """
            public ghost fun explicit(wide: Box.{2}, left: Box.{1}): Tag = take.{1,2}(wide, left)
            public ghost fun inferred(wide: Box.{2}, left: Box.{1}): Tag = take(wide, left)
            public ghost fun swapped(wide: Box.{2}, left: Box.{1}): Tag = other(left, wide)
            public ghost fun zero(wide: Box.{0}): Tag = single(wide)
        """).environment
        fun body(name: String) = checkNotNull(environment.lookup(LName(name))?.value)
        fun callee(name: String): LymTerm.Const {
            var term = body(name)
            while (term is LymTerm.Lam) term = term.body
            while (term is LymTerm.App) term = term.function
            return assertIs<LymTerm.Const>(term)
        }
        assertEquals(body("explicit"), body("inferred"))
        assertEquals(listOf(level(1), level(2)), callee("swapped").levels)
        assertEquals(listOf(level(0), level(0)), callee("zero").levels)

        fun reject(call: String, reason: String, vararg details: String) {
            val failure = assertFailsWith<LogicDiagnostic> {
                check(declarations + """
                    public ghost fun bad(wide: Box.{2}, larger: Box.{3}): Tag = $call
                """)
            }
            assertContains(failure.message.orEmpty(), reason)
            for (detail in details) assertContains(failure.message.orEmpty(), detail)
        }
        reject("single(wide)", "missing positions 1, 2", "argument 1 'wide' at", "(Box level 1) requires max(?1, ?2) = 2")
        reject("take(wide, wide)", "missing positions 2", "argument 2 'left' at", "requires ?1 = 2")
        for (call in listOf("take(wide, larger)", "take(left = larger, wide = wide)")) {
            reject(call, "incompatible universe arguments", "argument 1 'wide' at", "argument 2 'left' at",
                "requires max(?1, ?2) = 2", "requires ?1 = 3")
        }
        reject("other(larger, wide)", "incompatible universe arguments", "argument 1 'left' at",
            "argument 2 'wide' at", "requires max(?2, ?1) = 2", "requires ?1 = 3")
        reject("take.{1,1}(wide, wide)", "type mismatch")
        val result = assertFailsWith<LogicDiagnostic> {
            check(declarations + "\npublic ghost fun bad(): Box.{2} = produce()")
        }
        assertContains(result.message.orEmpty(), "expected result (Box level 1) requires max(?1, ?2) = 2")
    }

    @Test
    fun aTypeValuedResultCanUseALargerUniverseThanTheActualFamily() {
        val source = """
            universe u, w
            public inductive class Box(value: Type u): Type (u + 1)
            public inductive class Tag: Type { case mark: Tag }
            public ghost fun inspect(box: Box.{u}): Type u = Tag
            public ghost fun explicit(box: Box.{w}): Type (w + 1) = inspect.{w}(box)
            public ghost fun inferred(box: Box.{w}): Type (w + 1) = inspect(box)
            public ghost fun select(A: Type u, box: Box.{u}): Type u = A
            public ghost fun other(box: Box.{u}, A: Type u): Type u = A
            public ghost fun smallFirst(box: Box.{1}): Type 1 = select(Tag, box)
            public ghost fun smallLast(box: Box.{1}): Type 1 = other(box, Tag)
            public ghost fun writtenFirst(box: Box.{1}): Type 1 = select.{1}(Tag, box)
            public ghost fun writtenLast(box: Box.{1}): Type 1 = other.{1}(box, Tag)
        """
        val environment = check(source).environment
        val explicit = checkNotNull(environment.lookup(LName("explicit"))?.value)
        assertEquals(explicit, environment.lookup(LName("inferred"))?.value)
        for (order in listOf("First", "Last")) {
            assertEquals(checkNotNull(environment.lookup(LName("written$order"))?.value),
                environment.lookup(LName("small$order"))?.value)
        }
        assertFailsWith<LogicDiagnostic> { check(source.replace("inspect.{w}(box)", "inspect.{w + 1}(box)")) }
    }

    @Test
    fun explicitUniverseArgumentsFollowSourceOrderAndSkipUnusedLevels() {
        val source = """
            universe unused, u, v
            public inductive class Flag: Type { case on: Flag }
            public fun first<B: Type v, A: Type u>(b: B, a: A): B #total #transparent = b
            public fun specialization(): Type 0 #total #transparent = first.{0, 1}<Type 0, Flag>(Flag, Flag.on)
        """
        val kernel = check(source)
        val names = kernel.environment.allDeclarations().map { it.name }
        assertEquals(listOf(1, 2), kernel.environment.lookup(names.callableName("first"))?.universeParameters)
        assertEquals(emptyList(), kernel.environment.lookup(names.callableName("specialization"))?.universeParameters)
        assertEquals(LymTerm.Const(LName("Flag")), kernel.whnf(CoreContext.empty, LymTerm.Const(names.callableName("specialization"))))
        for (replacement in listOf("first.{1, 0}", "first.{0, 1, 0}", "first.{missing, 1}")) {
            assertFailsWith<LogicDiagnostic> { check(source.replace("first.{0, 1}", replacement)) }
        }
    }

    @Test
    fun sourceUniverseExpressionsRejectInvalidLevelsAtTheirOwnLocation() {
        val invalid = listOf(
            "universe u, u\npublic fun id<A: Type u>(value: A): A = value",
            "public fun bad(): Type -1 = Type 0",
            "public fun bad(): Type 2147483647 = Type 0",
            "universe u\npublic fun bad<A: Type max(u,)>(value: A): A = value",
            "public fun bad(): Type (0 + 2) = Type 0",
        )
        for (source in invalid) {
            val failure = assertFailsWith<LogicDiagnostic> { check(source) }
            assertEquals("Indexed.lymx", failure.span.sourcePath)
        }
    }

    @Test
    fun explicitEliminatorKeepsTheOperandsAfterTheSubjectInTheSameCall() {
        val source = parseLogic(SourceFile("Explicit.lymx", """
            public inductive class Tag: Type {
                case mark: Tag
            }
            public fun choose(subject: Tag, result: Tag): Tag #transparent =
                Tag.rec.{1}({ _: Tag -> Tag -> Tag }, { value: Tag -> value }, subject, result)
        """.trimIndent()))
        val elaborator = SourceElaborator(source)
        val kernel = LymKernel.create()
        val inductive = assertIs<DeclarationCandidate.Inductive>(elaborator.elaborate(source.declarations[0], kernel, { null }, { null }))
        kernel.checkInductive(inductive.inductive)
        val function = assertIs<DeclarationCandidate.Program>(elaborator.elaborate(source.declarations[1], kernel, { null }, { null }))
        kernel.checkDeclaration(function.definition)
        val call = assertIs<SirValue.RecursorCall>(function.sir.returned)
        assertEquals(LName("Tag.rec"), call.name)
        assertEquals(4, call.arguments.size)
        assertIs<SirValue.TypeValue>(call.arguments[0])
        assertIs<SirValue.Lambda>(call.arguments[1])
        assertEquals(listOf(SirValue.Local(0), SirValue.Local(1)), call.arguments.drop(2))
    }

    private fun check(source: String): LymKernel {
        val program = parseLogic(SourceFile("Indexed.lymx", source.trimIndent()))
        val elaborator = SourceElaborator(program)
        val kernel = LymKernel.create()
        val calls = mutableMapOf<LName, CallableSignature>()
        for (declaration in program.declarations) {
            when (val item = elaborator.elaborate(declaration, kernel, calls::get, { null })) {
                is DeclarationCandidate.Inductive -> kernel.checkInductive(item.inductive)
                is DeclarationCandidate.Definition -> {
                    kernel.checkDeclaration(item.declaration)
                    item.callSignature?.let { calls[item.declaration.name] = it }
                }
                is DeclarationCandidate.Program -> {
                    kernel.checkDeclaration(item.definition)
                    calls[item.definition.name] = item.sir.callSignature
                }
                is DeclarationCandidate.Theorem -> item.declaration.let {
                    kernel.checkTheorem(it.name, it.type, checkNotNull(it.value), it.universeParameters)
                }
                else -> error("unexpected declaration in indexed elimination test")
            }
        }
        return kernel
    }

    @Test
    fun anIndexedMatchForwardsDependentLocalsInTelescopeOrder() {
        val source = parseLogic(SourceFile("DependentLocals.lymx", """
            public inductive class Stage: Type {
                case first: Stage
                case second: Stage
            }
            public inductive class Token<stage: Stage>: Type {
                case first: Token<Stage.first>
                case second: Token<Stage.second>
            }
            public fun choose<B: Stage -> Type>(stage: Stage, subject: Token<stage>, value: B(stage),
                D: (token: Token<stage>, B(stage)) -> Type, payload: D(subject, value)): D(subject, value) =
                when (subject) motive (index, current) { D(current, value) } {
                case Token.first => payload
                case Token.second => payload
            }
        """.trimIndent()))
        val elaborator = SourceElaborator(source)
        val kernel = LymKernel.create()
        for (declaration in source.declarations.dropLast(1)) {
            val family = assertIs<DeclarationCandidate.Inductive>(elaborator.elaborate(declaration, kernel, { null }, { null }))
            kernel.checkInductive(family.inductive)
        }
        val candidate = assertIs<DeclarationCandidate.Program>(elaborator.elaborate(source.declarations.last(), kernel, { null }, { null }))
        kernel.checkDeclaration(candidate.definition)
        val call = assertIs<SirValue.Apply>(candidate.sir.returned)
        assertEquals(SirValue.Local(3), call.arguments[0])
        assertIs<SirValue.TypeValue>(call.arguments[1])
        assertEquals(SirValue.Local(5), call.arguments[2])
        val match = assertIs<SirValue.Match>(call.function)
        for (case in match.cases) {
            assertTrue(case.binders.isEmpty())
            val continuation = assertIs<SirValue.Lambda>(case.body)
            assertEquals(3, continuation.binders.size)
            assertEquals(SirValue.Local(8), continuation.body)
        }
    }

    @Test
    fun conditionsBindTheirProofBeforeDependentArgumentsInBothBranches() {
        val source = """
            package lym.core
            universe u
            public inductive class Bool: Type { case true: Bool; case false: Bool }
            public inductive class Eq<A: Sort u, left: A, right: A>: Prop {
                case refl(value: A): Eq<A,value,value>
            }
            public fun choose<W: Bool -> Type>(flag: Bool, x: W(flag), y: W(flag)): W(flag) #transparent =
                if (flag) x else y
            public theorem atTrue<W: Bool -> Type>(x: W(true), y: W(true)): choose<W>(true,x,y) == x
                by proof { @exact(refl) }
            public theorem atFalse<W: Bool -> Type>(x: W(false), y: W(false)): choose<W>(false,x,y) == y
                by proof { @exact(refl) }
        """
        installMatches("Choose.lymx", source)
        val error = assertFailsWith<CoreKernelException> {
            installMatches("Choose.lymx", source.replace("if (flag) x else y", "if (flag) y else x"))
        }
        assertContains(error.message.orEmpty(), "type mismatch")
    }

    @Test
    fun proofCasesIntroduceTheRefinedLocalsBeforeUsingTheirEvidence() {
        val source = """
            public inductive class Tag: Type {
                case mark: Tag
            }
            public inductive class Tagged<tag: Tag>: Type {
                case item: Tagged<Tag.mark>
            }
            public theorem keep(tag: Tag, subject: Tagged<tag>, P: Tagged<tag> -> Prop, evidence: P(subject)): P(subject) by proof {
                when (subject) {
                    case Tagged.item => { @intro(P) @intro(evidence) @exact(evidence) }
                }
            }
        """
        assertTrue(check(source).environment.lookup(LName("keep")) != null)
        val failure = assertFailsWith<LogicDiagnostic> { check(source.replace("@intro(P) @intro(evidence) ", "")) }
        assertTrue(failure.message.orEmpty().contains("unknown logical name 'evidence'"))
    }

    @Test
    fun nestedProofMatchesSkipUnusedRecursorBinders() {
        val source = """
            public inductive class Count: Type {
                case zero: Count
                case next(previous: Count): Count
            }
            public inductive class Empty: Prop {}
            public inductive class Valid: Prop { case yes: Valid }

            public ghost fun admissible(left: Count, right: Count): Prop #transparent = when (left) {
                case Count.zero => Valid
                case Count.next(previous) => when (right) {
                    case Count.zero => Empty
                    case Count.next(other) => Valid
                }
            }
            public theorem verified(left: Count, right: Count): admissible(left, right) -> Valid by proof {
                when (left) {
                    case Count.zero => { @intro(evidence) @exact(evidence) }
                    case Count.next(previous) => when (right) {
                        case Count.zero => { @intro(impossible) when (impossible) {} }
                        case Count.next(other) => { @intro(evidence) @exact(evidence) }
                    }
                }
            }
        """
        assertTrue(check(source).environment.lookup(LName("verified")) != null)
    }

    @Test
    fun inductionBindsEachHypothesisToItsRecursiveField() {
        val source = """
            public inductive class Tree: Type {
                case leaf: Tree
                case fork(left: Tree, right: Tree): Tree
            }
            public inductive class Inspected<tree: Tree>: Prop {
                case leaf: Inspected<Tree.leaf>
                case fork<left: Tree, right: Tree>(first: Inspected<left>, second: Inspected<right>):
                    Inspected<Tree.fork(left, right)>
            }
            public theorem inspected(tree: Tree): Inspected<tree> by proof {
                @induct(tree) {
                    case Tree.leaf => @exact(Inspected.leaf)
                    case Tree.fork(left, right) with ihLeft, ihRight =>
                        @exact(Inspected.fork<left, right>(ihLeft, ihRight))
                }
            }
        """
        assertTrue(check(source).environment.lookup(LName("inspected")) != null)
        assertFailsWith<LogicDiagnostic> { check(source.replace("(ihLeft, ihRight)", "(ihRight, ihLeft)")) }
        val excess = assertFailsWith<LogicDiagnostic> { check(source.replace("case Tree.leaf =>", "case Tree.leaf with missing =>")) }
        assertTrue(excess.message.orEmpty().contains("only 0 induction hypotheses"))
    }

    @Test
    fun explicitRecursiveTypeArgumentsMustKeepTheCheckedInstance() {
        val source = """
            public inductive class Count: Type {
                case zero: Count
                case next(previous: Count): Count
            }
            public ghost fun keep<A: Type>(n: Count, value: A): A = when (n) {
                case Count.zero => value
                case Count.next(previous) => keep<A>(previous, value)
            }
        """
        assertTrue(check(source).environment.lookup(LName("keep")) != null)
        val changed = assertFailsWith<LogicDiagnostic> { check(source.replace("keep<A>(", "keep<Count>(")) }
        assertTrue(changed.message.orEmpty().contains("must keep its type arguments"))
    }

    @Test
    fun recursiveInstancesFollowTheFieldIndicesInTheDeclaredOrder() {
        val source = """
            public inductive class Length: Type {
                case zero: Length
                case next(k: Length): Length
            }
            public inductive class Grid<A: Type, x: Length, y: Length>: Type {
                case end: Grid<A, Length.zero, Length.zero>
                case step<i: Length, j: Length>(value: A, rest: Grid<A, j, i>): Grid<A, Length.next(i), Length.next(j)>
            }
            public fun copy<A: Type, y: Length, x: Length>(g: Grid<A, x, y>): Grid<A, x, y> = when (g) {
                case Grid.end => Grid.end<A>
                case Grid.step(i, j, value, rest) => Grid.step<A, i, j>(value, copy<A, i, j>(rest))
            }
        """
        for (text in listOf(source, source.replace("fun copy", "ghost fun copy"))) {
            for (call in listOf("copy<A, i, j>", "copy<A, _, j>", "copy<A>", "copy")) {
                installMatches("Copy.lymx", text.replace("copy<A, i, j>", call))
            }
            val wrong = assertFailsWith<LogicDiagnostic> { check(text.replace("copy<A, i, j>", "copy<A, j, i>")) }
            assertContains(wrong.message.orEmpty(), "index does not match the smaller field")
            val changed = assertFailsWith<LogicDiagnostic> { check(text.replace("copy<A, i, j>", "copy<Length, i, j>")) }
            assertContains(changed.message.orEmpty(), "must keep its type arguments")
        }
    }

    @Test
    fun higherOrderDescentKeepsArgumentsAndOnlyAcceptsActualFieldApplications() {
        val source = """
            public inductive class Flag: Type {
                case left: Flag
                case right: Flag
            }
            public inductive class Tree: Type {
                case leaf(value: Flag): Tree
                case branch(child: Flag -> Tree): Tree
            }
            private ghost fun keep(tree: Tree): Tree #transparent = tree
            public ghost fun read(tree: Tree, selector: Flag, other: Flag -> Tree): Flag #transparent = when (tree) {
                case Tree.leaf(value) => value
                case Tree.branch(child) => read(child(selector), selector, other)
            }
            public ghost fun selected(): Flag #transparent =
                read(Tree.branch({ x -> Tree.leaf(x) }), Flag.right, { _ -> Tree.leaf(Flag.left) })
        """
        val direct = "read(child(selector), selector, other)"
        for (next in listOf(direct,
            "{ val choose = child; val picked = choose(selector); read(picked, selector, other) }")) {
            val kernel = check(source.replace(direct, next))
            assertTrue(kernel.isDefEq(CoreContext.empty, LymTerm.Const(LName("selected")), LymTerm.Const(LName("Flag.right"))))
        }
        for (invalid in listOf("other(selector)", "keep(child(selector))", "tree",
            "{ val choose = other; choose(selector) }")) {
            val failure = assertFailsWith<LogicDiagnostic> { check(source.replace("child(selector)", invalid)) }
            assertContains(failure.message.orEmpty(), "recursive call needs a direct smaller constructor field")
        }
        val program = assertFailsWith<LogicDiagnostic> { check(source.replace("ghost fun read", "fun read")) }
        assertContains(program.message.orEmpty(), "function field requires a logical position")
    }

    @Test
    fun dataAliasesPreserveTheOriginalFieldInProgramAndLogicalRecursion() {
        val source = """
            public inductive class Count: Type {
                case zero: Count
                case next(k: Count): Count
            }
            public fun copy(n: Count, another: Count): Count = when (n) {
                case Count.zero => Count.zero
                case Count.next(k) => {
                    val tail = k
                    val alias = tail
                    Count.next(copy(alias, another))
                }
            }
        """
        for (text in listOf(source, source.replace("fun copy", "ghost fun copy"))) {
            installMatches("Alias.lymx", text)
            for (other in listOf("n", "another", "Count.next(k)")) {
                val wrong = assertFailsWith<LogicDiagnostic> { check(text.replace("tail = k", "tail = $other")) }
                assertContains(wrong.message.orEmpty(), "recursive call needs a direct smaller constructor field")
            }
        }
    }

    @Test
    fun aRecursiveHypothesisDoesNotBroadenTheDeclaredSubject() {
        val source = """
            public inductive class Length: Type {
                case zero: Length
                case next(k: Length): Length
            }
            public inductive class Chain<n: Length>: Type {
                case empty: Chain<Length.zero>
                case push<k: Length>(tail: Chain<k>): Chain<Length.next(k)>
            }
            public fun count<n: Length>(xs: Chain<Length.next(n)>): Length = when (xs) {
                case Chain.empty => Length.zero
                case Chain.push(k, tail) => Length.next(count<n>(tail))
            }
        """
        for (text in listOf(source, source.replace("fun count", "ghost fun count"))) {
            for (call in listOf("count<n>", "count")) {
                val wrong = assertFailsWith<LogicDiagnostic> { check(text.replace("count<n>", call)) }
                assertContains(wrong.message.orEmpty(), "does not match the declared subject indices")
            }
            check(text.replace("Chain<Length.next(n)>", "Chain<Length.zero>").replace("Chain<k>", "Chain<Length.zero>"))
            val follower = text.replace("count<n: Length>(xs: Chain<Length.next(n)>)", "count<n: Length, prior: Chain<n>>(xs: Chain<n>)")
            val dependent = assertFailsWith<LogicDiagnostic> { check(follower.replace("count<n>", "count")) }
            assertContains(dependent.message.orEmpty(), "do not fit parameter 'prior'")
        }
    }

    @Test
    fun destructuringRestoresDependentFieldsAndRefinesTheWholeAlias() {
        val source = """
            public inductive class Tag: Type {
                case mark: Tag
            }
            public inductive class Packed<P: Tag -> Prop>(tag: Tag, witness: P(tag)): Type

            public theorem read(P: Tag -> Prop, packed: Packed<P>): P(Tag.mark) by proof {
                @destruct(packed)
                @destruct(tag)
                @exact(witness)
            }

            public theorem useAlias(P: Tag -> Prop, F: Packed<P> -> Prop,
                use: (box: Packed<P>, P(Tag.mark)) -> F(box)): (box: Packed<P>) -> F(box) by proof {
                @intro(whole: Packed(mark(), evidence))
                @exact(use(whole, evidence))
            }
        """
        val environment = check(source).environment
        assertTrue(environment.lookup(LName("read")) != null)
        assertTrue(environment.lookup(LName("useAlias")) != null)
        val incomplete = assertFailsWith<LogicDiagnostic> {
            check(source.replace("case mark: Tag", "case mark: Tag\n    case other: Tag"))
        }
        assertTrue(incomplete.message.orEmpty().contains("single-constructor"))
    }

    @Test
    fun structuralRecursionInstantiatesDependentArgumentsAroundTheSubject() {
        val source = """
            universe u
            public inductive class Length: Type {
                case zero: Length
                case suc(previous: Length): Length
            }
            public inductive class Chain<A: Type u, n: Length>: Type u {
                case empty: Chain<A, Length.zero>
                case cons<k: Length>(head: A, tail: Chain<A, k>): Chain<A, Length.suc(k)>
            }
            public ghost fun copy<A: Type u, n: Length>(index: Length, witness: Chain<A, index>, xs: Chain<A, n>,
                finish: Chain<A, n> -> Chain<A, n>): Chain<A, n> #transparent = when (xs) {
                case Chain.empty => finish(xs)
                case Chain.cons(k, head, tail) =>
                    finish(Chain.cons<A, k>(head, copy(k, tail, tail, { rest: Chain<A, k> -> rest })))
            }
            public ghost fun input(): Chain<Length, Length.suc(Length.zero)> #transparent =
                Chain.cons<Length, Length.zero>(Length.zero, Chain.empty<Length>)
            public ghost fun copied(): Chain<Length, Length.suc(Length.zero)> #transparent =
                copy(Length.zero, Chain.empty<Length>, input(), { rest: Chain<Length, Length.suc(Length.zero)> -> rest })
        """
        val kernel = check(source)
        val input = LymTerm.Const(LName("input"))
        val result = LymTerm.Const(LName("copied"))
        assertTrue(kernel.isDefEq(CoreContext.empty, input, result))
        assertFailsWith<LogicDiagnostic> { check(source.replace("copy(k, tail, tail,", "copy(index, tail, tail,")) }
    }

    @Test
    fun explicitMotiveBindsDependentIndicesInFamilyOrder() {
        val source = """
            public inductive class Tag: Type {
                case plain: Tag
            }
            public inductive class Code<t: Tag>: Type {
                case plain: Code<Tag.plain>
            }
            public inductive class Packed<t: Tag, c: Code<t>>: Type {
                case pack<index: Tag>(code: Code<index>): Packed<index, code>
            }
            public ghost fun unpack<t: Tag, c: Code<t>>(value: Packed<t, c>): Code<t> =
                when (value) motive (index, _, _) { Code<index> } {
                    case Packed.pack(index, code) => code
                }
        """
        check(source)
        assertFailsWith<LogicDiagnostic> { check(source.replace("motive (index, _, _)", "motive (index, _)")) }
        assertFailsWith<LogicDiagnostic> {
            check(source.replace("=> code", "=> Code.plain"))
        }
    }

    @Test
    fun aLaterFixedIndexUsesTheEarlierEqualityAtItsActualCarrier() {
        val source = """
            package lym.core
            universe u
            public inductive class Unit: Type { case unit: Unit }
            public inductive class False: Prop {}
            public inductive class Eq<A: Sort u, left: A, right: A>: Prop {
                case refl(value: A): Eq<A,value,value>
            }
            public inductive class Tag: Type {
                case off: Tag
                case on: Tag
            }
            public inductive class Code<t: Tag>: Type {
                case idle: Code<Tag.off>
                case cold: Code<Tag.on>
                case hot: Code<Tag.on>
            }
            public inductive class Packed<t: Tag, c: Code<t>>: Type {
                case rest: Packed<Tag.off, Code.idle>
                case cool: Packed<Tag.on, Code.cold>
                case warm(value: Tag): Packed<Tag.on, Code.hot>
            }
            public fun read(p: Packed<Tag.on, Code.hot>): Tag =
                when (p) { case Packed.warm(x) => x }
            public theorem atHot(goal: (t: Tag, c: Code<t>, p: Packed<t, c>) -> Prop,
                step: (x: Tag) -> goal(Tag.on, Code.hot, Packed.warm(x)),
                p: Packed<Tag.on, Code.hot>): goal(Tag.on, Code.hot, p) by proof {
                @induct(p) { case Packed.warm(x) => @exact(step(x)) }
            }
        """
        check(source)
        val missing = assertFailsWith<LogicDiagnostic> {
            check(source.replace("case warm(value:", "case also: Packed<Tag.on, Code.hot>\n                case warm(value:"))
        }
        assertContains(missing.message.orEmpty(), "missing constructor case 'lym.core.Packed.also'")
        val explicit = assertFailsWith<LogicDiagnostic> {
            check(source.replace("case Packed.warm(x) => x", "case Packed.cool => Tag.off\n                    case Packed.warm(x) => x"))
        }
        assertContains(explicit.message.orEmpty(), "case 'lym.core.Packed.cool' is unreachable")
        assertFailsWith<LogicDiagnostic> { check(source.replace("@exact(step(x))", "@exact(step(Tag.on))")) }
        val open = assertFailsWith<LogicDiagnostic> {
            check(source.replace("read(p: Packed<Tag.on, Code.hot>", "read<c: Code<Tag.on>>(p: Packed<Tag.on, c>"))
        }
        assertContains(open.message.orEmpty(), "missing constructor case 'lym.core.Packed.cool'")
    }

    @Test
    fun aThirdIndexCanDistinguishCasesAfterDependentTransport() {
        val source = """
            package lym.core
            universe u
            public inductive class Unit: Type { case unit: Unit }
            public inductive class False: Prop {}
            public inductive class Eq<A: Sort u, left: A, right: A>: Prop {
                case refl(value: A): Eq<A,value,value>
            }

            public inductive class Stage: Type { case off: Stage; case on: Stage }
            public inductive class Code<t: Stage>: Type {
                case wait: Code<Stage.off>
                case stop: Code<Stage.on>
                case go: Code<Stage.on>
            }
            public inductive class Slot<t: Stage, c: Code<t>>: Type {
                case hold: Slot<Stage.off, Code.wait>
                case done: Slot<Stage.on, Code.stop>
                case left: Slot<Stage.on, Code.go>
                case right: Slot<Stage.on, Code.go>
            }
            public inductive class Packet<t: Stage, c: Code<t>, s: Slot<t,c>>: Type {
                case a: Packet<Stage.off, Code.wait, Slot.hold>
                case b: Packet<Stage.on, Code.stop, Slot.done>
                case l: Packet<Stage.on, Code.go, Slot.left>
                case r(x: Stage): Packet<Stage.on, Code.go, Slot.right>
            }
            public fun extract(p: Packet<Stage.on, Code.go, Slot.right>): Stage #transparent =
                when (p) { case Packet.r(x) => x }
            public theorem saved(x: Stage): extract(Packet.r(x)) == x by proof { @exact(refl) }
            public theorem atRight(goal: (t: Stage, c: Code<t>, s: Slot<t,c>, p: Packet<t,c,s>) -> Prop,
                step: (x: Stage) -> goal(Stage.on, Code.go, Slot.right, Packet.r(x)),
                p: Packet<Stage.on, Code.go, Slot.right>): goal(Stage.on, Code.go, Slot.right, p) by proof {
                @induct(p) { case Packet.r(x) => @exact(step(x)) }
            }
        """
        check(source)
        // The last two cases agree even on the fourth constructor. Only
        // disjointness of its argument rules out the other stamped bit.
        check(source.substringBefore("public inductive class Packet") + """
            public inductive class Seal<t: Stage, c: Code<t>, s: Slot<t,c>>: Type {
                case stamped(bit: Stage): Seal<Stage.on, Code.go, Slot.right>
                case other: Seal<Stage.on, Code.go, Slot.left>
            }
            public inductive class Token<t: Stage, c: Code<t>, s: Slot<t,c>, k: Seal<t,c,s>>: Type {
                case ignore: Token<Stage.on, Code.go, Slot.left, Seal.other>
                case off: Token<Stage.on, Code.go, Slot.right, Seal.stamped(Stage.off)>
                case on(value: Stage): Token<Stage.on, Code.go, Slot.right, Seal.stamped(Stage.on)>
            }
            public fun extract(p: Token<Stage.on, Code.go, Slot.right, Seal.stamped(Stage.on)>): Stage #transparent =
                when (p) { case Token.on(x) => x }
            public theorem saved(x: Stage): extract(Token.on(x)) == x by proof { @exact(refl) }
        """)
        val missing = assertFailsWith<LogicDiagnostic> {
            check(source.replace("case r(x:", "case alt: Packet<Stage.on, Code.go, Slot.right>\n                case r(x:"))
        }
        assertContains(missing.message.orEmpty(), "missing constructor case 'lym.core.Packet.alt'")
        val explicit = assertFailsWith<LogicDiagnostic> {
            check(source.replace("case Packet.r(x) => x", "case Packet.l => Stage.off\n                    case Packet.r(x) => x"))
        }
        assertContains(explicit.message.orEmpty(), "case 'lym.core.Packet.l' is unreachable")
        val open = assertFailsWith<LogicDiagnostic> {
            check(source.replace("extract(p: Packet<Stage.on, Code.go, Slot.right>",
                "extract<s: Slot<Stage.on, Code.go>>(p: Packet<Stage.on, Code.go, s>"))
        }
        assertContains(open.message.orEmpty(), "missing constructor case 'lym.core.Packet.l'")
        assertFailsWith<LogicDiagnostic> { check(source.replace("@exact(step(x))", "@exact(step(Stage.off))")) }
    }

    @Test
    fun transportedConstructorTagsRemainDisjointWithArbitraryPositions() {
        val source = """
            package lym.core
            universe u
            public inductive class Unit: Type { case unit: Unit }
            public inductive class False: Prop {}
            public inductive class Eq<A: Sort u, left: A, right: A>: Prop {
                case refl(value: A): Eq<A,value,value>
            }

            public inductive class Stage: Type { case off: Stage; case on: Stage }
            public inductive class Code<t: Stage>: Type {
                case wait: Code<Stage.off>
                case stop: Code<Stage.on>
                case go(n: Stage): Code<Stage.on>
            }
            public inductive class Slot<t: Stage, c: Code<t>>: Type {
                case hold: Slot<Stage.off, Code.wait>
                case done: Slot<Stage.on, Code.stop>
                case left(i: Stage): Slot<Stage.on, Code.go(i)>
                case right(i: Stage): Slot<Stage.on, Code.go(i)>
            }
            public inductive class Packet<t: Stage, c: Code<t>, s: Slot<t,c>>: Type {
                case a: Packet<Stage.off, Code.wait, Slot.hold>
                case b: Packet<Stage.on, Code.stop, Slot.done>
                case l(i: Stage): Packet<Stage.on, Code.go(i), Slot.left(i)>
                case r(i: Stage, x: Stage): Packet<Stage.on, Code.go(i), Slot.right(i)>
            }
            public fun extract<n: Stage>(p: Packet<Stage.on, Code.go(n), Slot.right(n)>): Stage #transparent =
                when (p) { case Packet.r(i,x) => x }
            public theorem saved(n: Stage, x: Stage): extract<n>(Packet.r(n,x)) == x by proof { @exact(refl) }
            public theorem atRight<n: Stage>(goal: Prop, ok: goal, p: Packet<Stage.on, Code.go(n), Slot.right(n)>):
                goal by proof { @induct(p) { case Packet.r(i, x) => @exact(ok) } }
        """
        check(source)
        val part = source.substringBefore("public theorem saved")
        check(part.replace("extract<n: Stage>", "fixed").replace("go(n), Slot.right(n)>", "go(Stage.on), Slot.right(Stage.on)>"))
        val skipped = assertFailsWith<LogicDiagnostic> {
            check(part.replace("case r(i:", "case extra(j: Stage): Packet<Stage.on, Code.go(j), Slot.right(j)>\n                case r(i:"))
        }
        assertContains(skipped.message.orEmpty(), "missing constructor case 'lym.core.Packet.extra'")
        val explicit = assertFailsWith<LogicDiagnostic> {
            check(part.replace("case Packet.r(i,x)", "case Packet.l(j) => j\n                    case Packet.r(i,x)"))
        }
        assertContains(explicit.message.orEmpty(), "case 'lym.core.Packet.l' is unreachable")
        val partial = assertFailsWith<LogicDiagnostic> {
            check(part.replace("extract<n: Stage>", "extract<n: Stage, s: Slot<Stage.on, Code.go(n)>>")
                .replace("go(n), Slot.right(n)>", "go(n), s>"))
        }
        assertContains(partial.message.orEmpty(), "missing constructor case 'lym.core.Packet.l'")

        val indexed = source.substringBefore("public inductive class Packet")
            .replace("public inductive class Slot", """
                public fun same(n: Stage): Stage #transparent = n
                public inductive class Slot
            """.trimIndent())
            .replace("case right(i: Stage): Slot<Stage.on, Code.go(i)>",
                "case right(i: Stage): Slot<Stage.on, Code.go(same(i))>") + """
            public inductive class Piece<n: Stage>: Type { case at(index: Stage): Piece<index> }
            public inductive class Delivery<t: Stage, c: Code<t>, s: Slot<t,c>>: Type {
                case left<i: Stage>(x: Piece<i>): Delivery<Stage.on, Code.go(i), Slot.left(i)>
                case right<i: Stage>(x: Piece<i>): Delivery<Stage.on, Code.go(i), Slot.right(i)>
            }
            public fun keep<n: Stage>(p: Delivery<Stage.on, Code.go(n), Slot.right(n)>): Piece<n> #transparent =
                when (p) { case Delivery.right(i,x) => x }
            public theorem keeps<n: Stage>(x: Piece<n>): keep<n>(Delivery.right<n>(x)) == x by proof { @exact(refl) }
        """
        check(indexed)
        // The same spelling in two independent positions fixes neither
        // binder. Returning either field against the outer n is unsound.
        val separate = indexed + """
            public inductive class Pairing<a: Code<Stage.on>, b: Code<Stage.on>>: Type {
                case empty: Pairing<Code.stop, Code.stop>
                case both<i: Stage,j: Stage>(x: Piece<i>,y: Piece<j>): Pairing<Code.go(i),Code.go(j)>
            }
            public fun choose<n: Stage>(p: Pairing<Code.go(n),Code.go(n)>, original: Piece<n>): Piece<n> =
                when (p) { case Pairing.both(i,j,x,y) => original }
        """
        check(separate)
        for (field in listOf("x", "y")) {
            assertFailsWith<LogicDiagnostic> { check(separate.replace("=> original", "=> $field")) }
        }
    }

    @Test
    fun aPairOfEqualWrittenTagsStillTransportsAlongTwoDifferentSlots() {
        val source = """
            package lym.core
            universe u
            public inductive class Unit: Type { case unit: Unit }
            public inductive class False: Prop {}
            public inductive class Eq<A: Sort u, left: A, right: A>: Prop {
                case refl(value: A): Eq<A,value,value>
            }
            public inductive class Flag: Type { case on: Flag; case off: Flag }
            public inductive class Edge<a: Flag, b: Flag>: Type {
                case up: Edge<Flag.off, Flag.on>
                case stop: Edge<Flag.on, Flag.on>
                case stay: Edge<Flag.on, Flag.on>
            }
            public inductive class Hop<a: Flag, b: Flag, e: Edge<a, b>>: Type {
                case first: Hop<Flag.off, Flag.on, Edge.up>
                case last: Hop<Flag.on, Flag.on, Edge.stop>
                case again(x: Flag): Hop<Flag.on, Flag.on, Edge.stay>
            }
            public fun extract(p: Hop<Flag.on, Flag.on, Edge.stay>): Flag #transparent =
                when (p) { case Hop.again(x) => x }
            public theorem saved(x: Flag): extract(Hop.again(x)) == x by proof { @exact(refl) }
        """
        check(source)
        val missing = assertFailsWith<LogicDiagnostic> {
            check(source.replace("p: Hop<Flag.on, Flag.on, Edge.stay>", "p: Hop<Flag.on, Flag.on, Edge.stop>"))
        }
        assertContains(missing.message.orEmpty(), "missing constructor case 'lym.core.Hop.last'")
    }

    @Test
    fun indexedConstructorFieldsSpecializeTheReturnTelescopeAndFixedEndpoints() {
        val source = """
            package lym.core
            universe u
            public inductive class Unit: Type { case unit: Unit }
            public inductive class False: Prop {}
            public inductive class Eq<A: Sort u, left: A, right: A>: Prop {
                case refl(value: A): Eq<A,value,value>
            }
            public inductive class Tag: Type { case idle: Tag; case active: Tag }
            public inductive class Code<t: Tag>: Type {
                case skip: Code<Tag.idle>
                case done: Code<Tag.active>
                case pair(left: Tag, right: Tag): Code<Tag.active>
            }
            public inductive class Part<t: Tag>: Type { case item(value: Tag): Part<value> }
            public inductive class Frame<t: Tag, c: Code<t>>: Type {
                case empty: Frame<Tag.idle, Code.skip>
                case end: Frame<Tag.active, Code.done>
                case both<a: Tag, b: Tag>(left: Part<a>, right: Part<b>): Frame<Tag.active, Code.pair(a,b)>
            }
            public fun second<a: Tag, b: Tag>(p: Frame<Tag.active, Code.pair(a,b)>): Part<b> #transparent =
                when (p) { case Frame.both(i, j, x, y) => y }
            public theorem read<a: Tag, b: Tag>(x: Part<a>, y: Part<b>):
                second<a,b>(Frame.both<a,b>(x,y)) == y by proof { @exact(refl) }
            public theorem finished(p: Frame<Tag.active, Code.done>): p == Frame.end by proof {
                when (p) { case Frame.end => @exact(refl) }
            }
        """
        check(source)
        val function = source.substringBefore("public theorem read")
        assertFailsWith<LogicDiagnostic> { check(function.replace("x, y) => y", "x, y) => x")) }
        val absent = assertFailsWith<LogicDiagnostic> {
            check(source.replace("case end:", "case alternate: Frame<Tag.active, Code.done>\n                case end:"))
        }
        assertContains(absent.message.orEmpty(), "missing constructor case 'lym.core.Frame.alternate'")
        assertFailsWith<LogicDiagnostic> {
            check(function.replace("Frame<Tag.active, Code.pair(a,b)>): Part<b>", "Frame<Tag.active, Code.pair(a,a)>): Part<a>"))
        }
    }

    @Test
    fun anExplicitDependentParameterCanBeRebasedWithoutAnEqualityForAnOpenIndex() {
        val source = """
            package lym.core
            universe u
            public inductive class Unit: Type { case unit: Unit }
            public inductive class False: Prop {}
            public inductive class Eq<A: Sort u, left: A, right: A>: Prop {
                case refl(value: A): Eq<A,value,value>
            }
            public inductive class Code<A: Type u>: Type {
                case left: Code<A>
                case right: Code<A>
            }
            public inductive class Packed<T: Type u, c: Code<T>>: Type (u + 1) {
                case choose<T: Type u>(value: T): Packed<T, Code.left<T>>
                case other<T: Type u>(value: T): Packed<T, Code.right<T>>
            }
            public ghost fun choose<A: Type u>(p: Packed<A, Code.left<A>>): A =
                when (p) { case Packed.choose(T, x) => x }
        """
        check(source)
        assertFailsWith<LogicDiagnostic> { check(source.replace("p: Packed<A, Code.left<A>>", "p: Packed<A, Code.right<A>>")) }
    }

    @Test
    fun fixedIndexProofRefinesTheScrutineeInItsGoal() {
        val source = """
            package lym.core
            universe u
            public inductive class Unit: Type { case unit: Unit }
            public inductive class False: Prop {}
            public inductive class Eq<A: Sort u, left: A, right: A>: Prop {
                case refl(value: A): Eq<A,value,value>
            }
            public inductive class Length: Type {
                case zero: Length
                case next(prior: Length): Length
            }
            public inductive class Chain<n: Length>: Type {
                case empty: Chain<Length.zero>
                case link<k: Length>(tail: Chain<k>): Chain<Length.next(k)>
            }
            public inductive class Position<n: Length>: Type {
                case last<k: Length>: Position<Length.next(k)>
            }
            public theorem split<n: Length>(goal: (size: Length, Chain<size>) -> Prop,
                step: (prior: Length, tail: Chain<prior>) -> goal(Length.next(prior),Chain.link<prior>(tail)),
                value: Chain<Length.next(n)>): goal(Length.next(n),value) by proof {
                when (value) {
                    case Chain.link(prior,tail) => @exact(step(prior,tail))
                }
            }
            public theorem splitAtPosition<n: Length>(goal: (size: Length, Position<size>, Chain<size>) -> Prop,
                step: (prior: Length, tail: Chain<prior>) -> goal(Length.next(prior),Position.last<prior>,Chain.link<prior>(tail)),
                value: Chain<Length.next(n)>): goal(Length.next(n),Position.last<n>,value) by proof {
                when (value) {
                    case Chain.link(prior,tail) => @exact(step(prior,tail))
                }
            }
        """
        val kernel = check(source)
        assertTrue(kernel.environment.lookup(LName("lym.core.split")) != null)
        assertTrue(kernel.environment.lookup(LName("lym.core.splitAtPosition")) != null)
        assertFailsWith<LogicDiagnostic> {
            check(source.replace("Chain<Length.next(n)>): goal(Length.next(n),value)", "Chain<n>): goal(n,value)"))
        }
    }

    @Test
    fun fixedConstructorEndpointsSpecializeEvenWithoutProjectedFields() {
        val source = """
            package lym.core
            universe u
            public inductive class Unit: Type { case unit: Unit }
            public inductive class False: Prop {}
            public inductive class Eq<A: Sort u, left: A, right: A>: Prop {
                case refl(value: A): Eq<A,value,value>
            }
            public inductive class Flag: Type {
                case off: Flag
                case on: Flag
            }
            public inductive class Cell<row: Flag, column: Flag>: Type {
                case origin: Cell<Flag.off, Flag.off>
                case edge: Cell<Flag.on, Flag.off>
                case corner: Cell<Flag.on, Flag.on>
            }
            public theorem atEdge(x: Cell<Flag.on, Flag.off>): x == Cell.edge by proof {
                when (x) { case Cell.edge => @exact(refl) }
            }
            public theorem atCorner(x: Cell<Flag.on, Flag.on>): x == Cell.corner by proof {
                @induct(x) {
                    case Cell.corner => @exact(refl)
                }
            }
        """
        check(source)
        val extra = "case another: Cell<Flag.on, Flag.on>"
        val two = source.replace("case corner:", "$extra\n                case corner:")
        val missing = assertFailsWith<LogicDiagnostic> { check(two) }
        assertContains(missing.message.orEmpty(), "missing constructor case 'lym.core.Cell.another'")
        assertFailsWith<LogicDiagnostic> {
            check(two.replace("case Cell.corner =>", "case Cell.another => @exact(refl)\n                    case Cell.corner =>"))
        }
    }

    @Test
    fun compoundFieldsAndRepeatedFieldsNeverCreateAnEqualityBetweenDistinctBinders() {
        val source = """
            package lym.core
            universe u
            public inductive class Unit: Type { case unit: Unit }
            public inductive class False: Prop {}
            public inductive class Eq<A: Sort u, left: A, right: A>: Prop {
                case refl(value: A): Eq<A,value,value>
            }
            public inductive class Length: Type {
                case zero: Length
                case next(prior: Length): Length
            }
            public inductive class Key: Type {
                case none: Key
                case pair(x: Length, y: Length): Key
            }
            public inductive class Tag<key: Key>: Type {
                case empty: Tag<Key.none>
                case both(a: Length, b: Length): Tag<Key.pair(a,b)>
            }
            public inductive class Entry<k: Length>: Type { case make(n: Length): Entry<n> }
            public inductive class Token<key: Key>: Type {
                case none: Token<Key.none>
                case unknown(k: Key): Token<k>
            }
            public fun retain<n: Length>(p: Token<Key.pair(n,n)>, fixed: Entry<n>): Entry<n> #transparent =
                when (p) { case Token.unknown(k) => fixed }
            public theorem keeps<n: Length>(fixed: Entry<n>):
                retain<n>(Token.unknown(Key.pair(n,n)),fixed) == fixed by proof { @exact(refl) }
            public fun second<n: Length>(s: Tag<Key.pair(n,Length.next(n))>): Entry<Length.next(n)> =
                when (s) { case Tag.both(a,b) => Entry.make(b) }
            public theorem shadow<n: Length>(P: (k: Key, t: Tag<k>) -> Prop, s: Tag<Key.pair(n,n)>):
                (n: Length) -> P(Key.pair(n,n),Tag.both(n,n)) -> P(Key.pair(n,n),Tag.both(n,n)) by proof {
                when (s) {
                    case Tag.both(a,b) => {
                        @intro(j)
                        @intro(h)
                        @exact(h)
                    }
                }
            }
            public theorem diagonal<n: Length>(P: (k: Key, t: Tag<k>) -> Prop,
                step: (a: Length,b: Length) -> P(Key.pair(a,b),Tag.both(a,b)), s: Tag<Key.pair(n,n)>):
                P(Key.pair(n,n),s) by proof {
                when (s) { case Tag.both(a,b) => @exact(step(a,b)) }
            }
        """
        check(source)
        assertFailsWith<LogicDiagnostic> { check(source.replace("Entry.make(b)", "Entry.make(a)")) }
        assertFailsWith<LogicDiagnostic> { check(source.replace("step(a,b)", "step(a,a)")) }
        assertFailsWith<LogicDiagnostic> { check(source.replace("Key.pair(n,Length.next(n))", "Key.none")) }
    }

    @Test
    fun fixedIndexDefaultsCoverOnlyReachableConstructors() {
        fun install(rows: String) {
            installMatches("IndexedDefault.lymx", """
                package lym.core
                universe u
                public inductive class Unit: Type { case unit: Unit }
                public inductive class False: Prop {}
                public inductive class Bool: Type { case true: Bool; case false: Bool }
                public inductive class Eq<A: Sort u, left: A, right: A>: Prop {
                    case refl(value: A): Eq<A,value,value>
                }
                public inductive class Flag: Type { case low: Flag; case high: Flag }
                public inductive class Tag<flag: Flag>: Type {
                    case off: Tag<Flag.low>
                    case first: Tag<Flag.high>
                    case second: Tag<Flag.high>
                }
                public fun select(tag: Tag<Flag.high>): Flag #transparent = when (tag) {
                    $rows
                }
                public theorem selectsFirst(): select(Tag.first) == Flag.low by proof { @exact(refl) }
                public theorem selectsSecond(): select(Tag.second) == Flag.high by proof { @exact(refl) }
            """.trimIndent())
        }

        install("case Tag.first => Flag.low\ncase _ => Flag.high")
        install("case Tag.first if false => Flag.high\ncase Tag.first => Flag.low\ncase Tag.second => Flag.high")
        val redundant = assertFailsWith<LogicDiagnostic> {
            install("case Tag.first => Flag.low\ncase Tag.second => Flag.high\ncase _ => Flag.low")
        }
        assertContains(redundant.message.orEmpty(), "unreachable default '_'")
        val impossible = assertFailsWith<LogicDiagnostic> {
            install("case Tag.off => Flag.low\ncase _ => Flag.high")
        }
        assertContains(impossible.message.orEmpty(), "constructor case 'lym.core.Tag.off' is unreachable")
    }

    @Test
    fun nestedRowsShareTheCheckedConstructorFieldsInValuesAndProofs() {
        val rows = listOf(
            "case Packet.pair(Flag.on(), _) => Flag.on",
            "case Packet.pair(Flag.off(), Flag.on()) => Flag.off",
            "case Packet.pair(Flag.off(), Flag.off()) => Flag.on",
        )
        fun install(rows: List<String>) {
            installMatches("NestedRows.lymx", """
                package lym.core
                universe u
                public inductive class Eq<A: Sort u, left: A, right: A>: Prop {
                    case refl(value: A): Eq<A,value,value>
                }
                public inductive class Flag: Type { case off: Flag; case on: Flag }
                public inductive class Packet: Type { case pair(first: Flag, second: Flag): Packet }
                public fun select(packet: Packet): Flag #transparent = when (packet) {
                    ${rows.joinToString("\n")}
                }
                public theorem first(): select(Packet.pair(Flag.on,Flag.off)) == Flag.on by proof { @exact(refl) }
                public theorem second(): select(Packet.pair(Flag.off,Flag.on)) == Flag.off by proof { @exact(refl) }
                public theorem last(): select(Packet.pair(Flag.off,Flag.off)) == Flag.on by proof { @exact(refl) }

                public inductive class Choice<P: Prop,Q: Prop>: Type {
                    case left(other: Q,witness: P): Choice<P,Q>
                    case right(witness: P,other: Q): Choice<P,Q>
                }
                public inductive class Wrapped<P: Prop,Q: Prop>: Type {
                    case wrap(choice: Choice<P,Q>): Wrapped<P,Q>
                }
                public theorem extract<P: Prop,Q: Prop>(wrapped: Wrapped<P,Q>): P by proof {
                    when (wrapped) {
                        case Wrapped.wrap(Choice.left(_, evidence)) => @exact(evidence)
                        case Wrapped.wrap(Choice.right(evidence, _)) => @exact(evidence)
                    }
                }
            """.trimIndent())
        }

        install(rows)
        install(rows.reversed())
        val missing = assertFailsWith<LogicDiagnostic> { install(rows.dropLast(1)) }
        assertContains(missing.message.orEmpty(), "missing constructor case 'lym.core.Flag.off'")
        val overlap = assertFailsWith<LogicDiagnostic> { install(rows + "case Packet.pair(_, Flag.off()) => Flag.off") }
        assertContains(overlap.message.orEmpty(), "overlapping or duplicate pattern branches")
        val redundant = assertFailsWith<LogicDiagnostic> { install(rows + "case _ => Flag.off") }
        assertContains(redundant.message.orEmpty(), "unreachable default '_'")
    }

    @Test
    fun splittingEarlierFieldsRefinesTheFamilyOfLaterFields() {
        installMatches("DependentRows.lymx", """
            package lym.core
            universe u
            public inductive class Eq<A: Sort u, left: A, right: A>: Prop {
                case refl(value: A): Eq<A,value,value>
            }
            public inductive class Flag: Type { case off: Flag; case on: Flag }
            public inductive class Low: Type { case absent: Low }
            public inductive class High: Type { case first: High; case second: High }
            public fun fieldType(flag: Flag): Type #transparent = when (flag) {
                case Flag.on => High
                case Flag.off => Low
            }
            public inductive class Packet: Type { case pair(first: Flag, second: fieldType(first)): Packet }
            public fun select(packet: Packet): Flag #transparent = when (packet) {
                case Packet.pair(Flag.on(), High.first()) => Flag.on
                case Packet.pair(Flag.on(), High.second()) => Flag.off
                case Packet.pair(Flag.off(), Low.absent()) => Flag.off
            }
            public theorem first(): select(Packet.pair(Flag.on,High.first)) == Flag.on by proof { @exact(refl) }
            public theorem other(): select(Packet.pair(Flag.off,Low.absent)) == Flag.off by proof { @exact(refl) }
        """.trimIndent())
    }

    @Test
    fun anAlternativeGuardResumesAtTheNextAuthoredRow() {
        val rows = listOf(
            "case Packet.triple(true(), _, flag) | Packet.triple(flag, true(), _) if flag => Outcome.first",
            "case Packet.triple(_, flag, _) if flag => Outcome.second",
            "case Packet.empty => Outcome.fallback",
            "case _ => Outcome.fallback",
        )
        fun install(rows: List<String>, observations: String = "") {
            installMatches("GuardedRows.lymx", """
                package lym.core
                universe u
                public inductive class Eq<A: Sort u, left: A, right: A>: Prop {
                    case refl(value: A): Eq<A,value,value>
                }
                public inductive class Bool: Type { case true: Bool; case false: Bool }
                public inductive class Packet: Type {
                    case triple(first: Bool, second: Bool, third: Bool): Packet
                    case empty: Packet
                }
                public inductive class Outcome: Type {
                    case first: Outcome; case second: Outcome; case fallback: Outcome
                }
                private fun accept(actual: Bool): Outcome #requires { actual == true } = Outcome.first
                private fun resume(actual: Bool, outer: Bool): Outcome #requires { actual == false } =
                    if (outer) Outcome.second else Outcome.fallback
                public fun scoped(packet: Packet, flag: Bool): Outcome #transparent = when (packet) {
                    case Packet.triple(flag, _, _) if flag => accept(flag)
                    case Packet.triple(actual, _, _) => resume(actual, flag)
                    case _ if flag => Outcome.second
                    case Packet.empty => Outcome.fallback
                }
                public fun select(packet: Packet): Outcome #transparent = when (packet) {
                    ${rows.joinToString("\n")}
                }
                $observations
            """.trimIndent())
        }

        install(rows, """
            public theorem first(): select(Packet.triple(true,false,true)) == Outcome.first by proof { @exact(refl) }
            public theorem next(): select(Packet.triple(true,true,false)) == Outcome.second by proof { @exact(refl) }
            public theorem neither(): select(Packet.triple(false,false,false)) == Outcome.fallback by proof { @exact(refl) }
            public theorem originalScope(): scoped(Packet.triple(false,false,false),true) == Outcome.second by proof { @exact(refl) }
            public theorem wildcardGuard(): scoped(Packet.empty,true) == Outcome.second by proof { @exact(refl) }
        """.trimIndent())
        val alwaysAcceptAlternative = listOf(rows.first().replace("if flag", "if true")) + rows.drop(1)
        install(alwaysAcceptAlternative, """
            public theorem secondAlternative(): select(Packet.triple(false,true,false)) == Outcome.first by proof { @exact(refl) }
        """.trimIndent())
        val exhausted = assertFailsWith<LogicDiagnostic> { install(rows.dropLast(1)) }
        assertContains(exhausted.message.orEmpty(), "pattern guard can fail without a matching fallback")
        val overlap = assertFailsWith<LogicDiagnostic> { install(rows.map { it.replace(" if flag", "") }) }
        assertContains(overlap.message.orEmpty(), "overlapping")

        val shadowed = rows.first().replace("Packet.triple(flag, true(), _)", "Packet.triple(true(), flag, _)")
        val shadowedAlternative = assertFailsWith<LogicDiagnostic> { install(listOf(shadowed) + rows.drop(1)) }
        assertContains(shadowedAlternative.message.orEmpty(), "or-pattern alternative is shadowed by an earlier pattern")
    }

    @Test
    fun alternativeBindingsAreComparedAfterDependentFieldRefinement() {
        val source = """
            package lym.core
            universe u
            public inductive class Eq<A: Sort u, left: A, right: A>: Prop {
                case refl(value: A): Eq<A,value,value>
            }
            public inductive class Bool: Type { case true: Bool; case false: Bool }
            public inductive class Other: Type { case item: Other }
            public fun fieldType(flag: Bool): Type #transparent = when (flag) {
                case true => Bool
                case false => Bool
            }
            public inductive class Packet: Type {
                case pair(flag: Bool, value: fieldType(flag)): Packet
            }
            public fun select(packet: Packet, enabled: Bool): Bool = when (packet) {
                case Packet.pair(true(), value) | Packet.pair(false(), value) if enabled => true
                case _ => false
            }
            public inductive class Either: Type {
                case left(tag: Bool, item: fieldType(tag)): Either
                case right(tag: Bool, item: fieldType(tag)): Either
            }
            public fun preserveTag(packet: Either): Bool = when (packet) {
                case Either.left(tag, item) | Either.right(tag, item) => tag
            }
            public inductive class Marker: Type { case left(value: Bool): Marker; case right(value: Bool): Marker }
            public inductive class Shared: Type { case wrap(tag: Bool, item: fieldType(tag), choose: Marker): Shared }
            public fun preserveSharedDependency(packet: Shared): Bool = when (packet) {
                case Shared.wrap(_, item, Marker.left(_)) | Shared.wrap(_, item, Marker.right(_)) => true
            }
        """.trimIndent()

        installMatches("DependentAlternatives.lymx", source)
        val mismatched = assertFailsWith<LogicDiagnostic> {
            installMatches("DependentAlternatives.lymx", source.replace("case false => Bool", "case false => Other"))
        }
        assertContains(mismatched.message.orEmpty(), "or-pattern alternatives must have convertible binding types")
    }

    private fun installMatches(file: String, text: String) {
        val source = parseLogic(SourceFile(file, text))
        val elaborator = SourceElaborator(source)
        ModuleInstallation().install("lym.core") {
            for (declaration in source.declarations) {
                when (val item = elaborator.elaborate(declaration, queryKernel(), ::queryCallable, ::queryRecordAccessor)) {
                    is DeclarationCandidate.Inductive -> inductive(item.inductive, item.exported, item.hiddenMembers, item.ghostParameters)
                    is DeclarationCandidate.Definition -> define(item.declaration, item.exported, item.exportEquation,
                        item.typeAlias, item.callSignature)
                    is DeclarationCandidate.Program -> program(item.sir, item.definition, item.certificate, item.exported, item.exportEquation)
                    is DeclarationCandidate.Theorem -> theorem(item.declaration, item.exported)
                    else -> error("unexpected declaration in match fixture")
                }
            }
        }
    }
}
