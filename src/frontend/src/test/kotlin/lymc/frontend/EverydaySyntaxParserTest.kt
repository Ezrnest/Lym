package lymc.frontend

import lymc.frontend.ast.*
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class EverydaySyntaxParserTest {
    @Test
    fun recordsAndAliasesEndBeforeGroupsWithoutExplicitVisibility() {
        val (program, diagnostics) = parse("""
            trusted package types
            inductive class Box<A: Type>(item: A): Type
            mutual {
                inductive class Left: Type { case next(x: Right): Left }
                inductive class Right: Type { case back(x: Left): Right }
            }
            type Bare = Nat
            rulegroup facts { lemma }
            type Label = Box<rulegroup>
            native add for plus using jvm "lib.jar" "digest" "Owner.add" assumes lawOfAdd
        """)
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        assertEquals(5, program.declarations.size)
        assertEquals("Type", assertIs<InductiveClassDecl>(program.declarations[0]).sort?.render())
        assertEquals(listOf("Left", "Right"), assertIs<MutualInductiveDecl>(program.declarations[1]).families.map { it.name })
        assertEquals("Nat", assertIs<TypeAliasDecl>(program.declarations[2]).body.render())
        assertEquals("facts", assertIs<RuleGroupDecl>(program.declarations[3]).name)
        assertEquals("Box<rulegroup>", assertIs<TypeAliasDecl>(program.declarations[4]).body.render())
        assertEquals("add", program.nativeBindings.single().name)
    }

    @Test
    fun contextualDeclarationWordsStillNameTypes() {
        for (name in listOf("rulegroup", "native", "ref")) {
            val (program, diagnostics) = parse("""
                type Alias = $name
                interface Empty {}
                type F = Nat -> $name
                type G = labels.$name
            """)
            assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
            assertEquals(listOf(name, "Nat -> $name", "labels.$name"),
                program.declarations.filterIsInstance<TypeAliasDecl>().map { it.body.render() })
        }
    }

    @Test
    fun checkIsAnExpressionAndUsesOrdinaryValueBindings() {
        val fn = function("""
            fun test(flag: Bool): Bool {
                val h = check { flag } by proof { @assumption() }
                use(h, check { flag })
            }
        """)
        val body = assertIs<Expr.Block>(fn.body)
        val local = assertIs<ValStmt>(body.statements.single())
        assertEquals("h", local.name)
        assertEquals("check { flag } by proof { ... }", assertIs<Expr.Check>(local.value).render())
        assertIs<Expr.Check>(assertIs<Expr.Call>(body.result).args.last())
        val (_, diagnostics) = parse("fun invalid(): Unit { check(h) { true } }")
        assertTrue(diagnostics.any { "val name = check" in it.message })
    }

    @Test
    fun preconditionNamesDoNotChangeTheCheckModeOrFailureClause() {
        val fn = function("""
            fun guarded(x: Nat, issue: Failure): Nat
                #requires static { permitted(x) }
                #requires static { valid: inRange(x) }
                #requires { positive(x) }
                #requires { ready: usable(x, valid) } else throw issue
            = x
        """)
        val requirements = fn.contracts.map { assertIs<Requires>(it) }
        assertEquals(listOf(null, "valid", null, "ready"), requirements.map { it.proofName })
        assertEquals(listOf(true, true, false, false), requirements.map { it.isStatic })
        assertEquals(listOf("permitted(x)", "inRange(x)", "positive(x)", "usable(x, valid)"),
            requirements.map { it.expr.render() })
        assertEquals(listOf(null, null, null, "issue"), requirements.map { it.error?.render() })
    }

    @Test
    fun onlyALeadingNameAndColonBindPreconditionEvidence() {
        val fn = function("""
            fun guarded(flag: Bool): Bool
                #requires { flag }
                #requires { static: flag }
                #requires static { (x: Nat) -> x == x }
            = flag
        """)
        val clauses = fn.contracts.map { assertIs<Requires>(it) }
        assertEquals(listOf(null, "static", null), clauses.map { it.proofName })
        assertEquals(listOf(false, false, true), clauses.map { it.isStatic })
        assertIs<Expr.Pi>(clauses.last().expr)
    }

    @Test
    fun callablePreconditionsRetainBindingAndOrderWhenRendered() {
        val type = "fun(x: Nat, y: Nat): Nat #nothrow #requires static { same: x == y } " +
            "#requires static { stable: same == same } #requires static { y == 0 }"
        val (program, diagnostics) = parse("type Guarded = $type")
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val callable = assertIs<TypeAst.Callable>(assertIs<TypeAliasDecl>(program.declarations.single()).body)
        assertEquals(listOf("same", "stable", null), callable.requirements.map { it.proofName })
        assertEquals(type, callable.render())
    }

    @Test
    fun retiredPreconditionsSuggestBracesAndRecoverAtTheNextClause() {
        for (prefix in listOf("#requires", "#requires static")) {
            for (legacy in listOf("(valid: accepted(flag))", "(valid) { flag }")) {
                val (program, diagnostics) = parse("""
                    fun keep(flag: Bool): Bool $prefix $legacy #ensures { result == flag } = flag
                """)
                assertTrue("$prefix { valid: condition }" in diagnostics.single().message, "$prefix $legacy")
                val fn = assertIs<FunDecl>(program.declarations.single())
                assertIs<Ensures>(fn.contracts.last())
                assertEquals("flag", fn.body?.render())
            }
        }
    }

    @Test
    fun noThrowProofAndContractsKeepTheirOwnScopes() {
        val declared = function("fun main(): Bool #nothrow = true")
        assertTrue(declared.noThrow)
        assertEquals(null, declared.noThrowProof)
        val certified = function("""
            fun main(flag: Bool): Bool #nothrow by proof { @exact(outcome) }
                #requires { valid: flag == true }
                #ensures { result == true }
            = flag
        """)
        assertTrue(certified.noThrow)
        val action = assertIs<ProofStmt.Action>(certified.noThrowProof?.statements?.single())
        assertEquals("outcome", assertIs<Expr.Name>(action.args.single()).value)
        assertEquals("valid", assertIs<Requires>(certified.contracts.first()).proofName)
        assertIs<Ensures>(certified.contracts.last())
    }

    @Test
    fun exceptionSyntaxKeepsErrorsOnTheCallableThatCanFail() {
        val fn = function("""
            fun recover(
                parse: fun(input: Input): Output<input> #throws ParseFailure,
                prepare: Unit -> (fun(Input): Output #throws { ParseFailure, RangeFailure }),
                input: Input
            ): Output #throws { RangeFailure, ReportFailure<Input> }
                #requires { true }
            = try { parse(input) } catch {
                case ParseFailure.Invalid(location) => throw ReportFailure(input, location)
                case ParseFailure.Empty => prepare(unit)(input)
            }
        """)
        assertEquals(listOf("RangeFailure", "ReportFailure<Input>"), fn.throwsTypes?.map { it.render() })
        val parse = assertIs<TypeAst.Callable>(fn.params[0].type)
        assertEquals("input", parse.params.single().name)
        assertEquals("Output<input>", parse.result.render())
        assertEquals(listOf("ParseFailure"), parse.throwsTypes.map { it.render() })
        val prepare = assertIs<TypeAst.Pi>(fn.params[1].type)
        assertEquals(listOf("ParseFailure", "RangeFailure"),
            assertIs<TypeAst.Callable>(prepare.codomain).throwsTypes.map { it.render() })
        assertIs<Requires>(fn.contracts.single())
        val body = assertIs<Expr.Try>(fn.body)
        assertIs<Expr.Call>(body.body.result)
        assertEquals("ParseFailure.Invalid", assertIs<Pattern.Constructor>(body.handlers.first().pattern).name)
        assertIs<Expr.Call>(assertIs<Expr.Throw>(body.handlers.first().body).value)
        assertEquals("ParseFailure.Empty", assertIs<Pattern.Constructor>(body.handlers.last().pattern).name)
    }

    @Test
    fun declaresNullaryConstructorsWithAnExplicitCaseWithoutParens() {
        val (_, accepted) = parse("inductive class Signal: Type { case ready: Signal }")
        assertTrue(accepted.isEmpty(), accepted.joinToString("\n"))
        val (_, emptyCase) = parse("inductive class Signal: Type { case ready(): Signal }")
        assertTrue(emptyCase.any { it.message == "omit parentheses for a nullary constructor" })
        val (_, emptyPrimary) = parse("inductive class Signal(): Type")
        assertTrue(emptyPrimary.any { it.message == "use an explicit case for a nullary constructor" })
    }

    @Test
    fun malformedExceptionSyntaxReportsErrors() {
        val sources = listOf(
            "fun invalid(): Bool #throws {} = true",
            "fun invalid(f: fun(Bool): Bool #throws {}): Bool = true",
            "fun invalid(f: Bool -> (Bool #throws Failure)): Bool = true",
            "fun invalid(): Bool = try { true }",
            "fun invalid(): Bool = try { true } catch {}",
            "fun invalid(): Bool = try true catch { case _ => false }",
            "fun invalid(): Bool #nothrow #throws Failure = true",
            "fun invalid(): Bool #throws Failure #nothrow = true",
            "fun invalid(): Bool #nothrow #nothrow = true",
            "fun invalid(): Bool #nothrow by = true",
        )
        for (source in sources) {
            val (_, diagnostics) = parse(source)
            assertTrue(diagnostics.isNotEmpty(), source)
        }
    }

    @Test
    fun listLiteralsIndexingAndTrailingLambdasCompose() {
        val function = function("""
            fun main(): Nat {
                val xs: List<Nat> = [3, 1, 2,]
                val ys = xs.map { x -> x + 1 }.filter { item -> item > 1 }
                val nested: List<List<Nat>> = [[], [0]]
                return ys[0]
            }
        """)
        val block = assertIs<Expr.Block>(function.body)
        val xs = assertIs<ValStmt>(block.statements[0])
        assertEquals(listOf("3", "1", "2"), assertIs<Expr.ListLiteral>(xs.value).elements.map { it.render() })
        val filtered = assertIs<Expr.Call>(assertIs<ValStmt>(block.statements[1]).value)
        assertEquals("filter", assertIs<Expr.Field>(filtered.callee).name)
        val filterLambda = assertIs<Expr.Lambda>(filtered.args.single())
        assertIs<TypeAst.Hole>(filterLambda.params.single().type)
        val mapped = assertIs<Expr.Call>(assertIs<Expr.Field>(filtered.callee).target)
        assertEquals("map", assertIs<Expr.Field>(mapped.callee).name)
        val nested = assertIs<Expr.ListLiteral>(assertIs<ValStmt>(block.statements[2]).value)
        assertTrue(assertIs<Expr.ListLiteral>(nested.elements.first()).elements.isEmpty())
        val access = assertIs<Expr.Index>(assertIs<ReturnStmt>(block.statements.last()).value)
        assertEquals("ys", access.target.render())
        assertEquals(0, assertIs<Expr.IntLiteral>(access.index).value.toInt())
        assertEquals(5, access.span.start.line)
    }

    @Test
    fun aTrailingLambdaUsesTheLastArgumentPosition() {
        val declaration = function("fun main(): Nat = use(1, { x -> x }) { y -> y }")
        val call = assertIs<Expr.Call>(declaration.body)
        assertEquals(3, call.args.size)
        assertIs<Expr.Lambda>(call.args[1])
        assertIs<Expr.Lambda>(call.args[2])
        val (_, diagnostics) = parse("fun main(): Nat = use(1) { x -> x } { y -> y }")
        assertTrue(diagnostics.any { it.message == "only the last argument may be a trailing lambda" })
    }

    @Test
    fun namedCallArgumentsKeepTheirSourceOrderAndEvidence() {
        val declaration = function("""
            fun main(): Nat = service.choose(1, right = input(value = 2), left = 3) using (legal) gives (checked)
        """)
        val call = assertIs<Expr.Call>(declaration.body)
        assertEquals(listOf(null, "right", "left"), call.argumentNames)
        assertEquals(listOf("1", "input(value = 2)", "3"), call.args.map(Expr::render))
        assertEquals(listOf("value"), assertIs<Expr.Call>(call.args[1]).argumentNames)
        assertEquals("legal", call.using.single().proof.render())
        assertEquals("checked", call.gives?.name)
        assertEquals("service.choose(1, right = input(value = 2), left = 3)", call.render())
    }

    @Test
    fun namedValueApplicationsAreParsedInsideTypesAndPropositions() {
        val declaration = function("""
            fun main(value: Sized<choose(right = 2, left = 1)>): Good(item = value)
                #requires { admits(item = value) }
            = make(item = value)
        """)
        val size = assertIs<TypeAst.App>(declaration.params.single().type)
        assertTrue(size.argumentNames.isEmpty())
        val index = assertIs<TypeAst.App>(size.args.single())
        assertTrue(index.isValueApplication)
        assertEquals(listOf("right", "left"), index.argumentNames)
        assertEquals("Sized<choose(right = 2, left = 1)>", size.render())
        assertEquals(listOf("item"), assertIs<TypeAst.App>(declaration.returnType).argumentNames)
        val requirement = assertIs<Requires>(declaration.contracts.single())
        assertEquals(listOf("item"), assertIs<Expr.Call>(requirement.expr).argumentNames)
    }

    @Test
    fun duplicateNamesAndPositionalSuffixesReportArgumentErrors() {
        val cases = listOf(
            "fun main(): Nat = choose(left = 1, left = 2)" to "duplicate named argument 'left'",
            "fun main(): Nat = choose(left = 1, 2)" to "positional argument cannot follow a named argument",
            "fun main(): Nat = choose(left = 1) { x -> x }" to "positional argument cannot follow a named argument",
            "fun main(value: Sized<choose(left = 1, 2)>): Nat = 1" to "positional argument cannot follow a named argument",
        )
        for ((text, expected) in cases) {
            val (_, diagnostics) = parse(text)
            assertTrue(diagnostics.any { it.message == expected }, diagnostics.joinToString("\n"))
        }
    }

    @Test
    fun unicodeCharactersKeepCodeUnitsAndPrimedIdentifiers() {
        val source = SourceFile("characters.lym", """
            fun mark'(): Char = '\uD800'
            fun han(): Char = '林'
            fun tab(): Char = '\t'
            fun quote(): Char = '\''
            fun text(): String = "林\uD83D\uDE00\r\n"
        """.trimIndent())
        val tokens = Lexer(source).lex()
        assertEquals(TokenKind.IDENT, tokens.first { it.text == "mark'" }.kind)
        val (program, diagnostics) = Parser(tokens).parseProgram()
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val bodies = program.declarations.filterIsInstance<FunDecl>().map { it.body }
        assertEquals(0xd800, assertIs<Expr.CharLiteral>(bodies[0]).value.code)
        assertEquals('林', assertIs<Expr.CharLiteral>(bodies[1]).value)
        assertEquals('\t', assertIs<Expr.CharLiteral>(bodies[2]).value)
        assertEquals('\'', assertIs<Expr.CharLiteral>(bodies[3]).value)
        assertEquals("林😀\r\n", assertIs<Expr.StringLiteral>(bodies[4]).value)
    }

    @Test
    fun invalidCharacterAndStringLiteralsProduceDiagnostics() {
        for (literal in listOf("''", "'ab'", "'😀'", "'\\q'", "'\\u12x4'", "'a", "\"unfinished")) {
            val prefix = "fun main(): Char = "
            val (_, diagnostics) = Parser(Lexer(SourceFile("invalid-literal.lym",
                "$prefix$literal")).lex()).parseProgram()
            assertTrue(diagnostics.isNotEmpty(), literal)
            assertTrue(diagnostics.any { it.span?.start?.column == prefix.length + 1 }, literal)
        }
    }

    @Test
    fun pairsDestructureAndFiniteRangesKeepTheirOwnAst() {
        val block = assertIs<Expr.Block>(function("""
            fun main(): Unit {
                val pair = ("Lym", 3)
                val (name, version) = pair
                for (i in 0..<version + 1) {
                    val selected = name[i]
                }
            }
        """).body)
        val pair = assertIs<Expr.PairLiteral>(assertIs<ValStmt>(block.statements[0]).value)
        assertEquals("Lym", assertIs<Expr.StringLiteral>(pair.first).value)
        assertEquals(listOf("name", "version"), assertIs<DestructureValStmt>(block.statements[1]).bindings)
        val loop = assertIs<ForStmt>(block.statements[2])
        assertEquals("i", assertIs<Pattern.Binding>(loop.pattern).name)
        val range = assertIs<Expr.Range>(assertIs<Expr.Field>(assertIs<Expr.Call>(loop.traversal).callee).target)
        assertIs<Expr.IntLiteral>(range.start)
        assertEquals("+", assertIs<Expr.Binary>(range.end).op)
        val access = assertIs<Expr.Index>(assertIs<ValStmt>(loop.body.statements.single()).value)
        assertEquals("i", access.index.render())
    }

    @Test
    fun indexedForHasInvariantsAndBlockBody() {
        val block = assertIs<Expr.Block>(function("""
            fun count(xs: List<Nat>): Nat {
                var total: Nat = 0
                for ((key, x) in xs.withIndex()) progress (_, i)
                    #invariant { total == xs.take(i).sum() }
                {
                    total = total + x
                }
                return total
            }
        """).body)
        val loop = assertIs<ForStmt>(block.statements[1])
        val pair = assertIs<Pattern.Constructor>(loop.pattern)
        assertEquals("Pair.intro", pair.name)
        assertEquals(listOf("key", "x"), pair.args.map { assertIs<Pattern.Binding>(it).name })
        assertEquals(ForProgress(null, "i"), loop.progress)
        assertIs<Invariant>(loop.contracts.single())
        assertIs<AssignStmt>(loop.body.statements.single())
        val traversal = assertIs<Expr.Field>(assertIs<Expr.Call>(loop.traversal).callee)
        assertEquals("traversal", traversal.name)
        assertEquals("withIndex", assertIs<Expr.Field>(assertIs<Expr.Call>(traversal.target).callee).name)
    }

    @Test
    fun receiverDeclarationsBecomeExplicitFirstParameters() {
        val (program, diagnostics) = parse("""
            public fun map<A: Type, B: Type>(this: List<A>, transform: A -> B): List<B> = this
            public fun empty(this: String): Bool = false
        """)
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val mapped = assertIs<FunDecl>(program.declarations[0])
        assertTrue(mapped.name.startsWith("List.map\$overload"))
        assertEquals("map", mapped.extensionMemberName)
        assertTrue(FunModifier.EXTENSION in mapped.modifiers)
        assertEquals(listOf("this", "transform"), mapped.params.map { it.name })
        assertEquals("List<A>", mapped.params.first().type.render())
        val empty = assertIs<FunDecl>(program.declarations[1])
        assertTrue(empty.name.startsWith("String.empty\$overload"))
        assertEquals("empty", empty.extensionMemberName)
        assertEquals("String", empty.params.single().type.render())
    }

    @Test
    fun receiverOverloadsUseStableAlphaNormalizedParameterSignatures() {
        val (program, diagnostics) = parse("""
            public fun pick(this: Box): Bool = true
            public fun pick(this: Box, value: Bool): Bool = value
            public fun pick(this: Box, value: Nat): Nat = value
            public fun map<A: Type>(this: Box<A>, convert: A -> A): Box<A> = this
            public fun map<B: Type>(this: Box<B>, renamed: B -> B): Bool = true
            public fun ordinary(value: Bool): Bool = value
        """)
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val functions = program.declarations.filterIsInstance<FunDecl>()
        assertEquals(3, functions.take(3).map { it.name }.toSet().size)
        assertTrue(functions.take(3).all { it.extensionMemberName == "pick" })
        assertEquals(functions[3].name, functions[4].name, "result types and binder spelling cannot distinguish overloads")
        assertEquals("ordinary", functions.last().name)
        assertEquals(null, functions.last().extensionMemberName)
        val (repeated, repeatedDiagnostics) = parse("public fun pick(this: Box, renamed : Nat) : Nat = renamed")
        assertTrue(repeatedDiagnostics.isEmpty(), repeatedDiagnostics.joinToString("\n"))
        assertEquals(functions[2].name, assertIs<FunDecl>(repeated.declarations.single()).name)
    }

    @Test
    fun lessThanStopsBeforeTheNextStatementOrDeclaration() {
        val (program, diagnostics) = parse("""
            fun before(xs: List<Nat>, i: Nat): Bool = i < xs.size
            fun after(n: Nat): Bool = n > 0
            fun guarded(xs: List<Nat>, i: Nat): Nat {
                if (i < xs.size) { return xs[i] }
                return 0
            }
        """)
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        assertEquals("<", assertIs<Expr.Binary>(assertIs<FunDecl>(program.declarations[0]).body).op)
        assertEquals(">", assertIs<Expr.Binary>(assertIs<FunDecl>(program.declarations[1]).body).op)
    }

    @Test
    fun lambdaBodiesCanContainLocalBindingsAndMultipleParameters() {
        val function = function("""
            fun total(xs: List<Nat>): Nat =
                xs.fold(0) { acc, x ->
                    val next = acc + x
                    next
                }
        """)
        val call = assertIs<Expr.Call>(function.body)
        assertEquals(2, call.args.size)
        val lambda = assertIs<Expr.Lambda>(call.args.last())
        assertEquals(listOf("acc", "x"), lambda.params.map { it.name })
        val body = assertIs<Expr.Block>(lambda.body)
        assertIs<ValStmt>(body.statements.single())
        assertEquals("next", body.result?.render())
    }

    @Test
    fun malformedDestructuringReportsBindingErrors() {
        for (bindings in listOf("(x)", "(x, y, z)", "(x, x)")) {
            val (_, diagnostics) = parse("fun main(): Unit { val $bindings = (0, 1) }")
            assertTrue(diagnostics.any { "destructuring" in it.message }, bindings)
        }
        val (_, diagnostics) = parse("fun main(): Unit { for ((x, x) in []) {} }")
        assertTrue(diagnostics.any { "distinct names" in it.message })
    }

    private fun function(text: String): FunDecl {
        val (program, diagnostics) = parse(text)
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        return assertIs<FunDecl>(program.declarations.single())
    }

    private fun parse(text: String) =
        Parser(Lexer(SourceFile("everyday.lym", text.trimIndent())).lex()).parseProgram()
}
