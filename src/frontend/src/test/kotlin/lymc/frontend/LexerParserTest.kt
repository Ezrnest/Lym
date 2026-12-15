package lymc.frontend

import lymc.frontend.ast.*
import lymc.frontend.ast.TypeAst
import lymc.frontend.ast.render
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class LexerParserTest {
    @Test fun mapsDistinguishDifferentRevisionsOfOneSourceFile() {
        fun parse(value: Int): Program {
            val file = SourceFile("same.lymx", "fun answer(): Nat = $value")
            val (program, diagnostics) = Parser(Lexer(file).lex()).parseProgram()
            assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
            return program
        }
        val revisions = mapOf(parse(1) to "first", parse(2) to "second")
        assertEquals("first", revisions[parse(1)])
        assertEquals("second", revisions[parse(2)])
    }

    @Test fun specificationsUseTheirOwnCallableLayer() {
        val source = SourceFile("specifications.lym", """
            fun build(flag: Bool): (fun(x: Nat): Nat #pure #nothrow #reads {} #ensures { result == x })
                #requires static { accepted: flag == true }
                #ensures { True } by proof { @exact(True.intro) }
                #total
            = { x -> x }

            fun repeat(): Unit #throws { First, Second } #terminating {
                while (true) #invariant { True } #decreases { 0 } #exits { True } { break }
                for (item in items) #invariant { True } #exits { True } { break }
            }

            fun recover(): Bool #nothrow by proof { @exact(True.intro) } = true
        """.trimIndent())
        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val (build, repeat, recover) = program.declarations.filterIsInstance<FunDecl>()
        val returned = assertIs<TypeAst.Callable>(build.returnType)
        assertEquals(setOf(FunModifier.PURE), returned.modifiers)
        assertTrue(returned.noThrow)
        assertEquals(emptyList(), returned.reads?.places)
        assertEquals("result == x", returned.ensures.single().expr.render())
        assertEquals(setOf(FunModifier.TOTAL), build.modifiers)
        val requirement = assertIs<Requires>(build.contracts.first())
        assertTrue(requirement.isStatic)
        assertEquals("accepted", requirement.proofName)
        assertTrue(assertIs<Ensures>(build.contracts.last()).proof != null)
        assertEquals(listOf("First", "Second"), repeat.throwsTypes.orEmpty().map(TypeAst::render))
        assertTrue(repeat.requiresTermination)
        val (whileLoop, forLoop) = assertIs<Expr.Block>(repeat.body).statements
        assertTrue(assertIs<WhileStmt>(whileLoop).decreases != null)
        assertIs<Exits>(assertIs<ForStmt>(forLoop).contracts.last())
        assertTrue(recover.noThrowProof != null)
    }

    @Test fun relationalDecreaseAndEffectBoundsStaySeparateFromNamedContracts() {
        val source = SourceFile("recursive.lym", """
            fun walk(c: Cell, n: Nat): Unit #terminating #nothrow
                #decreases (n, Smaller, accessible(n)) #effects(scope(c)) #noescape(c)
                #unchanged(c) = unit
        """.trimIndent())
        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val walk = program.declarations.filterIsInstance<FunDecl>().single()
        val descent = assertIs<WellFoundedDecreaseClause>(walk.wellFoundedDecrease)
        assertEquals("n", descent.parameter)
        assertEquals("Smaller", descent.relation.render())
        assertEquals("accessible(n)", descent.witness.render())
        assertEquals("scope(c)", walk.effects?.render())
        assertEquals("c", walk.noEscape.single().parameter)
        assertIs<Ensures>(walk.contracts.single())
    }

    @Test fun specificationsCheckConflictsAndContext() {
        val invalid = mapOf(
            "fun f(): Nat #pure #pure = 0" to "duplicate pure modifier",
            "fun f(): Nat #throws Failure #nothrow = 0" to "throws and nothrow are mutually exclusive",
            "fun f(): Nat #throws Failure #total = 0" to "cannot declare throws",
            "fun f(): Nat #reads {} #reads {} = 0" to "duplicate reads clause",
            "fun f(): Nat #effects(e) #effects(g) = 0" to "duplicate effects clause",
            "fun f(): Nat #reads * #effects(e) = 0" to "duplicate effects clause",
            "fun f(): Nat #effects(e) #modifies {} = 0" to "duplicate modifies clause",
            "type Step = fun(): Nat #modifies * #effects(e)" to "duplicate effects clause",
            "type Step = fun(): Nat #effects(e) #reads {}" to "duplicate reads clause",
            "fun f(): Nat #requiresSomething = 0" to "unsupported specification '#requiresSomething'",
            "type Callback = fun(): Nat #ensures throws { True } #nothrow" to "nothrow callable cannot declare ensures throws",
            "type Callback = fun(): Nat #requires static (ok: True)" to "#requires static { ok: condition }",
            "operator(\"#\", infixl, 60) fun hash(a: Nat, b: Nat): Nat = a" to "reserved for specifications",
        )
        for ((text, expected) in invalid) {
            val (_, diagnostics) = Parser(Lexer(SourceFile("invalid-specification.lym", text)).lex()).parseProgram()
            assertTrue(diagnostics.any { expected in it.message }, "$text\n${diagnostics.joinToString("\n")}")
        }
        val (_, diagnostics) = Parser(Lexer(SourceFile("implicit-total.lymx", "fun f(): Nat #throws Failure = 0")).lex()).parseProgram()
        assertTrue(diagnostics.any { "throws is unavailable in .lymx source" in it.message })
    }

    @Test fun oldFunctionAndCallableSpecifiersAreRejected() {
        val invalid = listOf(
            "pure fun f(): Nat = 0",
            "terminating fun f(): Nat = 0",
            "total fun f(): Nat = 0",
            "fun f(): Nat nothrow = 0",
            "fun f(): Nat requires { True } = 0",
            "fun f(): Nat decreases { 0 } = 0",
            "fun f(): Nat reads {} = 0",
            "type Callback = terminating fun(): Nat",
            "type Callback = fun(): Nat throws Failure",
        )
        for (text in invalid) {
            val (_, diagnostics) = Parser(Lexer(SourceFile("old-specifier.lym", text)).lex()).parseProgram()
            assertTrue(diagnostics.isNotEmpty(), text)
        }
    }

    @Test fun specificationWordsCanBeIdentifiersOutsideSpecifiers() {
        val source = SourceFile("specification-identifiers.lym", """
            universe ensures
            fun id<A: Type ensures>(requires: A): A #total = requires
            fun call(receiver: Cell, throws: Nat): Nat #nothrow = receiver.ensures(throws)
            fun loop(invariant: Unit): Unit #nothrow { while (false) invariant }
        """.trimIndent())
        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val (identity, call, loop) = program.declarations.filterIsInstance<FunDecl>()
        val bound = assertIs<TypeAst.Sort>(identity.typeParams.single().bound)
        assertEquals("ensures", assertIs<LevelAst.Name>(bound.level).name)
        assertEquals("ensures", assertIs<Expr.Field>(assertIs<Expr.Call>(call.body).callee).name)
        assertEquals(emptyList(), assertIs<WhileStmt>(assertIs<Expr.Block>(loop.body).statements.single()).contracts)
    }

    @Test fun unprefixedLoopClauseHasNoContractMeaning() {
        val source = SourceFile("old-invariant.lym", "fun f(): Unit { while (false) invariant { True } {} }")
        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()
        if (diagnostics.isNotEmpty()) return
        val body = assertIs<Expr.Block>(assertIs<FunDecl>(program.declarations.single()).body)
        assertEquals(emptyList(), assertIs<WhileStmt>(body.statements.first()).contracts)
    }

    @Test
    fun functionAndMethodFootprintsKeepTheirPlacesAndBounds() {
        val source = SourceFile("footprints.lym", """
            fun transfer(src: Cell, dst: Cell): Unit #terminating #nothrow
                #reads { src.value, src.next.value }
                #modifies { dst.value }
            { dst.value = src.value }

            class Cell(var value: Nat) {
                fun update(src: Cell): Unit #terminating
                    #modifies { this.value }
                    #reads { src }
                    #nothrow
                { this.value = src.value }
            }

            fun reads(modifies: Nat): Nat
                #ensures { result == modifies }
                #reads *
                #modifies {}
            = modifies

            fun unspecified(): Nat = 0
        """.trimIndent())
        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val transfer = assertIs<FunDecl>(program.declarations[0])
        assertEquals(listOf("src.value", "src.next.value"), transfer.reads?.places?.map { it.render() })
        assertEquals(listOf("dst.value"), transfer.modifies?.places?.map { it.render() })
        assertTrue(transfer.noThrow)
        val update = assertIs<ClassDecl>(program.declarations[1]).methods.single().declaration
        assertEquals("src", assertIs<Expr.Name>(update.reads?.places?.single()).value)
        assertEquals("this.value", assertIs<Expr.Field>(update.modifies?.places?.single()).render())
        assertTrue(update.noThrow)
        val explicit = assertIs<FunDecl>(program.declarations[2])
        assertEquals("reads", explicit.name)
        assertEquals(null, assertIs<FootprintClause>(explicit.reads).places)
        assertEquals(emptyList(), explicit.modifies?.places)
        val unspecified = assertIs<FunDecl>(program.declarations[3])
        assertEquals(null, unspecified.reads)
        assertEquals(null, unspecified.modifies)
    }

    @Test
    fun aGenericFootprintSelectorHasTheSameCallSyntaxInADeclarationAndACallback() {
        val source = SourceFile("selector.lym", """
            fun step(box: Store, action: fun(p: Store): Unit #modifies { items<A,B>(p.buffer)[lo..<hi] }, k: Nat): Unit
                #reads { box.buffer, items<A,B>(box.buffer) }
                #modifies { items<A,B>(box.buffer)[lo..<hi] } = action(box)
        """.trimIndent())
        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val step = assertIs<FunDecl>(program.declarations.single())
        val action = assertIs<TypeAst.Callable>(step.params[1].type)
        assertEquals(2, step.reads?.places?.size)
        for (bound in listOf(step.modifies, action.modifies)) {
            val place = assertIs<Expr.Index>(bound?.places?.single())
            val call = assertIs<Expr.Call>(place.target)
            assertEquals(2, assertIs<Expr.TypeApply>(call.callee).args.size)
            assertEquals("buffer", assertIs<Expr.Field>(call.args.single()).name)
            assertIs<Expr.Range>(place.index)
        }
    }

    @Test
    fun footprintClausesRejectWildcardsInSetsAndRepeatedBounds() {
        val invalid = mapOf(
            "#reads { *, src.value }" to "outside braces",
            "#reads *, src.value" to "entire reads footprint",
            "#reads { src.value } #reads *" to "duplicate reads clause",
            "#modifies {} #modifies { src.value }" to "duplicate modifies clause",
            "#modifies src.value" to "expected '*' or '{'",
            "#reads { 0 }" to "expected an object name or field path",
        )
        for ((clauses, message) in invalid) {
            val source = SourceFile("invalid-footprint.lym", "fun get(src: Cell): Unit $clauses = unit")
            val (_, diagnostics) = Parser(Lexer(source).lex()).parseProgram()
            assertTrue(diagnostics.any { message in it.message }, diagnostics.joinToString("\n"))
        }
    }

    @Test
    fun callableFootprintsBindInsideTheirType() {
        val source = SourceFile("callback-footprints.lym", """
            fun make(cell: Cell, wrap: fun(Cell): Unit #terminating #nothrow #reads *, marker: Nat):
                (fun(target: Cell): Unit #terminating #nothrow #reads {} #modifies { target.value })
                #nothrow #reads {} #modifies {} = wrap
        """.trimIndent())
        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val function = assertIs<FunDecl>(program.declarations.single())
        val parameter = assertIs<TypeAst.Callable>(function.params[1].type)
        assertEquals(null, assertIs<FootprintClause>(parameter.reads).places)
        val result = assertIs<TypeAst.Callable>(function.returnType)
        assertEquals(emptyList(), result.reads?.places)
        assertEquals("target.value", result.modifies?.places?.single()?.render())
        assertEquals(emptyList(), function.modifies?.places)
    }

    @Test
    fun callablePostconditionsBindInsideTheirType() {
        val source = SourceFile("callback-postconditions.lym", """
            type Read = fun(path: String): String #terminating #throws ReadFailure
                #reads {} #ensures { result == path } #ensures throws { error.message == path }

            operator("⋆", infixl, 70) fun star(a: Nat, b: Nat): Nat = a

            fun make(action: fun(x: Nat): Nat #terminating #nothrow #ensures { (x < result) || (x ⋆ x == result) }, marker: Nat):
                (fun(n: Nat): Nat #terminating #nothrow #ensures { result == n })
                #nothrow #ensures { True } = action
        """.trimIndent())
        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val alias = assertIs<TypeAliasDecl>(program.declarations.first())
        val read = assertIs<TypeAst.Callable>(alias.body)
        assertEquals("result == path", read.ensures.single().expr.render())
        assertEquals("error.message == path", read.exceptional?.expr?.render())
        assertTrue("#ensures throws { error.message == path }" in read.render())

        val function = assertIs<FunDecl>(program.declarations.last())
        val parameter = assertIs<TypeAst.Callable>(function.params.first().type)
        val goal = assertIs<Expr.Binary>(parameter.ensures.single().expr)
        assertEquals("<", assertIs<Expr.Binary>(goal.left).op)
        val equality = assertIs<Expr.Binary>(goal.right)
        assertEquals("⋆", assertIs<Expr.Binary>(equality.left).op)
        assertEquals("marker", function.params.last().name)
        val result = assertIs<TypeAst.Callable>(function.returnType)
        assertEquals("result == n", result.ensures.single().expr.render())
        assertEquals("True", assertIs<Ensures>(function.contracts.single()).expr.render())
    }

    @Test
    fun renderedCallableKeepsAnOuterEnsuresWhenReturningACallable() {
        val original = parseCallableType("fun(): (fun(): Bool #nothrow) #ensures { True }")
        val rendered = parseCallableType(original.render())
        assertEquals("True", rendered.ensures.single().expr.render())
        val returned = assertIs<TypeAst.Callable>(rendered.result)
        assertTrue(returned.noThrow)
        assertTrue(returned.ensures.isEmpty())
    }

    @Test
    fun renderedCallableKeepsAnOuterExceptionalEnsuresWhenItsResultEndsInACallable() {
        val original = parseCallableType(
            "fun(): ((n: Nat) -> fun(): Bool #nothrow) #throws Failure #ensures throws { error.message == message }",
        )
        val rendered = parseCallableType(original.render())
        assertEquals("Failure", rendered.throwsTypes.single().render())
        assertEquals("error.message == message", rendered.exceptional?.expr?.render())
        val result = assertIs<TypeAst.Pi>(rendered.result)
        assertEquals("n", result.paramName)
        val returned = assertIs<TypeAst.Callable>(result.codomain)
        assertTrue(returned.noThrow)
        assertTrue(returned.throwsTypes.isEmpty())
        assertEquals(null, returned.exceptional)
    }

    private fun parseCallableType(text: String): TypeAst.Callable {
        val source = SourceFile("callback-rendering.lym", "type Callback = $text")
        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        return assertIs<TypeAst.Callable>(assertIs<TypeAliasDecl>(program.declarations.single()).body)
    }

    @Test
    fun callablePostconditionsRejectProofBlocksAndContradictoryGuarantees() {
        val invalid = mapOf(
            "fun(): Nat #nothrow #ensures throws { True }" to "nothrow callable cannot declare ensures throws",
            "fun(): Nat #ensures throws { True } #ensures throws { False }" to "duplicate callable ensures throws",
            "fun(): Nat #ensures { True } by proof { @exact(refl) }" to "callable types cannot supply postcondition proofs",
            "fun(result: Nat): Nat #ensures { result == result }" to "callable ensures reserves 'result'",
        )
        for ((type, message) in invalid) {
            val source = SourceFile("invalid-callback-postcondition.lym", "type Callback = $type")
            val (_, diagnostics) = Parser(Lexer(source).lex()).parseProgram()
            assertTrue(diagnostics.any { message in it.message }, "$type\n${diagnostics.joinToString("\n")}")
        }
    }

    @Test
    fun footprintWordsRemainIdentifiersInTypes() {
        val source = SourceFile("footprint-identifiers.lym", """
            universe reads
            fun rank(): Type reads = Nat
            fun callable(): (fun(): modifies #pure) { value }
            fun law(a: Nat, reads: Nat): a == reads = value
            fun qualified(src: Cell): pkg.reads #reads { src } = value
        """.trimIndent())
        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val (rank, callable, law, qualified) = program.declarations.filterIsInstance<FunDecl>()
        assertEquals("reads", assertIs<LevelAst.Name>(assertIs<TypeAst.Sort>(rank.returnType).level).name)
        assertEquals("modifies", assertIs<TypeAst.Callable>(callable.returnType).result.render())
        assertEquals("reads", assertIs<TypeAst.Equality>(law.returnType).right.render())
        assertEquals("pkg.reads", qualified.returnType.render())
        assertEquals("src", qualified.reads?.places?.single()?.render())
    }

    @Test
    fun ordinaryClassSyntaxRetainsSlotsParentsAndLaws() {
        val source = SourceFile("inheritance.lym", """
            public abstract class Base<A: Type>(protected var value: A) {
                public abstract fun read(): A #pure #nothrow
                protected open fun current(): A #pure #nothrow = value
            }
            public open class Child<A: Type>(initial: Box<A>) : pkg.Base<Box<A>>(initial), Reader<A>, Other {
                public open override fun read(): Box<A> #pure #nothrow = super.current()
                law reflexive(x: A): x == x by proof { @rfl() }
            }
        """.trimIndent())
        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val base = assertIs<ClassDecl>(program.declarations[0])
        assertEquals(ClassModality.ABSTRACT, base.modality)
        assertEquals(Visibility.PROTECTED, base.fields.single().parameter.fieldVisibility)
        assertTrue(base.methods[0].isAbstract)
        assertEquals(null, base.methods[0].declaration.body)
        assertTrue(base.methods[1].isOpen)
        assertEquals(Visibility.PROTECTED, base.methods[1].declaredVisibility)

        val child = assertIs<ClassDecl>(program.declarations[1])
        assertEquals(ClassModality.OPEN, child.modality)
        val parent = checkNotNull(child.parent)
        assertEquals("pkg.Base<Box<A>>", parent.type.render())
        assertEquals("initial", parent.arguments.single().render())
        assertEquals(listOf("Reader<A>", "Other"), child.interfaces.map { it.render() })
        assertTrue(child.methods.single().isOverride)
        assertTrue(child.methods.single().isOpen)
        val call = assertIs<Expr.Call>(child.methods.single().declaration.body)
        assertEquals("super.current", call.callee.render())
        assertEquals("reflexive", child.laws.single().declaration.name)
    }

    @Test
    fun castsAndTypedCatchesRetainAppliedTargets() {
        val source = SourceFile("casts.lym", """
            fun cast(value: Parent<Nat>): Option<Child<Nat>> = get(value) as? Child<Nat>
            fun recover(): Nat = try { fail() } catch {
                case error: pkg.Failure => error.code
                case old: OldFailure(code) => code
            }
        """.trimIndent())
        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val cast = assertIs<Expr.SafeCast>(assertIs<FunDecl>(program.declarations[0]).body)
        assertIs<Expr.Call>(cast.value)
        assertEquals("Child<Nat>", cast.target.render())
        val recover = assertIs<Expr.Try>(assertIs<FunDecl>(program.declarations[1]).body)
        val typed = assertIs<Pattern.Binding>(recover.handlers[0].pattern)
        assertEquals("error", typed.name)
        assertEquals("pkg.Failure", typed.type?.render())
        val legacy = assertIs<Pattern.Alias>(recover.handlers[1].pattern)
        assertEquals("OldFailure", assertIs<Pattern.Constructor>(legacy.pattern).name)
    }

    @Test
    fun aClassCannotDeclareItsParentAfterAnInterface() {
        val source = SourceFile("parents.lym", "class Child() : Reader, Base()")
        val (_, diagnostics) = Parser(Lexer(source).lex()).parseProgram()
        assertTrue(diagnostics.any { "parent class must be unique and precede interfaces" in it.message })
    }

    @Test
    fun initRemainsAnIdentifierOutsideClassInitializerSyntax() {
        val source = SourceFile("initializer.lym", """
            abstract class Base(var state: Nat) {
                abstract fun read(): Nat
                init {
                    var init: Nat = 0
                    init = 1
                    state = init
                }
            }
        """.trimIndent())
        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val initializer = assertIs<ClassInitBlock>(assertIs<ClassDecl>(program.declarations.single()).members.last())
        assertEquals("init", assertIs<AssignStmt>(initializer.body.statements[1]).name)
    }

    @Test
    fun formerPlaceholderWordsAreOrdinaryIdentifiers() {
        val names = listOf("assert", "assume", "narrow", "unreachable", "modifies", "reads", "effect", "old", "snapshot",
            "label", "guard", "reveal", "hide", "using", "fuel", "null")
        val tokens = Lexer(SourceFile("ordinary-identifiers.lym", names.joinToString(" "))).lex().dropLast(1)
        assertEquals(names, tokens.map { it.text })
        assertTrue(tokens.all { it.kind == TokenKind.IDENT })
    }

    @Test fun mutualWorkersCanNameTheirOwnDecreasingArguments() {
        val source = """
            mutual {
                fun f(n: Nat): Nat #terminating #decreases (n, Lt, proofOf(n)) = n
                fun g(x: Nat, k: Nat): Nat #terminating #decreases (k, Lt, proofOf(k)) = x
            }
        """.trimIndent()
        fun parse(text: String) = Parser(Lexer(SourceFile("group.lym", text)).lex()).parseProgram()
        val (program, diagnostics) = parse(source)
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        assertEquals(listOf("n", "k"), program.declarations.map { assertIs<FunDecl>(it).wellFoundedDecrease?.parameter })
        fun reject(text: String, message: String) {
            val (_, errors) = parse(text)
            assertTrue(errors.any { message in it.message }, errors.joinToString("\n"))
        }
        reject(source.replace("#terminating", "#total"), "top-level effect functions")
        reject("fun outer(): Nat { $source return 0 }", "top-level effect functions")
        reject(source.replace("#decreases (k, Lt, proofOf(k))", ""), "requires a decreases clause")
        reject(source.replace("= n", "#decreases { n } = n"), "only one decreases clause")
    }

    @Test
    fun whileCarriesOneContextualDecreasesClause() {
        val source = SourceFile("measure.lym", """
            fun sample(decreases: Nat): Nat {
                while (false) #invariant { True } #decreases { decreases } { }
                return decreases
            }
        """.trimIndent())
        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val function = assertIs<FunDecl>(program.declarations.single())
        val loop = assertIs<WhileStmt>(assertIs<Expr.Block>(function.body).statements.first())
        assertIs<Invariant>(loop.contracts.single())
        assertEquals("decreases", assertIs<Expr.Name>(loop.decreases?.expr).value)
        assertEquals(2, loop.decreases?.span?.start?.line)

        val duplicate = source.copy(text = source.text.replace("#decreases { decreases }", "#decreases { decreases } #decreases { Zero }"))
        val (_, errors) = Parser(Lexer(duplicate).lex()).parseProgram()
        assertTrue(errors.any { "only one decreases clause" in it.message })
    }

    @Test
    fun lexerTracksTokenSpans() {
        val tokens = Lexer(SourceFile("test.lym", "fun main(): Int {\n  return 1\n}\n")).lex()
        val returnToken = tokens.first { it.text == "return" }
        assertEquals(2, returnToken.span.start.line)
        assertEquals(3, returnToken.span.start.column)
    }

    @Test
    fun blockCommentsRequireAClosingDelimiter() {
        val source = SourceFile("comment.lym", "fun first(): Nat = 1\n  /*\nfun hidden(): Nat = 2")
        val tokens = Lexer(source).lex()
        assertEquals(TokenKind.EOF, tokens.last().kind)
        val (_, errors) = Parser(tokens).parseProgram()
        val error = errors.single()
        assertEquals("unterminated block comment", error.message)
        assertEquals(spanOf(source.text, source.text.indexOf("/*"), source.text.length, source.path), error.span)
        assertIs<TypeAst.Error>(parseTypeAstText("Nat /*", spanOf("Nat /*", 0, 6)))

        val closed = source.copy(text = source.text + " /* */ fun last(): Nat = 3")
        val (program, diagnostics) = Parser(Lexer(closed).lex()).parseProgram()
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        assertEquals(listOf("first", "last"), program.declarations.map { assertIs<FunDecl>(it).name })
    }

    @Test
    fun sortSyntaxRequiresKeywords() {
        for (name in listOf("Type", "Prop", "Sort")) {
            val level = if (name == "Sort") " 1" else ""
            val source = SourceFile("sort.lym", "type T = $name$level")
            val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()
            assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
            assertIs<TypeAst.Sort>(assertIs<TypeAliasDecl>(program.declarations.single()).body)

            val quoted = source.copy(text = "type T = \"$name\"$level")
            val (_, errors) = Parser(Lexer(quoted).lex()).parseProgram()
            val error = errors.first()
            assertTrue("expected type name" in error.message)
            assertEquals(quoted.text.indexOf('"'), error.span?.start?.offset)
        }
    }

    @Test
    fun lexerTreatsPartialAsIdentifier() {
        val tokens = Lexer(SourceFile("test.lym", "fun partial(): Int = 0")).lex()
        val partialToken = tokens.first { it.text == "partial" }

        assertEquals(TokenKind.IDENT, partialToken.kind)
    }

    @Test
    fun lexerKeepsMathlibStyleIdentifierSuffixesTogether() {
        val tokens = Lexer(SourceFile("test.lym", "theorem forall₂_imp'(P: Prop): P by proof { @exact(p) }")).lex()
        val theoremName = tokens.first { it.text == "forall₂_imp'" }

        assertEquals(TokenKind.IDENT, theoremName.kind)
    }

    @Test
    fun parserAcceptsQualifiedMathlibStyleProofNames() {
        val source = SourceFile(
            "test.lym",
            """
            package test
            theorem Exists₃.imp'(P: Prop): P -> P by proof {
                @intro(p)
                @exact(p)
            }
            axiom Classical.em'(P: Prop): P
            """.trimIndent(),
        )
        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()

        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        assertEquals("Exists₃.imp'", assertIs<ProofDecl>(program.declarations[0]).name)
        assertEquals("Classical.em'", assertIs<AxiomDecl>(program.declarations[1]).name)
    }

    @Test
    fun parserBuildsTransparentValAst() {
        val source = SourceFile("test.lym", "package test\nval two: Nat = Nat.Succ(Nat.Succ(Nat.Zero))")
        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()

        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val declaration = assertIs<TopValDecl>(program.declarations.single())
        assertEquals("two", declaration.name)
        assertEquals("Nat", declaration.type?.render())
        assertEquals("Nat.Succ(Nat.Succ(Nat.Zero))", declaration.value.render())
    }

    @Test
    fun parserDoesNotTreatPublicDeclarationAsPublicImport() {
        val source = SourceFile(
            "test.lym",
            """
            package test
            public inductive class Bool : Type {
                case true : Bool
                case false : Bool
            }
            """.trimIndent(),
        )
        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()

        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val declaration = assertIs<InductiveClassDecl>(program.declarations.single())
        assertEquals("Bool", declaration.name)
    }

    @Test
    fun parserPreservesSourceDeclarationAndFormalMemberVisibility() {
        val source = SourceFile(
            "test.lym",
            """
            package test
            public fun exported(n: Nat): Nat = n
            private theorem hidden(n: Nat): n == n by proof { @exact(refl) }
            private theorem helper(n: Nat): n == n by proof { @exact(refl) }
            theorem visible(n: Nat): n == n by proof { @exact(refl) }
            public inductive class Box : Type {
                case MkBox : Box
            }
            internal axiom trusted(): True
            public interface Laws<T> {
                context val defaultCtx: T
                private context val hiddenCtx: T
                operator("+", infixl) fun plus(left: T, right: T): T
                public theorem assoc(x: T): x == x
            }
            internal object NatLaws : Laws<Nat> {
                context val defaultCtx: Nat = Nat.Zero
            }
            """.trimIndent(),
        )

        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()

        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        assertEquals(Visibility.PUBLIC, assertIs<FunDecl>(program.declarations[0]).visibility)
        assertEquals(Visibility.PRIVATE, assertIs<ProofDecl>(program.declarations[1]).visibility)
        assertEquals(Visibility.PRIVATE, assertIs<ProofDecl>(program.declarations[2]).visibility)
        assertEquals(Visibility.PUBLIC, assertIs<ProofDecl>(program.declarations[3]).visibility)
        assertEquals(Visibility.PUBLIC, assertIs<InductiveClassDecl>(program.declarations[4]).visibility)
        assertEquals(Visibility.INTERNAL, assertIs<AxiomDecl>(program.declarations[5]).visibility)

        val interfaceDecl = assertIs<FormalInterfaceDecl>(program.declarations[6])
        assertEquals(Visibility.PUBLIC, interfaceDecl.visibility)
        assertEquals(Visibility.PUBLIC, assertIs<FormalContextValMember>(interfaceDecl.members[0]).visibility)
        assertEquals(Visibility.PRIVATE, assertIs<FormalContextValMember>(interfaceDecl.members[1]).visibility)
        assertEquals(Visibility.PUBLIC, assertIs<FormalFunMember>(interfaceDecl.members[2]).declaration.visibility)
        assertEquals(Visibility.PUBLIC, assertIs<FormalProofMember>(interfaceDecl.members[3]).visibility)

        val objectDecl = assertIs<FormalObjectDecl>(program.declarations[7])
        assertEquals(Visibility.INTERNAL, objectDecl.visibility)
        assertEquals(Visibility.PUBLIC, assertIs<FormalContextValMember>(objectDecl.members.single()).visibility)
    }

    @Test
    fun parserBuildsFormalInterfaceAndObjectAstForSource() {
        val source = SourceFile(
            "test.lym",
            """
            package test
            interface Add<T> {
            }
            object NatAdd : Add<Nat> {
            }
            """.trimIndent(),
        )
        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()

        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val interfaceDecl = assertIs<FormalInterfaceDecl>(program.declarations[0])
        assertEquals("Add", interfaceDecl.name)
        assertEquals(listOf("T"), interfaceDecl.typeParams.map { it.name })
        val objectDecl = assertIs<FormalObjectDecl>(program.declarations[1])
        assertEquals("NatAdd", objectDecl.name)
        assertEquals("Add<Nat>", objectDecl.targetType?.render())
    }

    @Test
    fun parserRejectsLegacyModuleKeywordAsPackageDeclaration() {
        val source = SourceFile("test.lym", "module test\nlemma id(n: Nat): n == n by proof { @exact(refl) }")
        val (_, diagnostics) = Parser(Lexer(source).lex()).parseProgram()

        assertTrue(
            diagnostics.any { it.message.contains("unexpected top-level token 'module'") },
            diagnostics.joinToString("\n"),
        )
    }

    @Test
    fun parserBuildsSourceProofLibraryPostfixAndLambdaAst() {
        val source = SourceFile(
            "test.lym",
            """
            package test
            fun projected(f: Nat): Nat = id<Nat>(f).pred
            fun lambdaArg(n: Nat): Nat = apply({ x: Nat -> x }, n)
            """.trimIndent(),
        )

        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()

        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val projected = assertIs<FunDecl>(program.declarations[0])
        val field = assertIs<Expr.Field>(projected.body)
        assertEquals("pred", field.name)
        val call = assertIs<Expr.Call>(field.target)
        val typeApply = assertIs<Expr.TypeApply>(call.callee)
        assertEquals("id", typeApply.callee.render())
        assertEquals(listOf("Nat"), typeApply.args.map { it.render() })

        val lambdaArg = assertIs<FunDecl>(program.declarations[1])
        val applyCall = assertIs<Expr.Call>(lambdaArg.body)
        val lambda = assertIs<Expr.Lambda>(applyCall.args.first())
        assertEquals(listOf("x"), lambda.params.map { it.name })
        assertEquals("Nat", lambda.params.single().type.render())
        assertEquals("x", lambda.body.render())
    }

    @Test
    fun parserBuildsSourceTypeAliasAndFunctionTypeAst() {
        val source = SourceFile(
            "test.lym",
            """
            package test
            type Not(P: Prop) = P -> False
            inductive class Truth : Prop {
                case intro : Truth
            }
            fun contradiction(P: Prop, negative: Not(P), positive: P): False = negative(positive)
            fun dependent<A: Type>(P: A -> Prop, x: A, proof: P(x)): P(x) = proof
            fun eqParam<A: Type>(left: A, right: A, path: left == right): left == right = path
            """.trimIndent(),
        )

        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()

        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val alias = assertIs<TypeAliasDecl>(program.declarations[0])
        assertEquals("Not", alias.name)
        assertEquals(listOf("P"), alias.params.map { it.name })
        assertEquals("P -> False", alias.body.render())
        assertIs<TypeAst.Pi>(alias.body)

        val inductive = assertIs<InductiveClassDecl>(program.declarations[1])
        assertEquals("Truth.intro", inductive.constructors.single().name)

        val contradiction = assertIs<FunDecl>(program.declarations[2])
        assertEquals("Not<P>", contradiction.params[1].type.render())

        val dependent = assertIs<FunDecl>(program.declarations[3])
        assertEquals("A -> Prop", dependent.params[0].type.render())
        assertEquals("P<x>", dependent.params[2].type.render())

        val eqParam = assertIs<FunDecl>(program.declarations[4])
        assertEquals("left == right", eqParam.params[2].type.render())
        assertEquals("left == right", eqParam.returnType.render())
        assertIs<TypeAst.Equality>(eqParam.params[2].type)
    }

    @Test
    fun parserBuildsPropositionSugarAst() {
        val source = SourceFile(
            "test.lym",
            """
            package test
            theorem sugar(P: Prop, Q: Prop, R: Prop, h: P ∧ ¬Q): ¬P ∨ Q ∧ R ↔ P -> Q by proof {
                @exact(dummy)
            }
            """.trimIndent(),
        )

        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()

        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val theorem = assertIs<ProofDecl>(program.declarations.single())
        assertEquals("And<P, Not<Q>>", theorem.params[3].type.render())

        val iff = assertIs<Expr.Binary>(theorem.proposition)
        assertEquals("↔", iff.op)
        val or = assertIs<Expr.Binary>(iff.left)
        assertEquals("∨", or.op)
        val not = assertIs<Expr.Unary>(or.left)
        assertEquals("¬", not.op)
        assertEquals("P", not.expr.render())
        val and = assertIs<Expr.Binary>(or.right)
        assertEquals("∧", and.op)
        assertEquals("Q", and.left.render())
        assertEquals("R", and.right.render())
        val implication = assertIs<Expr.Binary>(iff.right)
        assertEquals("->", implication.op)
        assertEquals("P", implication.left.render())
        assertEquals("Q", implication.right.render())
    }

    @Test
    fun parserBuildsAnonymousTypePredicateAst() {
        val source = SourceFile(
            "test.lym",
            """
            package test
            type PrimeAbove(lower: Nat) = Exists<Nat, { prime: Nat -> And<Prime<prime>, Lt<lower, prime>> }>
            inductive class PredicateBox(
                predicate: { prime: Nat -> Prime<prime> },
                marker: Nat
            ) : Type
            fun lambdaArg(n: Nat): Nat = apply({ x: Nat -> x }, n)
            """.trimIndent(),
        )

        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()

        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val alias = assertIs<TypeAliasDecl>(program.declarations[0])
        val exists = assertIs<TypeAst.App>(alias.body)
        assertEquals("Exists<Nat, { prime: Nat -> And<Prime<prime>, Lt<lower, prime>> }>", exists.render())
        val predicate = assertIs<TypeAst.Lambda>(exists.args[1])
        assertEquals(listOf("prime"), predicate.params.map { it.name })
        assertEquals("Nat", predicate.params.single().type.render())
        assertEquals("And<Prime<prime>, Lt<lower, prime>>", predicate.body.render())

        val box = assertIs<InductiveClassDecl>(program.declarations[1])
        val constructor = box.constructors.single()
        assertEquals(listOf("predicate", "marker"), constructor.fields.map { it.name })
        val fieldPredicate = assertIs<TypeAst.Lambda>(constructor.fields.first().type)
        assertEquals("Prime<prime>", fieldPredicate.body.render())

        val lambdaArg = assertIs<FunDecl>(program.declarations[2])
        val applyCall = assertIs<Expr.Call>(lambdaArg.body)
        assertIs<Expr.Lambda>(applyCall.args.first())
    }

    @Test
    fun parserBuildsFunctionAst() {
        val source = SourceFile("test.lym", "fun main(): Int { return 1 }")
        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val function = assertIs<FunDecl>(program.declarations.single())
        assertEquals("main", function.name)
        assertEquals("Int", function.returnType.render())
        val body = assertIs<Expr.Block>(function.body)
        assertIs<ReturnStmt>(body.statements.single())
    }

    @Test
    fun universeApplicationsInReturnTypesPreserveExpressionAndBlockBodies() {
        val source = SourceFile("universes.lym", """
            package test
            universe u, v
            fun expression(x: A): Box.{u, max(u, v)}<A> = x
            fun block(x: A): Box.{u, max(u, v)}<A> { return x }
            fun following(x: A): A = x
        """.trimIndent())
        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        assertEquals(3, program.declarations.size)
        val expression = assertIs<FunDecl>(program.declarations[0])
        val block = assertIs<FunDecl>(program.declarations[1])
        assertEquals(expression.returnType.render(), block.returnType.render())
        assertIs<Expr.Name>(expression.body)
        assertIs<ReturnStmt>(assertIs<Expr.Block>(block.body).statements.single())
        assertEquals("following", assertIs<FunDecl>(program.declarations[2]).name)
    }

    @Test
    fun parserRejectsBareProofCommands() {
        val source = SourceFile(
            "test.lym",
            """
            package test
            private theorem demo(n: Nat): n == n by proof {
                exact refl
            }
            """.trimIndent(),
        )

        val (_, diagnostics) = Parser(Lexer(source).lex()).parseProgram()

        assertTrue(
            diagnostics.any { it.message.contains("proof actions must use '@name(...)'") },
            diagnostics.joinToString("\n"),
        )
    }

    @Test
    fun parserBuildsProofActionCallsAndBodies() {
        val source = SourceFile(
            "test.lym",
            """
            package test
            private theorem demo(n: Int): n == n by proof {
                @intro(h)
                @intro(And(left, right))
                @destruct(h)
                @rewriteBack(h)
                @have(same, n == n) {
                    @exact(refl)
                }
                @show(n == n) {
                    @simpOnly(same)
                }
            }
            """.trimIndent(),
        )

        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()

        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val theorem = assertIs<ProofDecl>(program.declarations.single())
        val actions = theorem.proof.statements.map { assertIs<ProofStmt.Action>(it) }
        assertEquals(listOf("intro", "intro", "destruct", "rewriteBack", "have", "show"), actions.map { it.name })
        assertEquals("h", actions[0].args.single().render())
        assertEquals("And(left, right)", actions[1].args.single().render())
        assertEquals("h", actions[2].args.single().render())
        assertEquals("h", actions[3].args.single().render())
        assertEquals(listOf("same", "n == n"), actions[4].args.map { it.render() })
        assertEquals("exact", assertIs<ProofStmt.Action>(actions[4].body?.statements?.single()).name)
        assertEquals("simpOnly", assertIs<ProofStmt.Action>(actions[5].body?.statements?.single()).name)
    }

    @Test
    fun parserBuildsStructuredProofWhenAndInduction() {
        val source = SourceFile(
            "test.lym",
            """
            package test
            private theorem demo(n: Nat): n == n by proof {
                when (n) {
                    case Zero => @exact(refl)
                    case Succ(pred) => @exact(refl)
                }
                @induct(n) {
                    case Zero => @exact(refl)
                    case Succ(pred) with ih => @exact(refl)
                }
            }
            """.trimIndent(),
        )

        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()

        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val theorem = assertIs<ProofDecl>(program.declarations.single())
        val cases = assertIs<ProofStmt.When>(theorem.proof.statements[0])
        val induction = assertIs<ProofStmt.Action>(theorem.proof.statements[1])
        assertEquals("n", cases.subject.render())
        assertEquals(listOf("Zero", "Succ"), cases.branches.map { (it.pattern as Pattern.Constructor).name })
        assertEquals(listOf(emptyList(), listOf("pred")), cases.branches.map { (it.pattern as Pattern.Constructor).bindings })
        assertEquals("induct", induction.name)
        assertEquals("n", induction.args.single().render())
        assertEquals(listOf(emptyList(), listOf("pred")), induction.caseBlock.orEmpty().map { (it.pattern as Pattern.Constructor).bindings })
        assertEquals(listOf(emptyList(), listOf("ih")), induction.caseBlock.orEmpty().map { it.inductionHypotheses })
        assertTrue(induction.caseBlock.orEmpty().all { it.inductionHypothesisTypes.isEmpty() })
    }

    @Test
    fun parserKeepsInductionHypothesisAnnotationsInBindingOrder() {
        val source = SourceFile(
            "test.lymx",
            """
            theorem demo(tree: Tree<Nat>): tree == tree by proof {
                @induct(tree) {
                    case Tree.node(label, children) with ordinary,
                        childrenIH: sumSizes(mapChildren(transform, children)) == sumSizes(children),
                        localIH: label == label => @exact(refl)
                }
            }
            """.trimIndent(),
        )

        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()

        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val theorem = assertIs<ProofDecl>(program.declarations.single())
        val branch = assertIs<ProofStmt.Action>(theorem.proof.statements.single()).caseBlock.orEmpty().single()
        assertEquals(listOf("ordinary", "childrenIH", "localIH"), branch.inductionHypotheses)
        assertEquals(listOf(null, "sumSizes(mapChildren(transform, children)) == sumSizes(children)", "label == label"),
            branch.inductionHypothesisTypes.map { it?.render() })
        assertEquals("exact", assertIs<ProofStmt.Action>(branch.proof.statements.single()).name)
    }

    @Test
    fun parserKeepsProofLevelWhenAsBuiltinMatch() {
        val source = SourceFile(
            "test.lym",
            """
            package test
            private theorem demo(impossible: False, b: Bool): b == b by proof {
                when (b) {
                    case true => @exact(refl)
                    case false => @unreachable() { @exact(impossible) }
                }
            }
            """.trimIndent(),
        )

        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()

        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val theorem = assertIs<ProofDecl>(program.declarations.single())
        val whenStep = assertIs<ProofStmt.When>(theorem.proof.statements.single())
        assertEquals("b", whenStep.subject.render())
        assertEquals(listOf("true", "false"), whenStep.branches.map { (it.pattern as Pattern.Constructor).name })
        assertEquals("unreachable", assertIs<ProofStmt.Action>(whenStep.branches.last().proof.statements.single()).name)
    }

    @Test
    fun parsesStructuredTypeAst() {
        val type = parseTypeAstText(
            "Vec<Int, Nat.Succ(n)>",
            spanOf("Vec<Int, Nat.Succ(n)>", 0, "Vec<Int, Nat.Succ(n)>".length),
        )

        val app = assertIs<TypeAst.App>(type)
        assertEquals("Vec", app.callee.render())
        assertEquals(listOf("Int", "Nat.Succ<n>"), app.args.map { it.render() })
    }

    @Test
    fun parserBuildsTrustedAxiomAst() {
        val source = SourceFile("test.lym", "trusted package test\naxiom one(): 1 == 1")
        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))

        assertTrue(program.isTrusted)
        val axiom = assertIs<AxiomDecl>(program.declarations.single())
        assertEquals("one", axiom.name)
        assertIs<Expr.Binary>(axiom.proposition)
    }

    @Test
    fun parserBuildsResultEnsuresAst() {
        val source = SourceFile(
            "test.lym",
            """
            package test
            fun mod(a: Nat, b: Nat): Nat
                #requires { 0 < b }
                #ensures { result < b }
            {
                return a
            }
            """.trimIndent(),
        )
        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()
        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))

        val function = assertIs<FunDecl>(program.declarations.single())
        assertEquals("Nat", function.returnType.render())
        assertIs<Requires>(function.contracts.first())
        assertIs<Ensures>(function.contracts.last())
    }

    @Test
    fun parserBuildsOperatorFunctionModifierAst() {
        val source = SourceFile(
            "test.lym",
            """
            package test
            operator("+", infixl) fun natAdd(a: Nat, b: Nat): Nat = a
            """.trimIndent(),
        )
        val tokens = Lexer(source).lex()
        val (program, diagnostics) = Parser(tokens).parseProgram()

        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        assertTrue(tokens.any { it.isKeyword("operator") })
        val function = assertIs<FunDecl>(program.declarations.single())
        assertEquals("natAdd", function.name)
        assertTrue(FunModifier.OPERATOR in function.modifiers)
        assertEquals("+", function.operatorSpec?.token)
        assertEquals(SourceOperatorFixity.INFIXL, function.operatorSpec?.fixity)
        assertEquals(null, function.operatorSpec?.precedence)
    }

    @Test
    fun parserUsesCustomOperatorPrecedenceFromOperatorFunctionModifier() {
        val source = SourceFile(
            "test.lym",
            """
            package test
            operator("⋆", infixl, 70) fun star(a: Nat, b: Nat): Nat = a
            fun demo(a: Nat, b: Nat, c: Nat): Nat = a + b ⋆ c
            """.trimIndent(),
        )

        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()

        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val function = assertIs<FunDecl>(program.declarations[1])
        val plus = assertIs<Expr.Binary>(function.body)
        assertEquals("+", plus.op)
        assertEquals("a", plus.left.render())
        val star = assertIs<Expr.Binary>(plus.right)
        assertEquals("⋆", star.op)
        assertEquals("b", star.left.render())
        assertEquals("c", star.right.render())
    }

    @Test
    fun parserRejectsCustomOperatorTokenAsFunctionName() {
        val source = SourceFile(
            "test.lym",
            """
            package test
            operator("+", infixl) fun +(a: Nat, b: Nat): Nat = a
            """.trimIndent(),
        )

        val (_, diagnostics) = Parser(Lexer(source).lex()).parseProgram()

        assertTrue(
            diagnostics.any { it.message.contains("expected function name") },
            diagnostics.joinToString("\n"),
        )
    }

    @Test
    fun parserBuildsDependentInductiveClassAndWhenAst() {
        val source = SourceFile(
            "test.lym",
            """
            package test
            inductive class Vec<T: Type, len: Nat> : Type {
                case Nil : Vec<T, Nat.Zero>
                case Cons<n: Nat>(head: T, tail: Vec<T, n>) : Vec<T, Nat.Succ(n)>
            }
            fun headOrZero(xs: Vec<Int, n>): Int {
                return when (xs) {
                    case Nil => 0
                    case Cons(head, tail) => head
                }
            }
            """.trimIndent(),
        )

        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()

        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val inductiveClass = assertIs<InductiveClassDecl>(program.declarations.first())
        assertEquals("Vec", inductiveClass.name)
        assertEquals(listOf("T", "len"), inductiveClass.typeParams.map { it.name })
        assertEquals("Type", inductiveClass.sort?.render())
        assertEquals(listOf("Vec.Nil", "Vec.Cons"), inductiveClass.constructors.map { it.name })

        val function = assertIs<FunDecl>(program.declarations.last())
        val body = assertIs<Expr.Block>(function.body)
        val returnStmt = assertIs<ReturnStmt>(body.statements.single())
        val whenExpr = assertIs<Expr.When>(returnStmt.value)
        assertEquals(2, whenExpr.cases.size)
        val consPattern = assertIs<Pattern.Constructor>(whenExpr.cases.last().pattern)
        assertEquals(listOf("head", "tail"), consPattern.bindings)
    }

    @Test
    fun parserRejectsLegacyWhenIsArrowBranches() {
        val source = SourceFile(
            "test.lym",
            """
            package test
            fun headOrZero(xs: Vec<Int, n>): Int {
                return when (xs) {
                    is Nil -> 0
                }
            }
            """.trimIndent(),
        )

        val (_, diagnostics) = Parser(Lexer(source).lex()).parseProgram()

        assertTrue(
            diagnostics.any { it.message.contains("when branch must start with 'case'") },
            diagnostics.joinToString("\n"),
        )
        assertTrue(
            diagnostics.any { it.message.contains("when branch must use '=>'") },
            diagnostics.joinToString("\n"),
        )
    }

    @Test
    fun parserBuildsWildcardWhenCase() {
        val source = SourceFile(
            "test.lym",
            """
            package test
            fun value(n: Nat): Int =
                when (n) {
                    case _ => 0
                }
            """.trimIndent(),
        )

        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()

        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val function = assertIs<FunDecl>(program.declarations.single())
        val whenExpr = assertIs<Expr.When>(function.body)
        assertIs<Pattern.Wildcard>(whenExpr.cases.single().pattern)
    }

    @Test
    fun parserBuildsInductiveClassAstForSource() {
        val source = SourceFile(
            "test.lym",
            """
            package test
            inductive class Vec<T: Type, len: Nat> : Type {
                case Nil : Vec<T, Nat.Zero>
                case Cons<n: Nat>(head: T, tail: Vec<T, n>) : Vec<T, Nat.Succ(n)>
            }
            """.trimIndent(),
        )

        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()

        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val inductiveClass = assertIs<InductiveClassDecl>(program.declarations.single())
        assertEquals("Vec", inductiveClass.name)
        assertEquals(listOf("T", "len"), inductiveClass.typeParams.map { it.name })
        assertEquals(listOf("Vec.Nil", "Vec.Cons"), inductiveClass.constructors.map { it.name })
        assertEquals(listOf("n"), inductiveClass.constructors.last().typeParams.map { it.name })
        assertEquals(listOf("head", "tail"), inductiveClass.constructors.last().fields.map { it.name })
    }

    @Test
    fun parserBuildsPrimaryConstructorInductiveClassAstForSource() {
        val source = SourceFile(
            "test.lym",
            """
            package test
            public inductive class PrimeAbove<lower: Nat>(
                prime: Nat,
                primeProof: Prime<prime>,
                ltProof: Lt<lower, prime>
            ) : Prop
            """.trimIndent(),
        )

        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()

        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val inductiveClass = assertIs<InductiveClassDecl>(program.declarations.single())
        assertEquals(Visibility.PUBLIC, inductiveClass.visibility)
        assertEquals("PrimeAbove", inductiveClass.name)
        assertEquals(listOf("lower"), inductiveClass.typeParams.map { it.name })
        assertEquals("Nat", inductiveClass.typeParams.single().bound.render())
        assertEquals("Prop", inductiveClass.sort?.render())

        val constructor = inductiveClass.constructors.single()
        assertEquals("PrimeAbove.intro", constructor.name)
        assertEquals(emptyList(), constructor.typeParams)
        assertEquals(listOf("prime", "primeProof", "ltProof"), constructor.fields.map { it.name })
        assertEquals(listOf("Nat", "Prime<prime>", "Lt<lower, prime>"), constructor.fields.map { it.type.render() })
        assertEquals("PrimeAbove<lower>", constructor.returnType.render())
        assertFalse(constructor.isObject)
    }

    @Test
    fun parserBuildsPrimaryConstructorCallAndPatternSugarAst() {
        val source = SourceFile(
            "test.lym",
            """
            package test
            inductive class PairBox<A: Type>(
                left: A,
                right: A
            ) : Type

            fun make<A: Type>(left: A, right: A): PairBox<A> =
                PairBox<A>(left, right)

            fun first<A: Type>(box: PairBox<A>): A =
                when (box) {
                    case PairBox(left, right) => left
                }
            """.trimIndent(),
        )

        val (program, diagnostics) = Parser(Lexer(source).lex()).parseProgram()

        assertTrue(diagnostics.isEmpty(), diagnostics.joinToString("\n"))
        val make = assertIs<FunDecl>(program.declarations[1])
        val call = assertIs<Expr.Call>(make.body)
        val typeApply = assertIs<Expr.TypeApply>(call.callee)
        assertEquals("PairBox", typeApply.callee.render())
        assertEquals(listOf("A"), typeApply.args.map { it.render() })
        assertEquals(listOf("left", "right"), call.args.map { it.render() })

        val first = assertIs<FunDecl>(program.declarations[2])
        val whenExpr = assertIs<Expr.When>(first.body)
        val pattern = assertIs<Pattern.Constructor>(whenExpr.cases.single().pattern)
        assertEquals("PairBox", pattern.name)
        assertEquals(listOf("left", "right"), pattern.bindings)
    }

    @Test
    fun parserRejectsLegacyIndexListWhenItIsFollowedByExplicitCaseBlock() {
        val source = SourceFile(
            "test.lym",
            """
            package test
            inductive class Vec<T: Type>(len: Nat) : Type {
                case Nil : Vec<T, Nat.Zero>
            }
            """.trimIndent(),
        )

        val (_, diagnostics) = Parser(Lexer(source).lex()).parseProgram()

        assertTrue(
            diagnostics.any { it.message.contains("primary constructor") && it.message.contains("explicit cases") },
            diagnostics.joinToString("\n"),
        )
    }

    @Test
    fun parserRejectsPrimaryConstructorAndExplicitCaseBlockMix() {
        val source = SourceFile(
            "test.lym",
            """
            package test
            inductive class Box(value: Nat) : Type {
                case other : Box
            }
            """.trimIndent(),
        )

        val (_, diagnostics) = Parser(Lexer(source).lex()).parseProgram()

        assertTrue(
            diagnostics.any { it.message.contains("primary constructor") && it.message.contains("explicit cases") },
            diagnostics.joinToString("\n"),
        )
    }
}
