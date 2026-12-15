package lymc.elab

import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.core.bound
import lymc.frontend.SourceFile
import lymc.signature.CallableSignature
import lymc.sir.EffectCallSignature
import lymc.sir.SirEffectFunction
import lymc.sir.SirEffectTerminator
import lymc.sir.SirFunction
import lymc.sir.SirValue
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs

class ProofLocalElaborationTest {
    @Test
    fun checkProducesEvidenceInBindingsArgumentsAndResults() {
        val programs = elaborate("""
            public theorem checked(value: Tag): FactAt<value> by proof {
                @exact(check { FactAt<value> } by proof { @exact(witnessAt(value)) })
            }
            public fun evidence(input: Tag): FactAt<input> = {
                check { FactAt<input> } by proof { @exact(witnessAt(input)) }
            }
            public fun use(input: Tag): Tag {
                val h = check { FactAt<input> } by proof { @exact(witnessAt(input)) }
                val typed: FactAt<input> = check { FactAt<input> } by proof { @exact(h) }
                check { FactAt<input> } by proof { @exact(typed) }
                return consumeAt(input, check { FactAt<input> })
            }
        """)
        val local = assertIs<SirValue.Let>(programs.getValue(programs.keys.callableName("use")).returned)
        assertIs<SirValue.Proof>(local.initializer)
        val typed = assertIs<SirValue.Let>(local.body)
        assertIs<SirValue.Proof>(typed.initializer)
        val discarded = assertIs<SirValue.Let>(typed.body)
        assertIs<SirValue.Proof>(assertIs<SirValue.Call>(discarded.body).arguments.last())
    }

    @Test
    fun checkRequiresEvidenceForTheWrittenGoalAtItsOwnProgramPoint() {
        for (binding in listOf(
            "val h = check { Fact }",
            "val h = check { Fact } by proof { @exact(h) }",
            "val h: FactAt<input> = check { Fact } by proof { @exact(Fact.holds) }",
            "val h = consumeAt(input, check { Fact } by proof { @exact(Fact.holds) })",
        )) {
            assertFailsWith<LogicDiagnostic>(binding) {
                elaborate("public fun invalid(input: Tag): Tag { $binding return input }")
            }
        }
    }

    @Test
    fun anInferredGhostContextUsesAnErasedOperand() {
        val source = """
            private fun keep(value: Tag, context ghost evidence: Tagged<Tag.mark>): Tag = value
            public fun forward(value: Tag, context ghost evidence: Tagged<Tag.mark>): Tag = keep(value)
        """
        val programs = elaborate(source)
        val call = assertIs<SirValue.Call>(programs.getValue(programs.keys.callableName("forward")).returned)
        assertEquals(listOf(SirValue.Local(0), SirValue.Ghost(bound(0))), call.arguments)

        val failure = assertFailsWith<LogicDiagnostic> {
            elaborate(source.replaceFirst("context ghost evidence", "context evidence"))
        }
        assertContains(failure.message.orEmpty(), "missing lexical context")
    }

    @Test
    fun namedProofOperandsResolveInTheCheckedDependentTelescope() {
        val source = """
            public theorem keepEvidence(value: Tag, checked: FactAt<value>): FactAt<value> by proof {
                @exact(checked)
            }
            public theorem inferred(): FactAt<Tag.mark> by proof {
                @exact(keepEvidence(checked = FactAt.holds(value = Tag.mark)))
            }
            public fun use(input: Tag): Tag {
                val evidence = keepEvidence(checked = witnessAt(value = input), value = input)
                return consumeAt(input, evidence)
            }
        """
        val programs = elaborate(source)
        val local = assertIs<SirValue.Let>(programs.getValue(programs.keys.callableName("use")).returned)
        val proof = assertIs<SirValue.Proof>(local.initializer)
        val second = assertIs<LymTerm.App>(proof.term)
        val first = assertIs<LymTerm.App>(second.function)
        assertEquals(LymTerm.Const(LName("keepEvidence")), first.function)
        assertEquals(first.argument, assertIs<LymTerm.App>(second.argument).argument)

        val failure = assertFailsWith<LogicDiagnostic> {
            elaborate(source.replace("), value = input)", "), value = Tag.mark)"))
        }
        assertContains(failure.message.orEmpty(), "type mismatch")
    }

    @Test
    fun namedProofOperandsRequireDistinctAuthoredParameters() {
        val declaration = """
            public theorem staged<T: Type>(initial: T): (later: T) -> Fact by proof {
                @intro(later)
                @exact(Fact.holds)
            }
        """
        elaborate(declaration + "public theorem valid(input: Tag): Fact by proof { @exact(staged(initial = input)(input)) }")
        for ((call, diagnostic) in listOf(
            "staged(input, initial = input)" to "argument 'initial' was already supplied",
            "staged(initial = input, initial = input)" to "duplicate named argument 'initial'",
            "staged(unknown = input)" to "unknown argument 'unknown'",
            "staged(later = input)" to "unknown argument 'later'",
        )) {
            val failure = assertFailsWith<LogicDiagnostic> {
                elaborate(declaration + "public theorem invalid(input: Tag): Fact by proof { @exact($call) }")
            }
            assertContains(failure.message.orEmpty(), diagnostic)
        }
    }

    @Test
    fun namedTypeFamilyOperandsAndUsingProofsUseTheirOwnBinders() {
        elaborate("""
            public type At(value: Tag) = FactAt<value>
            public theorem supplied(input: Tag): At(value = input) by proof {
                @exact(guarded(P = At(value = input)) using (premise = witnessAt(value = input)))
            }
        """)
    }

    @Test
    fun namedCallAppliesItsResultAfterTheDeclaredOperandsAndPreconditions() {
        val source = """
            public fun make<T: Type>(input: Tag): T -> T #requires { premise: Fact } = { value: T -> value }
            public fun use(input: Tag): Tag {
                val result = (make<Tag>(input) using (premise = Fact.holds))(echo(input))
                return result
            }
        """
        val programs = elaborate(source)
        val local = assertIs<SirValue.Let>(programs.getValue(programs.keys.callableName("use")).returned)
        val application = assertIs<SirValue.Apply>(local.initializer)
        val factory = assertIs<SirValue.Call>(application.function)
        assertEquals(programs.keys.callableName("make"), factory.name)
        assertEquals(listOf(LymTerm.Const(LName("Tag"))), factory.genericArguments)
        assertEquals(SirValue.Local(0), factory.arguments.first())
        assertEquals(2, factory.arguments.size)
        assertIs<SirValue.Proof>(factory.arguments.last())
        assertEquals(programs.keys.callableName("echo"), assertIs<SirValue.Call>(application.arguments.single()).name)

        val missing = assertFailsWith<LogicDiagnostic> {
            elaborate(source.replace(" using (premise = Fact.holds)", ""))
        }
        assertContains(missing.message.orEmpty(), "missing static evidence for precondition 'premise'")
    }

    @Test
    fun namedCallAppliesAResultAfterReducingItsType() {
        val programs = elaborate("""
            public type Endomorphism(T: Type) = (value: T) -> T
            public fun make(input: Tag): Endomorphism<Tag> = { value: Tag -> value }
            public fun use(input: Tag): Tag = make(input)(input)
        """)
        val application = assertIs<SirValue.Apply>(programs.getValue(programs.keys.callableName("use")).returned)
        assertEquals(listOf(SirValue.Local(0)), assertIs<SirValue.Call>(application.function).arguments)
        assertEquals(listOf(SirValue.Local(0)), application.arguments)

        val failure = assertFailsWith<LogicDiagnostic> {
            elaborate("public fun use(input: Tag): Tag = echo(input, input)")
        }
        assertContains(failure.message.orEmpty(), "program application needs a function value")
    }

    @Test
    fun proofExpressionsApplyRemainingOperandsAfterCheckedRequirements() {
        val programs = elaborate("""
            public fun make(input: Tag): Tag -> Fact #requires { premise: Fact } = { value: Tag -> premise }
            public fun use(input: Tag): Fact = (make(input) using (premise = Fact.holds))(input)
        """)
        val proof = assertIs<SirValue.Proof>(programs.getValue(programs.keys.callableName("use")).returned)
        val application = assertIs<LymTerm.App>(proof.term)
        val requirement = assertIs<LymTerm.App>(application.function)
        assertEquals(LymTerm.Const(LName("Fact.holds")), requirement.argument)
        assertEquals(application.argument, assertIs<LymTerm.App>(requirement.function).argument)
    }

    @Test
    fun checkedTheoremPrefixAndItsGroupedApplicationAreProofValues() {
        val source = """
            public theorem staged<T: Type>(initial: T): (value: T) -> Fact by proof {
                @intro(value)
                @exact(Fact.holds)
            }
            public fun use(input: Tag): Tag {
                val prefix = staged(input)
                val evidence = staged(input)(ghostData(input))
                return consume(input, evidence)
            }
        """
        val programs = elaborate(source)
        val prefix = assertIs<SirValue.Let>(programs.getValue(programs.keys.callableName("use")).returned)
        val proof = assertIs<SirValue.Proof>(prefix.initializer)
        val specialization = assertIs<LymTerm.App>(assertIs<LymTerm.App>(proof.term).function)
        assertEquals(LymTerm.Const(LName("staged")), specialization.function)
        assertEquals(LymTerm.Const(LName("Tag")), specialization.argument)
        assertIs<LymTerm.Pi>(prefix.type)
        val evidence = assertIs<SirValue.Let>(prefix.body)
        val application = assertIs<LymTerm.App>(assertIs<SirValue.Proof>(evidence.initializer).term)
        assertIs<LymTerm.App>(application.function)
        assertEquals(LymTerm.Const(LName("Fact")), evidence.type)

        val failure = assertFailsWith<LogicDiagnostic> {
            elaborate(source.replace("ghostData(input)", "Fact.holds"))
        }
        assertContains(failure.message.orEmpty(), "type mismatch")
    }

    @Test
    fun applyingAnOrdinaryCallResultRetainsItsProgramPhaseEvenWhenItProvesAProposition() {
        val programs = elaborate("""
            public fun make(input: Tag): Tag -> Fact = { ignored: Tag -> Fact.holds }
            public fun use(input: Tag): Tag {
                val evidence = make(input)(input)
                return consume(input, evidence)
            }
        """)
        val local = assertIs<SirValue.Let>(programs.getValue(programs.keys.callableName("use")).returned)
        val application = assertIs<SirValue.Apply>(local.initializer)
        assertEquals(programs.keys.callableName("make"), assertIs<SirValue.Call>(application.function).name)
        assertEquals(listOf(SirValue.Local(0)), application.arguments)
    }

    @Test
    fun dependentLocalUsesTheCheckedInitializerInTypesAndItsSlotAtRuntime() {
        val source = """
            public fun use(input: Tag): Tag {
                val data = echo(input)
                val evidence = witnessAt(echo(input))
                return consumeAt(data, evidence)
            }
        """
        val programs = elaborate(source)
        val data = assertIs<SirValue.Let>(programs.getValue(programs.keys.callableName("use")).returned)
        assertEquals(programs.keys.callableName("echo"), assertIs<SirValue.Call>(data.initializer).name)
        val evidence = assertIs<SirValue.Let>(data.body)
        val call = assertIs<SirValue.Call>(evidence.body)
        assertEquals(SirValue.Local(1), call.arguments.first())
        assertIs<SirValue.Proof>(call.arguments.last())
        assertFailsWith<LogicDiagnostic> { elaborate(source.replace("witnessAt(echo(input))", "witnessAt(Tag.mark)")) }
    }

    @Test
    fun matchContinuesToRefineTheCheckedLocalIndex() {
        val programs = elaborate("""
            public fun use(input: Tag): Tag {
                val data = echo(input)
                val checked: Tagged<data> = when (data) { case Tag.mark => Tagged.item }
                return data
            }
        """)
        val data = assertIs<SirValue.Let>(programs.getValue(programs.keys.callableName("use")).returned)
        val checked = assertIs<SirValue.Let>(data.body)
        val match = assertIs<SirValue.Match>(checked.initializer)
        assertEquals(SirValue.Local(1), match.subject)
        assertEquals(SirValue.Local(1), checked.body)
    }

    @Test
    fun unannotatedLocalsRetainTheoremEvidenceAndOrdinaryCalls() {
        val programs = elaborate("""
            public fun use(input: Tag): Tag {
                val evidence = witness(input)
                val checked = guarded(Fact) using (premise = evidence)
                val data = echo(input)
                val evaluated = ordinaryProof(data)
                return consume(data, checked)
            }
        """)

        val evidence = assertIs<SirValue.Let>(programs.getValue(programs.keys.callableName("use")).returned)
        val proof = assertIs<SirValue.Proof>(evidence.initializer)
        val application = assertIs<LymTerm.App>(proof.term)
        val genericApplication = assertIs<LymTerm.App>(application.function)
        assertEquals(LymTerm.Const(LName("witness")), genericApplication.function)
        assertEquals(LymTerm.Const(LName("Fact")), evidence.type)

        val checked = assertIs<SirValue.Let>(evidence.body)
        assertIs<SirValue.Proof>(checked.initializer)
        val data = assertIs<SirValue.Let>(checked.body)
        assertEquals(programs.keys.callableName("echo"), assertIs<SirValue.Call>(data.initializer).name)
        val evaluated = assertIs<SirValue.Let>(data.body)
        assertEquals(programs.keys.callableName("ordinaryProof"), assertIs<SirValue.Call>(evaluated.initializer).name)
        val use = assertIs<SirValue.Call>(evaluated.body)
        assertEquals(programs.keys.callableName("consume"), use.name)
        assertIs<SirValue.Proof>(use.arguments.last())
    }

    @Test
    fun localGhostDataAndItsDependentProofStayInTheLogicalScope() {
        val source = """
            public fun use(input: Tag): Tag #total {
                ghost val saved = ghostData(input)
                ghost val evidence: FactAt<saved> = witnessAt(saved)
                check { FactAt<saved> } by proof { @exact(evidence) }
                val retained = echo(input)
                return retained
            }
        """
        val programs = elaborate(source)
        val saved = assertIs<SirValue.Let>(programs.getValue(programs.keys.callableName("use")).returned)
        assertEquals(LymTerm.Const(LName("ghostData")), assertIs<LymTerm.App>(assertIs<SirValue.Ghost>(saved.initializer).term).function)
        val evidence = assertIs<SirValue.Let>(saved.body)
        assertIs<SirValue.Ghost>(evidence.initializer)
        val checked = assertIs<SirValue.Let>(evidence.body)
        assertIs<SirValue.Proof>(checked.initializer)
        val retained = assertIs<SirValue.Let>(checked.body)
        assertEquals(listOf(SirValue.Local(0)), assertIs<SirValue.Call>(retained.initializer).arguments)
        assertEquals(SirValue.Local(4), retained.body)

        for (escaped in listOf("saved", "withContext(saved) { retained }")) {
            val failure = assertFailsWith<LogicDiagnostic> { elaborate(source.replace("return retained", "return $escaped")) }
            assertContains(failure.message.orEmpty(), "ghost binding 'saved' cannot be used as a runtime value")
        }
    }

    @Test
    fun effectfulBodyUsesGhostAliasesOnlyInItsStaticProofs() {
        val source = """
            public fun use(input: Tag): Tag #nothrow {
                val observed = step(input)
                ghost val saved = observed
                ghost val model = ghostData(saved)
                ghost val evidence: FactAt<model> = witnessAt(model)
                check { FactAt<model> } by proof { @assumption() }
                return observed
            }
        """
        val tag = LymTerm.Const(LName("Tag"))
        val name = LName("external.step")
        val step = EffectCallSignature(name, listOf(tag), tag, LymTerm.Const(name),
            LymTerm.Const(LName("lym.program.computation.PublishedCode.owner")), noThrow = true)
        elaborate(source, step) { program ->
            val (call, returned) = program.blocks.map { it.end }
            assertEquals(2, program.blocks.size)
            assertEquals(name, assertIs<SirEffectTerminator.Invoke>(call).target)
            assertEquals(SirValue.Local(3), assertIs<SirEffectTerminator.Return>(returned).value)
        }

        val failure = assertFailsWith<LogicDiagnostic> {
            elaborate(source.replace("return observed", "return saved"), step) { error("escaped ghost alias") }
        }
        assertContains(failure.message.orEmpty(), "ghost binding 'saved' cannot be used as a runtime value")
    }

    @Test
    fun proofLocalInferenceChecksRequiredEvidence() {
        val missing = assertFailsWith<LogicDiagnostic> {
            elaborate("""
                public fun use(input: Tag): Tag {
                    val missing = guarded(Fact)
                    return input
                }
            """)
        }
        assertContains(missing.message.orEmpty(), "missing static evidence for precondition 'premise'")
    }

    @Test
    fun proofLocalInferenceChecksDeclaredPhaseAndSolvesRequiredGenerics() {
        for ((initializer, diagnostic) in listOf(
            "ghostData(input)" to "cannot be used as a runtime value",
            "witness" to "unresolved argument 1 of 'witness'",
            "guarded" to "wrong number of arguments for 'guarded'",
        )) {
            val failure = assertFailsWith<LogicDiagnostic> {
                elaborate("""
                    public fun use(input: Tag): Tag {
                        val invalid = $initializer
                        return input
                    }
                """)
            }
            assertContains(failure.message.orEmpty(), diagnostic)
        }
    }

    private fun elaborate(
        body: String,
        effect: EffectCallSignature? = null,
        onEffect: (SirEffectFunction) -> Unit = { error("unexpected effectful program in proof local test") },
    ): Map<LName, SirFunction> {
        val sourcePath = if (effect == null) "ProofLocals.lymx" else "EffectProofLocals.lym"
        val source = parseLogic(SourceFile(sourcePath, """
            public inductive class Tag: Type { case mark: Tag }
            public inductive class Fact: Prop { case holds: Fact }
            public inductive class FactAt<value: Tag>: Prop { case holds(value: Tag): FactAt<value> }
            public inductive class Tagged<tag: Tag>: Type { case item: Tagged<Tag.mark> }
            public theorem witness<T: Type>(input: T): Fact by proof { @exact(Fact.holds) }
            public theorem witnessAt(value: Tag): FactAt<value> by proof { @exact(FactAt.holds(value)) }
            public ghost fun guarded(P: Prop): P #requires { premise: P } by proof { @exact(premise) }
            public ghost fun ghostData(value: Tag): Tag = value
            public fun ordinaryProof(value: Tag): Fact #total by proof { @exact(Fact.holds) }
            public fun echo(value: Tag): Tag #total = value
            public fun consume(value: Tag, evidence: Fact): Tag #total = value
            public fun consumeAt(value: Tag, evidence: FactAt<value>): Tag #total = value
        """.trimIndent() + "\n" + body.trimIndent()))
        val kernel = LymKernel.create()
        val imports = effect?.let { mapOf("step" to listOf(LogicNameBinding(it.name))) }.orEmpty()
        val elaborator = SourceElaborator(source, imports)
        val programs = mutableMapOf<LName, SirFunction>()
        val signatures = mutableMapOf<LName, CallableSignature>()
        for (declaration in source.declarations) {
            when (val item = elaborator.elaborate(declaration, kernel, signatures::get, { null },
                effectCall = { name -> effect?.takeIf { it.name == name } },
            )) {
                is DeclarationCandidate.Inductive -> kernel.checkInductive(item.inductive)
                is DeclarationCandidate.MutualInductives -> error("unexpected mutual inductive group in proof local test")
                is DeclarationCandidate.Definition -> {
                    kernel.checkDeclaration(item.declaration)
                    item.callSignature?.let { signatures[item.declaration.name] = it }
                }
                is DeclarationCandidate.Theorem -> {
                    val proof = item.declaration
                    kernel.checkTheorem(proof.name, proof.type, checkNotNull(proof.value), proof.universeParameters)
                }
                is DeclarationCandidate.Program -> {
                    kernel.checkDeclaration(item.definition)
                    signatures[item.sir.name] = item.sir.callSignature
                    programs[item.sir.name] = item.sir
                }
                is DeclarationCandidate.NominalClass -> error("unexpected ordinary class in proof local test")
                is DeclarationCandidate.RuleGroup -> error("unexpected rule group in proof local test")
                is DeclarationCandidate.Quotient -> error("unexpected quotient in proof local test")
                is DeclarationCandidate.EffectProgram -> onEffect(item.sir)
            }
        }
        return programs
    }
}
