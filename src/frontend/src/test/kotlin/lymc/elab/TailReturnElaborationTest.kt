package lymc.elab

import lymc.core.LName
import lymc.frontend.SourceFile
import lymc.installation.CheckedModule
import lymc.installation.ModuleInstallation
import lymc.sir.SirValue
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull

class TailReturnElaborationTest {
    @Test
    fun nestedTailBranchesRetainThePrecedingRuntimeBinding() {
        val module = install("""
            public fun choose(input: Tag): Tag = when (input) {
                case Tag.first => {
                    val saved = keep(Tag.second)
                    when (saved) {
                        case Tag.first => { return Tag.first }
                        case Tag.second => { return Tag.second }
                    }
                }
                case Tag.second => { return Tag.first }
            }
        """)
        val function = assertNotNull(module.programOf(module.exports.callableName("lym.core.choose")))
        val outer = assertIs<SirValue.Match>(function.sir.returned)
        val saved = assertIs<SirValue.Let>(outer.cases.first().body)
        assertEquals(module.exports.callableName("lym.core.keep"), assertIs<SirValue.Call>(saved.initializer).name)
        assertEquals(SirValue.Local(1), assertIs<SirValue.Match>(saved.body).subject)
    }

    @Test
    fun conditionalTailBranchesCanReturnInProgramsAndLogicalFunctions() {
        val module = install("""
            public fun program(flag: Bool, input: Tag): Tag {
                val saved = keep(input)
                return if (flag) { return saved } else { return Tag.first }
            }
            public ghost fun logical(flag: Bool, input: Tag): Tag =
                if (flag) { return input } else { return Tag.first }
        """)
        assertNotNull(module.programOf(module.exports.callableName("lym.core.program")))
        assertNotNull(module.typeOf(LName("lym.core.logical")))
    }

    @Test
    fun returnCannotCrossAValuePositionOrSkipASubsequentExpression() {
        for (body in listOf(
            """public fun invalid(input: Tag): Tag {
                val intermediate: Tag = when (input) {
                    case Tag.first => { return input }
                    case Tag.second => input
                }
                return intermediate
            }""",
            "public fun invalid(input: Tag): Tag = keep({ return input })",
            "public fun invalid(input: Tag): Tag = when ({ return input }) { case _ => input }",
            "public fun invalid(input: Tag): Tag = if ({ return Bool.true }) input else input",
            "public fun invalid(input: Tag): Tag -> Tag = { ignored: Tag -> { return input } }",
            "public fun invalid(input: Tag): Tag { return input; keep(input) }",
        )) {
            val failure = assertFailsWith<LogicDiagnostic>(body) { install(body) }
            assertContains(failure.message.orEmpty(), "return only in a function's tail position")
        }
    }

    private fun install(body: String): CheckedModule {
        val source = parseLogic(SourceFile("TailReturn.lymx", """
            package lym.core
            universe u
            public inductive class Bool: Type { case true: Bool; case false: Bool }
            public inductive class Eq<A: Sort u, left: A, right: A>: Prop {
                case refl(value: A): Eq<A, value, value>
            }
            public inductive class Tag: Type { case first: Tag; case second: Tag }
            public fun keep(input: Tag): Tag = input
        """.trimIndent() + "\n" + body.trimIndent()))
        val elaborator = SourceElaborator(source)
        return ModuleInstallation().install("lym.core") {
            for (declaration in source.declarations) {
                when (val item = elaborator.elaborate(declaration, queryKernel(), ::queryCallable, ::queryRecordAccessor)) {
                    is DeclarationCandidate.Inductive -> inductive(item.inductive, item.exported, item.hiddenMembers, item.ghostParameters)
                    is DeclarationCandidate.Program -> program(item.sir, item.definition, item.certificate, item.exported)
                    is DeclarationCandidate.Definition -> define(item.declaration, item.exported, item.exportEquation,
                        item.typeAlias, item.callSignature)
                    else -> error("unexpected declaration in tail return test")
                }
            }
        }
    }
}
