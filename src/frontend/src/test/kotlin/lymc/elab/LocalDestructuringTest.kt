package lymc.elab

import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import lymc.core.LName
import lymc.frontend.SourceFile
import lymc.installation.CheckedModule
import lymc.installation.ModuleInstallation
import lymc.sir.SirValue

class LocalDestructuringTest {
    @Test fun destructuringEvaluatesTheProducerOnceAndBindsBothCheckedFields() {
        val module = install("""
            public fun select(left: Tag, right: Tag): Tag {
                val (first, second) = produce(left, right)
                return second
            }
            public ghost fun firstOf(left: Tag, right: Tag): Tag {
                val (first, second) = produce(left, right)
                return first
            }
            public fun secondOf(left: Tag, right: Tag): Tag {
                val (_, second) = produce(left, right)
                return second
            }
        """)
        val select = assertNotNull(module.programOf(module.exports.callableName("lym.core.select")))
        val pair = assertIs<SirValue.Let>(select.sir.returned)
        assertEquals(module.exports.callableName("lym.core.produce"), assertIs<SirValue.Call>(pair.initializer).name)
        val first = assertIs<SirValue.Let>(pair.body)
        val second = assertIs<SirValue.Let>(first.body)
        val fields = listOf(first, second).map { assertIs<SirValue.Projection>(it.initializer) }
        assertEquals(listOf("lym.core.Pair.first", "lym.core.Pair.second"), fields.map { it.field.projection.value })
        assertEquals(listOf(SirValue.Local(2), SirValue.Local(2)), fields.map { it.receiver })
        assertEquals(SirValue.Local(4), second.body)
        assertNotNull(module.typeOf(LName("lym.core.firstOf")))
        val secondOf = assertNotNull(module.programOf(module.exports.callableName("lym.core.secondOf")))
        val retained = assertIs<SirValue.Let>(secondOf.sir.returned)
        assertEquals(module.exports.callableName("lym.core.produce"), assertIs<SirValue.Call>(retained.initializer).name)
        val extracted = assertIs<SirValue.Let>(retained.body)
        val projection = assertIs<SirValue.Projection>(extracted.initializer)
        assertEquals("lym.core.Pair.second", projection.field.projection.value)
        assertEquals(SirValue.Local(2), projection.receiver)
        assertEquals(SirValue.Local(3), extracted.body)
    }

    @Test fun aNonPairCannotProvideTwoBindings() {
        val error = assertFailsWith<LogicDiagnostic> {
            install("""
                public fun invalid(value: Tag): Tag {
                    val (first, second) = value
                    return first
                }
            """)
        }
        assertContains(error.message.orEmpty(), "destructuring requires a Pair")
    }

    @Test fun constructorBindingKeepsTheActualGhostIndexForItsDependentField() {
        val source = """
            public inductive class At<selected: Tag>: Prop { case holds<selected: Tag>: At<selected> }
            public inductive class Packet(value: Tag, ghost selected: Tag, witness: At<selected>): Type
            private fun keep(value: Tag, ghost selected: Tag, witness: At<selected>): Tag = value
            public fun select(packet: Packet): Tag {
                val Packet(value, selected, witness) = packet
                return keep(value, selected, witness)
            }
        """
        val module = install(source)
        val program = assertNotNull(module.programOf(module.exports.callableName("lym.core.select")))
        assertIs<SirValue.Match>(program.sir.returned)
        val failure = assertFailsWith<LogicDiagnostic> {
            install(source.replace("keep(value, selected, witness)", "selected"))
        }
        assertContains(failure.message.orEmpty(), "ghost binding 'selected' cannot be used as a runtime value")
    }

    private fun install(body: String): CheckedModule {
        val source = parseLogic(SourceFile("Destructuring.lymx", """
            package lym.core
            universe u, v
            public inductive class Pair<A: Sort u, B: Sort v>(first: A, second: B): Sort max(1, max(u, v))
            public inductive class Tag: Type { case mark: Tag }
            public fun produce(left: Tag, right: Tag): Pair<Tag, Tag> = (left, right)
        """.trimIndent() + "\n" + body.trimIndent()))
        val elaborator = SourceElaborator(source)
        return ModuleInstallation().install("lym.core") {
            for (declaration in source.declarations) {
                when (val item = elaborator.elaborate(declaration, queryKernel(), ::queryCallable, ::queryRecordAccessor,
                    ::queryGhostParameters)) {
                    is DeclarationCandidate.Inductive -> inductive(item.inductive, item.exported, item.hiddenMembers, item.ghostParameters)
                    is DeclarationCandidate.Program -> program(item.sir, item.definition, item.certificate, item.exported)
                    is DeclarationCandidate.Definition -> define(item.declaration, item.exported, item.exportEquation,
                        item.typeAlias, item.callSignature)
                    else -> error("unexpected declaration in destructuring test")
                }
            }
        }
    }
}
