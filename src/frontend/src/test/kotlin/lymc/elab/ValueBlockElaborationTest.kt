package lymc.elab

import lymc.core.LName
import lymc.core.LymKernel
import lymc.core.LymTerm
import lymc.frontend.SourceFile
import lymc.sir.EffectCallSignature
import lymc.sir.SirEffectTerminator
import lymc.sir.SirValue
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs

class ValueBlockElaborationTest {
    private val tag = LymTerm.Const(LName("Tag"))
    private val discard = LName("workers.discard")
    private val fetch = LName("workers.fetch")

    @Test
    fun nestedValueBlocksKeepCallOrderAndRestoreOuterBindings() {
        val input = source("""
            val saved = outer
            val result = {
                val saved = keep(alternate)
                var inside: Tag = saved
                discard(inside)
                inside = fetch(inside)
                inside
            }
            return choose(result, {
                val after = fetch(saved)
                after
            })
        """)
        val (symbols, entry) = elaborate(input)
        val blocks = entry.sir.blocks
        assertEquals(listOf(null, tag, tag, tag, tag, tag), blocks.map { it.replyType })
        val prepare = assertIs<SirEffectTerminator.Evaluate>(blocks[0].end)
        val discarded = assertIs<SirEffectTerminator.Invoke>(blocks[1].end)
        val assigned = assertIs<SirEffectTerminator.Invoke>(blocks[2].end)
        val later = assertIs<SirEffectTerminator.Invoke>(blocks[3].end)
        val combine = assertIs<SirEffectTerminator.Evaluate>(blocks[4].end)
        assertEquals(listOf(1, 2, 3, 4, 5),
            listOf(prepare.next, discarded.next, assigned.next, later.next, combine.next).map { it.target })

        val prepareCall = assertIs<SirValue.Call>(prepare.value)
        assertEquals(symbols.callableName("keep"), prepareCall.name)
        assertEquals(listOf(SirValue.Local(3)), prepareCall.arguments)
        assertEquals(listOf(discard, fetch, fetch), listOf(discarded.target, assigned.target, later.target))
        assertEquals(listOf(SirValue.Local(4)), discarded.arguments)
        assertEquals(listOf(SirValue.Local(4)), assigned.arguments)
        assertEquals(listOf(SirValue.Local(2)), later.arguments)

        val combineCall = assertIs<SirValue.Call>(combine.value)
        assertEquals(symbols.callableName("choose"), combineCall.name)
        assertEquals(listOf(SirValue.Local(6), SirValue.Local(7)), combineCall.arguments)
        assertEquals(SirValue.Local(8), assertIs<SirEffectTerminator.Return>(blocks[5].end).value)
    }

    @Test
    fun valueBlockCannotAssignAnOuterMutable() {
        val body = """
            var count: Tag = outer
            val result = {
                val next = fetch(count)
                count = next
                next
            }
            return result
        """
        assertRejectedAt(body, "count = next")
        assertRejectedAt(body.replace("count = next", "try { next } finally { count = next; next }"), "count = next")
    }

    @Test
    fun valueBlockBindingsAreUnavailableAfterTheBlock() {
        assertRejectedAt("""
            val result = {
                val inside = fetch(outer)
                inside
            }
            return inside
        """, "inside", last = true)
    }

    @Test
    fun valueBlockCannotReturnFromTheFunction() {
        assertRejectedAt("""
            val result = {
                val inside = fetch(outer)
                return inside
            }
            return result
        """, "return inside")
    }

    private fun assertRejectedAt(body: String, site: String, last: Boolean = false) {
        val input = source(body)
        val expected = if (last) input.text.lastIndexOf(site) else input.text.indexOf(site)
        val failure = assertFailsWith<LogicDiagnostic> { elaborate(input) }
        assertEquals(expected, failure.span.start.offset, failure.message)
    }

    private fun source(body: String) = SourceFile("ValueBlocks.lym", """
        public inductive class Tag: Type { case mark: Tag }
        public fun keep(value: Tag): Tag #total = value
        public fun choose(first: Tag, second: Tag): Tag #total = second
        public fun entry(outer: Tag, alternate: Tag): Tag #nothrow {
    """.trimIndent() + "\n" + body.trimIndent().prependIndent("    ") + "\n}")

    private fun elaborate(input: SourceFile): Pair<Set<LName>, DeclarationCandidate.EffectProgram> {
        val source = parseLogic(input)
        val owner = LymTerm.Const(LName("lym.program.computation.PublishedCode.owner"))
        val workers = listOf(discard, fetch).associateWith { name ->
            EffectCallSignature(name, listOf(tag), tag, LymTerm.Const(name), owner)
        }
        val imports = mapOf("discard" to listOf(LogicNameBinding(discard)), "fetch" to listOf(LogicNameBinding(fetch)))
        val kernel = LymKernel.create()
        val elaborator = SourceElaborator(source, imports)
        val (family, keep, choose, entry) = source.declarations
        val checkedFamily = assertIs<DeclarationCandidate.Inductive>(elaborator.elaborate(family, kernel, { null }, { null }))
        kernel.checkInductive(checkedFamily.inductive)
        val functions = listOf(keep, choose).map { declaration ->
            val program = assertIs<DeclarationCandidate.Program>(elaborator.elaborate(declaration, kernel, { null }, { null }))
            kernel.checkDeclaration(program.definition)
            program.sir
        }
        val signatures = functions.associate { it.name to it.callSignature }
        return signatures.keys to assertIs<DeclarationCandidate.EffectProgram>(elaborator.elaborate(entry, kernel,
            checkedCallable = signatures::get, checkedAccessor = { null }, effectCall = workers::get,
        ))
    }
}
