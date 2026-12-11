package lymc.artifact

import java.io.DataInputStream
import java.io.DataOutputStream
import java.io.IOException
import lymc.core.CoreInterfaceEntry
import lymc.core.CoreTransparency
import lymc.core.LName
import lymc.core.LymTerm
import lymc.core.UncheckedConstructor
import lymc.core.UncheckedDeclaration
import lymc.core.UncheckedInductive
import lymc.core.UncheckedInductiveBlock
import lymc.core.UncheckedRecordClass

/** A bounded Core section containing public types and explicitly selected equations. */
class CoreInterfaceCodec(private val limits: CoreTermLimits = CoreTermLimits()) {
    fun encode(entries: List<CoreInterfaceEntry>): ByteArray {
        val metadata = BoundedBytes(limits.bytes)
        val writer = InterfaceWriter(DataOutputStream(metadata))
        writer.writeEntries(entries)
        val terms = CoreTermCodec(limits).encode(writer.terms)
        val bytes = BoundedBytes(limits.bytes)
        DataOutputStream(bytes).apply {
            writeInt(FORMAT)
            writeInt(terms.size)
            write(terms)
            metadata.writeTo(this)
        }
        return bytes.toByteArray()
    }

    fun decode(bytes: ByteArray): List<CoreInterfaceEntry> {
        format(bytes.size <= limits.bytes, "Core interface exceeds the byte limit")
        val input = DataInputStream(bytes.inputStream())
        format(input.readInt() == FORMAT, "unsupported Core interface format")
        val termSize = input.readCount(input.available())
        val terms = CoreTermCodec(limits).decode(input.readNBytes(termSize)).roots
        return InterfaceReader(input, terms, limits.references).readEntries()
    }

    private companion object {
        const val FORMAT = 0x4C594C01
    }
}

private enum class InterfaceTag { OPAQUE_DEFINITION, THEOREM, EQUATION, AXIOM, INDUCTIVES, REGENERATE }
private enum class FamilyTag { INDUCTIVE, RECORD }

private class InterfaceWriter(private val output: DataOutputStream) {
    val terms = mutableListOf<LymTerm>()

    fun writeEntries(entries: List<CoreInterfaceEntry>) {
        output.writeInt(entries.size)
        for (entry in entries) when (entry) {
            is CoreInterfaceEntry.Signature -> {
                tag(if (entry.theorem) InterfaceTag.THEOREM else InterfaceTag.OPAQUE_DEFINITION)
                signature(entry.name, entry.type, entry.universes)
                output.writeInt(entry.axioms.size)
                entry.axioms.sorted().forEach { output.writeString(it.value) }
            }
            is CoreInterfaceEntry.Definition -> {
                val declaration = entry.declaration
                tag(if (declaration.trusted) InterfaceTag.AXIOM else InterfaceTag.EQUATION)
                signature(declaration.name, declaration.type, declaration.universeParameters)
                declaration.value?.let(terms::add)
            }
            is CoreInterfaceEntry.Inductives -> {
                tag(InterfaceTag.INDUCTIVES)
                output.writeInt(entry.block.inductives.size)
                for (family in entry.block.inductives) writeFamily(family)
            }
            is CoreInterfaceEntry.Regenerate -> {
                tag(InterfaceTag.REGENERATE)
                output.writeString(entry.name.value)
            }
        }
    }

    private fun tag(value: InterfaceTag) = output.writeByte(value.ordinal)

    private fun signature(name: LName, type: LymTerm, universes: List<Int>) {
        output.writeString(name.value)
        output.writeInt(universes.size)
        universes.forEach(output::writeInt)
        terms.add(type)
    }

    private fun writeFamily(family: UncheckedInductive) {
        signature(family.name, family.type, family.universeParameters)
        output.writeInt(family.parameterCount)
        output.writeInt(family.constructors.size)
        for (constructor in family.constructors) {
            output.writeString(constructor.name.value)
            terms.add(constructor.type)
        }
        val record = family as? UncheckedRecordClass
        output.writeByte((if (record == null) FamilyTag.INDUCTIVE else FamilyTag.RECORD).ordinal)
        if (record != null) {
            output.writeInt(record.fieldNames.size)
            record.fieldNames.forEach(output::writeString)
        }
    }
}

private class InterfaceReader(private val input: DataInputStream, private val terms: List<LymTerm>, maxEntries: Int) {
    private data class Signature(val name: LName, val type: LymTerm, val universes: List<Int>)
    private var nextTerm = 0
    private var entriesRemaining = maxEntries

    fun readEntries(): List<CoreInterfaceEntry> {
        val entries = List(count()) {
            when (val tag = input.readTag(InterfaceTag.entries)) {
                InterfaceTag.OPAQUE_DEFINITION, InterfaceTag.THEOREM -> {
                    val (name, type, universes) = signature()
                    val axiomCount = count()
                    val axioms = buildSet {
                        repeat(axiomCount) { format(add(readName()), "duplicate axiom in Core interface") }
                    }
                    CoreInterfaceEntry.Signature(name, type, universes, tag == InterfaceTag.THEOREM, axioms)
                }
                InterfaceTag.EQUATION, InterfaceTag.AXIOM -> {
                    val (name, type, universes) = signature()
                    val declaration = if (tag == InterfaceTag.EQUATION) UncheckedDeclaration(name, type, term(), universeParameters = universes)
                    else UncheckedDeclaration(name, type, transparency = CoreTransparency.OPAQUE, trusted = true, universeParameters = universes)
                    CoreInterfaceEntry.Definition(declaration)
                }
                InterfaceTag.INDUCTIVES -> CoreInterfaceEntry.Inductives(UncheckedInductiveBlock(List(count()) { readFamily() }))
                InterfaceTag.REGENERATE -> CoreInterfaceEntry.Regenerate(readName())
            }
        }
        format(input.available() == 0 && nextTerm == terms.size, "unused Core interface metadata or terms")
        return entries
    }

    private fun count(): Int = input.readCount(minOf(entriesRemaining, input.available())).also { entriesRemaining -= it }
    private fun readName(): LName = LName(input.readRequiredString())
    private fun term(): LymTerm = terms.getOrNull(nextTerm++) ?: throw IOException("missing Core interface term")

    private fun signature(): Signature {
        val name = readName()
        val universes = List(count()) { input.readCount(Int.MAX_VALUE) }
        return Signature(name, term(), universes)
    }

    private fun readFamily(): UncheckedInductive {
        val (name, type, universes) = signature()
        val parameterCount = input.readCount(Int.MAX_VALUE)
        val constructors = List(count()) { UncheckedConstructor(readName(), term()) }
        return when (input.readTag(FamilyTag.entries)) {
            FamilyTag.INDUCTIVE -> UncheckedInductive(name, type, constructors, universes, parameterCount)
            FamilyTag.RECORD -> UncheckedRecordClass(name, type, constructors, List(count()) { input.readRequiredString() },
                universes, parameterCount)
        }
    }
}
