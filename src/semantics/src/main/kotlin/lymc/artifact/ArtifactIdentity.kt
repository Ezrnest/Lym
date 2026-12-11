package lymc.artifact

import java.io.DataOutputStream
import java.io.OutputStream
import java.io.InputStream
import java.nio.file.Files
import java.nio.file.Path
import java.security.DigestOutputStream
import java.security.MessageDigest
import java.util.HexFormat

@JvmInline
value class ArtifactIdentity private constructor(val hex: String) {
    fun bytes(): ByteArray = HexFormat.of().parseHex(hex)

    companion object {
        fun parse(hex: String): ArtifactIdentity {
            require(hex.length == 64 && hex.all { it in '0'..'9' || it in 'a'..'f' })
            return ArtifactIdentity(hex)
        }

        fun file(path: Path): ArtifactIdentity = Files.newInputStream(path).use(::content)

        fun content(bytes: ByteArray): ArtifactIdentity =
            ArtifactIdentity(HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(bytes)))

        fun content(input: InputStream): ArtifactIdentity {
            val digest = MessageDigest.getInstance("SHA-256")
            val buffer = ByteArray(32 * 1_024)
            while (true) {
                val bytes = input.read(buffer)
                if (bytes < 0) break
                digest.update(buffer, 0, bytes)
            }
            return ArtifactIdentity(HexFormat.of().formatHex(digest.digest()))
        }

        fun build(domain: String, fields: ArtifactIdentityFields.() -> Unit): ArtifactIdentity {
            val digest = MessageDigest.getInstance("SHA-256")
            val output = DataOutputStream(DigestOutputStream(OutputStream.nullOutputStream(), digest))
            val writer = ArtifactIdentityFields(output)
            writer.text("Lym artifact identity 1")
            writer.text(domain)
            writer.fields()
            return ArtifactIdentity(HexFormat.of().formatHex(digest.digest()))
        }
    }
}

/** Canonical framing uses big-endian code units, lengths, and fixed-size SHA-256 values. */
class ArtifactIdentityFields internal constructor(private val output: DataOutputStream) {
    fun text(value: String) {
        count(value.length)
        output.writeChars(value)
    }

    fun optionalText(value: String?) {
        flag(value != null)
        if (value != null) text(value)
    }

    fun path(value: Path) = text(value.toString())
    fun hash(value: ArtifactIdentity) = output.write(value.bytes())
    fun count(value: Int) = output.writeInt(value)
    fun flag(value: Boolean) = output.writeBoolean(value)
}
