package lymc.frontend

import java.nio.ByteBuffer
import java.security.MessageDigest
import java.util.HexFormat

/** Stable digest of an exact source text. */
fun sourceTextDigest(text: String): String {
    val digest = MessageDigest.getInstance("SHA-256")
    // Transcoding can replace isolated surrogates. Hash raw UTF-16 with bounded scratch space.
    val buffer = ByteBuffer.allocate(minOf(text.length, 4_096) * Char.SIZE_BYTES)
    for (unit in text) {
        if (!buffer.hasRemaining()) {
            digest.update(buffer.flip())
            buffer.clear()
        }
        buffer.putChar(unit)
    }
    digest.update(buffer.flip())
    return HexFormat.of().formatHex(digest.digest())
}
