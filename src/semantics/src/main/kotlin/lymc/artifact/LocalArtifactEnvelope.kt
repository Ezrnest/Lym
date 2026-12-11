package lymc.artifact

import java.io.ByteArrayInputStream
import java.io.DataInputStream
import java.nio.ByteBuffer
import java.security.MessageDigest
import javax.crypto.Mac
import javax.crypto.SecretKey

/** Authenticate the input identity and payload together, before passing bytes to an artifact decoder. */
class LocalArtifactEnvelope(private val key: SecretKey, private val maxPayloadBytes: Int) {
    init { require(maxPayloadBytes in 0..(Int.MAX_VALUE - HEADER_BYTES - TAG_BYTES)) }
    val maxRecordBytes: Int get() = HEADER_BYTES + maxPayloadBytes + TAG_BYTES

    fun seal(identity: ByteArray, payload: ByteArray): ByteArray {
        require(identity.size == DIGEST_BYTES && payload.size <= maxPayloadBytes)
        val record = ByteArray(HEADER_BYTES + payload.size + TAG_BYTES)
        val buffer = ByteBuffer.wrap(record)
        buffer.putInt(FORMAT)
        buffer.putInt(payload.size)
        buffer.put(identity)
        buffer.put(payload)
        buffer.put(authenticationTag(record, buffer.position()))
        return record
    }

    fun verify(identity: ByteArray, record: ByteArray): Payload? {
        require(identity.size == DIGEST_BYTES)
        if (record.size !in (HEADER_BYTES + TAG_BYTES)..maxRecordBytes) return null
        val snapshot = record.copyOf()
        val range = payloadRange(identity, snapshot, maxPayloadBytes) ?: return null
        val contentEnd = snapshot.size - TAG_BYTES
        val tag = snapshot.copyOfRange(contentEnd, snapshot.size)
        if (!MessageDigest.isEqual(tag, authenticationTag(snapshot, contentEnd))) return null
        return Payload(snapshot, range.first, range.last - range.first + 1)
    }

    class Payload internal constructor(private val bytes: ByteArray, private val start: Int, val size: Int) {
        fun copyBytes(): ByteArray = bytes.copyOfRange(start, start + size)
        fun input(): DataInputStream = DataInputStream(ByteArrayInputStream(bytes, start, size))

        fun section(offset: Int, length: Int): Payload? =
            if (offset in 0..size && length in 0..size - offset) Payload(bytes, start + offset, length) else null
    }

    private fun authenticationTag(record: ByteArray, size: Int): ByteArray =
        Mac.getInstance("HmacSHA256").apply {
            init(key)
            update(record, 0, size)
        }.doFinal()

    companion object {
        private const val FORMAT = 0x4C594101
        private const val DIGEST_BYTES = 32
        private const val TAG_BYTES = 32
        private const val HEADER_BYTES = 2 * Int.SIZE_BYTES + DIGEST_BYTES

        /** Locate an envelope's payload when authority comes from an externally pinned digest. */
        fun payloadRange(identity: ByteArray, record: ByteArray, maxPayload: Int): IntRange? {
            val size = record.size - HEADER_BYTES - TAG_BYTES
            if (size !in 0..maxPayload || identity.size != DIGEST_BYTES) return null
            val buffer = ByteBuffer.wrap(record)
            if (buffer.int != FORMAT || buffer.int != size) return null
            val recorded = ByteArray(DIGEST_BYTES).also { buffer.get(it) }
            return (HEADER_BYTES until HEADER_BYTES + size).takeIf { MessageDigest.isEqual(identity, recorded) }
        }
    }
}
