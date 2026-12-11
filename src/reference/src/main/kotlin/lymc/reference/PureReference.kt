package lymc.reference

import lymc.core.LymTerm
import lymc.installation.PureExecutionEntry
import lymc.installation.PureResultCertificate

/** Execute an installed pure Core application and certify this invocation's result. */
fun certifyPureCall(entry: PureExecutionEntry, arguments: List<LymTerm>): PureResultCertificate {
    val invocation = entry.bind(arguments)
    return invocation.certify(invocation.normalizeCall())
}
