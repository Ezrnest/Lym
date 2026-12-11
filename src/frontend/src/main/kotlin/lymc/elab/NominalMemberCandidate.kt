package lymc.elab

import lymc.core.LName
import lymc.sir.NominalMemberKind
import lymc.sir.nominalMemberWorker

/** An authored member's identity and the untrusted definition of its worker. */
data class NominalMemberCandidate(
    val name: LName, val kind: NominalMemberKind, val program: DeclarationCandidate.MemberProgram,
) {
    init {
        require(program.definition.name == nominalMemberWorker(name, kind)) { "member '$name' has the wrong worker name" }
        require(!kind.virtual || program is DeclarationCandidate.EffectProgram) { "virtual member '$name' needs an effect worker" }
    }
}
