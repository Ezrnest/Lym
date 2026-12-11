package lymc.installation

import lymc.core.LName

/** An exported executable retains the entry selected by its checked publication. */
sealed interface CheckedExecutable {
    val name: LName

    class Pure internal constructor(val program: CheckedProgram) : CheckedExecutable {
        override val name get() = program.sir.name
        val entry: PureExecutionEntry by lazy(program::prepare)
        val libraryFunction: PureRuntimeFunction by lazy(program::prepareLibraryFunction)
    }

    class Effect internal constructor(
        override val name: LName,
        prepare: () -> CheckedEffectExecutionEntry,
    ) : CheckedExecutable {
        val entry: CheckedEffectExecutionEntry by lazy(prepare)
    }
}
