package lymc.signature

import lymc.core.CoreBinding
import lymc.core.outerBinders

/** The search key has to be well-typed before any output is known. Outputs may depend on earlier slots. */
fun firstDependentInput(parameters: List<CoreBinding>, outputs: Set<Int>): Int? {
    if (outputs.isEmpty()) return null
    return parameters.indices.firstOrNull { input ->
        input !in outputs && parameters[input].type.outerBinders().any { input - 1 - it in outputs }
    }
}
