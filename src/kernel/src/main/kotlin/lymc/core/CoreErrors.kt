package lymc.core

class CoreKernelException(message: String, val missingDeclaration: LName? = null) : RuntimeException(message)

class CoreResourceException(message: String) : RuntimeException(message)

class CoreKernelInternalException(message: String, cause: Throwable? = null) : RuntimeException(message, cause)
