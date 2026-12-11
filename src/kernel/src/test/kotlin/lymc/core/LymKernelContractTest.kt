package lymc.core

import java.math.BigInteger
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertSame

class LymKernelContractTest {
    private fun kernelWithFalse() = LymKernel.create().apply { installTestFalse() }

    @Test
    fun theoremRegistrationChecksTheProofAndKeepsOnlyItsStatement() {
        val kernel = kernelWithNat()
        val name = LName("KernelContract.identityProof")
        val statement = lccTerm { pi("P", prop()) { "P".v to "P".v } }
        val proof = lccTerm { lam("P", prop()) { lam("p", "P".v) { "p".v } } }

        assertFailsWith<CoreKernelException> { kernel.checkTheorem(name, statement, lccTerm { zero }) }
        assertFailsWith<CoreKernelException> { kernel.checkTheorem(name, lccTerm { nat }, lccTerm { zero }) }
        assertEquals(null, kernel.environment.lookup(name))
        kernel.checkTheorem(name, statement, proof)

        val declaration = checkNotNull(kernel.environment.lookup(name))
        assertEquals(LDeclarationKind.CHECKED_THEOREM, declaration.kind)
        assertEquals(null, declaration.value)
        assertFalse(declaration.trusted)
        assertEquals(statement, kernel.infer(CoreContext.empty, LymTerm.Const(name)))
        assertEquals(LymTerm.Const(name), kernel.whnf(CoreContext.empty, LymTerm.Const(name)))
    }

    @Test
    fun certificateReplayRequiresTheActualDependencyProofAndReportsItsAxioms() {
        val kernel = kernelWithFalse()
        val axiom = LName("KernelContract.assumption")
        val first = LName("KernelContract.first")
        val second = LName("KernelContract.second")
        val statement = lccTerm { falseProp }
        kernel.checkDeclaration(lccTrustedAxiom(axiom.value, statement))
        kernel.checkTheorem(first, statement, LymTerm.Const(axiom))
        kernel.checkTheorem(second, statement, LymTerm.Const(first))
        val replay = TheoremReplay()

        assertFailsWith<CoreKernelException> {
            replay.check(kernel, listOf(second)) { if (it == second) LymTerm.Const(first) else null }
        }
        assertFailsWith<CoreKernelException> {
            replay.check(kernel, listOf(second)) { LymTerm.Const(it) }
        }
        val requested = mutableListOf<LName>()
        assertEquals(2, replay.check(kernel, listOf(second)) {
            requested += it
            LymTerm.Const(if (it == first) axiom else first)
        })
        assertEquals(listOf(first, second), requested)
        assertEquals(setOf(axiom), replay.axioms(second))
        assertEquals(0, replay.check(kernel, listOf(second)) { error("already replayed") })

        val rebuilt = kernelWithFalse()
        rebuilt.checkDeclaration(lccTrustedAxiom(axiom.value, statement))
        rebuilt.checkTheorem(first, statement, LymTerm.Const(axiom))
        assertEquals(1, replay.check(rebuilt, listOf(first)) { LymTerm.Const(axiom) })
        assertEquals(0, replay.check(kernel, listOf(first)) { error("still replayed in the earlier snapshot") })
    }

    @Test
    fun severalTrustRootsIncludeTheirErasedDependenciesInTheSelectedEnvironment() {
        val kernel = kernelWithFalse()
        val goal = lccTerm { falseProp }
        val first = LName("Trust.first")
        val second = LName("Trust.second")
        val unused = LName("Trust.unused")
        for (name in listOf(first, second, unused)) kernel.checkDeclaration(lccTrustedAxiom(name.value, goal))
        val shared = LName("Trust.shared")
        val outer = LName("Trust.outer")
        val other = kernel.copy()
        kernel.checkTheorem(shared, goal, LymTerm.Const(first))
        kernel.checkTheorem(outer, goal, LymTerm.Const(shared))
        other.checkTheorem(shared, goal, LymTerm.Const(second))
        other.checkTheorem(outer, goal, LymTerm.Const(shared))

        assertEquals(setOf(first, second), kernel.environment.trustedAxiomsOf(listOf(shared, second, outer, shared)))
        assertEquals(setOf(second), other.environment.trustedAxiomsOf(listOf(shared, outer)))
        assertEquals(emptySet(), kernel.environment.trustedAxiomsOf(emptyList()))
        assertFailsWith<IllegalStateException> {
            kernel.environment.trustedAxiomsOf(listOf(outer, LName("Trust.missing")))
        }
    }

    @Test
    fun infersPrimitiveLiteralAndUniverseTerms() {
        val kernel = kernelWithInt()

        assertEquals(type(0), kernel.infer(CoreContext.empty, prop()))
        assertEquals(type(1), kernel.infer(CoreContext.empty, type(0)))
        assertEquals(
            lccTerm { int },
            kernel.infer(CoreContext.empty, lccTerm { intLiteral(BigInteger.valueOf(42)) }),
        )
    }

    @Test
    fun checkTermAllowsUniverseCumulativityOnlyInTheWideningDirection() {
        val kernel = LymKernel.create()

        val success = kernel.checkTerm(CoreContext.empty, prop(), type(1))

        assertEquals(LymKernelCheckKind.TERM, success.kind)
        assertEquals(type(0), success.inferredType)
        assertFailsWith<CoreKernelException> {
            kernel.checkTerm(CoreContext.empty, type(1), prop())
        }
    }

    @Test
    fun lambdaInferenceKeepsDependentBinderTypesInDeBruijnForm() {
        val kernel = LymKernel.create()
        val term = lccTerm {
            lam("A", type(0)) {
                lam("x", "A".v) {
                    "x".v
                }
            }
        }

        assertEquals(
            lccTerm {
                pi("A", type(0)) {
                    pi("x", "A".v) {
                        "A".v
                    }
                }
            },
            kernel.infer(CoreContext.empty, term),
        )
    }

    @Test
    fun lambdaCheckingReusesThePreparedBodyContext() {
        val kernel = LymKernel.create()
        val context = CoreContext.empty.extend("A", type(0)).extend("B", type(0))
        val binder = CheckedGhostBinder.mark("x")
        val domain = LymTerm.BVar(1)
        val body = LymTerm.Lam("y", LymTerm.BVar(1), LymTerm.BVar(1))
        val term = LymTerm.Lam(binder, domain, body)
        val expected = LymTerm.Pi(binder, domain, LymTerm.Pi("y", LymTerm.BVar(1), LymTerm.BVar(3)))
        val bodyContext = context.extend(binder, domain)
        val bodyType = kernel.infer(bodyContext, body)

        val ordinary = LymKernel.create().checkTerm(context, term, expected)
        val checked = kernel.checkLambda(context, term, expected, bodyContext)

        assertEquals(ordinary.kind, checked.kind)
        assertEquals(ordinary.inferredType, checked.inferredType)
        val inferred = assertIs<LymTerm.Pi>(checked.inferredType)
        assertEquals(binder, inferred.nameHint)
        assertSame(bodyType, inferred.codomain)
        assertSame(inferred, kernel.infer(context, term))
    }

    @Test
    fun inferenceCacheKeepsDistinctLocalContexts() {
        val kernel = LymKernel.create()
        val firstType = LymTerm.Sort(CoreLevel.Fixed(1))
        val secondType = LymTerm.Sort(CoreLevel.Fixed(1))
        val first = CoreContext.empty.extend("first", firstType)
        val second = CoreContext.empty.extend("second", secondType)
        assertEquals(first, second)

        val local = LymTerm.BVar(0)
        assertSame(firstType, kernel.infer(first, local))
        assertSame(secondType, kernel.infer(second, local))
        assertFailsWith<CoreKernelException> { kernel.infer(CoreContext.empty, local) }
        assertSame(firstType, kernel.infer(first, local))
        assertSame(secondType, kernel.infer(second, local))
    }

    @Test
    fun closedApplicationInferenceCanBeReusedAcrossValidContexts() {
        val kernel = LymKernel.create()
        val type = LymTerm.Sort(CoreLevel.Fixed(1))
        val context = CoreContext.empty.extend("A", type)
        val higher = CoreContext.empty.extend("A", LymTerm.Sort(CoreLevel.Fixed(2)))
        val identity = LymTerm.Lam("A", type, LymTerm.Lam("value", LymTerm.BVar(0), LymTerm.BVar(0)))
        val closed = identity.app(prop())
        val inferred = kernel.infer(context, closed)
        assertSame(inferred, kernel.infer(higher, closed))
        val invalid = CoreContext.empty.extend("invalid", LymTerm.BVar(0))
        assertFailsWith<CoreKernelException> { kernel.infer(invalid, closed) }

        val open = identity.app(LymTerm.BVar(0))
        kernel.infer(context, open)
        assertFailsWith<CoreKernelException> { kernel.infer(higher, open) }
        assertFailsWith<CoreKernelException> { kernel.infer(CoreContext.empty, open) }
    }

    @Test
    fun preparedLambdaCheckingRejectsWrongScopesAndIllTypedTerms() {
        val kernel = LymKernel.create()
        val context = CoreContext.empty.extend("A", type(0)).extend("B", type(0))
        val anotherContext = CoreContext.empty.extend("A", type(0)).extend("B", type(0))
        val binder = CheckedGhostBinder.mark("x")
        val domain = LymTerm.BVar(1)
        val term = LymTerm.Lam(binder, domain, LymTerm.BVar(0))
        val expected = LymTerm.Pi(binder, domain, LymTerm.BVar(2))
        val bodyContext = context.extend(binder, domain)
        kernel.checkLambda(context, term, expected, bodyContext)

        val wrongScopes = listOf(
            context,
            anotherContext.extend(binder, domain),
            context.extend(binder, LymTerm.BVar(1)),
            context.extend("x", domain),
        )
        for (scope in wrongScopes) {
            assertFailsWith<CoreKernelException> { kernel.checkLambda(context, term, expected, scope) }
        }

        val invalidChecks = listOf(
            LymTerm.Lam(binder, domain, LymTerm.BVar(3)) to expected,
            LymTerm.Lam(binder, LymTerm.BVar(2), LymTerm.BVar(0)) to expected,
            term to term,
            term to LymTerm.Pi(binder, domain, LymTerm.BVar(1)),
        )
        for ((lambda, target) in invalidChecks) {
            val ordinary = assertFailsWith<CoreKernelException> { kernel.checkTerm(context, lambda, target) }
            val prepared = assertFailsWith<CoreKernelException> {
                kernel.checkLambda(context, lambda, target, context.extend(lambda.nameHint, lambda.domain))
            }
            assertEquals(ordinary.message, prepared.message)
        }
    }

    @Test
    fun dependentApplicationAndLetInferenceSubstituteCodomains() {
        val kernel = kernelWithNat()
        val predicateName = LName("KernelContract.P")
        val functionName = LName("KernelContract.f")
        kernel.checkDeclaration(
            lccTrustedAxiom(predicateName.value, lccTerm { nat to type(0) }),
        )
        kernel.checkDeclaration(
            lccTrustedAxiom(
                functionName.value,
                lccTerm {
                    pi("n", nat) {
                        const(predicateName)("n".v)
                    }
                },
            ),
        )

        assertEquals(
            lccTerm { const(predicateName)(zero) },
            kernel.infer(CoreContext.empty, lccTerm { const(functionName)(zero) }),
        )

        val letTerm = lccTerm {
            let_("A", type(0), nat) {
                lam("x", "A".v) {
                    "x".v
                }
            }
        }
        assertEquals(
            lccTerm { nat to nat },
            kernel.infer(CoreContext.empty, letTerm),
        )
    }

    @Test
    fun projectionInferenceChecksProjectionDomainAgainstTarget() {
        val kernel = kernelWithNat().apply { installTestBooleanFamily() }
        val natStruct = LName("KernelContract.NatStruct")
        val boolStruct = LName("KernelContract.BoolStruct")
        kernel.checkDeclaration(
            lccTrustedAxiom(natStruct.child("field").value, lccTerm { nat to nat }),
        )
        kernel.checkDeclaration(
            lccTrustedAxiom(boolStruct.child("field").value, lccTerm { bool to nat }),
        )

        assertEquals(
            lccTerm { nat },
            kernel.infer(CoreContext.empty, lccTerm { proj(natStruct.value, "field", zero) }),
        )
        assertFailsWith<CoreKernelException> {
            kernel.infer(CoreContext.empty, lccTerm { proj(boolStruct.value, "field", zero) })
        }
    }

    @Test
    fun structuralDefEqStillRequiresReferencedConstantsToExist() {
        val kernel = LymKernel.create()

        assertFailsWith<CoreKernelException> {
            kernel.isDefEq(
                CoreContext.empty,
                lccTerm { const("KernelContract.Missing") },
                lccTerm { const("KernelContract.Missing") },
            )
        }
    }

    @Test
    fun checksResultEqualityAfterNormalizationAndEnvironmentChanges() {
        val kernel = kernelWithNat().apply { installTestEquality() }
        val wrapper = LName("KernelContract.wrap")
        val type = lccTerm { nat }
        val context = CoreContext.empty
        val level = CoreLevel.Fixed(1)
        kernel.checkDeclaration(lccDefinition(wrapper.value, lccTerm { nat to nat },
            lccTerm { lam("value", nat) { succ("value".v) } }))
        val application = lccTerm { const(wrapper)(zero) }
        val candidate = lccTerm { succ(zero) }
        kernel.normalize(context, type, application)
        val result = kernel.normalize(context, type, candidate)
        val proof = CorePrelude.eqRefl(type, application, level)
        val equality = CorePrelude.eqType(type, application, result, level)
        val evidence = kernel.checkTerm(context, proof, equality)
        assertEquals(LymKernelCheckKind.TERM, evidence.kind)

        val wrong = kernel.normalize(context, type, lccTerm { zero })
        assertFailsWith<CoreKernelException> {
            kernel.checkTerm(context, proof, CorePrelude.eqType(type, application, wrong, level))
        }

        kernel.checkDeclaration(lccDefinition("KernelContract.anotherValue", type, lccTerm { zero }))
        assertEquals(LymKernelCheckKind.TERM, kernel.checkTerm(context, proof, equality).kind)
    }

    @Test
    fun declarationValidationRejectsTrustBoundaryMistakes() {
        val kernel = kernelWithNat().apply { installTestFalse() }

        assertFailsWith<CoreKernelException> {
            kernel.checkDeclaration(
                lccDeclaration("KernelContract.trustedValue", lccTerm { nat }, value = lccTerm { zero }, trusted = true),
            )
        }
        assertFailsWith<CoreKernelException> {
            kernel.checkDeclaration(
                lccDeclaration("KernelContract.opaqueProp", lccTerm { falseProp }),
            )
        }
        assertFailsWith<CoreKernelException> {
            kernel.checkDeclaration(
                lccDeclaration("KernelContract.opaqueNat", lccTerm { nat }),
            )
        }
        assertFailsWith<CoreKernelException> {
            kernel.checkDeclaration(
                lccDeclaration("KernelContract.badType", lccTerm { zero }),
            )
        }
        assertFailsWith<CoreKernelException> {
            kernel.checkDeclaration(
                lccDeclaration("KernelContract.duplicateUniverse", lccTerm { type(universe(0)) }, universeParameters = listOf(0, 0)),
            )
        }
    }

    @Test
    fun moduleCheckReportsTrustedAxiomsAndReturnsExtendedEnvironment() {
        val kernel = kernelWithNat()
        val axiomName = LName("KernelContract.unsafeNat")
        val definitionName = LName("KernelContract.safeZero")

        val success = kernel.checkModule(
            lccModule {
                trustedAxiom(axiomName.value, nat)
                definition(definitionName.value, nat, zero)
            },
        )

        assertEquals(LymKernelCheckKind.MODULE, success.kind)
        assertEquals(listOf(axiomName.value), success.trustedAxioms)
        assertEquals(lccTerm { nat }, success.environment.lookup(axiomName)?.type)
        assertEquals(lccTerm { nat }, kernel.infer(CoreContext.empty, lccTerm { const(definitionName) }))
    }

    @Test
    fun inductiveValidationRejectsNegativeOccurrencesAndBadParameterReturns() {
        val kernel = kernelWithNat()
        val badName = LName("KernelContract.Bad")
        assertFailsWith<CorePositivityException> {
            kernel.checkInductive(
                lccInductive(badName.value, lccTerm { type(0) }) {
                    constructor(
                        badName.child("mk").value,
                        pi("contra", const(badName) to nat) {
                            const(badName)
                        },
                    )
                },
            )
        }

        val boxName = LName("KernelContract.Box")
        assertFailsWith<CoreKernelException> {
            kernel.checkInductive(
                lccInductive(
                    name = boxName.value,
                    type = lccTerm { type(0) to type(0) },
                    parameterCount = 1,
                ) {
                    constructor(
                        name = boxName.child("mk").value,
                        type = pi("A", type(0)) {
                            pi("value", "A".v) {
                                const(boxName)(nat)
                            }
                        },
                    )
                },
            )
        }
    }

    private fun LymKernel.installTestEquality() {
        val equality = CorePrelude.EQ
        val sortLevel = universeParam(0)
        val signature = lccTerm {
            pi("A", sort(sortLevel)) { pi("left", "A".v) { pi("right", "A".v) { prop } } }
        }
        val reflexivity = lccTerm {
            pi("A", sort(sortLevel)) {
                pi("value", "A".v) { const(equality, sortLevel)("A".v, "value".v, "value".v) }
            }
        }
        checkInductive(lccInductive(equality.value, signature, parameterCount = 1, universeParameters = listOf(0)) {
            constructor(CorePrelude.EQ_REFL.value, reflexivity)
        })
    }
}
