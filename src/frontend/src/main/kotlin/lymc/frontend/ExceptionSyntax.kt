package lymc.frontend

import lymc.frontend.ast.*

internal fun Decl.usesExceptionSupport(): Boolean = when (this) {
    is FunDecl -> !requiresNoThrow || noThrow || noThrowProof?.usesSupport() == true ||
        typeParams.useSupport() || params.useSupport() ||
        returnType.usesSupport() || contracts.any { it.usesSupport() } ||
        decreases?.expr?.usesSupport() == true || wellFoundedDecrease?.relation?.usesSupport() == true ||
        wellFoundedDecrease?.witness?.usesSupport() == true || body?.usesSupport() == true
    is TopValDecl -> type?.usesSupport() == true || value.usesSupport()
    is ProofDecl -> typeParams.useSupport() || params.useSupport() ||
        proposition.usesSupport() || proof.usesSupport()
    is AxiomDecl -> typeParams.useSupport() || params.useSupport() || proposition.usesSupport()
    is TypeAliasDecl -> typeParams.useSupport() || params.useSupport() || body.usesSupport()
    is QuotientDecl -> params.useSupport() || sort.usesSupport()
    is FormalInterfaceDecl -> typeParams.useSupport() || parents.any { it.type.usesSupport() } ||
        members.any { it.usesSupport() }
    is FormalObjectDecl -> typeParams.useSupport() || targetType?.usesSupport() == true ||
        members.any { it.usesSupport() }
    is InductiveClassDecl -> typeParams.useSupport() || sort?.usesSupport() == true || constructors.any {
        it.typeParams.useSupport() || it.fields.useSupport() || it.returnType.usesSupport()
    }
    is MutualInductiveDecl -> families.any { it.usesExceptionSupport() }
    is ClassDecl -> typeParams.useSupport() || constructorParams.useSupport() ||
        parent?.let { it.type.usesSupport() || it.arguments.any { arg -> arg.usesSupport() } } == true ||
        interfaces.any { it.usesSupport() } || members.any {
            when (it) {
                is ClassFieldInitializer -> it.field.parameter.type.usesSupport() || it.value.usesSupport()
                is ClassInitBlock -> it.body.usesSupport()
                is ClassMethod -> it.declaration.usesExceptionSupport()
                is ClassLaw -> it.declaration.usesSupport()
            }
        }
    is RuleGroupDecl, is UnsupportedDecl -> false
}

private fun FormalMember.usesSupport(): Boolean = when (this) {
    is FormalFunMember -> declaration.usesExceptionSupport()
    is FormalContextValMember -> type.usesSupport() || value?.usesSupport() == true
    is FormalProofMember -> typeParams.useSupport() || params.useSupport() ||
        proposition.usesSupport() || proof?.usesSupport() == true
    is UnsupportedFormalMember -> false
}

@JvmName("typeParamsUseSupport")
private fun List<TypeParam>.useSupport(): Boolean = any { it.bound.usesSupport() }

private fun List<Param>.useSupport(): Boolean = any { it.type.usesSupport() }

private fun TypeAst.usesSupport(): Boolean = when (this) {
    is TypeAst.Pi -> domain.usesSupport() || codomain.usesSupport()
    // A closed callback may need a continuation to expose its normal-result witness.
    is TypeAst.Callable -> !requiresNoThrow || ensures.isNotEmpty() || exceptional != null ||
        requirements.any { it.usesSupport() } || params.useSupport() || result.usesSupport()
    is TypeAst.App -> callee.usesSupport() || args.any { it.usesSupport() }
    is TypeAst.Field -> target.usesSupport()
    is TypeAst.Operator -> left?.usesSupport() == true || right.usesSupport()
    is TypeAst.Equality -> left.usesSupport() || right.usesSupport()
    is TypeAst.Lambda -> params.useSupport() || body.usesSupport()
    is TypeAst.Name, is TypeAst.Sort, is TypeAst.Literal, is TypeAst.Hole, is TypeAst.Error -> false
}

private fun Contract.usesSupport(): Boolean =
    expr.usesSupport() || when (this) {
        is Requires -> error?.usesSupport() == true
        is Ensures -> proof?.usesSupport() == true
        is ExceptionalEnsures -> true
        is Exits -> proof?.usesSupport() == true
        else -> false
    }

private fun Expr.usesSupport(): Boolean = when (this) {
    is Expr.Throw, is Expr.Try -> true
    is Expr.StringLiteral, is Expr.CharLiteral, is Expr.Name -> false
    is Expr.ListLiteral -> elements.any { it.usesSupport() }
    is Expr.PairLiteral -> first.usesSupport() || second.usesSupport()
    is Expr.Index -> target.usesSupport() || index.usesSupport()
    is Expr.Range -> start.usesSupport() || end.usesSupport()
    is Expr.Unary -> expr.usesSupport()
    is Expr.Binary -> left.usesSupport() || right.usesSupport()
    is Expr.Call -> gives != null || callee.usesSupport() || args.any { it.usesSupport() }
    is Expr.TypeApply -> callee.usesSupport() || args.any { it.usesSupport() }
    is Expr.Field -> target.usesSupport()
    is Expr.InterfaceCast -> value.usesSupport() || target.usesSupport()
    is Expr.SafeCast -> value.usesSupport() || target.usesSupport()
    is Expr.Lambda -> params.useSupport() || body.usesSupport()
    is Expr.Pi -> param.type.usesSupport() || body.usesSupport()
    is Expr.If -> condition.usesSupport() || thenBranch.usesSupport() || elseBranch.usesSupport()
    is Expr.When -> subject.usesSupport() || motive?.result?.usesSupport() == true || cases.any { it.usesSupport() }
    is Expr.Check -> proposition.usesSupport() || proof?.usesSupport() == true
    is Expr.Block -> statements.any { it.usesSupport() } || result?.usesSupport() == true
    is Expr.WithContext -> entries.any { it.value.usesSupport() } || body.usesSupport()
    is Expr.TypeOperand -> type.usesSupport()
    is Expr.IntLiteral, is Expr.BoolLiteral, is Expr.UnitLiteral,
    is Expr.Hole, is Expr.Sort, is Expr.Unsupported -> false
}

private fun WhenCase.usesSupport(): Boolean = guard?.usesSupport() == true || body.usesSupport()

private fun Stmt.usesSupport(): Boolean = when (this) {
    is LocalFunStmt -> declarations.any { it.usesExceptionSupport() }
    is ValStmt -> type?.usesSupport() == true || value.usesSupport()
    is VarStmt -> type?.usesSupport() == true || value.usesSupport()
    is DestructureValStmt -> value.usesSupport()
    is AssignStmt -> value.usesSupport()
    is FieldAssignStmt -> target.usesSupport() || value.usesSupport()
    is ReturnStmt -> value?.usesSupport() == true
    is WhileStmt -> condition.usesSupport() || contracts.any { it.usesSupport() } ||
        decreases?.expr?.usesSupport() == true || body.usesSupport()
    is ForStmt -> traversal.usesSupport() || contracts.any { it.usesSupport() } || body.usesSupport()
    is GhostStmt -> statement.usesSupport()
    is ExprStmt -> expr.usesSupport()
    is BreakStmt, is ContinueStmt -> false
}

private fun ProofBlock.usesSupport(): Boolean = statements.any {
    when (it) {
        is ProofStmt.Action -> it.call.usesSupport() ||
            it.caseBlock?.any(ProofCaseBranch::usesSupport) == true || it.body?.usesSupport() == true
        is ProofStmt.When -> it.subject.usesSupport() || it.branches.any(ProofCaseBranch::usesSupport)
        is ProofStmt.Unsupported -> false
    }
}

private fun ProofCaseBranch.usesSupport(): Boolean =
    inductionHypothesisTypes.any { it?.usesSupport() == true } || proof.usesSupport()
