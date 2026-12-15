package lymc.frontend

import kotlinx.collections.immutable.toPersistentList
import kotlinx.collections.immutable.toPersistentSet
import lymc.frontend.ast.*

/** Detaches every AST container from parser builders and caller-owned collections. */
internal fun Program.freezeSourceTree(): Program = copy(
    imports = imports.toPersistentList(),
    declarations = declarations.frozen { it.freeze() },
    universeParameters = universeParameters.toPersistentList(),
    visibleGlobals = visibleGlobals?.toPersistentSet(),
    nativeBindings = nativeBindings.toPersistentList(),
    decisionExports = decisionExports.toPersistentSet(),
)

private inline fun <T, R> List<T>.frozen(transform: (T) -> R): List<R> =
    map(transform).toPersistentList()

private fun Decl.freeze(): Decl = when (this) {
    is FunDecl -> freeze()
    is TopValDecl -> copy(type = type?.freeze(), value = value.freeze())
    is ProofDecl -> copy(typeParams = typeParams.frozen { it.freeze() }, params = params.frozen { it.freeze() },
        proposition = proposition.freeze(), proof = proof.freeze())
    is AxiomDecl -> copy(typeParams = typeParams.frozen { it.freeze() }, params = params.frozen { it.freeze() },
        proposition = proposition.freeze())
    is TypeAliasDecl -> copy(typeParams = typeParams.frozen { it.freeze() }, params = params.frozen { it.freeze() },
        body = body.freeze())
    is QuotientDecl -> copy(params = params.frozen { it.freeze() }, sort = sort.freeze())
    is FormalInterfaceDecl -> copy(typeParams = typeParams.frozen { it.freeze() },
        parents = parents.frozen { it.copy(type = it.type.freeze()) },
        members = members.frozen { it.freeze() })
    is FormalObjectDecl -> copy(typeParams = typeParams.frozen { it.freeze() }, targetType = targetType?.freeze(),
        members = members.frozen { it.freeze() })
    is InductiveClassDecl -> freeze()
    is MutualInductiveDecl -> copy(families = families.frozen { it.freeze() })
    is ClassDecl -> copy(typeParams = typeParams.frozen { it.freeze() },
        constructor = constructor.frozen { it.copy(parameter = it.parameter.freeze()) },
        parent = parent?.let { it.copy(type = it.type.freeze(), arguments = it.arguments.frozen { arg -> arg.freeze() }) },
        interfaces = interfaces.frozen { it.freeze() },
        members = members.frozen { member -> when (member) {
            is ClassFieldInitializer -> member.copy(
                field = member.field.copy(parameter = member.field.parameter.freeze()), value = member.value.freeze())
            is ClassInitBlock -> member.copy(body = member.body.freeze())
            is ClassMethod -> member.copy(declaration = member.declaration.freeze(), receiverUniverse = member.receiverUniverse?.freeze())
            is ClassLaw -> member.copy(declaration = member.declaration.freeze())
        } })
    is RuleGroupDecl -> copy(members = members.toPersistentList())
    is UnsupportedDecl -> this
}

private fun FunDecl.freeze(): FunDecl = copy(
    modifiers = modifiers.toPersistentSet(),
    parameterGroupSizes = parameterGroupSizes.toPersistentList(),
    typeParams = typeParams.frozen { it.freeze() },
    params = params.frozen { it.freeze() },
    returnType = returnType.freeze(),
    throwsTypes = throwsTypes?.frozen { it.freeze() },
    noThrowProof = noThrowProof?.freeze(),
    proofBody = proofBody?.freeze(),
    decisionFor = decisionFor?.let { it.copy(proposition = it.proposition.freeze()) },
    coercionRoles = coercionRoles.toPersistentSet(),
    contracts = contracts.frozen { it.freeze() },
    decreases = decreases?.let { it.copy(expr = it.expr.freeze()) },
    wellFoundedDecrease = wellFoundedDecrease?.let { it.copy(relation = it.relation.freeze(), witness = it.witness.freeze()) },
    body = body?.freeze(),
    effects = effects?.freeze(),
    reads = reads?.freeze(),
    modifies = modifies?.freeze(),
    noEscape = noEscape.toPersistentList(),
)

private fun FormalMember.freeze(): FormalMember = when (this) {
    is FormalFunMember -> copy(declaration = declaration.freeze())
    is FormalContextValMember -> copy(type = type.freeze(), value = value?.freeze())
    is FormalProofMember -> freeze()
    is UnsupportedFormalMember -> this
}

private fun FormalProofMember.freeze(): FormalProofMember =
    copy(typeParams = typeParams.frozen { it.freeze() }, params = params.frozen { it.freeze() },
        proposition = proposition.freeze(), proof = proof?.freeze())

private fun InductiveClassDecl.freeze(): InductiveClassDecl = copy(typeParams = typeParams.frozen { it.freeze() },
    sort = sort?.freeze(), constructors = constructors.frozen { it.freeze() })

private fun InductiveCaseDecl.freeze(): InductiveCaseDecl = copy(
    typeParams = typeParams.frozen { it.freeze() }, fields = fields.frozen { it.freeze() }, returnType = returnType.freeze(),
)

private fun TypeParam.freeze(): TypeParam = copy(bound = bound.freeze())
private fun Param.freeze(): Param = copy(type = type.freeze(), coercionRoles = coercionRoles.toPersistentSet())

private fun LevelAst.freeze(): LevelAst = when (this) {
    is LevelAst.Succ -> copy(level = level.freeze())
    is LevelAst.Max -> copy(left = left.freeze(), right = right.freeze())
    is LevelAst.IMax -> copy(left = left.freeze(), right = right.freeze())
    is LevelAst.Fixed, is LevelAst.Name -> this
}

private fun FootprintClause.freeze(): FootprintClause =
    copy(places = places?.frozen { it.freeze() })

private fun TypeAst.freeze(): TypeAst = when (this) {
    is TypeAst.Name -> copy(parts = parts.toPersistentList(),
        projectionCandidates = projectionCandidates?.frozen { it.toPersistentSet() })
    is TypeAst.App -> copy(callee = callee.freeze(), args = args.frozen { it.freeze() },
        universeArgs = universeArgs?.frozen { it.freeze() }, argumentNames = argumentNames.toPersistentList())
    is TypeAst.Pi -> copy(domain = domain.freeze(), codomain = codomain.freeze(),
        parameterGroupSizes = parameterGroupSizes.toPersistentList())
    is TypeAst.Callable -> copy(modifiers = modifiers.toPersistentSet(), params = params.frozen { it.freeze() },
        result = result.freeze(), throwsTypes = throwsTypes.frozen { it.freeze() },
        effects = effects?.freeze(), reads = reads?.freeze(), modifies = modifies?.freeze(), requirements = requirements.frozen { it.freeze() },
        ensures = ensures.frozen { it.freeze() }, exceptional = exceptional?.freeze(), noEscape = noEscape.toPersistentList())
    is TypeAst.Operator -> copy(left = left?.freeze(), right = right.freeze())
    is TypeAst.Equality -> copy(left = left.freeze(), right = right.freeze())
    is TypeAst.Field -> copy(target = target.freeze(), extensionCandidates = extensionCandidates?.toPersistentSet())
    is TypeAst.Lambda -> copy(params = params.frozen { it.freeze() }, body = body.freeze())
    is TypeAst.Sort -> copy(level = level?.freeze())
    is TypeAst.Literal, is TypeAst.Hole, is TypeAst.Error -> this
}

private fun Requires.freeze(): Requires = copy(expr = expr.freeze(), error = error?.freeze())

private fun Ensures.freeze(): Ensures = copy(expr = expr.freeze(), proof = proof?.freeze())

private fun ExceptionalEnsures.freeze(): ExceptionalEnsures = copy(expr = expr.freeze(), proof = proof?.freeze())

private fun Contract.freeze(): Contract = when (this) {
    is Requires -> freeze()
    is Ensures -> freeze()
    is ExceptionalEnsures -> freeze()
    is Invariant -> copy(expr = expr.freeze())
    is Exits -> copy(expr = expr.freeze(), proof = proof?.freeze())
}

private fun Stmt.freeze(): Stmt = when (this) {
    is LocalFunStmt -> copy(declarations = declarations.frozen { it.freeze() })
    is ValStmt -> copy(type = type?.freeze(), value = value.freeze())
    is VarStmt -> copy(type = type?.freeze(), value = value.freeze())
    is DestructureValStmt -> copy(bindings = bindings.toPersistentList(), value = value.freeze())
    is AssignStmt -> copy(value = value.freeze())
    is FieldAssignStmt -> copy(target = target.freeze() as Expr.Field, value = value.freeze())
    is ReturnStmt -> copy(value = value?.freeze())
    is BreakStmt, is ContinueStmt -> this
    is WhileStmt -> copy(condition = condition.freeze(), contracts = contracts.frozen { it.freeze() }, body = body.freeze(),
        decreases = decreases?.let { it.copy(expr = it.expr.freeze()) })
    is ForStmt -> copy(pattern = pattern.freeze(), traversal = traversal.freeze(),
        contracts = contracts.frozen { it.freeze() }, body = body.freeze())
    is GhostStmt -> copy(statement = statement.freeze())
    is ExprStmt -> copy(expr = expr.freeze())
}

private fun Expr.Block.freeze(): Expr.Block = copy(
    statements = statements.frozen { it.freeze() }, result = result?.freeze(),
)

private fun Expr.Call.freeze(): Expr.Call = copy(callee = callee.freeze(), args = args.frozen { it.freeze() },
    using = using.frozen { it.copy(proof = it.proof.freeze()) },
    gives = gives?.let { it.copy(proposition = it.proposition?.freeze()) }, argumentNames = argumentNames.toPersistentList())

private fun Expr.freeze(): Expr = when (this) {
    is Expr.ListLiteral -> copy(elements = elements.frozen { it.freeze() })
    is Expr.PairLiteral -> copy(first = first.freeze(), second = second.freeze())
    is Expr.Index -> copy(target = target.freeze(), index = index.freeze())
    is Expr.Range -> copy(start = start.freeze(), end = end.freeze())
    is Expr.Unary -> copy(expr = expr.freeze())
    is Expr.Binary -> copy(left = left.freeze(), right = right.freeze())
    is Expr.Call -> freeze()
    is Expr.TypeApply -> copy(callee = callee.freeze(), args = args.frozen { it.freeze() },
        universeArgs = universeArgs?.frozen { it.freeze() })
    is Expr.TypeOperand -> copy(type = type.freeze())
    is Expr.Sort -> copy(sort = sort.freeze() as TypeAst.Sort)
    is Expr.Field -> copy(target = target.freeze(), visibleGlobals = visibleGlobals?.toPersistentSet(),
        extensionCandidates = extensionCandidates?.toPersistentSet())
    is Expr.InterfaceCast -> copy(value = value.freeze(), target = target.freeze())
    is Expr.SafeCast -> copy(value = value.freeze(), target = target.freeze())
    is Expr.Lambda -> copy(params = params.frozen { it.freeze() }, body = body.freeze())
    is Expr.Pi -> copy(param = param.freeze(), body = body.freeze())
    is Expr.If -> copy(condition = condition.freeze(), thenBranch = thenBranch.freeze(), elseBranch = elseBranch.freeze())
    is Expr.When -> copy(subject = subject.freeze(), cases = cases.frozen { it.freeze() },
        motive = motive?.let { it.copy(binders = it.binders.toPersistentList(), result = it.result.freeze()) })
    is Expr.Throw -> copy(value = value.freeze())
    is Expr.Try -> copy(body = body.freeze(), handlers = handlers.frozen { it.freeze() }, finalizer = finalizer?.freeze())
    is Expr.Check -> copy(proposition = proposition.freeze(), proof = proof?.freeze())
    is Expr.Block -> freeze()
    is Expr.WithContext -> copy(entries = entries.frozen { it.copy(value = it.value.freeze()) }, body = body.freeze())
    is Expr.Name -> if (resolution?.shortPatternCandidates == null && resolution?.callableOverloads == null) this else
        copy(resolution = checkNotNull(resolution).copy(shortPatternCandidates = resolution.shortPatternCandidates?.toPersistentList(),
            callableOverloads = resolution.callableOverloads?.toPersistentList()))
    is Expr.IntLiteral, is Expr.StringLiteral, is Expr.CharLiteral, is Expr.BoolLiteral, is Expr.UnitLiteral,
    is Expr.Hole, is Expr.Unsupported -> this
}

private fun WhenCase.freeze(): WhenCase = copy(pattern = pattern.freeze(), body = body.freeze(), guard = guard?.freeze(),
    alternatives = alternatives.frozen { it.freeze() })

private fun Pattern.freeze(): Pattern = when (this) {
    is Pattern.Alias -> copy(pattern = pattern.freeze())
    is Pattern.Constructor -> copy(args = args.frozen { it.freeze() }, shortCandidates = shortCandidates?.toPersistentList())
    is Pattern.Binding -> copy(type = type?.freeze())
    is Pattern.Wildcard -> this
}

private fun ProofBlock.freeze(): ProofBlock = copy(statements = statements.frozen { it.freeze() })
private fun ProofCaseBranch.freeze(): ProofCaseBranch = copy(pattern = pattern.freeze(), proof = proof.freeze(),
    inductionHypotheses = inductionHypotheses.toPersistentList(),
    inductionHypothesisTypes = inductionHypothesisTypes.frozen { it?.freeze() })

private fun ProofStmt.freeze(): ProofStmt = when (this) {
    is ProofStmt.Action -> copy(call = call.freeze(), caseBlock = caseBlock?.frozen { it.freeze() }, body = body?.freeze())
    is ProofStmt.When -> copy(subject = subject.freeze(), branches = branches.frozen { it.freeze() })
    is ProofStmt.Unsupported -> this
}
