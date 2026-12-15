package lymc.frontend.ast

import java.math.BigInteger
import lymc.frontend.Lexer
import lymc.frontend.SourceOperatorSpec
import lymc.frontend.SourceSpan
import lymc.frontend.decimalMagnitude

data class Program(
    val packageName: String?,
    val isTrusted: Boolean,
    val imports: List<ImportDecl>,
    val declarations: List<Decl>,
    val span: SourceSpan?,
    val universeParameters: List<UniverseParam> = emptyList(),
    /** Populated only by the explicit source-module resolver, never by source syntax. */
    val visibleGlobals: Set<String>? = null,
    /** Supplied by a source loader; absent for programs constructed without an origin. */
    val sourcePath: String? = null,
    val nativeBindings: List<NativeBindingDecl> = emptyList(),
    /** Annotated decisions exported by this source package, including public re-exports. */
    val decisionExports: Set<String> = emptySet(),
) {
    // Module scope maps index one parsed file per origin. Keep structural equality for revisions of
    // the same file, without recursively hashing every proof and function body on each lookup.
    override fun hashCode(): Int = sourcePath?.hashCode() ?: (31 * packageName.hashCode() + span.hashCode())
}

data class NativeBindingDecl(
    val name: String,
    val reference: String,
    val artifact: String,
    val sha256: String,
    val entry: String,
    val axiom: String,
    val span: SourceSpan,
    val resolvedReference: String? = null,
)

data class UniverseParam(val name: String, val span: SourceSpan)

sealed interface LevelAst {
    val span: SourceSpan
    data class Fixed(val value: Int, override val span: SourceSpan) : LevelAst
    data class Name(val name: String, override val span: SourceSpan) : LevelAst
    data class Succ(val level: LevelAst, override val span: SourceSpan) : LevelAst
    data class Max(val left: LevelAst, val right: LevelAst, override val span: SourceSpan) : LevelAst
    data class IMax(val left: LevelAst, val right: LevelAst, override val span: SourceSpan) : LevelAst
}

fun LevelAst.render(): String = when (this) {
    is LevelAst.Fixed -> value.toString()
    is LevelAst.Name -> name
    is LevelAst.Succ -> "(${level.render()} + 1)"
    is LevelAst.Max -> "max(${left.render()}, ${right.render()})"
    is LevelAst.IMax -> "imax(${left.render()}, ${right.render()})"
}

data class ImportDecl(
    val name: String,
    val isPublic: Boolean,
    val alias: String?,
    val span: SourceSpan,
)

data class RuleGroupMember(val name: String, val span: SourceSpan)

data class RuleGroupDecl(
    val name: String,
    val members: List<RuleGroupMember>,
    override val span: SourceSpan,
    val visibility: Visibility = Visibility.INTERNAL,
) : Decl

sealed interface Decl {
    val span: SourceSpan
}

enum class Visibility {
    PRIVATE,
    PROTECTED,
    INTERNAL,
    PUBLIC,
}

/** Specifications shared by a declared function and a callable type at one application. */
sealed interface CallableSpec {
    val modifiers: Set<FunModifier>
    val noThrow: Boolean
    val throwsTypes: List<TypeAst>?
    val effects: Expr?
    val reads: FootprintClause?
    val modifies: FootprintClause?
    val noEscape: List<NoEscapeClause>

    val isGhost: Boolean get() = FunModifier.GHOST in modifiers
    val isPure: Boolean get() = isGhost || FunModifier.PURE in modifiers || FunModifier.TOTAL in modifiers
    val requiresTermination: Boolean get() = isGhost || FunModifier.TERMINATING in modifiers || FunModifier.TOTAL in modifiers
    val requiresNoThrow: Boolean get() = isGhost || FunModifier.TOTAL in modifiers || noThrow
    val isTotal: Boolean get() = isPure && requiresTermination && requiresNoThrow
    /** An explicit empty range is binding. A wildcard imposes no upper bound. */
    val hasAccessBound: Boolean get() = effects != null || reads?.places != null || modifies?.places != null
    val hasAccessClause: Boolean get() = effects != null || reads != null || modifies != null
}

data class FunDecl(
    val name: String,
    override val modifiers: Set<FunModifier>,
    val typeParams: List<TypeParam>,
    val params: List<Param>,
    val returnType: TypeAst,
    val contracts: List<Contract>,
    val body: Expr?,
    override val span: SourceSpan,
    val visibility: Visibility = Visibility.INTERNAL,
    val operatorSpec: SourceOperatorSpec? = null,
    /** Source member spelling; receiver declarations have a separate signature-qualified [name]. */
    val extensionMemberName: String? = null,
    /** Source-declared errors in addition to the default runtime error. */
    override val throwsTypes: List<TypeAst>? = null,
    override val noThrow: Boolean = false,
    val noThrowProof: ProofBlock? = null,
    val decreases: DecreaseClause? = null,
    val wellFoundedDecrease: WellFoundedDecreaseClause? = null,
    /** Members of a source-level mutual block share this span, in phase order. */
    val mutualGroup: SourceSpan? = null,
    val tacticAnnotation: SourceSpan? = null,
    val intrinsic: IntrinsicAnnotation? = null,
    val proofBody: ProofBlock? = null,
    val decisionFor: DecisionAnnotation? = null,
    val isExtensionProperty: Boolean = false,
    val mayReferenceSelf: Boolean = true,
    /** Set when a member must account for both exits of its public exception carrier. */
    val maintainsClassInvariant: Boolean = false,
    override val reads: FootprintClause? = null,
    override val modifies: FootprintClause? = null,
    override val noEscape: List<NoEscapeClause> = emptyList(),
    /** An exported computational equation may be used in conversion by another source module. */
    val transparent: Boolean = false,
    val coercionRoles: Set<CoercionRole> = emptySet(),
    /** Authored value arities, including the first group. Empty for single-list declarations. */
    val parameterGroupSizes: List<Int> = emptyList(),
    /** A public builder attached to its single source record's defining package. */
    val isInstance: Boolean = false,
    override val effects: Expr? = null,
) : Decl, CallableSpec {
    val hasFinalGroupContract: Boolean get() = contracts.isNotEmpty() || hasAccessBound || requiresTermination
    val hasDecreaseClause: Boolean get() = decreases != null || wellFoundedDecrease != null
}

data class IntrinsicAnnotation(val id: String, val span: SourceSpan)
data class DecisionAnnotation(val proposition: Expr, val span: SourceSpan)

data class TopValDecl(
    val name: String,
    val type: TypeAst?,
    val value: Expr,
    override val span: SourceSpan,
    val visibility: Visibility = Visibility.INTERNAL,
    val transparent: Boolean = false,
) : Decl

data class ProofDecl(
    val name: String,
    val typeParams: List<TypeParam>,
    val params: List<Param>,
    val proposition: Expr,
    val proof: ProofBlock,
    override val span: SourceSpan,
    val visibility: Visibility = Visibility.PUBLIC,
) : Decl

data class AxiomDecl(
    val name: String,
    val typeParams: List<TypeParam>,
    val params: List<Param>,
    val proposition: Expr,
    override val span: SourceSpan,
    val visibility: Visibility = Visibility.INTERNAL,
) : Decl

data class TypeAliasDecl(
    val name: String,
    val params: List<Param>,
    val body: TypeAst,
    override val span: SourceSpan,
    val visibility: Visibility = Visibility.INTERNAL,
    val typeParams: List<TypeParam> = emptyList(),
) : Decl

data class QuotientDecl(
    val name: String,
    val params: List<Param>,
    val sort: TypeAst,
    override val span: SourceSpan,
    val visibility: Visibility,
) : Decl

internal val quotientMembers = listOf("mk", "lift", "ind")

data class InterfaceParent(val type: TypeAst, val role: String?, val span: SourceSpan)

data class FormalInterfaceDecl(
    val name: String,
    val typeParams: List<TypeParam>,
    val parents: List<InterfaceParent>,
    override val span: SourceSpan,
    val members: List<FormalMember> = emptyList(),
    val visibility: Visibility = Visibility.INTERNAL,
    val reference: Boolean = false,
) : Decl

internal fun FormalInterfaceDecl.recordMembers(): List<FormalMember> =
    parents.map { FormalValMember(it.role ?: "super", it.type, null, it.span, isContext = true) } + members

data class FormalObjectDecl(
    val name: String,
    val typeParams: List<TypeParam>,
    val targetType: TypeAst?,
    override val span: SourceSpan,
    val members: List<FormalMember> = emptyList(),
    val visibility: Visibility = Visibility.INTERNAL,
) : Decl

sealed interface FormalMember {
    val span: SourceSpan
}

internal fun FormalMember.declaredName(): String? = when (this) {
    is FormalFunMember -> declaration.name
    is FormalValMember -> name
    is FormalProofMember -> name
    is UnsupportedFormalMember -> null
}

data class FormalFunMember(
    val declaration: FunDecl,
) : FormalMember {
    override val span: SourceSpan
        get() = declaration.span
}

data class FormalValMember(
    val name: String,
    val type: TypeAst,
    val value: Expr?,
    override val span: SourceSpan,
    val isContext: Boolean,
    val visibility: Visibility = Visibility.PUBLIC,
    val isInstance: Boolean = false,
) : FormalMember

data class FormalProofMember(
    val name: String,
    val typeParams: List<TypeParam>,
    val params: List<Param>,
    val proposition: Expr,
    val proof: ProofBlock?,
    override val span: SourceSpan,
    val visibility: Visibility = Visibility.PUBLIC,
) : FormalMember

data class UnsupportedFormalMember(
    val detail: String,
    override val span: SourceSpan,
) : FormalMember

data class InductiveClassDecl(
    val name: String,
    val typeParams: List<TypeParam>,
    val sort: TypeAst?,
    val constructors: List<InductiveCaseDecl>,
    override val span: SourceSpan,
    val visibility: Visibility = Visibility.INTERNAL,
) : Decl

data class MutualInductiveDecl(val families: List<InductiveClassDecl>, override val span: SourceSpan) : Decl

data class ClassDecl(
    val name: String,
    val typeParams: List<TypeParam>,
    val constructor: List<ClassParameter>,
    override val span: SourceSpan,
    val visibility: Visibility = Visibility.INTERNAL,
    val members: List<ClassMember> = emptyList(),
    val modality: ClassModality = ClassModality.FINAL,
    val parent: ClassParent? = null,
    val interfaces: List<TypeAst> = emptyList(),
) : Decl {
    val constructorParams: List<Param> = java.util.List.copyOf(constructor.map(ClassParameter::parameter))
    val fields: List<ClassField> = java.util.List.copyOf(
        constructor.mapNotNull(ClassParameter::field) + members.filterIsInstance<ClassFieldInitializer>().map(ClassFieldInitializer::field),
    )
    val methods: List<ClassMethod> = java.util.List.copyOf(members.filterIsInstance<ClassMethod>())
    val laws: List<ClassLaw> = java.util.List.copyOf(members.filterIsInstance<ClassLaw>())
    val hasStructuralInitializer: Boolean get() {
        if (members.any { it is ClassFieldInitializer || it is ClassInitBlock }) return false
        val parameters = constructorParams.mapTo(hashSetOf()) { it.name }
        return parent?.arguments.orEmpty().all { it is Expr.Name && (it.resolution?.sourceName ?: it.value) in parameters }
    }
    val hasInitializationBody: Boolean =
        parent != null || constructor.any { it.mutableField == null } || members.any { it is ClassFieldInitializer || it is ClassInitBlock }
}

enum class ClassModality { FINAL, OPEN, ABSTRACT }

data class ClassParent(val type: TypeAst, val arguments: List<Expr>, val span: SourceSpan)

data class ClassParameter(val parameter: Param, val mutableField: Boolean?) {
    val field: ClassField? get() = mutableField?.let { ClassField(parameter, it) }
}

sealed interface ClassMember {
    val span: SourceSpan
}

data class ClassFieldInitializer(
    val field: ClassField, val value: Expr, val invariant: Boolean = false,
) : ClassMember {
    override val span: SourceSpan get() = this.field.span
}

data class ClassInitBlock(val body: Expr.Block, override val span: SourceSpan) : ClassMember

data class ClassMethod(
    val name: String,
    val declaration: FunDecl,
    val declaredVisibility: Visibility?,
    val isOpen: Boolean = false,
    val isAbstract: Boolean = false,
    val isOverride: Boolean = false,
    val receiverUniverse: LevelAst? = null,
    val isGetter: Boolean = false,
) : ClassMember {
    override val span: SourceSpan get() = declaration.span
}

data class ClassLaw(val declaration: FormalProofMember) : ClassMember {
    override val span: SourceSpan get() = declaration.span
}

data class ClassField(val parameter: Param, val mutable: Boolean) {
    val name: String get() = parameter.name
    val span: SourceSpan get() = parameter.span

    fun visibilityIn(owner: ClassDecl): Visibility =
        minOf(owner.visibility, parameter.fieldVisibility ?: owner.visibility)
}

internal fun ClassDecl.initializationBinding(name: String): String =
    if (constructor.any { it.mutableField == true && it.parameter.name == name }) "\$field.$name" else name

/** Source candidates are checked against the actual recursor before any accessor is installed. */
fun InductiveClassDecl.recordConstructor(packageName: String? = null): InductiveCaseDecl? {
    val constructor = constructors.singleOrNull()?.takeIf { it.fields.isNotEmpty() } ?: return null
    if (constructor.isPrimary) return constructor
    if (constructor.typeParams.isNotEmpty() || inferredIndexCount() != 0 || sort?.headName() == "Prop") return null
    val familyNames = setOfNotNull(name, packageName?.takeIf(String::isNotEmpty)?.let { "$it.$name" }).toMutableSet()
    for (parameter in typeParams) familyNames.remove(parameter.name)
    for (field in constructor.fields) {
        if (field.type.hasResultFamily(familyNames)) return null
        familyNames.remove(field.name)
    }
    return constructor
}

private tailrec fun TypeAst.hasResultFamily(names: Set<String>): Boolean = when (this) {
    is TypeAst.Name -> parts.joinToString(".") in names
    is TypeAst.App -> callee.hasResultFamily(names)
    is TypeAst.Pi -> codomain.hasResultFamily(if (paramName != null && paramName in names) names - paramName else names)
    else -> false
}

internal fun InductiveClassDecl.recordFields(explicitNames: Set<String>, packageName: String? = null): List<Param> {
    val constructor = recordConstructor(packageName) ?: return emptyList()
    val constructorName = constructor.name.withoutFileScope()
    return constructor.fields.filter { field ->
        val fieldName = "$name.${field.name}".withoutFileScope()
        field.name != "rec" && fieldName != constructorName && fieldName !in explicitNames
    }
}

private fun String.withoutFileScope(): String {
    val start = indexOf("\$private")
    return if (start < 0) this else removeRange(start, indexOf('.', start) + 1)
}

fun Param.fieldVisibilityIn(owner: InductiveClassDecl): Visibility =
    minOf(owner.constructors.single().visibilityIn(owner), fieldVisibility ?: owner.visibility)

internal fun InductiveClassDecl.recordRecursorVisibility(packageName: String? = null): Visibility =
    recordConstructor(packageName)?.fields?.minOf { it.fieldVisibilityIn(this) } ?: visibility

internal fun recordFieldAccessKey(name: String): String = "$name.\$recordField"

internal fun List<Decl>.explicitDeclarationNames(): Set<String> =
    mapNotNullTo(hashSetOf()) { it.sourceDeclarationName()?.withoutFileScope() }

fun Decl.sourceVisibility(): Visibility? = when (this) {
    is FunDecl -> visibility
    is TopValDecl -> visibility
    is ProofDecl -> visibility
    is AxiomDecl -> visibility
    is RuleGroupDecl -> visibility
    is TypeAliasDecl -> visibility
    is QuotientDecl -> visibility
    is FormalInterfaceDecl -> visibility
    is FormalObjectDecl -> visibility
    is InductiveClassDecl -> visibility
    is MutualInductiveDecl -> null
    is ClassDecl -> visibility
    is UnsupportedDecl -> null
}

internal fun Decl.sourceDeclarationName(): String? = when (this) {
    is FunDecl -> name
    is TopValDecl -> name
    is ProofDecl -> name
    is AxiomDecl -> name
    is TypeAliasDecl -> name
    is QuotientDecl -> name
    is RuleGroupDecl -> name
    is InductiveClassDecl -> name
    is MutualInductiveDecl -> null
    is ClassDecl -> name
    is FormalInterfaceDecl -> name
    is FormalObjectDecl -> name
    is UnsupportedDecl -> null
}

data class InductiveCaseDecl(
    val name: String,
    val typeParams: List<TypeParam>,
    val fields: List<Param>,
    val returnType: TypeAst,
    val isObject: Boolean,
    val span: SourceSpan,
    val isPrimary: Boolean = false,
    val visibility: Visibility? = null,
) {
    fun visibilityIn(owner: InductiveClassDecl): Visibility = minOf(owner.visibility, visibility ?: owner.visibility)
}

data class UnsupportedDecl(
    val keyword: String,
    val detail: String,
    override val span: SourceSpan,
) : Decl

enum class FunModifier {
    OPERATOR,
    PURE,
    TERMINATING,
    TOTAL,
    /** A source receiver is the first explicit parameter named this. */
    EXTENSION,
    GHOST,
}

data class Param(
    val name: String,
    val type: TypeAst,
    val isGhost: Boolean,
    val span: SourceSpan,
    val isContext: Boolean = false,
    val fieldVisibility: Visibility? = null,
    val coercionRoles: Set<CoercionRole> = emptySet(),
    /** The checked receiver of a definition written inside a record interface. */
    val isInterfaceReceiver: Boolean = false,
)

data class TypeParam(
    val name: String,
    val bound: TypeAst,
    val span: SourceSpan,
    val isOutput: Boolean = false,
)

/** A source lookup candidate; actual proof locals always take precedence. */
data class SourceNameResolution(
    val globalName: String? = null,
    val diagnostic: String? = null,
    val sourceName: String? = null,
    val shortPatternCandidates: List<String>? = null,
    val callableOverloads: List<String>? = null,
)

sealed interface TypeAst {
    val span: SourceSpan

    data class Name(
        val parts: List<String>, override val span: SourceSpan, val resolution: SourceNameResolution? = null,
        val projectionCandidates: List<Set<String>>? = null,
    ) : TypeAst {
        init {
            require(parts.isNotEmpty()) { "type name must not be empty" }
        }
    }
    data class App(
        val callee: TypeAst,
        val args: List<TypeAst>,
        override val span: SourceSpan,
        val universeArgs: List<LevelAst>? = null,
        val isValueApplication: Boolean = false,
        /** Labels of a parenthesized value application, in source order. */
        val argumentNames: List<String?> = emptyList(),
    ) : TypeAst
    data class Field(
        val target: TypeAst,
        val name: String,
        override val span: SourceSpan,
        val extensionCandidates: Set<String>? = null,
    ) : TypeAst
    data class Pi(
        val paramName: String?,
        val domain: TypeAst,
        val codomain: TypeAst,
        override val span: SourceSpan,
        val isGhost: Boolean = false,
        /** Nonempty only on the outer binder of a grouped callable annotation. */
        val parameterGroupSizes: List<Int> = emptyList(),
    ) : TypeAst
    data class Callable(
        override val modifiers: Set<FunModifier>,
        val params: List<Param>,
        val result: TypeAst,
        override val throwsTypes: List<TypeAst>,
        override val noThrow: Boolean,
        override val span: SourceSpan,
        override val reads: FootprintClause? = null,
        override val modifies: FootprintClause? = null,
        val ensures: List<Ensures> = emptyList(),
        val exceptional: ExceptionalEnsures? = null,
        override val noEscape: List<NoEscapeClause> = emptyList(),
        val requirements: List<Requires> = emptyList(),
        override val effects: Expr? = null,
    ) : TypeAst, CallableSpec
    /** An authored operator. Its operands may themselves contain binders or type applications. */
    data class Operator(val left: TypeAst?, val op: String, val right: TypeAst, override val span: SourceSpan,
        val postfix: Boolean = false) : TypeAst
    data class Equality(val left: TypeAst, val right: TypeAst, override val span: SourceSpan) : TypeAst
    data class Lambda(val params: List<Param>, val body: TypeAst, override val span: SourceSpan) : TypeAst
    data class Sort(val name: SortName, override val span: SourceSpan, val level: LevelAst? = null) : TypeAst
    data class Literal(val text: String, override val span: SourceSpan) : TypeAst {
        val value = decimalMagnitude(text)
    }
    data class Hole(override val span: SourceSpan) : TypeAst
    data class Error(override val span: SourceSpan) : TypeAst
}

enum class SortName {
    PROP,
    TYPE,
    SORT,
}

sealed interface Contract {
    val expr: Expr
    val span: SourceSpan
}

data class Requires(
    override val expr: Expr, override val span: SourceSpan, val proofName: String? = null, val error: Expr? = null,
    val isStatic: Boolean = false,
    /** Expose the projected admission separately from the other components of a protocol. */
    val projectedEntry: Boolean = false,
) : Contract
data class Ensures(override val expr: Expr, override val span: SourceSpan, val proof: ProofBlock? = null) : Contract
data class ExceptionalEnsures(override val expr: Expr, override val span: SourceSpan, val proof: ProofBlock? = null) : Contract
data class Invariant(override val expr: Expr, override val span: SourceSpan) : Contract
data class Exits(override val expr: Expr, override val span: SourceSpan, val proof: ProofBlock? = null) : Contract
sealed interface Stmt {
    val span: SourceSpan
}

data class LocalFunStmt(val declarations: List<FunDecl>, override val span: SourceSpan) : Stmt

data class ValStmt(
    val name: String,
    val type: TypeAst?,
    val value: Expr,
    val isGhost: Boolean,
    override val span: SourceSpan,
) : Stmt

data class VarStmt(
    val name: String,
    val type: TypeAst?,
    val value: Expr,
    override val span: SourceSpan,
) : Stmt

data class DestructureValStmt(
    val bindings: List<String>,
    val value: Expr,
    val isGhost: Boolean,
    override val span: SourceSpan,
) : Stmt

data class AssignStmt(
    val name: String,
    val value: Expr,
    override val span: SourceSpan,
) : Stmt

data class FieldAssignStmt(
    val target: Expr.Field,
    val value: Expr,
    override val span: SourceSpan,
) : Stmt

data class ReturnStmt(
    val value: Expr?,
    override val span: SourceSpan,
) : Stmt

data class BreakStmt(override val span: SourceSpan) : Stmt
data class ContinueStmt(override val span: SourceSpan) : Stmt

data class WhileStmt(
    val condition: Expr,
    val contracts: List<Contract>,
    val body: Expr.Block,
    override val span: SourceSpan,
    val decreases: DecreaseClause? = null,
) : Stmt

data class DecreaseClause(val expr: Expr, val span: SourceSpan)

data class NoEscapeClause(val parameter: String, val span: SourceSpan)

/** A null place list denotes the explicit wildcard. */
data class FootprintClause(val places: List<Expr>?, val span: SourceSpan)

data class WellFoundedDecreaseClause(
    val parameter: String,
    val relation: Expr,
    val witness: Expr,
    val span: SourceSpan,
)

data class ForStmt(
    val pattern: Pattern,
    val traversal: Expr,
    val contracts: List<Contract>,
    val body: Expr.Block,
    override val span: SourceSpan,
    val progress: ForProgress? = null,
    val yielded: ForTransition? = null,
    val completion: String? = null,
) : Stmt

data class ForProgress(val count: String?, val position: String?) {
    val names: List<String> get() = listOfNotNull(count, position)
}

data class ForTransition(val next: String?, val evidence: String?) {
    val names: List<String> get() = listOfNotNull(next, evidence)
}

data class RequireArgument(val name: String?, val proof: Expr)
data class EnsuresBinding(val name: String, val proposition: Expr?, val span: SourceSpan)

data class GhostStmt(
    val statement: Stmt,
    override val span: SourceSpan,
) : Stmt

data class ExprStmt(
    val expr: Expr,
    override val span: SourceSpan,
) : Stmt

sealed interface Expr {
    val span: SourceSpan

    data class IntLiteral(val value: BigInteger, override val span: SourceSpan) : Expr {
        constructor(value: Int, span: SourceSpan) : this(BigInteger.valueOf(value.toLong()), span)
    }
    data class StringLiteral(val value: String, override val span: SourceSpan) : Expr
    data class CharLiteral(val value: Char, override val span: SourceSpan) : Expr
    data class ListLiteral(val elements: List<Expr>, override val span: SourceSpan) : Expr
    data class PairLiteral(val first: Expr, val second: Expr, override val span: SourceSpan) : Expr
    data class Index(val target: Expr, val index: Expr, override val span: SourceSpan) : Expr {
        internal fun getCall() = Call(Field(target, "get", span), listOf(index), span)
    }
    data class Range(val start: Expr, val end: Expr, override val span: SourceSpan) : Expr
    data class BoolLiteral(val value: Boolean, override val span: SourceSpan) : Expr
    data class UnitLiteral(override val span: SourceSpan) : Expr
    data class Name(val value: String, override val span: SourceSpan, val resolution: SourceNameResolution? = null) : Expr
    data class Check(val proposition: Expr, val proof: ProofBlock?, override val span: SourceSpan) : Expr
    data class Hole(override val span: SourceSpan) : Expr
    data class Unary(val op: String, val expr: Expr, override val span: SourceSpan, val postfix: Boolean = false) : Expr
    data class Binary(val left: Expr, val op: String, val right: Expr, override val span: SourceSpan) : Expr
    data class Call(
        val callee: Expr, val args: List<Expr>, override val span: SourceSpan,
        val using: List<RequireArgument> = emptyList(), val gives: EnsuresBinding? = null,
        /** Empty for positional calls. Otherwise a null entry marks each positional operand. */
        val argumentNames: List<String?> = emptyList(),
        /** A forwarding call introduced by callback binding must prove the implementation's entry. */
        val isCallbackRefinement: Boolean = false,
    ) : Expr
    data class TypeApply(val callee: Expr, val args: List<TypeAst>, override val span: SourceSpan, val universeArgs: List<LevelAst>? = null) : Expr
    /** A type-syntax operand passed to expression elaboration without changing its binding structure. */
    data class TypeOperand(val type: TypeAst, override val span: SourceSpan = type.span) : Expr
    data class Sort(val sort: TypeAst.Sort, override val span: SourceSpan = sort.span) : Expr
    data class Field(
        val target: Expr, val name: String, override val span: SourceSpan,
        val resolution: SourceNameResolution? = null,
        val visibleGlobals: Set<String>? = null,
        /** Exact visible receiver overloads; null leaves standalone discovery unrestricted. */
        val extensionCandidates: Set<String>? = null,
    ) : Expr
    data class Lambda(
        val params: List<Param>, val body: Expr, override val span: SourceSpan,
        val isParameterGroup: Boolean = false,
    ) : Expr
    data class Pi(val param: Param, val body: Expr, override val span: SourceSpan) : Expr
    data class If(val condition: Expr, val thenBranch: Expr, val elseBranch: Expr, override val span: SourceSpan) : Expr
    data class When(
        val subject: Expr,
        val cases: List<WhenCase>,
        override val span: SourceSpan,
        val motive: WhenMotive? = null,
        val isLocalBinding: Boolean = false,
    ) : Expr
    data class Throw(val value: Expr, override val span: SourceSpan) : Expr
    data class Try(val body: Block, val handlers: List<WhenCase>, override val span: SourceSpan, val finalizer: Block? = null) : Expr
    data class InterfaceCast(val value: Expr, val target: TypeAst, override val span: SourceSpan) : Expr
    data class SafeCast(val value: Expr, val target: TypeAst, override val span: SourceSpan) : Expr
    data class Block(val statements: List<Stmt>, val result: Expr?, override val span: SourceSpan) : Expr
    data class WithContext(val entries: List<ContextEntry>, val body: Expr, override val span: SourceSpan) : Expr
    data class Unsupported(val detail: String, override val span: SourceSpan) : Expr
}

enum class CoercionRole {
    TYPE,
    CALL,
    VALUE,
}

enum class ScopedContextRule(val keyword: String) {
    INSTANCE("instance"),
    VALUE_COERCION("coercion"),
    TYPE_COERCION("typeCoercion"),
    FUNCTION_COERCION("functionCoercion"),
}

data class ContextEntry(
    val name: String?,
    val value: Expr,
    val span: SourceSpan,
    val rule: ScopedContextRule? = null,
)

data class WhenMotive(
    val binders: List<String>,
    val result: TypeAst,
    val span: SourceSpan,
)

data class WhenCase(
    val pattern: Pattern,
    val body: Expr,
    val span: SourceSpan,
    val guard: Expr? = null,
    val alternatives: List<Pattern> = emptyList(),
)

sealed interface Pattern {
    val span: SourceSpan

    data class Binding(val name: String, override val span: SourceSpan, val type: TypeAst? = null) : Pattern
    data class Alias(val name: String, val pattern: Pattern, override val span: SourceSpan) : Pattern
    data class Constructor(
        val name: String, val args: List<Pattern>, override val span: SourceSpan,
        val shortCandidates: List<String>? = null,
    ) : Pattern {
        val bindings: List<String>
            get() = args.mapNotNull { (it as? Binding)?.name }
    }
    data class Wildcard(override val span: SourceSpan) : Pattern
}

internal fun Pattern.boundNames(): List<String> = when (this) {
    is Pattern.Binding -> listOf(name)
    is Pattern.Alias -> listOf(name) + pattern.boundNames()
    is Pattern.Constructor -> args.flatMap { it.boundNames() }
    is Pattern.Wildcard -> emptyList()
}

data class ProofBlock(
    val statements: List<ProofStmt>,
    val span: SourceSpan,
)

data class ProofCaseBranch(
    val pattern: Pattern,
    val proof: ProofBlock,
    val span: SourceSpan,
    val inductionHypotheses: List<String> = emptyList(),
    val inductionHypothesisTypes: List<Expr?> = emptyList(),
)

internal val builtinProofActionNames = setOf(
    "exact", "assumption", "apply", "solve",
    "sequence", "first", "try", "onGoal", "intro", "have", "show",
    "rewrite", "rewriteBack", "subst", "simp", "simpOnly", "calc",
    "destruct", "induct", "exfalso", "unreachable", "contradiction", "arithmetic", "smt",
)

sealed interface ProofStmt {
    val span: SourceSpan

    data class Action(
        val name: String,
        val call: Expr.Call,
        val caseBlock: List<ProofCaseBranch>?,
        val body: ProofBlock?,
        override val span: SourceSpan,
    ) : ProofStmt {
        val args: List<Expr> get() = call.args
        val isBuiltin: Boolean get() = name in builtinProofActionNames
    }

    data class When(
        val subject: Expr,
        val branches: List<ProofCaseBranch>,
        override val span: SourceSpan,
    ) : ProofStmt

    data class Unsupported(val detail: String, override val span: SourceSpan) : ProofStmt
}

fun Expr.render(): String = when (this) {
    is Expr.IntLiteral -> value.toString()
    is Expr.StringLiteral -> "\"$value\""
    is Expr.CharLiteral -> "'${escapeChar(value)}'"
    is Expr.ListLiteral -> "[${elements.joinToString(", ") { it.render() }}]"
    is Expr.PairLiteral -> "(${first.render()}, ${second.render()})"
    is Expr.Index -> "${target.render()}[${index.render()}]"
    is Expr.Range -> "${start.render()}..<${end.render()}"
    is Expr.BoolLiteral -> value.toString()
    is Expr.UnitLiteral -> "unit"
    is Expr.Name -> value
    is Expr.Check -> "check { ${proposition.render()} }" + if (proof == null) "" else " by proof { ... }"
    is Expr.Hole -> "_"
    is Expr.Unary -> {
        val argument = if (expr is Expr.Binary || expr is Expr.Unary || expr is Expr.Range) "(${expr.render()})" else expr.render()
        renderUnary(op, argument, postfix)
    }
    is Expr.Binary -> "${left.render()} $op ${right.render()}"
    is Expr.Call -> "${callee.render()}(${renderCallArguments(args, argumentNames, Expr::render)})"
    is Expr.TypeApply -> buildString {
        append(callee.render())
        universeArgs?.let { append(it.joinToString(", ", ".{", "}") { level -> level.render() }) }
        if (universeArgs == null || args.isNotEmpty()) append(args.joinToString(", ", "<", ">") { it.render() })
    }
    is Expr.TypeOperand -> type.render()
    is Expr.Sort -> sort.render()
    is Expr.Field -> "${target.render()}.$name"
    is Expr.Lambda -> "{ ${params.joinToString(", ") { if (it.type is TypeAst.Hole) it.name else "${it.name}: ${it.type.render()}" }} -> ${body.render()} }"
    is Expr.Pi -> "(${param.name}: ${param.type.render()}) -> ${body.render()}"
    is Expr.If -> "if (${condition.render()}) ${thenBranch.render()} else ${elseBranch.render()}"
    is Expr.When -> "when (${subject.render()})" +
        (motive?.let { " motive (${it.binders.joinToString()}) { ${it.result.render()} }" } ?: "") + " { ... }"
    is Expr.Throw -> "throw ${value.render()}"
    is Expr.Try -> "try { ... }" + (if (handlers.isEmpty()) "" else " catch { ... }") + (if (finalizer == null) "" else " finally { ... }")
    is Expr.InterfaceCast -> "${value.render()} as ${target.render()}"
    is Expr.SafeCast -> "${value.render()} as? ${target.render()}"
    is Expr.Block -> "{ ... }"
    is Expr.WithContext -> "withContext(${entries.joinToString(", ") { entry ->
        val prefix = entry.rule?.let { "${it.keyword} " } ?: entry.name?.let { "$it = " }.orEmpty()
        prefix + entry.value.render()
    }}) { ... }"
    is Expr.Unsupported -> "<unsupported: $detail>"
}

private fun escapeChar(value: Char): String = when (value) {
    '\n' -> "\\n"
    '\r' -> "\\r"
    '\t' -> "\\t"
    '\b' -> "\\b"
    '\'' -> "\\'"
    '\\' -> "\\\\"
    else -> if (value.isISOControl() || value.isSurrogate()) "\\u${value.code.toString(16).padStart(4, '0')}" else value.toString()
}

fun TypeAst.render(): String = when (this) {
    is TypeAst.Name -> parts.joinToString(".")
    is TypeAst.App -> callee.render() + when {
        universeArgs != null -> ".{${universeArgs.joinToString(", ") { it.render() }}}"
        argumentNames.isNotEmpty() -> "(${renderCallArguments(args, argumentNames, TypeAst::render)})"
        else -> "<${args.joinToString(", ") { it.render() }}>"
    }
    is TypeAst.Field -> "${target.render()}.$name"
    is TypeAst.Pi if parameterGroupSizes.isNotEmpty() -> renderGroupedFunction()
    is TypeAst.Pi -> {
        val ghost = if (isGhost) "ghost " else ""
        val input = if (paramName == null) domain.renderAsFunctionDomain() else "($ghost$paramName: ${domain.render()})"
        "$input -> ${codomain.render()}"
    }
    is TypeAst.Callable -> buildString {
        append(params.joinToString(", ", "fun(", "): ") {
            (if (it.isGhost) "ghost " else "") + if (it.name == "_") it.type.render() else "${it.name}: ${it.type.render()}"
        })
        val hasSuffix = modifiers.isNotEmpty() || noThrow || throwsTypes.isNotEmpty() || hasAccessClause ||
            requirements.isNotEmpty() || ensures.isNotEmpty() || exceptional != null || noEscape.isNotEmpty()
        val renderedResult = result.render()
        if (hasSuffix && result.endsWithCallable()) append('(').append(renderedResult).append(')')
        else append(renderedResult)
        for (modifier in modifiers) append(" #").append(modifier.name.lowercase())
        if (noThrow) append(" #nothrow")
        if (throwsTypes.size == 1) append(" #throws ").append(throwsTypes.single().render())
        if (throwsTypes.size > 1) append(throwsTypes.joinToString(", ", " #throws { ", " }", transform = TypeAst::render))
        effects?.let { append(" #effects(").append(it.render()).append(')') }
        for ((keyword, clause) in listOf("reads" to reads, "modifies" to modifies)) {
            if (clause == null) continue
            append(" #").append(keyword).append(' ')
            append(clause.places?.joinToString(", ", "{", "}", transform = Expr::render) ?: "*")
        }
        noEscape.forEach { append(" #noescape(").append(it.parameter).append(')') }
        for (requirement in requirements) {
            append(" #requires")
            if (requirement.isStatic) append(" static")
            append(" { ")
            requirement.proofName?.let { append(it).append(": ") }
            append(requirement.expr.render()).append(" }")
            requirement.error?.let { append(" else throw ").append(it.render()) }
        }
        ensures.forEach { append(" #ensures { ").append(it.expr.render()).append(" }") }
        exceptional?.let { append(" #ensures throws { ").append(it.expr.render()).append(" }") }
    }
    is TypeAst.Operator -> if (postfix) renderUnary(op, right.renderOperand(), true) else when (op) {
        "!", "¬" -> "Not<${right.render()}>"
        "&&", "∧" -> "And<${left?.render()}, ${right.render()}>"
        "||", "∨" -> "Or<${left?.render()}, ${right.render()}>"
        "↔" -> "Iff<${left?.render()}, ${right.render()}>"
        else -> if (left == null) renderUnary(op, right.renderOperand(), false) else "(${left.render()} $op ${right.render()})"
    }
    is TypeAst.Equality -> "${left.render()} == ${right.render()}"
    is TypeAst.Lambda -> "{ ${params.joinToString(", ") { "${it.name}: ${it.type.render()}" }} -> ${body.render()} }"
    is TypeAst.Sort -> when (name) {
        SortName.PROP -> "Prop"
        SortName.TYPE -> "Type" + (level?.let { " ${it.render()}" } ?: "")
        SortName.SORT -> "Sort ${level?.render() ?: "<missing>"}"
    }
    is TypeAst.Literal -> text
    is TypeAst.Hole -> "_"
    is TypeAst.Error -> "<error>"
}

private fun TypeAst.Pi.renderGroupedFunction(): String = buildString {
    var tail: TypeAst = this@renderGroupedFunction
    for (width in parameterGroupSizes) {
        val first = tail as TypeAst.Pi
        val parenthesize = width > 1 || first.paramName != null || first.isGhost
        if (parenthesize) append('(')
        repeat(width) { i ->
            val binder = tail as TypeAst.Pi
            if (i > 0) append(", ")
            if (binder.isGhost) append("ghost ")
            if (binder.paramName != null) append(binder.paramName).append(": ")
            append(if (parenthesize) binder.domain.render() else binder.domain.renderAsFunctionDomain())
            tail = binder.codomain
        }
        if (parenthesize) append(')')
        append(" -> ")
    }
    append(tail.render())
}

private tailrec fun TypeAst.endsWithCallable(): Boolean = when (this) {
    is TypeAst.Callable -> true
    is TypeAst.Pi -> codomain.endsWithCallable()
    else -> false
}

private fun TypeAst.renderAsFunctionDomain(): String =
    if (this is TypeAst.Pi || this is TypeAst.Callable) "(${render()})" else render()

private fun <T> renderCallArguments(values: List<T>, names: List<String?>, render: (T) -> String): String {
    if (names.isEmpty()) return values.joinToString(", ", transform = render)
    return values.indices.joinToString(", ") { index ->
        val name = names[index]
        val value = render(values[index])
        if (name == null) value else "$name = $value"
    }
}

fun TypeAst.headName(): String? = when (this) {
    is TypeAst.Name -> parts.last()
    is TypeAst.App -> callee.headName()
    is TypeAst.Sort -> when (name) {
        SortName.PROP -> "Prop"
        SortName.TYPE -> "Type"
        SortName.SORT -> "Sort"
    }
    is TypeAst.Lambda,
    is TypeAst.Field,
    is TypeAst.Pi,
    is TypeAst.Callable,
    is TypeAst.Operator,
    is TypeAst.Equality,
    is TypeAst.Literal,
    is TypeAst.Hole,
    is TypeAst.Error,
    -> null
}

fun TypeAst.arguments(): List<TypeAst> = when (this) {
    is TypeAst.App -> args
    else -> emptyList()
}

fun TypeAst.applicationArguments(): List<TypeAst> =
    when (this) {
        is TypeAst.App -> callee.applicationArguments() + args
        else -> emptyList()
    }

fun TypeAst.isUnqualifiedName(name: String): Boolean =
    this is TypeAst.Name && parts.size == 1 && parts.single() == name

fun TypeParam.isTypeLevelParameter(): Boolean =
    bound is TypeAst.Sort && bound.name in setOf(SortName.TYPE, SortName.SORT)

fun InductiveClassDecl.inferredParameterCount(): Int {
    var count = 0
    for ((offset, param) in typeParams.withIndex()) {
        val isUniform = constructors.all { constructor ->
            val localNames = constructor.typeParams.mapTo(mutableSetOf()) { it.name }
            constructor.fields.mapTo(localNames) { it.name }
            val args = constructor.returnType.applicationArguments()
            param.name !in localNames &&
                constructor.returnType.headName() == name &&
                args.getOrNull(offset)?.isUnqualifiedName(param.name) == true
        }
        if (!isUniform) break
        count += 1
    }
    return count
}

fun InductiveClassDecl.inferredIndexCount(): Int =
    typeParams.size - inferredParameterCount()

private fun renderUnary(op: String, argument: String, postfix: Boolean): String = when {
    postfix -> "$argument$op"
    Lexer.isIdentifier(op) -> "$op $argument"
    else -> "$op$argument"
}

private fun TypeAst.renderOperand(): String =
    if (this is TypeAst.Equality || this is TypeAst.Pi || this is TypeAst.Operator && left == null) "(${render()})" else render()
