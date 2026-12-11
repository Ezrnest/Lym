# Lym Kernel Rule Spec

本文档把 `LymKernel` 的可信规则边界写成可审计的 judgment spec，并维护规则到实现和测试的对应关系。实现重构时以本文件的 judgment 分组为准。当前 Kotlin prototype 仍由 `LymKernel` class 内部的私有 helper 承载规则；后续若拆分为独立 rule object，必须保持同一 judgment 边界。日志和 context 验证开关由 `LymKernel` 在应用规则时统一处理。转换规则不使用 reduction budget；透明常量展开只在 WHNF 递归中携带 `unfolding` 集合检测 δ 循环。

本文记录当前 kernel 的可信规则。新增基础理论、终止证书、商或外延性规则及其他可信对象时，必须说明并同步规则与对应测试。

## 1. 核心 judgment

```text
Γ wf
Γ ⊢ t ⇐ A
Γ ⊢ t ⇒ A
Γ ⊢ A sort
Γ ⊢ A ≡ B
Γ ⊢ A <= B
env ⊢ declaration ok
env ⊢ inductive ok
env ⊢ universe levels ok
```

`⇒` 是 infer / synthesis mode，`⇐` 是 check mode。`checkTerm(Γ, t, A)` 先验证 `Γ ⊢ A sort`。校验成功时返回唯一可信 `CheckSuccess`，失败抛出 kernel exception。

## 2. Typing rules

| Rule | Spec | Implementation | Minimum tests |
|---|---|---|---|
| Sort | `Prop : Type 0`; `Type u : Type (u+1)` | `LymKernel.inferCore`; private `inferSort` helper | sort inference; reject `Type u : Type u` |
| BVar | if de Bruijn index `i` points to `x : A ∈ Γ`, then `Γ ⊢ #i ⇒ A` with de Bruijn shifting | `LymKernel.inferCore`; private `inferBVar` helper | valid local variable; unbound index rejection |
| Const | if `c : A ∈ env`, then `Γ ⊢ c ⇒ A[levels]` | `LymKernel.inferCore`; private `inferConst` helper | known constant; unknown constant rejection; universe fresh instantiation |
| Pi | if `Γ ⊢ A sort` and `Γ,x:A ⊢ B sort`, then `Γ ⊢ Πx:A.B sort` | `LymKernel.inferCore`; private `inferPi` helper | valid dependent function; non-sort domain/codomain rejection |
| Lam | if `Γ ⊢ A sort` and `Γ,x:A ⊢ t ⇒ B`, then `Γ ⊢ λx:A.t ⇒ Πx:A.B` | `LymKernel.inferCore`; private `inferLam` helper | identity lambda; bad domain rejection |
| App | if `Γ ⊢ f ⇒ Πx:A.B` and `Γ ⊢ a ⇐ A`, then `Γ ⊢ f a ⇒ B[a/x]` | `LymKernel.inferCore`; private `inferApp` helper | beta/app type; non-function application rejection; bad argument rejection |
| Let | if `Γ ⊢ A sort`, `Γ ⊢ v ⇐ A` and `Γ,x:A ⊢ b ⇒ B`, then `Γ ⊢ let x:A=v; b ⇒ B[v/x]` | `LymKernel.inferCore`; private `inferLet` helper | zeta reduction; explicit let type checking |
| Literal | `Nat` stores a nonnegative `BigInteger`, `Int` stores a signed `BigInteger`, `UInt16`, `Int32` and `Int64` store machine integers, `Float64` stores canonical binary64 bits, and `String` stores an immutable UTF-16 sequence. Each synthesizes the corresponding checked family registered in the environment | `LymKernel.inferCore`; private `inferLit` helper | distinguish equal `Int` and `Nat` payloads, preserve isolated UTF-16 surrogates, reject literals with no registered family |
| Proj | if checked projection declaration `Struct.field : Π self:A. B` exists, then `Γ ⊢ proj Struct.field t ⇒ B[t/self]`; record projections are kernel-generated opaque declarations, while current `Proj` carries no universe arguments and therefore only applies directly to monomorphic projection declarations | `LymKernel.inferCore`; private `inferProj` / `projectionApplication` helpers | projection lookup; dependent result substitution; bad target rejection; missing / polymorphic projection rejection |

`Eq`、`Eq.refl` 和 `eqElim` 由工具链 prelude 源码声明。`checkInductive` 生成普通常量 `I.rec`，并建立驱动 ι 归约的内核元数据。

`Γ ⊢ A sort` 先推断 `A` 的类型，再用已有 WHNF 归约检查结果是否为 `Sort u`；不能要求推断结果在语法上已经是 Sort。例如递归定义的命题可能具有 `(λ x. Prop) value` 这样的推断类型。Pi、lambda、let、局部上下文、声明、constructor 类型及字段与公开转换入口均按此原则检查，仍先验证原项的类型。singleton Prop 的字段类别也按归约后的 Sort 判断，只有 proof 字段才满足已有 singleton large-elimination 条件。`LymKernelComputedSortTest` 覆盖可归约层级、非法实参、数据冒充类型、向下 universe 转换和超出 family 层级的字段拒绝，以及 proof/data 字段消去边界；归纳 family 的源码 telescope 仍须显式以 Sort 结束。此修正使用现有归约规则，不新增公理或转换原则，也不是 Kotlin 实现正确性的形式化证明。

内核从空环境启动。编译器检查工具链 prelude 的 `Quot`、`Eq`、`False`、`Bool`、`Unit`、`Nat`、`Int`、`Nothing` 和宇宙多态的 `Sigma`。数值登记核对归纳族、构造器类型和消去器布局，并绑定实际的已检查声明。内核审计列出启用的原语规则。

自动记录投影沿用归纳族已经受检的消去权限。只允许向 `Prop` 消去的族仍保留主构造器及其命题消去器，签发为普通归纳族。`Exists` 和 `Nonempty` 的见证因而只能在合法的命题消去中绑定。允许大消去的单例证明记录仍可签发投影。源码选择和 Core 接口重建使用同一份受检归纳族信息。

通用 `LccTermScope` 用核心常量和应用构造项，调用者从实际检查环境取得声明。

`LymTerm` 内部不再保留 named free variable 节点。局部变量只通过 de Bruijn index 参与 typing 和 conversion；binder 上的 `nameHint` 只服务 rendering、诊断和调试，不放在 data class 主构造器中，因此不参与自动 `equals` / `hashCode`、context lookup 或语义判断。全局声明引用使用 `LName`，因此 `Const`、checked declaration、inductive、constructor、instance 和 environment lookup 不再把语义名字表达为普通 `String`。

## 3. Conversion and assignability

比较已定型的依赖应用时，内核可以保留原始项与局部绑定环境，按需打开函数头、构造器及前置实参。进入两个对应的 binder 时分配同一层级的局部变量。已核验应用的共同常量头及前置实参确定参数域；当该域在本次宇宙实例中确为命题时，应用证明无关性。闭包比较在本次转换内限量记录成功的等式，未决问题回到带期望类型的转换以处理 η 等规则。[闭包比较](../src/kernel/src/main/kotlin/lymc/core/ClosureConversion.kt) · [作用域回归](../src/kernel/src/test/kotlin/lymc/core/ClosureConversionTest.kt)

| Rule | Spec | Implementation | Minimum tests |
|---|---|---|---|
| β | `(λx.t) a ↦ t[a/x]` | `LymKernel.whnfLoop` application frame | beta normalize and defeq |
| ζ | `let x=v; b ↦ b[v/x]` | `LymKernel.reduceAtomicHead` | let normalize and defeq |
| δ | transparent checked definitions unfold; opaque declarations do not | `LymKernel.reduceAtomicHead` | transparent/opaque delta |
| Proj | `proj Struct.field t ↦ Struct.field t`; target is first reduced to WHNF, then the checked projection declaration controls further δ/β/ι computation. For record metadata, `Struct.field` is generated by the kernel as opaque, so record η never trusts a user-supplied transparent implementation | `LymKernel.whnfLoop` projection frame and `projectionApplication` | projection application WHNF; transparent projection computation; opaque projection stuck as application; missing projection rejection |
| Recursor ι | `I.rec params motives cases indices (c params fields) ↦ case_c fields ihs`. Direct recursive fields call the corresponding family recursor. Higher-order recursive fields receive lambda-shaped IH. Recursive indices and IH binder types use the recursor's actual universe arguments before constructor arguments are substituted. | `LymKernel.whnfLoop` recursor frame and `LymInductionRecursion.reduceRecursorAfterTargetWhnf` | Nat/Vec constructor iota, mutual iota, polymorphic higher-order IH insertion and subject reduction |
| Quotient β | `lift A R B f h (mk A R a) ↦ f a`，保留其余应用实参。规则核对原语声明身份，并在商参数归约到原语 `mk` 时生效。 | `CoreQuotientPrimitives` 和 `LymKernel.whnfLoop` | 开放项及独立层级的归约，错误相容性证据和对数据做商归纳的拒绝 |
| 原生 `Nat` | `Zero ≡ Nat(0)`。已登记的后继构造器作用于具体值 `Nat(n)` 产生 `Nat(n+1)`。已登记的消去器从 `Nat(0)` 观察零构造器，从正数 `Nat(n)` 观察后继构造器与原生前驱 `Nat(n-1)`，随后使用原来的 ι 规则 | `CoreNatPrimitives`、`LymKernel` 的后继归约、转换和消去器目标 | 混合构造器转换、大数的一层消去、依赖返回族、符号后继、同名未登记声明 |
| Concrete `Nat` arithmetic | 两个已知自然数分别按加法、乘法、截断减法、等值或不大于关系得到 `Nat` 或 `Bool`。规则绑定基础环境中实际签发的声明，没有宇宙实参且给足两个实参时适用 | `CoreNativeRule`、`LymKernel` 的运算帧 | 与普通归纳消去对照并验证等式证书、跨 64 位值、截断减法边界、含变量的外层后继、同名源码归约 |
| 原生 `Int` | 已登记的 `Int.NonNeg(n)` 与 `Int.NegSucc(n)` 分别等于整数 `n` 与 `−(n+1)`。对应消去器按符号选择分支，传入原生 `Nat`。登记的自然数差定义接收两个具体 `Nat` 时，产生任意精度的带符号差。符号实参沿用已检查的逐对消去定义 | `CoreIntPrimitives`、类型与构造器转换、复用自然数实参运算帧 | 大数的符号选择和混合等式，双零归一、任意精度差、参考定义对照、错误候选拒绝 |
| 原生定宽整数 | `UInt16` 与带边界证明的 `Nat` 构造器视图相等。 `Int32` 和 `Int64` 对应带范围证明的 `Int`。具体运算按位宽回绕，比较使用各类型的数值解释。商余额外核对已知除数非零，向零取整，返回同宽商和余数 | `CoreScalarPrimitives`、`CoreScalarOperation`、`CoreNativeRule` | 三种位宽的边界、范围内的精确结果、最小值除以负一、零除数拒绝、同名假类型拒绝 |
| 原生 `Float64` | 构造器视图按 binary64 区分正负零，所有 NaN 对应一个构造器。四则运算逐次按最近偶数舍入，比较产生普通值，逻辑等式按规范编码判断 | `CoreScalarPrimitives`、`CoreScalarOperation`、`CoreNativeRule` | 最近偶数、次正规值、有符号零、除零、NaN 的数值比较及逻辑自反 |
| 原生 `String` | 具体文本逐码元相等。与普通 `String(units)` 比较时逐项读取已登记的 `List<Char>` 视图，每项经核对为包装一个 `UInt16` 的 `Char`。对应消去器使用原 ι 规则，按需构造逻辑码元列表 | `CoreTextPrimitives`、`LymKernel` 的转换与消去器目标 | 代理对、独立代理码元、NUL、构造器等式、未登记的同名类型 |
| Euclidean `divRem` | `natDivRemValues` 与 `intDivRem` 接收具体操作数和已检查的非零除数前提。归约返回参考定义的 `Pair`。`Nat` 余数满足 `0 ≤ r < b`，`Int` 余数满足 `0 ≤ r < abs(b)`。两个结果均满足 `a = b*q + r`。`natDivRemSuccValues` 接收正除数的前驱并使用同样的自然数商余语义。规则只作用于已登记的参考定义 | `CoreNativeRule` 与 `LymKernel` 的原生运算帧 | 与普通源码归约对照，检查定义相等和返回类型，覆盖符号、任意精度和零除数拒绝 |
| Concrete `String` operations | 已登记的参考定义在给足具体操作数、没有宇宙实参且满足运行条件时，按 UTF-16 码元语义归约。长度返回原生 `Nat`，可选访问越界返回 `Option.none`，截取和删除截断至文本长度。有证明参数的访问与半开切片额外核对实际索引范围 | `CoreNativeRule`、`LymKernel` 的原生运算帧 | 长度、拼接、相等、安全访问、越界访问与切片，对照普通消去，拒绝错误候选 |
| Typed NbE conversion | `Γ ⊢ t ≡ u ⇐ A` first uses WHNF/structural conversion, then type-directed η: `Pi` compares fresh applications, checked `LRecordClass` metadata compares projections, and `Prop` proofs are proof-irrelevant | `LymKernel.isDefEq(context, expectedType, left, right)` and kernel-private typed conversion helpers; untyped `isDefEq` first infers both operand types, throws on malformed input, returns false for non-equivalent types, and does not expose raw structural conversion | function η; proof irrelevance; explicit record η; reject `Nat ≡ Bool`; primitive computation stays stuck |
| Application congruence | For matching application heads, compare differing arguments at their instantiated dependent domains using existing typed conversion, after checking both arguments inhabit the domain | `LymKernel.defEqSpine`; structural equality remains the fast path | proof arguments in equality/dependent types; function η as an argument; reject unequal data and ill-typed proof arguments |
| Assignability | defeq or upward universe cumulativity, including the result of a type-valued function under definitionally equal domains | `LymKernel.isAssignableCore` with `CoreLevel.leq` | cumulative result after normalization, downward and domain mismatch rejection |

最外层应用以同一个已检查的归纳类型族为头部时，内核可以在 WHNF 之前尝试应用合同性。对齐实参时复用已完成的普通规范形。嵌套应用可按同一常量或同一局部变量对齐。比较两个 lambda 时先核对参数类型，再在扩展的上下文中比较函数体。需要继续展开时，内核尝试有限的 β、δ、ζ 步骤，并在一次探测的嵌套比较中共用工作量和深度预算。每对通过对齐得到相等结论的非同一实参，仍分别在父应用实例化后的参数类型下检查。探测无法对齐或检查失败时，回到常规 WHNF 和转换诊断。

当数据消去的目标是单构造器命题，且构造器的字段都能由实际索引直接给出时，可以用这些字段重建同一命题的构造器。归约前逐个检查构造器的实例化索引与实际索引有相同结构。检查可以采用有界的 β、δ、ζ 展开，使不同的透明别名能够对齐。重建只使用已检查的构造器及其参数和索引。原证明与重建证明可按 proof irrelevance 互换，然后应用已有的 ι 归约。索引条件不足或目标命题没有构造器时保留原来的归约结果。

Conversion includes function η, proof irrelevance for terms whose expected type lives in `Prop`, and record η only for checked families materialized as `LRecordClass` with kernel-generated projection declarations. It deliberately does not include arbitrary constructor η, propositional extensionality, quotient equality, function extensionality as a theorem principle, or record η for unregistered inductives.

原生自然数与普通零、后继链通过定义相等互用。比较具体原生自然数时直接比较其数值。消去保留原返回族和分支中的递归假设。已登记后继的符号实参保留普通构造器形式。加、乘、减、等值和顺序关系登记的参考定义均以普通消去器构造并通过检查。实参仍为符号时，按普通透明展开与消去求值。公开自然数函数 `plus`、`times`、`minus`、`natEqual` 和 `natLeBool` 使用这些参考定义，命题关系 `natLe` 继续用源码归纳定义。

数值登记核对四种标量的已检查归纳族、构造器载荷及范围声明。展开字面量时，根据实际构造器签名，用范围等式的布尔端点构造自反性证明。文本布局核对 `lym.core.String`、`lym.core.Char`、`lym.core.List` 和登记的 `UInt16` 视图。

工具链的随附 Prelude 安装入口按实际受检声明签发这些原语绑定。原生运算、参考定义及范围谓词的一致性属于这部分受信实现。登记检查运行签名和实际声明身份，布尔结果使用对应依赖中的受检构造器。打包工件携带运算标识，恢复时把它绑定到该工件安装的声明和依赖。普通源码、外部接口和项目工件只能引用已有的绑定。在源码检查模式中，编辑的 Prelude 文件沿普通规则定型。符号实参继续按声明的透明性和参考定义归约。 [布尔构造器与数值比较](../src/kernel/src/test/kotlin/lymc/core/CoreNativeBooleanResultTest.kt)

`prelude/lym/core/EqualityElimination.lymx` 的透明函数 `eqElim` 通过 `Eq.rec` 构造依赖传输。源码 `transport` 和重写使用同一归纳消去语义。

工具链 prelude 通过 `@primitive("quotient")` 声明一个商类型族。内核核对其签名为 `Π A : Sort u. Π R : A → A → Prop. Sort u`，用该族生成、检查并一起登记 `mk`、`lift` 和 `ind`。恢复随工具链发布的模块工件时核对同一组签名与声明身份。环境以 `quotient.lift-mk.v1` 报告商计算规则。

`ind` 的 motive 为 `Quot(A, R) → Prop`。原语 `lift` 的结果位于独立的 `Sort v`，相容性证据沿任意 `P : B → Prop` 将 `P(f(a))` 搬运至 `P(f(b))`。给定 `f(a) == f(b)`，源码 `quotLift` 使用受检的 `subst` 构造该证据。生成的签名独立于 prelude 的 `Eq`。商等式由 `lym.quotient.quotSound` 单独提供，显式导入后计入信任摘要。 [核心实现](../src/kernel/src/main/kotlin/lymc/core/CoreQuotientPrimitives.kt) · [源码接口](../prelude/lym/core/Quot.lymx) · [定向核心测试](../src/kernel/src/test/kotlin/lymc/core/CoreQuotientTest.kt)

普通等式声明为 `Eq.{u} : (A : Sort u) -> A -> A -> Prop`，层级对应载体的实际 Sort。`eqElim.{u, v}` 的 motive 结果位于 `Sort v`，其透明定义仍由 `Eq.rec` 派生并回检。source equality、index constraint、rewrite/calc、runtime 结果证书与 Kotlin 构造助手统一使用载体的 Sort 层级：`A: Type u` 对应 `u + 1`，证明载体对应 `0`。等式与转换的源码接口见 [等式与依赖值转换](stdlib/equality-and-transport.md)。

固定索引 proof split 需要在依赖应用中使用已有 proof irrelevance。typed conversion 也用于依赖应用参数；例如 `P : Prop, p q : P` 时，`Eq.refl(P, p)` 现在可检查为 `p == q`。`prelude/lym/logic/ProofIrrelevance.lymx` 给出普通 checked 源码接口。这些规则对已检查的命题族统一适用；分支转换仍显式生成 `eqElim`。以上回归不等于 Kotlin 实现的形式化验证。

## 4. Context, declaration, inductive, and universe rules

| Judgment | Spec | Implementation | Minimum tests |
|---|---|---|---|
| `Γ wf` | each binding type must infer to a sort in the prior context | `LymKernel.validateContext` | well-formed context; bad local type rejection |
| Declaration | `checkDeclaration` accepts `UncheckedDeclaration`; type is a sort; checked definitions carry checked value; trusted axiom / assumption has no value; non-trusted opaque user declarations are rejected even when their type is not `Prop`; successful checks materialize checked `LDeclaration` with `USER_CHECKED` origin; checked and unchecked declarations are sibling shapes, not subclasses | private `validateDeclarationShape` helper; `UncheckedDeclaration.toCheckedDeclaration`; `DeclarationShape` | checked theorem/definition; trusted axiom; rejected opaque user postulate; rejected trusted value; materialized origin audit |
| Nonrecursive definition | value is checked before name is added; forward references are rejected, so transparent recursive cycles cannot be introduced through the public kernel API | private `validateDeclarationShape` helper and sequential `checkModule` | self-recursive transparent declaration rejection; forward-recursive module rejection; explicit recursor acceptance |
| Environment audit | `LymEnvironment` is a read-only snapshot backed by persistent immutable `declarationsByName` and `inductivesByName` maps; constructor metadata is owned by `LInductiveClass.constructors` as `LConstructor`; recursor metadata is owned by `LInductiveClass.recursor`, and `lookupRecursorByName` derives the owning inductive from the required `I.rec` name; declarations record origin as `USER_CHECKED`, `KERNEL_GENERATED`, or `PRELUDE_BOOTSTRAP`; user trusted axioms remain distinguished by declaration kind; `corePrelude` contains only bootstrap declarations while `baseStdlib` adds kernel-checked standard-library declarations; environment merge is exposed only as kernel-to-kernel `importFrom` with no name-skipping operation | `LDeclaration.origin`; `LymEnvironment.audit`; `LymEnvironment.corePrelude`; checked toolchain prelude; `LymKernel.importFrom`; `LInductiveClass.sameMetadataAs` | prelude bootstrap audit; base stdlib audit; generated declaration audit; kernel import preserves origin and metadata; import conflict rejection; user trusted axiom audit |
| Inductive header | `checkInductive(Block)` accepts unchecked inductive input; header type is a sort; parameter count fits telescope; mutual blocks share universe parameters and parameter telescope; current block names are available through a provisional lookup overlay during checking | private `validateInductiveBlockShape` helper; provisional declarations in `LymKernel` | valid inductive; valid mutual block; bad parameter count; provisional scope cleanup |
| Constructor | constructor type is a sort; constructor return head is the owner inductive; return fully applies family arity; parameters match declared parameters; for non-Prop families, non-parameter field types must live no higher than the family result sort; unchecked constructors materialize as checked `LConstructor` metadata backed by constructor `LDeclaration` | private `validateInductiveBlockTypes` / `validateConstructorParameterConsistency` / `validateConstructorFieldSorts` helpers; `UncheckedConstructor`; `LConstructor` | constructor sort; return head rejection; parameter/index consistency; oversized field sort rejection |
| Positivity | strict positivity is kernel rule; direct, mutual, higher-order and known strictly-positive nested occurrences are accepted; negative, unknown type-function and non-positive argument occurrences are rejected | `LymPositivityChecker` via private `checkStrictPositivity` helper | positive inductive; mutual positive block; higher-order positive field; nested Sigma field; negative occurrence rejection |
| Recursor generation | each checked family owns an opaque generated `I.rec`; mutual blocks generate one recursor per family sharing motives/cases; direct recursive fields receive IH; higher-order recursive fields receive function IH; arbitrary nested functor fields are admitted by positivity but get only a sound weak eliminator until a traversal-IH encoding is added; recursor metadata records whether motives are `PROP_ONLY` or `LARGE`; the generated recursor type is kernel-synthesized and is always backchecked after materialization; failures report `CoreKernelInternalException`, after which the kernel instance is not trusted to recover or preserve environment consistency | `LymKernel.recursorMotivePolicy`; `LymInductionRecursion.generatedRecursor(s)`; `LymKernel.backcheckGeneratedInductiveDeclarations`; `LInductiveClass.recursor`; `LymEnvironment.lookupRecursorByName` / `lookupRecursorForInductive` | registration; ownership metadata; motive policy metadata; generated artifact backcheck; bad case application rejection; Vec indexed motive; mutual recursor; higher-order IH; constructor/recursor conflict |
| Record metadata | `UncheckedRecordClass` is the unchecked record marker plus field names; normal inductive checks run first; during checked class materialization the kernel accepts the marker only for non-mutual, non-indexed, single-constructor inductives without recursive fields, derives each projection type from the constructor telescope, registers opaque `KERNEL_GENERATED` projection declarations `I.field`, and materializes the checked class as `LRecordClass`; generated projection types are trusted kernel synthesis artifacts | `UncheckedRecordClass`; `UncheckedInductiveBlock.toCheckedInductives`; `LRecordClass`; `LymKernel.checkInductive(Block)` conflict checks | generated projection origin/transparency; dependent field projection type; checked `LRecordClass` metadata; malformed record shape rejection; spoofed projection name conflict |
| Prop elimination guard | Prop inductives eliminate only to Prop, except empty Prop inductives, structurally identity-like equality families, and non-mutual singleton Prop families whose non-parameter constructor fields all have type in `Prop` in their constructor-prefix context | `LymKernel.recursorMotivePolicy` / `isSingletonPropFamily`; generated recursor motive sort selection | Prop-to-Type rejection; empty Prop large elimination; Eq transport shape; singleton Prop large elimination; payload-carrying Prop and mutual singleton rejection |
| Universe | level parameters are distinct and scoped to the declaration / inductive that declares them; kernel `CoreLevel` has no solver meta; declaration `Param` nodes instantiate only to explicit level arguments; `Type u <= Type v` when `u <= v`; `Pi` uses `imax` so propositions remain impredicative; constructor field universes are bounded by non-Prop family sorts; diagnostics expose stable subject/name/universe/policy fragments but do not add new kernel rules | `CoreLevel` helpers, `LymKernel.validateUniverseParameterScope`, `LymKernel.validateConstructorFieldSorts`, `LymKernel.inferConst`, `LymKernel.inferPi`, and sort assignability | duplicate level rejection; undeclared level rejection; explicit polymorphic constructor / recursor instantiation; constructor field sort bound; Prop-only motive rejection diagnostics; cumulativity; Prop impredicativity; parameter/meta separation |

## 5. Soundness obligations tracked by tests

Universe comparison includes two successor bounds for non-negative levels: a positive concrete `k <= succ(u)` reduces to `k - 1 <= u`; a verified `a <= u` implies `a <= succ(u)`. In particular, `1 <= succ(u)` allows ordinary data fields in an indexed family at `Type u`. This does not identify `u` with `succ(u)` or permit downward cumulativity. `CoreLevelComparisonTest` checks positive/negative boundaries and accepted inequalities under bounded concrete assignments; this is regression evidence, not a formal verification of the Kotlin implementation. Source indexed recursion continues to use existing checked recursors, with no data-type-name exception or new axiom.

`Sort` 和常量的层级实参使用同一比较。若已有规则核验 `u ≤ v` 及 `v ≤ u`，层级值的反对称性给出定义相等。层级取自然数，故 `max(u, v) + 1 = max(u + 1, v + 1)`。比较左侧的后继与右侧的最大值时，可以分别核验这两个分量的上界。堆请求映射因此可以将 `max(u, v)` 作为共同层级，并接受从各来源推导出的等价层级表达式。

- **Substitution**: app, let, β, ζ, projection/application, and theorem closure tests must exercise de Bruijn substitution.
- **Weakening**: context validation and local variable tests must exercise shifted binding lookup.
- **Subject reduction**: every reduction rule has both normalize/defeq tests and `checkTerm` tests against the unreduced type, including projection reduction, indexed recursor ι and singleton Prop large eliminator ι.
- **Defeq soundness**: tests must include positive coverage for function η, proof irrelevance and explicit record η, plus negative coverage for unregistered / malformed record metadata and primitive computation.
- **Eliminator soundness**: kernel tests cover generated recursor registration, constructor iota, recursive IH insertion, mutual recursive calls, higher-order IH lambdas, fixed indexed arguments, Prop elimination guard, empty Prop elimination, singleton Prop elimination and Eq large elimination. `FixedIndexProofTest` and `SourceNestedProofPatternTest` cover source case splits, induction and rewriting with the generated eliminators.
- **Universe soundness**: tests must cover `Prop`, `Type u`, cumulativity, Prop impredicativity through `Pi`, declaration parameter scope, declaration parameter substitution, explicit universe arity rejection, duplicate universe parameter rejection, constructor field universe bounds, and universe-polymorphic `Eq` / `eqElim` at concrete level instances.
