# 15. 核心演算 LCC

LCC 即 Lym Core Calculus，包含显式证书所需的依赖类型、universe、conversion、等式、归纳族、生成消去器、Prop 消去限制和证明无关性。表层最终生成普通核心项。规则与实现的对应关系见 [kernel 规则](../kernel-rule-spec.md)。

`LymTerm` 不含 term metavariable；elaboration 使用 ETerm/ELevel/ESymbol，所有 wildcard 解决后才 lowering 并提交 kernel。

后续契约的索引、宇宙和堆世界编码优先用本章的通用规则开展验证。 [统一契约的核心边界](../roadmap/unified-contract-system.md#阶段与工件)

核心设计风格是优雅、简洁、高效：

- 优雅：逻辑能力优先通过声明、常量、应用和 elaboration certificate 组合表达，职责边界清楚，不把 proof action 推理混入 kernel。
- 简洁：`LymTerm` 只保留 binder、sort、constant、application、let、literal、projection 等少量通用节点；新增逻辑构造默认进入 prelude / 标准库。
- 高效：kernel 面对较小的 AST 分支和稳定的缓存 key；indexed matching、implicit、metavariable 和 proof search 放在 kernel 外求解，kernel 只复核显式 core term。

`LymKernel.create()` 从空环境启动，`copy()` 复用已有经过检查的环境。`checkDeclaration`、`checkInductive` 与 `checkModule` 接收 unchecked 输入，成功后扩充环境。工具链从普通源码检查 prelude，再把打包的检查增量恢复到空内核。

`LymEnvironment` 是只读快照，提供持久化的声明与归纳族索引。构造器与 recursor 元数据由所属归纳族持有。`LymKernel.importFrom` 合并已经检查的环境并拒绝同名冲突。记录字段及投影类型由内核根据构造器 telescope 推导。`checkDeclaration` 要求定义具有可检查的值，显式公理进入信任报告。内核区分普通已检查声明与自动生成的归纳声明。

内核提供层级、类型、归纳声明和定义相等检查，并根据 recursor 元数据做 ι 归约。生成归纳族和投影后，默认复核其类型。复核失败抛出 `CoreKernelInternalException`，当前内核会话应弃用。`checkTerm` 成功时返回由内核产生的 `CheckSuccess`。类型推断、归约与可转换性查询独立于证明接受。证明策略构造核心项，由 `ECertificateBuilder` 交给内核验证。

## 15.1 核心语法

```text
Level u,v ::= n | level-param | u + 1 | max(u, v) | imax(u, v)

Term t,u,A,B ::= x
               | Sort u
               | Const c[levels]
               | Pi x:A. B
               | lambda x:A. t
               | t u
               | let x : A = t in u
               | literal
               | proj Struct.field t
```

`LymTerm` 包含 `BVar`、`Sort`、`Const`、`App`、`Pi`、`Lam`、`Let`、`Literal` 和 `Proj`。局部变量通过 de Bruijn 索引 `BVar` 表示。`nameHint` 可提供显示和诊断所需的名字。绑定器的提示也可携带经源码检查的 `ghost` 阶段信息，供执行和布局选择使用。提示不参与核心绑定、类型检查或定义相等。 [Ghost 形参与字段](18-erasure-semantics.md#ghost-形参与字段)

全局声明名由 `LName` 表示，用于常量与环境查询。前端在解析到全局声明后将源码标识符转换为 `LName`。`Nat`、`Bool`、`Unit`、`Nothing`、`False`、`Sigma` 和 `Eq` 是源码声明。构造器和消去器用普通常量表达，例如 `Succ(n)` 是 `Succ` 对 `n` 的应用。

`Proj` 表示字段投影。`proj Struct.field t` 先解析已检查的声明 `Struct.field`，再按普通应用检查 `Struct.field t`。转换时，先将目标归约到 WHNF，再转成同一个投影应用。透明投影按 δ/β/ι 规则继续计算，不透明投影停在 `Struct.field t`。对于 `UncheckedRecordClass` 的字段，kernel 生成不透明的 `KERNEL_GENERATED` 投影声明，并将检查结果登记为 `LRecordClass`。记录 η 通过 `LRecordClass` 元数据启用。`Proj` 只用于单态投影。符号层级的接口访问函数使用带层级实参的普通核心应用。 [接口的符号层级](../implementation/checked-interface-laws.md#符号层级)

`CoreLevel` 表示已求解的宇宙层级。`Fixed` 对应非负整数，`Param` 对应声明绑定的层级参数，`Succ`、`Max` 和 `IMax` 分别表示后继、最大值和依赖函数所用的 impredicative maximum。前端和证明动作用 `ELevel.Wildcard` 表示待解层级，进入 `LymTerm` 前须解出这些占位项。多态常量应用必须携带与声明参数个数一致的显式层级实参。

上下文：

```text
Γ ::= · | Γ, x : A | Γ, h : P
```

判断形式：

```text
Γ ⊢ t : A              term typing
Γ ⊢ A : Sort u         type well-formedness
Γ ⊢ t ≡ u ⇐ A          typed definitional equality
Γ ⊢ P : Prop           proposition well-formedness
Γ valid                context well-formedness
```

## 15.2 Universe 规则

```text
Γ valid
-------------------------
Γ ⊢ Sort u : Sort (u + 1)
```

`Prop` 表示 `Sort 0`，`Type u` 表示 `Sort (u + 1)`。因此 `Prop : Type 0`，`Type u : Type (u + 1)`。

内核使用层级比较核验 `Sort` 及常量实例的层级实参。两个层级在双向比较均成立时定义相等，因此 `max(u, max(u, v))`、`max(v, u)` 和 `max(u, v)` 可以互换。单向比较用于累积性，例如 `u ≤ u + 1`。

## 15.3 Pi 类型

形成规则：

```text
Γ ⊢ A : Sort u       Γ, x:A ⊢ B : Sort v
------------------------------------------
Γ ⊢ Pi x:A. B : Sort (imax(u, v))
```

若值域是命题，`imax(u, 0) = 0`，全称命题可以量化任意层级的载体。

```text
Γ ⊢ A : Sort u      Γ, x:A ⊢ P : Prop
--------------------------------------
Γ ⊢ Pi x:A. P : Prop
```

引入规则：

```text
Γ, x:A ⊢ t : B
------------------------------
Γ ⊢ lambda x:A. t : Pi x:A. B
```

消去规则：

```text
Γ ⊢ f : Pi x:A. B     Γ ⊢ a : A
--------------------------------
Γ ⊢ f a : B[a/x]
```

β 规则：

```text
(lambda x:A. t) a ≡ t[a/x]
```

kernel 的 conversion 是 typed judgment。Pi 类型下启用函数 η，因此当 `Γ ⊢ f : (x:A) -> B x` 时，`f` 与 `lambda x:A. f x` definitionally equal。未指定预期类型的 `isDefEq` 先推断两侧类型。畸形输入抛出检查错误，两侧类型不定义相等时返回 `false`，否则按共同类型比较。该查询不颁发 `CheckSuccess`，证书仍经 `checkTerm` 检查。

## 15.4 Sigma 类型

[`Sigma.lymx`](../../prelude/lym/core/Sigma.lymx) 定义普通归纳类型 `Sigma<A, B>`。若 `A: Type u` 且 `B: A -> Type v`，则 `Sigma<A, B>: Type max(u, v)`。构造时核对 `first: A` 与 `second: B(first)`，字段投影保留同样的依赖。

```lym
universe u, v

fun <A: Type u, B: A -> Type v> pack(first: A, second: B(first)): Sigma<A, B> =
    Sigma.intro<A, B>(first, second)
```

带命题性质的值可用库中的 `Subtype<A, P>`。命题层的存在量 `Exists<A, P>` 受 Prop 消去规则约束。 [带性质的值](../stdlib/miscellany-and-subtype.md) · [存在见证](../stdlib/quantifiers-and-search.md)

## 15.5 等式类型

形成规则：

```text
Γ ⊢ A : Sort u     Γ ⊢ a : A     Γ ⊢ b : A
-------------------------------------------
Γ ⊢ Eq A a b : Prop
```

引入规则：

```text
Γ ⊢ a : A
---------------------
Γ ⊢ refl a : Eq A a a
```

消去规则 J：

```text
Γ ⊢ p : Eq A a b
Γ, y:A, q:Eq A a y ⊢ C(y, q) : Sort v
Γ ⊢ d : C(a, refl a)
------------------------------------
Γ ⊢ J C d b p : C(b, p)
```

`prelude/lym/core/Eq.lymx` 声明宇宙多态的归纳族 `Eq` 及构造器 `Eq.refl`。结构上的 identity-like 条件允许生成通用大消去器 `Eq.rec`，`EqualityElimination.lymx` 中的 `eqElim` 将它用于固定一个端点的替换。`Eq.{u}` 接受 `A: Sort u`，`eqElim.{u, v}` 的第二个层级为 motive 结果的 Sort。`transport`、`cast` 和重写通过这些已检查的声明生成证书。 [等式与依赖值转换](../stdlib/equality-and-transport.md)

异类型等式 `HEq` 是扩展库中的普通归纳定义，消去器由同一归纳检查路径生成。其自反、对称、传递以及与 `Eq`、`cast` 和 `transport` 的关系由已检查的源码定理给出。 [等式与依赖值转换](../stdlib/equality-and-transport.md)

`EqTools` 使用该消去器派生 `eqSym`、`eqTrans`、`congrArg`、`congr` 和 `subst` 等操作。

## 15.6 Prop 与 proof irrelevance

当 `P : Prop` 且 `p`、`q` 都具有类型 `P` 时，kernel 按 `P` 比较这两个证明，结果定义相等。这条转换规则也允许标准库用自反证书证明具名定理 [`proofIrrelevance`](../../prelude/lym/logic/ProofIrrelevance.lymx)。

参考解释器在允许的消去中可以归约证明以识别构造器。编译后的数据执行须能够擦除证明值，消去所需的计算以已检查的事实和实际数据表达。 [Ghost 与执行转换](18-erasure-semantics.md)

## 15.7 Prop 消去限制

`Prop` 归纳族默认消去到 `Prop`。若整个归纳块的每个族都允许大消去，消去结果可位于一般 Sort。每个 Prop 归纳族按以下条件判断：

允许：

- 从空的 `Prop` inductive（prelude `False`）通过通用 recursor 消去到任意类型；
- 结构符合 identity-like 条件的等式族允许大消去，例如用 `eqElim` 做依赖替换；
- 从 non-mutual singleton `Prop` inductive 通过通用 recursor 消去到任意类型；singleton 判定要求唯一 constructor，且所有非 parameter constructor fields 在 constructor 前缀 context 中本身位于 `Prop`。

禁止：

- 标准库的 `Exists<A, P>` 只允许消去到 `Prop`，因此不能从中取出任意类型的可执行见证。执行时需要保留的数据可使用 `Sigma` 或 `Subtype`。
- 互归纳块中的 Prop 族不能仅凭 singleton 条件获得大消去。

## 15.8 归纳类型

归纳类型声明 elaboration 为：

```text
Inductive I : params -> indices -> Sort u where
  c1 : ... -> I params indices1
  c2 : ... -> I params indices2
```

kernel 为每个 checked inductive family 注册消去器 `I.rec`。对于核心 record，还会按字段生成 projection。

以下名称不是 kernel primitive，也不由 kernel 自动注册；它们应作为 `I.rec` 的透明 wrapper 由标准库或 elaboration 派生：

```text
I.ind
I.cases
constructor injectivity
constructor disjointness
no-confusion principle
```

indexed inductive family 的 eliminator 需要处理 constructor result index 与目标 index 的相容性。

- `checkInductive` 注册普通常量 `I.rec`，并保存构造器上 ι 归约所需的元数据。
- `I.rec` 支持单个归纳族和互归纳族、显式参数与索引、直接递归字段、高阶递归字段及带索引的 motive。严格正的嵌套递归使用弱消去器，嵌套容器的遍历归纳假设须另行建立。
- Prop 归纳族遵循[按块确定的消去限制](#157-prop-消去限制)；
- 构造器结果到目标索引的匹配在 kernel 外由 ETerm/ESymbol/约束完成；
- Kotlin proof DSL 与 `.lym` source proof bridge 中的 `cases`、`induction`、`rewrite` 和 proof-level `when` 都生成 checked certificate；
- indexed pattern matching 仍可在 checker 层生成 constructor index equality obligation；前端使用 heterogeneous indexed transport、implicit constructor type argument elaboration 和源码层 certificate path 接入 proof bridge。

索引消去需要 heterogeneous index equality transport：当 constructor index 与 target index 只通过显式 equality proof 相连，而不是 definitional equality / unification 可解时，eliminator 还需要生成并检查相应 transport。

checked 源码前端把 `inductive class` 降低为归纳声明并交给 kernel 注册。程序及证明中的匹配借助同一个生成消去器。证明分支的索引细化和矛盾排除仍经核心证书检查。

示例：

```lym
inductive class DemoNat: Type {
    case zero: DemoNat
    case succ(pred: DemoNat): DemoNat
}
```

以标准库中的 `Nat` 为例，可基于 `Nat.rec` 派生下列归纳原则。此处是核心类型记法。

```text
Nat.ind :
  (P : Nat -> Prop) ->
  P Zero ->
  ((k : Nat) -> P k -> P (Succ k)) ->
  (n : Nat) -> P n
```

## 15.9 Definitional equality

kernel 的 definitional equality 包括：

```text
α-conversion
β-reduction
let-reduction
ι-reduction for recursors on constructors
unfolding of transparent definitions
projection reduction through checked projection declarations
function η under Pi expected types
proof irrelevance when the expected type lives in Prop
record η for explicitly checked `LRecordClass` metadata
```

不默认包括：

```text
record / constructor η for unregistered inductives
function extensionality
propositional extensionality
quotient equality
primitive computation / literal reduction
```

## 15.10 Core-level trust

可信核心包括：

- universe checker；
- term typing；
- definitional equality checker；
- inductive positivity checker；
- inductive declaration / constructor well-formedness checker；
- recursor / eliminator typing 与 constructor 上的 ι-reduction。

kernel 通过消去器检查递归。前端将源码中的 total 递归、互递归和程序流程证明转换为可检查的消去器应用。核心项使用普通常量及应用表达 `I.rec`，构造器上的计算由其 ι 归约元数据决定。结构终止性搜索由前端负责。

基础类型库边界：

- 空内核执行通用归纳检查。工具链以 `.lymx` 源码提供 `Bool`、`Unit`、`False`、`Eq` 及其传输。
- 工具链 prelude 提供 checked 的 `Nat`、`Int`、`Nothing` 和宇宙多态的 `Sigma`；
- `Option`、`Result`、`Pair`、`List`、`Vec`、`Exists`、`And`、`Or` 和自然数算术及其定理由 checked 源码标准库提供；
- kernel 需要可信实现的是 general inductive family checker、constructor checker、recursor / eliminator 规则、positivity 和 conversion，而不是为每个基础归纳类型增加专用 `LymTerm` 节点；
- 受信任的字面量与原生计算规则绑定到已检查的族、构造器及参考定义，审计报告列出实际登记的规则。

证明动作生成核心证明项，由证书检查用的 kernel 调用 `checkTerm` 核验。通过核验的证明项才能关闭证明义务。显式 `axiom` 进入 trust summary。
