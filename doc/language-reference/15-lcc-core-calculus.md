# 15. 核心演算 LCC

LCC（Lym Core Calculus）规定核心项的类型和定义相等，以及归纳声明的形成、消去和归约。核心项用显式参数表达依赖和宇宙实例。 [内核规则](../kernel-rule-spec.md)

提交内核的核心项须无未解的项或层级占位。源码编译负责隐式实参、索引匹配和证明搜索，并将结果表示为内核可检查的核心项。定义须有可检查的值，显式公理须计入信任摘要。 [源码定型](16-elaboration.md) · [诊断与信任](19-diagnostics-trust-build.md)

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

核心归约可在合法的消去中识别证明构造器。编译后的数据执行须能擦除证明值，并以实际数据和已核验事实实现消去所需的计算。 [Ghost 与执行转换](18-erasure-semantics.md)

## 15.7 Prop 消去限制

内核在声明处为整个归纳块选定消去权限，普通消去器和嵌套消去器沿用同一权限。只有块内每个族在所有合法层级代入下都允许大消去，动机才可取一般 `Sort`。否则整个块的动机限于 `Prop`。

结果层级始终为正的族满足这项要求。对于可能落在 `Prop` 的族，只有下列情形允许大消去。

- 空族，例如通过 `False` 的消去器证明或构造任意类型的项。
- 满足等式族结构条件的族，例如 `Eq` 支持 `eqElim` 所需的依赖替换。
- 独立的单构造器族，且每当族的结果层级为零时，所有非参数字段在各自构造器前缀上下文中的类型都位于 `Prop`。互归纳块不能使用这一单例条件。

例如，双构造器族的结果若声明为 `Sort u`，则在 `u = 1` 处也不能按构造器分支返回数据。改为 `Sort max(1,u)` 后，结果层级保证为正。标准库的 `Exists<A, P>` 只能消去到 `Prop`，执行时需要见证数据可使用 `Sigma` 或 `Subtype`。 [内核判定与回归](../kernel-rule-spec.md#5-soundness-obligations-tracked-by-tests)

## 15.8 归纳类型

归纳类型声明 elaboration 为：

```text
Inductive I : params -> indices -> Sort u where
  c1 : ... -> I params indices1
  c2 : ... -> I params indices2
```

kernel 为每个 checked inductive family 注册消去器 `I.rec`。对于核心 record，还会按字段生成 projection。

归纳原理 `I.ind`、分情况原理 `I.cases`、构造器单射性、构造器互异性和无混淆原理均可由库声明或前端借助 `I.rec` 派生。

`I.rec` 支持单个归纳族和互归纳族、显式参数与索引、直接递归字段、高阶递归字段及带索引的消去目标。对满足列表形容器规则的嵌套递归，`I.nestedRec` 另提供容器动机及内部递归子项的归纳假设，证明块中的 `@induct` 可生成对该消去器的调用。Prop 归纳族遵循[按块确定的消去限制](#157-prop-消去限制)。构造器上的计算由生成的 ι 规则决定。 [归纳定义与嵌套容器](13-formal-declarations.md#135-归纳定义)

程序与证明中的索引匹配都使用生成的消去器。前端核对构造器的结果索引与目标索引，在两者只能通过显式等式相连时，须生成相应的搬运证书。构造器参数推断、索引细化和矛盾排除均须产生可由内核检查的核心项。 [匹配与结构递归](13-formal-declarations.md#136-匹配与结构递归)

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
- 受信任的字面量与原生计算规则绑定到已检查的族、构造器及参考定义，审计报告列出实际登记的规则。

证明动作生成核心证明项，由证书检查用的 kernel 调用 `checkTerm` 核验。通过核验的证明项才能关闭证明义务。显式 `axiom` 进入 trust summary。
