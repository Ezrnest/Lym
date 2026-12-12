# 15. 核心演算 LCC

LCC（Lym Core Calculus）规定核心项的类型和定义相等，以及归纳声明的形成、消去和归约。核心项用显式参数表达依赖和宇宙实例。 [内核规则](../kernel-rule-spec.md)

提交内核的核心项须无未解的项或层级占位。源码编译负责隐式实参、索引匹配和证明搜索，并将结果表示为内核可检查的核心项。定义须有可检查的值，显式公理须计入信任摘要。 [源码定型](16-elaboration.md) · [诊断与信任](19-diagnostics-trust-build.md)

[记号与判断](#151-核心语法) · [宇宙](#152-universe-规则) · [依赖函数](#153-pi-类型) · [依赖对](#154-sigma-类型) · [等式](#155-等式类型) · [消去限制](#157-prop-消去限制) · [归纳类型](#158-归纳类型) · [定义相等](#159-definitional-equality) · [可信核心](#1510-core-level-trust)

## 15.1 核心语法

以下推导使用核心记法。`Γ` 是上下文，`⊢` 右边是要检查的判断，横线上方是前提，下方是结论。`B[a/x]` 表示在 `B` 中用 `a` 替换自由出现的 `x`。源码写法见[类型与形参](14-ebnf.md#类型与形参)。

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

`Proj` 表示字段投影。`proj Struct.field t` 先解析已检查的声明 `Struct.field`，再按普通应用检查 `Struct.field t`。转换时，先将目标归约到弱头正规形（WHNF），再转成同一个投影应用。透明投影按 δ/β/ι 规则继续计算，不透明投影停在 `Struct.field t`。对于 `UncheckedRecordClass` 的字段，内核生成不透明的 `KERNEL_GENERATED` 投影声明，并将检查结果登记为 `LRecordClass`。记录 η 通过 `LRecordClass` 元数据启用。`Proj` 只用于单态投影。符号层级的接口访问函数使用带层级实参的普通核心应用。 [接口的符号层级](../implementation/checked-interface-laws.md#符号层级)

`CoreLevel` 表示已求解的宇宙层级。`Fixed` 对应非负整数，`Param` 对应声明绑定的层级参数，`Succ`、`Max` 和 `IMax` 分别表示后继、最大值和依赖函数所用的 `imax`。前端和证明动作用 `ELevel.Wildcard` 表示待解层级，进入 `LymTerm` 前须解出这些占位项。多态常量应用必须携带与声明参数个数一致的显式层级实参。

上下文从空环境开始，依次加入变量或局部证明。

```text
Γ ::= · | Γ, x : A | Γ, h : P
```

| 判断 | 含义 |
| --- | --- |
| `Γ valid` | 上下文良构 |
| `Γ ⊢ t : A` | 项 `t` 具有类型 `A` |
| `Γ ⊢ A : Sort u` | `A` 是层级 `u` 上的类型 |
| `Γ ⊢ P : Prop` | `P` 是命题 |
| `Γ ⊢ t ≡ u ⇐ A` | 在预期类型 `A` 下，`t` 与 `u` 定义相等 |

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

内核按类型判断两个项是否定义相等。预期类型为 `Pi` 时可使用函数 η 规则。因此当 `Γ ⊢ f : (x:A) -> B x` 时，`f` 与 `lambda x:A. f x` 定义相等。未指定预期类型的 `isDefEq` 先推断两侧类型。畸形输入抛出检查错误，两侧类型不定义相等时返回 `false`，否则按共同类型比较。该查询不颁发 `CheckSuccess`，证书仍经 `checkTerm` 检查。

## 15.4 Sigma 类型

[`Sigma.lymx`](../../prelude/lym/core/Sigma.lymx) 定义普通归纳类型 `Sigma<A, B>`。若 `A: Type u` 且 `B: A -> Type v`，则 `Sigma<A, B>: Type max(u, v)`。构造时核对 `first: A` 与 `second: B(first)`，字段投影保留同样的依赖。

```lym
import lym.core.Sigma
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

当 `P : Prop` 且 `p`、`q` 都具有类型 `P` 时，内核按 `P` 比较这两个证明，结果定义相等。这条转换规则也允许标准库用自反证书证明具名定理 [`proofIrrelevance`](../../prelude/lym/logic/ProofIrrelevance.lymx)。

核心归约可在合法的消去中识别证明构造器。编译后的数据执行须能擦除证明值，并以实际数据和已核验事实实现消去所需的计算。 [Ghost 与执行转换](18-erasure-semantics.md)

## 15.7 Prop 消去限制

消去结果位于一般 `Sort` 的情形称为大消去。内核在声明处为整个归纳块选定消去权限，普通消去器和嵌套消去器沿用同一权限。只有块内每个族在所有合法层级代入下都允许大消去，动机才可取一般 `Sort`。否则整个块的动机限于 `Prop`。

结果层级始终为正的族允许大消去。对于可能落在 `Prop` 的族，按下表判断。

| 族的结构 | 消去范围 |
| --- | --- |
| 没有构造子的族，如 `False` | 可通过通用消去器得到任意类型的结果。 |
| 满足等式族结构条件的族，如 `Eq` | 允许大消去，例如用 `eqElim` 作依赖替换。 |
| 非互归纳、只有一个构造子，且每当族的结果层级为零时，所有非参数字段在各自前序字段的上下文中都属于 `Prop` | 允许大消去。互归纳块中的族不能仅凭这项条件获得大消去。 |
| 其他可能落在 `Prop` 的族，如 `Exists<A, P>` | 只能消去到 `Prop`。 |

例如，双构造子族的结果若声明为 `Sort u`，则在 `u = 1` 处也不能按构造子分支返回数据。改为 `Sort max(1,u)` 后，结果层级保证为正。 [内核判定与回归](../kernel-rule-spec.md#5-soundness-obligations-tracked-by-tests)

`Exists<A, P>` 允许在证明中使用见证。若程序执行时需要取出该值，可改用 [`Sigma`](#154-sigma-类型) 或 [`Subtype`](06-types-and-propositions.md#65-精化类型) 保存数据。

## 15.8 归纳类型

归纳声明定型后的结构如下。

```text
Inductive I : params -> indices -> Sort u where
  c1 : ... -> I params indices1
  c2 : ... -> I params indices2
```

内核为每个检查通过的归纳族注册消去器 `I.rec`。对核心记录类型，内核还会在允许的消去范围内生成字段投影。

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

定义相等是内核的转换判断。命题等式 `Eq A a b` 则是一个类型，需要提供证明。若两端在 `A` 下定义相等，自反证明即可通过转换检查。 [等式类型](#155-等式类型)

| 规则 | 适用情形 |
| --- | --- |
| α、β 与 `let` | 改变绑定名、把实参代入函数体、展开局部定义 |
| ι 与 δ | 消去器作用于构造子、展开透明定义 |
| 字段投影 | 按已检查的投影声明归约 |
| 函数 η | 预期类型为 `Pi` 时比较函数及其 η 展开 |
| 证明无关性 | 在同一命题类型下比较两个证明 |
| 记录 η | 仅适用于已核验并登记 `LRecordClass` 元数据的记录 |

一般归纳类型没有默认的记录或构造子 η 规则。函数外延性、命题外延性和商等式也不会自动成为定义相等。原语计算与字面量归约只适用已登记的规则，见[内核转换规则](../kernel-rule-spec.md#3-conversion-and-assignability)。

## 15.10 Core-level trust

可信核心负责检查宇宙层级、项的类型与定义相等、归纳声明和构造器的良构性、严格正性，以及消去器的类型和构造子上的 ι 归约。

前端负责寻找结构下降的依据，并将全函数递归、互递归和程序控制流的证明转成消去器应用。内核检查这些应用。核心项用普通常量和应用表示 `I.rec`，构造子上的计算由其 ι 归约规则决定。

### 核心规则与库定义

- 空内核提供通用归纳检查。随附的 [Prelude](../../prelude/lym/core) 用源码定义 `Bool`、`Unit`、`False`、`Eq`、`Nat`、`Int`、`Nothing` 和宇宙多态的 `Sigma`。
- `Option`、`Result`、`Pair`、`List`、`Exists`、`And`、`Or`、自然数算术及其定理也来自受检源码。用户可以按同一套规则定义[带索引的向量 `Vec`](../../examples/program-contracts/dependent-generator/dependentgenerator/DependentGenerator.lym)。
- 受信任的字面量与原生计算规则绑定到已检查的族、构造器及参考定义。检查报告列出实际登记的规则。

证明动作生成核心证明项，由内核调用 `checkTerm` 核验。只有通过核验的证明项才能关闭义务。显式公理计入[信任摘要](19-diagnostics-trust-build.md#192-trust-summary)。
