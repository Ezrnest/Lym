# Function 与 Relation 的构造性基础

`lym.logic.function` 与 `lym.logic.relation` 提供一般 Sort 上的函数与关系证据，使用 Prelude 的命题和等式。

## 基础定义与依赖

Prelude 的 `lym.logic` 提供基本命题、一般 `Sort u` 上的 `Exists` 和消去定理。`lym.core` 提供 `Eq`、`False`、等式传递、同余及依赖传输。

LymStdlib 的 `lym.logic.laws` 定义 `Equivalence<A, relation>`，保存自反、对称、传递的证据。`lym.logic.relation` 提供这三个性质的投影及拉回定理。`subsingletonOfInjective`、`Function.Injective.ite` 和排序证明使用的函数或关系前提，与相应的透明类型别名定义相等。

`lym.logic.function` 和 `lym.logic.relation` 都依赖 Prelude 的 `lym.core` 和 `lym.logic`。`lym.logic.relation` 另导入 `lym.logic.function` 和 `lym.logic.laws`。所有证据通过参数显式传入。

## 函数 API

| Lym 声明 | 数学含义 |
| --- | --- |
| `Injective<A, B, f>` | `∀ x y, f(x) = f(y) → x = y` |
| `Surjective<A, B, f>` | `∀ y, ∃ x, f(x) = y` |
| `Bijective<A, B, f>` | 单射与满射的合取 |
| `LeftInverse<A, B, g, f>` | `∀ x:A, g(f(x)) = x` |
| `RightInverse<A, B, g, f>` | `∀ y:B, f(g(y)) = y` |
| `functionId`、`functionCompose(g, f)` | 恒等函数与先 f 后 g 的复合 |

`A : Sort u`、`B : Sort v`，复合还保留独立的 `C : Sort w`、`D : Sort z`。证明值、普通数据和类型对象都在签名范围内；没有额外的非空前提。

定理覆盖恒等/结合律、恒等函数的单满双射、单满双射复合、从复合消去单射或满射、单射反映相等、左右逆推出相应单满射、逆的复合及逐点唯一性。`Function.id_comp`、`comp_id`、`comp_assoc` 保留函数相等结论，经 β/η 检查证明，不使用函数外延公理。

`Function.inverse_unique_at` 证明给定左逆和右逆在任意参数处相等；它是逐点构造性结论。由任意逐点相等推出函数相等需要显式导入 `funExt`。

`Surjective` 的见证位于 `Prop` 内。复合满射只在 `Prop` 内拆解存在证据；本包不从满射选择可执行的逆函数，不隐式引入 choice，也不把存在性证明当作计算数据。

## 关系 API

`Reflexive`、`Symmetric`、`Transitive`、`Antisymmetric`、`Irreflexive`、`Asymmetric`、`Total` 均为一般 `Sort u` 上的透明证据类型。`Subrelation<A, B, smaller, larger>` 保留独立端点 Sort，表示逐点包含。

`relationFlip(r)` 交换关系端点，允许不同 Sort；`relationPullback(r, f)` 表示 `r(f(a), f(b))`。相关定理包括：

- `Equivalence` 的三个性质投影及其沿函数的拉回；
- Subrelation 的自反与传递；对称关系的双向蕴含；
- flip 两次的函数等式及自反、对称、传递的保持；
- 拉回保持自反、对称、传递、非自反、不对称与完全性；
- 在 **显式单射前提** 下拉回反对称性；
- 复合拉回的函数等式、不对称推出非自反，以及传递与非自反推出不对称。
