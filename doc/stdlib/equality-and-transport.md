# 等式与依赖值转换

`Eq.lymx` 声明等式归纳族及其构造器。`EqualityElimination.lymx` 定义依赖传输的核心函数 `eqElim`。`EqTools.lymx` 提供对称、传递、相容性和依赖转换。`EqualityInterfaces.lymx` 提供类型转换 `cast`，并公开布尔相等、自然数相等和整数与零相等的判定。所有声明均由 kernel 检查。 [等式定义](../../prelude/lym/core/Eq.lymx) · [依赖传输](../../prelude/lym/core/EqualityElimination.lymx) · [等式接口](../../prelude/lym/core/EqualityInterfaces.lymx)

值位置的 `==` 计算布尔结果，需要反射规律或 `LawfulBEq` 的证据才能据此建立逻辑等式。`cast` 处理已有类型等式。后续的引用身份判断和动态类检查分别依赖实际对象与视图的证据。 [布尔相等的规律](beq-laws.md) · [引用身份比较](../roadmap/value-reference-semantics.md#等式身份比较和哈希) · [名义类型检查](../roadmap/value-reference-semantics.md#动态类检查与泛型)

## Sort 与层级参数

等式统一接受 `A: Sort u`，包括 `u = 0` 时的命题证明、普通数据和高层级类型对象：

```text
Eq.{u} : (A : Sort u) -> A -> A -> Prop
Eq.refl.{u} : (A : Sort u) -> (x : A) -> Eq.{u}(A, x, x)
```

`eqElim.{u, v}` 的第一个层级是载体的 Sort，第二个是 motive 结果的 Sort。`A: Type u` 等价于 `A: Sort (u + 1)`，因此它的等式使用 `Eq.{u + 1}`。证明对象的等式使用 `Eq.{0}`，命题本身的等式使用 `Eq.{1}`。`==`、`refl`、`@rewrite` 和调用推断自动选择对应层级。

## 转换 API

```lym
public fun <A: Sort u> transport(
    B: A -> Sort v, left: A, right: A, path: left == right, value: B(left)
): B(right)

public fun <A: Sort u, B: Sort u> cast(path: A == B, value: A): B
```

`transport` 沿已经证明的索引等式，将依赖值从 `B(left)` 转换到 `B(right)`；`cast` 是索引本身为类型时的特例。两者都消去真实等式证明，遇到自反证明时计算为原值。没有等式证据不能转换，返回类型也不能任意改变。

| 库定理 | 保证 |
| --- | --- |
| `eqRefl`、`eqSym`、`eqTrans` | 自反、对称、传递 |
| `congrArg`、`congrFun`、`congr`、`subst` | 函数实参、函数相等、两者同时变化与命题族替换 |
| `transportRefl`、`transportSymm`、`transportTrans` | 自反转换、往返还原、连续转换等于沿传递等式转换 |
| `dependentCongrArg` | 依赖函数的输出沿输入等式转换后相等 |
| `transportMap` | 依赖映射与转换相容 |
| `castRefl`、`castSymm` | 类型转换的自反与往返还原 |

用 `when` 消去等式后，依赖其端点的局部参数会泛化回分支目标，需要按顺序 `@intro`。库中 `transportTrans` 的证明重新引入后一个等式和待转换的值；这些都是目标中的真实参数，不是新增假设。

## 异类型等式 HEq

`core/HEq.lym` 用普通源码归纳定义提供 `HEq<A, left, B, right>`，其中 `A` 和 `B` 同属一个 `Sort u`，而两个值可以属于不同的类型。唯一构造器是同一类型、同一值的自反证明。它不是新公理，也没有专用 kernel 规则。

8 个通用定理提供：

- `heqRefl`、`heqSym`、`heqTrans`：自反、对称、传递。
- `typeEqOfHEq`：从异类型等式得到端点类型相等。
- `heqOfEq`、`eqOfHEq`：同类型时与普通等式互相转换。
- `castHEq`、`transportHEq`：经过已证明的转换后，值与原值满足 HEq。

```lym
public theorem castPreserves<A: Sort u, B: Sort u>(path: A == B, value: A):
    HEq<B, cast(path, value), A, value> by proof {
    @exact(castHEq(path, value))
}
```

不能仅凭两种类型都有值就构造 HEq，也不能由自反证明制造 `Bool == Nat`。同类型 HEq 消去依赖固定参数与索引的共享：索引变量若也出现于 uniform 参数中，必须保留等式约束，不能独立泛化。值 `when`、证明 `when`、`@destruct` 与 `@intro(pattern)` 共用这个判定；零字段 intro pattern 写为 `@intro(HEq.refl())`。`@assumption()` 会使用已有 kernel typed conversion 检查候选证明的类型，完整证书仍须复核。

`logic/Basic.lymx` 的 `Exists<A, P>`、`existsMap` 和 `falseElim` 已泛化到 `Sort u`；因此可表达“存在一个类型等式证明”。主构造器的期望类型和显式类型实参都保留 universe，依赖字段依次实例化；无法确定参数时仍须显式给出。
