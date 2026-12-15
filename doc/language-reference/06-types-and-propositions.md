# 6. 类型与命题

[宇宙层级](#61-sort) · [基本类型](#62-基本类型) · [可选值](#63-可选值) · [函数类型](#64-函数类型) · [精化类型](#65-精化类型) · [等式](#66-等式类型) · [逻辑连接词](#67-逻辑连接词) · [构造与析构](#68-按预期类型构造与析构) · [归纳类型](#69-归纳类型) · [商类型](#610-通用商类型)

## 6.1 Sort

```text
Prop       // Sort 0，命题 sort
Type       // Type 0，即 Sort 1
Type u     // Sort (u + 1)
Sort u     // 可包含命题层级的 sort
```

下列例子给出常用类型和表达式所在的层级。

```text
Int       : Type 0
Bool      : Type 0
Nat       : Type 0
String    : Type 0
UInt16    : Type 0
Int32     : Type 0
Int64     : Type 0
Float64   : Type 0
x > 0     : Bool  // 日常自然数比较
x == y    : Bool  // 值位置；命题位置为核心等式
```

宇宙层级可以是数值或具名参数。`universe u, v` 位于导入之后、声明之前。层级名与普通变量名分开，作用域为所在文件。`Type u : Type (u + 1)`，不能令 `Type 0 : Type 0`。

```lym
universe u, v

public fun identity<A: Type u>(x: A): A #total = x
public type Function<A: Sort u, B: Sort v> = A -> B
public theorem identityLaw<A: Type u>(x: A): identity(x) == x by proof {
    @exact(refl)
}

public fun typeIdentity(): Type 0 #total = identity.{1}<Type 0>(Bool)
```

### 层级的计算与实例化

层级表达式包括非负整数、已声明名字、`u + 1`、`max(u, v)`、`imax(u, v)` 与括号。依赖函数的类型层级使用 `imax`。右侧为 `0` 时结果为 `0`，否则取两侧最大值。`Sort` 必须有层级参数；无参数 `Type` 保持 `Type 0`，不会自动产生新的层级参数。

声明只量化其类型和定义/证明实际使用的层级，按文件 `universe` 声明顺序排列。调用可用 `name.{u, v}` 显式指定层级，层级实参位于 `<A, B>` 之前。省略时从实参和已知结果类型求解。例如 `identity<Bool>(true)` 使用层级 `0`，`identity<Type 0>(Bool)` 使用层级 `1`。无法求解时必须显式指定，不能把未解参数默认设为 `0`。不同文件的同名层级参数相互独立。

显式层级实参也能用于函数返回类型，例如 `Box.{u, v}<A>`；其中的花括号属于层级实参，后续函数体仍使用 `= expression` 或独立的 `{ ... }`。

记录投影采用接收者已有的归纳族实例。例如，`A : Type u` 也能作为 `Type max(u,v)` 的类型实参。当接收者已在较高层级构造时，读取其字段会保留该层级。要把一个已经构造的 `List.{u}<A>` 转为 `List.{max(u,v)}<A>`，仍须在目标层级提供值。[归纳族与转换](15-lcc-core-calculus.md)

### 实参占位与索引

类型应用的实参位置可以用 `_` 补全。例如，已知 `m: Matrix<Bool, n, k>` 时，`val copy: Matrix<_, _, k> = m` 从初始化值补出 `Bool` 和 `n`。普通调用的显式实参也可写占位，例如 `member<Bool, _, k>(m)`。检查器使用实参和已知类型中的约束，成功时核心项保留完整实参。在形参类型这类缺少补全依据的位置，须显式给出实参。

编译时默认擦除声明的 `<...>` 参数表中的类型索引。执行需要索引对应的普通值时，编译器生成已确定的常量，或通过复用已有值、直接投影来补全。缺少来源时须显式提供相应数据。普通数据也可用于依赖类型。 [类型索引擦除](18-erasure-semantics.md#类型索引的默认擦除)

`fun`、`val`、`type`、归纳定义、`theorem` 和显式 `axiom` 均可携带层级参数。归纳消去与透明定义展开保留实际层级。`@apply` 和 `@rewrite` 根据使用位置实例化所引用的定理。递归调用必须保持函数的宇宙参数、统一参数及其依赖。可变的索引和其余参数遵循结构递归规则。

对于 `A: Sort u`，`A` 上的等式使用 `Eq.{u}`。`Bool` 上的等式使用 `Eq.{1}`，命题证明之间的等式使用 `Eq.{0}`。相同源码定理可实例化到证明、普通数据和类型对象。`core/EqTools.lymx` 提供 Sort 多态的对称、传递、相容性与 `transport`，`core/EqualityInterfaces.lymx` 提供 `cast` 并公开默认判定。显式 core 调用的层级规则及 API 见 [等式与依赖值转换](../stdlib/equality-and-transport.md)。

使用符号层级时需显式声明 `universe u`，并写出所用的 `Type u` 或 `Sort u`。`Type*` 和 `Sort*` 不是层级绑定形式。一般 `max` 或 `imax` 方程可能需要调用处显式给出层级。接口、方法和定理字段 可复用所声明的层级。 [符号层级接口](../implementation/checked-interface-laws.md#符号层级)

示例可参见[宇宙多态列表](../../prelude/lym/core/List.lymx)与[跨层级列表程序](../../tests/fixtures/language/packages/examples/prototype/universeList/universe-list.lym)。

## 6.2 基本类型

常用类型包括 `Unit`、`Nothing`、`Bool`、`Nat`、`Size`、`Int`、`UInt16`、`Int32`、`Int64`、`Float64`、`Char` 和 `String`。命题层有 `False`。`Unit` 的唯一值是 `unit`。

`Nothing : Type 0` 是无值的程序类型，可描述没有成功值的函数。调用可传播的错误由独立的 `#throws` 子句描述。

`False : Prop` 是无证明的命题类型，用于逻辑矛盾。`Nothing` 与 `False` 都没有构造子，但前者属于程序值层，后者属于证明层；`False` 在核心前奏中注册，`Nothing` 由基础标准库定义，二者均为无构造子的归纳类型。

字符串字面量的类型是 `String`，字符字面量的类型是 `Char`。每个 `Char` 可通过 `codeUnit` 读取对应的 `UInt16`。两者的已检查参考定义随 `lym.core` 提供，文本操作由 `lym.text` 导入。

字符是 16 位 UTF-16 码元。长度、索引、切片、遍历和宿主文本互操作均使用这个单位。`textLength("林")` 为 1，`textLength("😀")` 为 2。可以用 `\uXXXX` 在字符串或字符字面量中表示任意码元，包括单独的代理码元。 [文本库](../stdlib/checked-text.md)

`Size` 用 `Size(n)` 包装任意 `n: Nat`，通过 `.toNat` 取回数学值。预期类型为 `Size` 时，非负整数字面量也可直接构造该值。加法、截断减法和比较沿用自然数定义。JVM 原生执行物化超过 `2³¹−1` 的 `Size` 时，运行器报告资源 `Error`。证明仍使用精确的自然数值。 [原生执行](../implementation/native-execution.md)

[`OfNat<A, n>`](../../prelude/lym/core/OfNat.lymx) 是以类型 `A: Type u` 和自然数 `n: Nat` 为输入的接口。字段 `value: A` 给出这个数字在该类型上的解释。`OfNat<A, 0>` 和 `OfNat<A, 1>` 可分别提供零和一。只需要其中一个值的函数可以只要求对应的实例。[数字的类型与上下文选择](07-expressions-statements.md#71-字面量)

## 6.3 可选值

可选值用 `Option<A>` 表示，构造子为 `Option.none` 和 `Option.some(value)`。当 `A` 是引用类型时，`some` 携带实际引用。在 `Option<Option<Nat>>` 中，外层 `some` 即使保存内层 `none`，也与外层 `none` 匹配到不同分支。显式携带错误数据的结果可使用 `Result<A, E>`。 [可选值与错误结果](../stdlib/result-data.md)

## 6.4 函数类型

### 全函数与参数分组

箭头类型和显式标注 `#total` 的函数类型都要求[纯性、终止和无异常](08-effects-purity-termination.md#函数效果速查)。每次应用须传齐一组实参，可以在组与组之间保存返回的函数。

要在类型中声明[全函数回调的静态前提与后件](10-contracts.md#全函数回调的静态前提与后件)，使用带形参名的 `fun` 写法，在 `#total` 之后写契约。

| 箭头写法 | 显式全函数类型 | 调用 |
| --- | --- | --- |
| `A -> B` | `fun(A): B #total` | `f(a)` |
| `(A, B) -> C` | `fun(A, B): C #total` | `f(a, b)` |
| `A -> B -> C` | `fun(A)(B): C #total` | `f(a)(b)` |
| `A -> (B, C) -> D` | `fun(A)(B, C): D #total` | `f(a)(b, c)` |
| `(x: A, y: B(x)) -> C(x, y)` | `fun(x: A, y: B(x)): C(x, y) #total` | `f(a, b)`，其中 `b: B(a)` |
| `(x: A) -> (y: B(x)) -> C(x, y)` | `fun(x: A)(y: B(x)): C(x, y) #total` | `f(a)(b)`，其中 `b: B(a)` |

`A -> B -> C` 右结合为 `A -> (B -> C)`。第一次调用 `f(a)` 返回 `B -> C`，第二次调用才传入 `b`。合写成 `f(a, b)` 会多传一个实参。`(A, B) -> C` 则要求一次传入两个实参，调用 `f(a)` 会缺少一个实参。 [分组调用](07-expressions-statements.md#分组调用)

**参数分组是全函数类型的一部分。** 绑定局部值、传入函数实参和返回函数时，分组都须匹配。例如，给定 `f: Nat -> Nat -> Nat`，写 `val g: (Nat, Nat) -> Nat = f` 会在绑定处报错。要合并或拆开参数组，可用 lambda 明确每次调用接收哪些实参。

```lym
fun together(f: Nat -> Nat -> Nat): (Nat, Nat) -> Nat #total =
    { a, b -> f(a)(b) }

fun separate(f: (Nat, Nat) -> Nat): Nat -> Nat -> Nat #total =
    { x -> { y -> f(x, y) } }
```

函数类型别名保留定义中的分组。例如 `type Curried = Nat -> Nat -> Nat` 要求 `f(a)(b)`，`type Together<A> = (A, A) -> A` 要求 `f(a, b)`。通过已发布接口导入这些别名或用 `as` 改名时，形参、局部值和显式声明的全函数返回类型仍遵守相同的调用规则。别名再引用另一个函数类型别名时，按定义处可见的名称逐层展开。

依赖函数的前一个形参在后续形参类型和结果类型中可见，同一签名中的具名形参不能重名。类型标注和类型别名允许成组绑定。定理目标和证明动作中的命题逐层引入参数。即使两种分组对应相同的嵌套核心 `Pi`，源码中的全函数值仍须遵守各自的分组。

```lym
type KeepFlag = (flag: Bool, evidence: flag == flag) -> Bool

fun applyBoth<A>(f: (A, A) -> A, x: A): A #total = f(x, x)
fun applyInOrder<A>(f: A -> A -> A, x: A): A #total = f(x)(x)

theorem reflexiveFlags(): (flag: Bool) -> flag == flag by proof {
    @intro(flag)
    @exact(refl)
}
```

全函数类型每组至少要有一个参数。`() -> B` 和 `fun(): B #total` 当前不受支持。`Unit -> B` 接受一个参数，调用时写 `f(unit)`。具名函数仍可声明为 `fun f(): B #total`，调用时写 `f()`。

<a name="无异常程序回调"></a>

### 程序回调类型

`fun(A): B` 描述一次程序调用。正常返回时结果类型为 `B`。省略异常声明时，签名允许 `RuntimeException` 及其子类逸出。写 `#throws E` 可增加业务异常，写 `#nothrow` 则保证无异常逸出。这三种签名都允许修改状态或不终止。

| 写法 | 调用 | 签名给出的保证 |
| --- | --- | --- |
| `fun(x: A): B(x)` | `f(a)` | 正常返回时结果类型为 `B(a)`，异常上界为 `RuntimeException` |
| `fun(x: A, y: A): B(x) #nothrow #requires static { agree: x == y }` | `f(a, b) using (agree = h)` | 用 `h` 证明 `a == b`，正常返回时结果类型为 `B(a)` |
| `fun(A): B #throws E` | `f(a)` | 允许 `RuntimeException`、`E` 及其子类逸出 |
| `fun(): B #nothrow` | `f()` | 无参回调，保证无异常逸出 |
| `fun(Unit): B #nothrow` | `f(unit)` | 接受一个 `Unit` 实参，保证无异常逸出 |
| `fun(A)(B, C): D #throws E` | `f(a)(b, c)` | 第一次调用无异常地返回回调，第二次调用适用 `#throws E` |

连续的参数组表示[分组应用](05-declarations.md#参数分组)。前几次调用无异常地返回下一组的函数值，最后一次调用才检查尾部声明的[静态前提](10-contracts.md#程序回调的静态前提)并使用声明的异常上界。省略异常声明时也如此。`fun(A)(B, C): D` 展开为 `fun(A): (fun(B, C): D) #nothrow`。若末组声明 `#nothrow`，则每次调用都保证无异常逸出。

分组程序函数的部分应用须匹配剩余的每一组。例如，`f: fun(A)(B)(C): D #throws E` 的 `f(a)` 仍须分两次调用。将其赋给 `fun(B, C): D #throws E` 会错误地合并两组，赋给 `fun(B)(C): D #nothrow` 会丢失末组可能抛出的异常。 [部分应用作为程序回调](10-contracts.md#部分应用作为程序回调) · [回调签名与异常上界](08-effects-purity-termination.md#回调签名与异常上界) · [类型与形参](14-ebnf.md#类型与形参)

## 6.5 精化类型

`Subtype<A, P>` 把一个 `A` 值与其满足 `P` 的证明封装在一起。`P` 可用[匿名类型层谓词](#671-匿名类型层谓词)表达。受检访问函数提供封装值及其证据。

```lym
import lym.core.Subtype
import lym.math.nat.order.Lt

type PositiveNat = Subtype<Nat, { value: Nat -> Lt<Nat.Zero, value> }>
```

函数也可用 [`#requires` / `#ensures`](10-contracts.md) 在调用边界表达这些性质。 [子类型与见证](../stdlib/miscellany-and-subtype.md)

## 6.6 等式类型

```text
a == b : Prop
```

推断等式操作数的类型时，会逐参数展开透明函数类型别名。例如 `f: Arrow<A, B>` 与 `g: Arrow<A, B>` 中 `Arrow(A, B) = A -> B`，`f(x) == g(x)` 的等式载体可推断为 `B`；嵌套别名和依赖返回族沿用同一规则，保留各自的 `Sort` 与宇宙层级。展开只帮助类型推断，实参、返回类型及最终证明仍由内核检查。要证明两个函数本身相等，仍须提供相应证据。

等式的自反证明具有下列类型。

```text
refl : x == x
```

给定 `h: x == y`，证明块中的 `@rewrite(h)` 可沿等式改写目标。若 `P: A -> Prop` 且 `hx: P(x)`，可用 Prelude 的 [`subst(P, x, y, h, hx)`](../../prelude/lym/core/EqTools.lymx) 得到 `P(y)` 的证明。需要沿等式转换依赖数据时用 `transport`。 [等式与计算](11-proof-language.md#112-等式与计算)

扩展库通过普通归纳定义提供 `HEq<A, left, B, right>`，表示可能属于不同类型的两个值相等；`A`、`B` 同属一个 `Sort u`。它只有自反构造器，不引入公理。两端同类型时，`heqOfEq` / `eqOfHEq` 与普通等式互相转换，`castHEq` / `transportHEq` 说明有证明的转换保持异类型等式；相应操作和规律见 [等式与依赖值转换](../stdlib/equality-and-transport.md)。

## 6.7 逻辑连接词

命题位置的 `P ∧ Q`、`P ∨ Q`、`¬P` 和 `P ↔ Q` 分别降低为 `And<P, Q>`、`Or<P, Q>`、`Not(P)` 和 `Iff(P, Q)`。`&&`、`||`、`!` 在命题位置也可使用，在值位置则计算布尔结果。蕴含写作 `P -> Q`。

程序分支按条件自动获得 `flag == true` 或 `flag == false`。要从布尔比较得到数学关系，须使用相应的受检库定理。 [布尔条件与命题](07-expressions-statements.md#日常比较与布尔值)

全称量词写为 `(x: A) -> P(x)`，存在量词写为 `Exists<A, P>`。源码 `Exists` 的载体为一般 `Sort u`，见证可以是证明、普通数据或类型对象。`existsMap` 支持不同 `Sort` 上的映射。

`Nonempty<A: Sort u>` 只记录类型有值，量词库提供最多三层显式依赖参数的蕴含映射定理。`Exists` 和 `Nonempty` 中的见证受命题消去规则限制。可执行的可选数据使用 `Option<A: Type u>`。相关定理与查找程序见 [量词与存在见证](../stdlib/quantifiers-and-search.md)。

扩展库的 `ExistsUnique<A, P>` 是 `Exists<A, { x: A -> And<P(x), ((y: A) -> P(y) -> y == x)> }>` 的透明别名，属于 `Prop`。唯一性本身不提供可执行的选择函数。`Subsingleton<A>` 是显式的任意两值相等证据，允许空类型，不隐含 Nonempty。相关基础、依赖量词交换与按键查询见 [唯一存在性](../stdlib/unique-existence.md)。

`Decidable<P>` 在 Type 中包含 `P` 或 `Not<P>` 证据；`DecidablePred` 表示显式的谓词判定函数。`DecidableEq` 由 LymStdlib 的 `lym.logic.decidable.beq` 提供，表示带证明的相等判定函数。两种别名接受一般 `Sort`。`decide` 读取结果为 `Bool`，`decisionOfBool` 则必须提供 `Iff<flag == true, P>` 证据。同一扩展包的 [`BEq` 与 `LawfulBEq`](../stdlib/beq-laws.md) 分别表示布尔比较及其正确性，有限列表量词与执行边界见 [判定与有限量词](../stdlib/decidable-programs.md)。排中律的 Prop 证明不自动成为可执行判定。`ite` / `dite` 可在一般 Sort 中选择返回值，后者给分支提供条件的证明或反证；详见 [条件与索引](../stdlib/conditionals-and-indexing.md)。

### 6.7.1 匿名类型层谓词

需要把依赖类型族作为类型参数传给 `Exists`、`Sigma`、集合或子类型构造时，可以在类型表达式位置写匿名类型层谓词。下面是类型参数片段：

```lym
{ x: A -> P(x) }
```

这种表达式在类型或命题位置中构造一个可传给类型族的依赖函数。参数的作用域仅覆盖箭头右侧，右侧按预期值域检查。例如 `Exists<A, P>` 的第二个参数具有类型 `A -> Prop`，因此函数体须为命题。

匿名谓词可以引用类型别名的参数。下例的 `lower` 来自外层，`value` 由匿名谓词绑定。下列三个片段取自[同一个源文件](../../tests/fixtures/language/anon-predicate-expected-type.lym)，共用其中的导入和声明。

```lym source=../../tests/fixtures/language/anon-predicate-expected-type.lym
public type Witness(value: Nat) = value == value

public inductive class WitnessAbove<lower: Nat>(value: Nat, found: Witness<value>, bound: Lt<lower, value>): Prop

public type WitnessAboveAlias(lower: Nat) =
    Exists<Nat, { value: Nat -> And<Witness<value>, Lt<lower, value>> }>
```

`WitnessAbove` 是归纳定义。`WitnessAboveAlias` 展开为存在命题，其中的见证须同时满足 `Witness<value>` 和 `Lt<lower, value>`。

## 6.8 按预期类型构造与析构

调用主构造器时，若预期类型确定了归纳族的类型、索引或谓词参数，源码可以省略这些参数，只提供可见字段。

```lym source=../../tests/fixtures/language/anon-predicate-expected-type.lym
public theorem packWitnessAboveAlias(
    lower: Nat,
    value: Nat,
    evidence: Witness<value>,
    ltProof: Lt<lower, value>
): WitnessAboveAlias(lower) by proof {
    @exact(Exists(value, And(evidence, ltProof)))
}
```

目标 `WitnessAboveAlias(lower)` 展开后确定了 `Exists` 的载体与谓词。填入见证 `value` 后，第二个字段的预期类型是 `And<Witness<value>, Lt<lower, value>>`。内层构造器据此得到两个命题参数。

析构时从已知类型获得相同的信息。下面的模式先取出见证，再拆开合取证明。最后用这三个字段构造 `WitnessAbove<lower>` 的证明。

```lym source=../../tests/fixtures/language/anon-predicate-expected-type.lym
public theorem aliasWitnessAboveToPrimary(
    lower: Nat,
    proof: WitnessAboveAlias(lower)
): WitnessAbove<lower> by proof {
    @destruct(proof, Exists(value, And(evidence, ltProof)))
    @exact(WitnessAbove(value, evidence, ltProof))
}
```

构造器根据局部预期类型、透明别名及归纳族的声明确定。若预期类型缺失、所属归纳族不符或构造器解释不唯一，须提供显式类型实参或类型标注。

主构造器与普通声明调用使用相同的宇宙层级实例化规则。显式 `<A, P>`、依赖字段类型和期望结果共同约束层级；即使已写 `<...>`，期望结果仍能决定只出现在返回类型中的层级。字段按顺序检查，后一个字段可以依赖前面的值；未解层级和不符合字段类型的实参都会拒绝。

局部函数和证明函数也会把已知参数类型传给实参，例如 `accept: Exists<A,P> -> Q` 可调用 `accept(Exists(value, property))`；嵌套构造器逐层获得期望类型。

`@destruct(subject)` 要求被析构项的类型在展开别名后属于单构造子归纳族，也可显式写出模式。`@intro(Pattern)` 先引入函数参数，再按同一规则析构，例如 `@intro(And(left, right))`。有多个构造子时可用证明中的 `when` 分情况。

嵌套模式的字段类型按外层实际层级及前序字段实例化。例如 `@intro(Exists(item, And(member, property)))` 引入 `member`，随后可对它使用 `when`。模式中的构造器必须属于对应字段的归纳族。透明别名和局部遮蔽沿用普通规则。 [索引匹配](13-formal-declarations.md#136-匹配与结构递归)

## 6.9 归纳类型

```lym
inductive class DemoNat: Type {
    case zero: DemoNat
    case succ(pred: DemoNat): DemoNat
}
```

带索引的归纳类型：

```lym
inductive class Vec<T: Type, len: Nat> {
    case Nil : Vec<T, Nat.Zero>

    case Cons<n: Nat>(
        head: T,
        tail: Vec<T, n>
    ) : Vec<T, Nat.Succ(n)>
}
```

只有一个带字段的构造子时，可把字段写在声明头。上节的 [`WitnessAbove`](#671-匿名类型层谓词) 使用这种简写，构造子名为 `WitnessAbove.intro`。多构造子、空构造子和显式指定索引结果的构造子使用 `case`，空构造子的声明省略括号。

编译器为归纳类型生成受检的构造子与消去器，匹配、结构递归及归纳证明使用这些定义。固定索引匹配可以构造用于排除冲突构造子的局部证书。构造子单射和互斥规律如需作为独立定理调用，可在库中逐条证明。

归纳族可以声明为 `Sort u`。消去器的同一签名适用于所有合法层级实参。结果层级始终为正时可以消去到数据。若可能取零，只有空归纳族、符合等式形状的归纳族及满足内核单构造器条件的归纳族仍可消去到数据。其余族的消去结果位于 `Prop`，即使某次使用的结果层级为正。自动记录投影同样遵守消去权限。 [内核规则](../kernel-rule-spec.md#4-context-declaration-inductive-and-universe-rules)

## 6.10 通用商类型

给定 `A : Sort u` 和任意关系 `R : A → A → Prop`，`Quot<A, R> : Sort u` 表示按 `R` 的自反、对称、传递闭包形成的商。关系是商类型的参数。例如自然数对 2 取模和对 3 取模形成两个不同的商。调用 `quotMk` 时可由预期商类型确定 `R`，仅知道代表元类型 `Nat` 不足以选择关系。

以下用数学记号列出规则。固定 `Q = Quot(A, R)`，取独立层级上的 `B : Sort v`。其中 `=` 是需要证明的命题等式，`≡` 表示内核的定义相等。

```text
mk    : A → Q
sound : ∀ a b, R(a, b) → mk(a) = mk(b)
lift  : (f : A → B) → (∀ a b, R(a, b) → f(a) = f(b)) → Q → B
ind   : (P : Q → Prop) → (∀ a, P(mk(a))) → ∀ q, P(q)

lift(f, h, mk(a)) ≡ f(a)
```

`lift` 要求函数在相关代表元上取相等的值。经过检查后，应用在 `mk(a)` 上就能计算，计算等式可用 `refl` 证明。`sound` 从关系证据得到命题等式，不触发归约。`ind` 允许在代表元上证明商值的性质。若结果是依赖于商值的数据，必须另外证明沿 `sound` 的等式搬运后结果相容；直接匹配并取回一个任意代表元不满足这项要求。

例如库可以把多重集 `Multiset<A>` 定义为列表按排列关系取商。长度在排列下保持，因而 `card(mk(xs)) ≡ length(xs)`。交换两个不同元素所得的商值由 `sound` 证明相等。取第一个元素的 `head?` 在两个排列上会给出不同结果，不能提升为多重集运算。运行时可保存代表元，但布尔比较、哈希和序列化等可观察结果都须与代表元的选择无关。商本身不提供可判定相等；用经典选择取得代表元只适用于非计算上下文。

Prelude 以 `@primitive("quotient") public type Quot(A: Sort u, R: (A, A) -> Prop): Sort u` 声明 `Quot`。内核核验该类型族并生成引入和消去规则，供源码接口 `quotMk`、`quotLift` 和 `quotInd` 使用。商计算规则列入 `kernelRules`。库另提供 `Setoid`（等价关系及其证明）、`Quotient`（按该关系取商）、`quotMap` 和 `quotLift2`。`quotMap` 接收目标商的等式证据。 [源码商接口](../../prelude/lym/core/Quot.lymx)

使用 `sound` 时写 `import lym.quotient.quotSound`。该导入将 `quotSound` 公理计入 `trustSummary`。例如多重集用它证明交换相邻元素所得的商值相等。 [商等式公理](../../prelude/lym/quotient/Sound.lymx) · [多重集示例](../../tests/fixtures/language/packages/fixture/quotient/Multiset.lymx)
