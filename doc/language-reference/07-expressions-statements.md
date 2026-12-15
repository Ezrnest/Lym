# 7. 表达式与语句

- [运算符](#运算符优先级与结合性) · [布尔值与命题](#日常比较与布尔值) · [字面量](#71-字面量) · [块与解构](#72-块表达式) · [if](#73-if-表达式) · [when](#74-when-表达式) · [lambda](#75-lambda) · [调用与下标](#76-调用)
- [赋值](#77-赋值) · [while](#78-while) · [for](#79-有限-for-与解构) · [break 与 continue](#710-循环局部跳转) · [return](#711-循环内的函数返回) · [异常](#712-throw-与-trycatch)

## 运算符优先级与结合性

值表达式、类型标注、契约、定理和证明共用下表中的内置优先级和可见的自定义运算符声明。数值越大，结合越紧。调用、成员访问、类型实参和下标先于表中的运算符结合。括号可显式指定分组。

解析先确定分组。类型检查再根据预期类型、操作数类型和可见声明确定运算的含义。预期类型不会改变分组，每个位置仍须满足相应的类型和效果要求。 [定型与核心检查](16-elaboration.md)

| 优先级 | 写法 | 分组 |
| ---: | --- | --- |
| 85 | `^`（幂） | 右结合 |
| 80 | 一元 `+`、`-` | 前缀 |
| 75 | `as T`、`as? T` | 依次转换左侧表达式 |
| 70 | `*`、`/`、`%` | 左结合 |
| 65 | 二元 `+`、`-` | 左结合 |
| 55 | `..<`（半开区间） | 左结合 |
| 50 | `<`、`<=`、`≤`、`>`、`>=`、`≥`、`==`、`!=` | 从左向右分组 |
| 40 | `!`、`¬` | 前缀 |
| 35 | `&&`、`∧` | 右结合 |
| 30 | `\|\|`、`∨` | 右结合 |
| 25 | `->` | 右结合 |
| 20 | `↔` | 从左向右分组 |

例如，`lo ..< hi + 1` 解析为 `lo ..< (hi + 1)`。比较结果仍须满足下一次运算的类型要求。要同时约束上下界，写 `lo <= i && i < hi`。

以下分组在类型标注和其他表达式中都成立。

| 源码 | 分组 | 依据 |
| --- | --- | --- |
| `-x ^ y ^ z` | `-(x ^ (y ^ z))` | 幂比一元负号结合紧。若底数为负，写 `(-x) ^ y`。 |
| `!a == b && p` | `(!(a == b)) && p` | 等式比否定结合紧，否定又比合取结合紧。要先否定 `a`，写 `(!a) == b`。 |
| `P ∧ Q ∧ R` | `P ∧ (Q ∧ R)` | 合取右结合。 |
| `P -> Q -> R` | `P -> (Q -> R)` | 箭头右结合。 |
| `P ↔ Q ↔ R` | `(P ↔ Q) ↔ R` | 等价从左向右分组。 |

幂运算 `x ^ y` 使用可见的 `operator("^")` 定义。底数、指数与结果可以有不同的类型。`x ^ -y` 表示 `x ^ (-y)`，是否允许取负取决于相应的定义。若底数是整数字面量，先用声明中确定的底数类型，再考虑表达式的期望类型，缺省为 `Int`。指数按自己的参数类型检查。例如 `pow(x: Int, n: Nat): Int` 的 `2 ^ 3` 中，`2` 是 `Int`，`3` 是 `Nat`。`**` 可以由库自行声明。[程序与依赖索引测试](../../src/frontend/src/test/kotlin/lymc/elab/OperatorBindingTest.kt)

[前缀运算符](05-declarations.md#运算符声明)的操作数包含右侧优先级大于或等于自身的中缀和后缀运算。连续的后缀依次作用于左侧结果。例如只声明后缀 `!` 时，`x!!` 解析为 `(x!)!`。同级中缀运算连续出现时，`infix` 和 `infixl` 先结合左边，`infixr` 先结合右边。例如可见的声明含 `operator("⋆", infixl, 70)` 时，`a + b ⋆ c` 解析为 `a + (b ⋆ c)`。

导入 LymStdlib 的 `lym.math.nat.factorial.factorial` 和 `lym.math.nat.gcd.natGcd` 后，后缀 `!` 的优先级为 90，中缀 `gcd` 为 60。

| 写法 | 等价调用 |
| --- | --- |
| `4!` | `factorial(4)` |
| `48 gcd 18` | `natGcd(48, 18)` |
| `a + b gcd c!` | `natGcd(a + b, factorial(c))` |

[单词前缀](03-lexical-conventions.md#单词运算符)可接名字、整数、字符、字符串、布尔值或括号中的表达式。若 `advance` 声明为优先级 80 的前缀，`advance n + m` 解析为 `(advance n) + m`，若要先相加，写 `advance (n + m)`。单独的 `advance` 仍是名字，`advance(n)` 是普通调用。

若单词前缀后紧接一个可用的中缀运算符，前面的名字作为左操作数。例如声明中缀 `compose` 后，`advance compose g` 将 `advance` 作为函数值使用。`f - x` 仍按减法分组，传入负值写 `f(-x)`。普通函数没有通用的 `f x` 或 `f x y` 调用形式。[程序、类型和契约示例](../../src/toolchain/src/test/kotlin/lymc/toolchain/OperatorApplicationTest.kt)

内置运算始终按表分组。例如接口方法上的 `operator("+")` 和顶层函数上的 `operator("+", infixl)` 都让 `a + b + c` 解析为 `(a + b) + c`。每次加法分别按[操作数类型和可见的上下文](13-formal-declarations.md#运算符的上下文参数)选择实现。

尖括号还用于界定类型实参。若实参中有 `<` 或 `>` 比较，可给比较加括号消歧，例如 `F<(x < y)>`。

## 日常比较与布尔值

值位置的比较计算 `Bool`。在契约、`check`、不变式、定理等期望 `Prop` 的位置，`==` 直接表示核心等式，无需导入布尔比较函数。顺序比较需要可见的运算符。返回 `Prop` 的[关系运算符](13-formal-declarations.md#关系运算符与判定)在命题位置直接给出关系，在 `if` 条件或布尔值位置还需要判定该关系的算法。若运算符返回 `Bool` 且其[反射证明](13-formal-declarations.md#比较运算符的反射证明)给出 `Iff<result == true, P>`，则该比较在命题位置表示代入实际操作数后的 `P`。

例如，令 `i`、`n` 为 `Nat`，导入 `lym.math.nat.compare.natEqual` 和 `lym.math.nat.order.*`。

| 写法 | 值位置的计算 | 命题位置的含义 |
| --- | --- | --- |
| `i == n` | `natEqual(i, n)` | `i` 与 `n` 的核心等式 |
| `i != n` | `!natEqual(i, n)` | `Not<i == n>` |
| `i < n` | `natLess(i, n)` | `Lt<i, n>` |
| `i <= n` | `natLeBool(i, n)` | `natLe(i, n)` |
| `i > n` | `natGreater(i, n)` | `Lt<n, i>` |
| `i >= n` | `natGreaterEqual(i, n)` | `natLe(n, i)` |

`Int` 的比较从 `lym.math.int` 导入。`String` 和 `Char` 的相等判定从 `lym.text` 导入，`Bool` 的从 `lym.logic.bool` 导入。`Size`、`UInt16`、`Int32`、`Int64` 和 `Float64` 的比较由 `lym.core` 提供。 [数系](../stdlib/numbers.md)

`lym.core` 为 `Float64` 提供的 `==` 判定核心等式。NaN 与自身相等，正零与负零不相等。需要 IEEE 754 数值比较时，用 `float64NumericEqual(a, b)`，它对任何包含 NaN 的输入都返回 `false`，对正负零返回 `true`。 [浮点比较与等式证据](../stdlib/numbers.md#binary64-值与比较)

布尔 `&&`、`||` 按短路分支检查，右侧可使用左侧分支提供的证据。`!` 计算布尔否定。例如 `0 < xs.size && xs[0] == xs[0]` 的右侧索引须由实际左侧条件取得边界证明。

逻辑连接词可以组合命题，布尔条件按 `condition == true` 解释。在要求可执行的前提和对应局部证据中，纯布尔操作数可直接用 `&&`、`||` 和 `!` 组成一个布尔条件。函数类型和依赖 `Pi` 的定义域、值域也属于类型或命题位置。Lambda 先按调用者提供的函数类型检查，再从已完成的核心项推断结果。

显式预期类型先决定表达式模式：`Prop` 请求命题，其余预期类型请求值；不会为选择模式而试探逻辑操作数。没有预期类型时，逻辑操作数中已知的命题类型可确定命题组合，否则使用布尔运算。布尔数据不是命题证明；`fun proposition(): Prop = false` 定义了一个命题，并不能证明它。

命题中若等式一侧已确定为 `Bool` 等值类型，另一侧也按该值类型检查。例如在 `result == (n == 0)` 中，若 `result` 的类型是 `Bool`，则内层等式是可计算的比较。两侧都是无其他类型约束的嵌套等式时，它们作为 `Prop` 对象比较。要比较两个布尔判定结果，可以先分别绑定为 `Bool` 局部值。

下例中的 `first == second` 计算一个布尔值。`check { same == same }` 产生等式的证明，作为独立语句使用时将该命题留作匿名事实。 [`check` 表达式](12-flow-proof-primitives.md#121-局部-check)

```lym
import lym.math.nat.compare.natEqual

fun compare(first: Nat, second: Nat): Bool {
    val same = first == second
    check { same == same }
    return same
}
```

## 7.1 字面量

以下是值表达式片段。空列表需要上下文提供元素类型。

```lym
true
false
0
1
"hello"
'林'
[3, 1, 2]
[]
("Lym", 3)
unit
```

十进制整数字面量先从标注、实参位置、预期结果或相等式的另一侧取得目标类型。已绑定的类型参数也可以是目标。没有其他约束的局部数字默认取 `Int`，`1 == 0` 也按 `Int` 解释。可用的数字实例不会反过来决定目标类型。

自定义运算符的操作数全是整数字面量时，可从每个操作数对应的形参类型分别确定目标。例如上面的 `4!` 和 `48 gcd 18` 都按函数的 `Nat` 形参检查数字。

二元运算中只有一侧是数字、另一侧的类型已知时，可以从运算符的参数类型或当前作用域的运算字典及其可见父角色确定数字的类型。例如 `v: V` 与 `Mul<S, V, V>` 使 `2 * v` 中的 `2` 取类型 `S`。同级出现不同的可行输入时，需给数字加类型标注。推断输入时不查派生规则，也不按 `out`、期望结果或可用的数字实例筛选。若运算字典的来源同时派生了该数字，独立选择的数字解释须与它定义相等，否则应显式选择整个结构或先写出转换。[运算示例](../../src/toolchain/src/test/kotlin/lymc/toolchain/LiteralOperatorInputTest.kt)

目标为 `Int`、`Nat`、`Size` 或定宽整数时，使用该类型的内建表示和范围检查。`Nat` 与 `Size` 只接受非负值。其他目标类型 `A` 上的非负字面量 `n` 通过[词法查找](13-formal-declarations.md#1385-字典实参的解析)取得 [`OfNat<A, n>`](../../prelude/lym/core/OfNat.lymx) 的 `value` 字段。同层同级存在多种定义不等的解释时，须显式选择，例如用 `withContext(first)` 开启内层作用域。一般的 `n: Nat` 变量仍保留原类型。例如 LymStdlib 的半环 `s` 提供普通方法 `s.fromNat(n)` 和派生实例方法 `s.ofNat(n)`。前者返回元素，后者将相同的值放入 `OfNat<A, n>`。字面量索引保留[精确的自然数](03-lexical-conventions.md#十进制整数-token)。

```lym
import lym.core.OfNat
universe u

public fun unitValue<A: Type u>(context one: OfNat<A, 1>): A #transparent = 1
public theorem unitLaw<A: Type u>(context one: OfNat<A, 1>):
    unitValue(one) == one.value by proof { @exact(refl) }
```

目标为泛型 `A` 时，`-2` 先取 `OfNat<A, 2>` 的值，再应用可见的前缀运算符 `-`。这条规则也适用于 `-0`。内建整数把负号与数字一起检查，因此 `-2147483648` 可以直接写在 `Int32` 位置。[程序与定理回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/NaturalLiteralTest.kt)

定宽整数的类型标注、参数或运算的另一侧可以约束字面量类型。导入 `lym.core.*` 后，`fun step(x: Int32): Int32 = x + 1` 中的 `1` 使用 32 位表示。超出目标范围的字面量在检查时报告，已定型的值使用显式转换。普通定宽运算同宽回绕，显式受检接口处理溢出。 [核心定宽整数](../stdlib/numbers.md#核心定宽整数)

列表字面量展开为普通源码构造器。没有外部预期类型时，先用同组元素中已知的普通类型约束数字与空列表，再应用数字默认类型。例如 `n: Nat` 使 `[1, n]` 与 `[n, 1]` 都具有 `List<Nat>`。只有数字的 `[1, 2]` 默认为 `List<Int>`。结构相同的嵌套列表和二元字面量逐层收集约束，所以 `[[[]], [[1, n]]]` 可推断为 `List<List<List<Nat>>>`，`[(1, n), (n, 1)]` 可推断为 `List<Pair<Nat, Nat>>`。每个元素仍按所得类型检查，不在已定型的 `Int` 和 `Nat` 值之间隐式转换。

局部初始化器的推断适用于纯函数和效果函数，也用于解构的右侧。调用的其他实参可以为字面量提供类型约束。类型推断不执行这些实参，实际求值仍按源码顺序进行。

`[]`、`[[], []]` 等完全没有元素类型信息的表达式必须提供类型；lambda 参数和泛型调用按各自的预期类型与约束规则检查。二元组类型使用源码 `Pair<A, B>`，二元字面量与解构都检查实际字段类型。

字符字面量只包含一个 UTF-16 码元，可用 `\uXXXX` 表达代理码元。字符串支持转义和连续码元。字符串字面量产生 `String`，字符字面量产生 `Char`。 [基本类型](06-types-and-propositions.md#62-基本类型) · [表达式定型](../implementation/daily-elaboration.md)

## 7.2 块表达式

```lym
import lym.math.nat.plus

fun sum(): Nat = {
    val x: Nat = 1
    val y: Nat = 2
    x + y
}
```

块的最后一个表达式可以作为块值。块尾的 [`check { P }`](12-flow-proof-primitives.md#121-局部-check) 在需要证明时给出 `P` 的证据。若块预期返回 `Unit`，或循环体、`finally` 丢弃块的结果，则按独立的局部检查处理。

函数控制流中的嵌套块和 `if`、`when` 分支可以用 `return` 提前返回。未返回的分支继续执行后续语句。每个返回路径都须满足函数返回类型。局部初始化器、调用实参和 lambda 中不得以非局部 `return` 退出外层函数。

### 局部解构

解构绑定先求值右侧一次，再将名字引入块的剩余部分。`_` 省略对应字段的绑定。

- `val (left, right) = pair()` 按 `Pair` 的字段顺序绑定。纯函数和效果函数都支持这种形式。即使写成 `val (_, _) = pair()`，右侧求值及其效果仍然发生。
- `val Packet(length, values) = readPacket()` 按构造器匹配。依赖字段的类型使用本次匹配得到的前序字段。这个模式须覆盖全部可达构造器，不能重复绑定名字或访问未公开字段。要分别处理多个构造器，可用 [`when`](#74-when-表达式)。

## 7.3 if 表达式

```lym
import lym.math.nat.order.natGreaterEqual

fun maxOf(a: Nat, b: Nat): Nat = if (a >= b) a else b
```

省略 `else` 时，另一分支为空，结果为 `Unit`。下例在条件为真时提前返回，因此后续代码可使用条件为假的事实。

```lym
fun identity(flag: Bool): Bool {
    if (flag) { return true }
    check { flag == false }
    return flag
}
```

两条分支均须通过检查，即使条件是常量。每条分支可使用对应的条件细化及外层词法绑定。分支局部值不会自动暴露到后续代码，丢弃纯表达式的结果也不能跳过其类型或调用前提检查。完整范围与证明示例见 [纯函数契约检查](../implementation/function-contracts.md)。

当 `predicate(x)` 返回 Bool 时，`if (predicate(x))` 的两个分支分别取得条件等于 `true` 或 `false` 的证据。证据可用于 `check`、proof 和 `#requires`，也可以沿提前退出后仍可达的路径使用。类型推断同样在各自的分支上下文中进行。

以下用注释标注分支内可用的事实。

```text
if (cond) {
    // cond == true
} else {
    // cond == false
}
```

当条件本身是命题 `P` 时，`if (P)` 运行已解析的可执行判定。两个分支分别得到 `P` 和 `Not<P>`，例如 `if (listInBounds(xs, i))` 的成功分支可以直接调用 `xs[i]`。缺少判定时在条件处报错。Bool 条件与数学关系的连接使用已核验的反射定理。搜索已有反射证据时先比较条件的核心语法。对写法不同的候选，仅在有界归约内尝试定义相等。超出搜索预算会跳过这一候选，后续证据仍可使用。可以把比较结果保存为局部值，并用该值作分支条件。需要显式控制判定算法时可以匹配相应的 `Decidable` 值。 [判定查找与前提](10-contracts.md#101-requires)

`if` 和 `while` 的 `a != b` 条件表示 `Not<a == b>`。可用否定命题自身的词法判定，也可由条件所在作用域可见的等式判定和实际操作数构造。条件成立时取得不等证据，条件不成立时取得该命题的否定。

在全函数里，若 `a != b` 由 `a == b` 的判定取反得到，假分支还可以复用原判定，从 `Not<Not<a == b>>` 得到 `a == b`。因此在自然数上直接判断 `if (a != b)`、写成 `if (!(a == b))` 或先保存布尔比较再分支，都能在假分支使用相等证据。若只有 `Decidable<Not<P>>`，则不能据此从双重否定恢复 `P`。 [判定与取反测试](../../src/toolchain/src/test/kotlin/lymc/toolchain/BooleanReflectionTest.kt)

在可执行程序中，若没有可用的命题判定，还可以用带反射证明的值相等运算符计算不等。保存 `val different = a != b` 后，`if (different)` 的真分支取得 `Not<a == b>`，假分支可由同一份相等判定恢复 `a == b`。 [字符与字符串分支测试](../../src/toolchain/src/test/kotlin/lymc/toolchain/TextComparisonReflectionTest.kt)

### 保存判定结果

在全函数里，返回 `Bool` 的调用若有受检后件 `Iff<result == true, P>`，则成功分支可使用 `P`，失败分支可使用 `Not<P>`。把结果存入局部 `val` 后再分支也保留这份证据，分支无需再次执行判定。

例如，对上表中的自然数写 `val valid = i < n`，则 `if (valid)` 的两个分支分别得到 `Lt<i, n>` 和 `Not<Lt<i, n>>`。对一般的 `<`，失败分支只能据此否定该关系，不能直接推出 `>=`。同样可以保存 `a == b`、`a != b` 或 `decide(d)` 的结果，其中 `d: Decidable<P>`。

下例中 `Size` 的 `<` 带有这样的后件。数组长度由类型中的 `n` 决定，因此 `valid` 成立时可以给 `read(i)` 补上最后一组需要的[静态前提](10-contracts.md#分组全函数的静态前提)。

```lym
import lym.core.*
import lym.collections.array.*

fun at<A, n: Size>(xs: Array<A, n>)(i: Size): A #total
    #requires static { valid: arrayInBounds(xs, i) }
= xs[i]

public fun getOr<A, n: Size>(xs: Array<A, n>, i: Size, fallback: A): A #total {
    val read = at(xs)
    val valid = i < xs.size
    if (valid) { return read(i) }
    return fallback
}
```

在全函数的不可变块里，`if (valid) { return read(i) }` 之后只有条件为假的路径继续执行。这里也可写成 `return if (valid) read(i) else fallback`。

把条件改为 `j < xs.size`，在没有 `i == j` 等额外依据时就无法推出 `i` 在范围内。一个独立的布尔参数同样不能证明数组下标有效。

## 7.4 when 表达式

`when` 对一个值做模式匹配。每个分支写成 `case Pattern => Expr`，`->` 用于函数类型和 lambda。

```lym
fun valueOrDefault(value: Option<Bool>, fallback: Bool): Bool = when (value) {
    case Option.none => fallback
    case Option.some(item) => item
}
```

字段中可继续使用构造子、普通变量、`_` 或 `name : Pattern` 整体别名。普通无守卫匹配的显式分支须互斥，唯一末尾 `case _` 覆盖剩余输入。带守卫的匹配按顺序尝试，守卫为假则继续；覆盖检查也包含守卫失败的路径。值分支还可用 `|` 书写备选模式。 [匹配与结构递归](13-formal-declarations.md#136-匹配与结构递归)

没有外部预期类型时，检查器在各分支的作用域中推断共同结果类型。下例的局部值 `selected` 可省略 `: Bool`，分支的书写顺序不影响结果类型。

```lym
fun readNested(box: Option<Option<Bool>>): Bool = {
    val selected = when (box) {
        case Option.some(Option.some(flag)) => flag
        case Option.some(Option.none()) => false
        case Option.none => false
    }
    selected
}
```

数字、列表与二元组分支沿用同组字面量约束：先利用已知普通类型，再应用默认类型。例如一条分支返回已知的 `Nat`，另一条返回 `0`，共同结果按 `Nat` 检查；不在已有 `Int` 与 `Nat` 值之间隐式转换。分支类型不兼容时拒绝，不按首分支选择一种类型强行覆盖其他分支。

块尾也参与相同约束，块内声明先在分支的实际作用域中检查。例如 `Option<Nat>` 的有值分支返回 `{ val copy = value; (copy, 0) }`、无值分支返回 `(0, Nat.Zero)` 时，共同结果为 `Pair<Nat, Nat>`。局部变量、解构及嵌套块按各自的规则检查，错误声明或 `check` 不会因为只看块尾而被跳过。局部声明本身已经确定的类型不被其他分支反向改写。

内层 `if` 和 `when` 的结果叶也参与外层共同约束。一个分支返回 `if (flag) 0 else 1`，另一个分支返回 `Nat.Zero` 时，前两个数字字面量接受 `Nat` 预期类型。每层条件和模式先建立自己的分支作用域。

共同结果不能泄漏分支局部类型身份。需要依赖返回族或没有足够预期类型的 lambda 时仍须提供返回类型、局部注解或调用处函数类型；这不包含自动猜测一般依赖 motive。

零字段嵌套构造子写括号，如 `Option.none()`。保留布尔字面量 `true`、`false` 在任意模式层级都表示 Bool 构造子，也接受 `true()`、`false()`；它们不会变成绑定变量。普通裸标识符才表示绑定，`_` 不产生源码名字。

固定索引仍沿用通用消去与转换证书。以下片段使用[依赖生成器中的 `Vec` 定义](../../examples/program-contracts/dependent-generator/dependentgenerator/DependentGenerator.lym)。索引 `Nat.Succ(n)` 排除了空向量，因此只需写非空分支。省略空分支的理由须由内核检查。

```lym
import lym.core.*
import dependentgenerator.Vec
universe u

fun first<A: Type u, n: Nat>(xs: Vec<A, Nat.Succ(n)>): A = when (xs) {
    case Vec.cons(k, head, tail) => head
}
```

构造器的索引参数也占一个模式位置，以上 `k` 是尾部长度。相同规则适用于复合字段。[等高二叉树的客户](../../tests/fixtures/proofs/indexed/client/Mirror.lymx)从高度为 `Succ(Succ(n))` 的树取出高度为 `Succ(n)` 的左子树，分支中的左子树高度是模式绑定的 `k`。

多个索引可以共同限制分支。例如 [`Mark<A, n, n>`](../../tests/fixtures/proofs/indexed/client/Grid.lymx) 的行和列相等。可以省去一维为零、另一维为后继的两个构造器。改为独立的 `Mark<A, r, c>` 时，这两个分支都要覆盖。即使知道行列相等，也不能直接把分支中的两个前驱当成同一个局部变量。

后一索引的类型可以依赖前一索引。例如 `p : Packed<Tag.on, Code.hot>` 中，若第二个索引属于 `Code<Tag.on>`，则同一标签下只接收 `Code.cold` 的构造器也可排除。检查器先[沿标签等式转换索引](../implementation/dependent-constructor-indices.md#后一索引依赖前一索引)，再核对第二个等式。只知道标签而不知道具体代码时，这两个分支都要检查。返回类型也能引用后一索引中的字段。[双载荷帧](../../tests/fixtures/proofs/indexed/client/Frame.lymx)的帧头记录两个长度，取第二项时返回类型保留第二个长度。若帧头和[传输方向](../../tests/fixtures/proofs/indexed/frame/Transfer.lymx)重复出现这个长度，只有各处在分支中定义相等时，才能用它确定[返回值的长度](../implementation/dependent-constructor-indices.md#多个位置共同确定的字段)。

一个索引还可同时依赖前面多个索引。检查器可以同时要求[索引类型和索引值的等式](../implementation/dependent-constructor-indices.md#多层依赖)，两者在原输入处都须能用自反性证明。若分支里的编号与外部编号不同，仍可使用[同一索引族的构造器互斥性](../implementation/dependent-constructor-indices.md#分支中的编号)排除冲突的分支。

判定分支不可达须提供内核可核验的证据。未解约束不构成这种证据。`@arithmetic` 和 `@smt` 不提供可用于此处的证明证书。 [证明语言](11-proof-language.md) · [固定索引的返回族](../implementation/dependent-constructor-indices.md)

### 显式返回族

当返回类型依赖被匹配值时，可写 `motive`，用归纳族的索引和被匹配值表达返回类型。以下片段使用[跨模块表达式求值项目](../../examples/dependent-evaluation/interpreter/Evaluate.lym)中的 `Tag`、`Expr` 和 `Value`。

```lym source=../../examples/dependent-evaluation/interpreter/Evaluate.lym
public fun eval(tag: Tag, expression: Expr<tag>): Value<tag> #total #transparent =
    when (expression) motive (index, _) { Value<index> } {
        case Expr.number(value) => value
        case Expr.flag(value) => value
    }
```

绑定项按归纳族的索引顺序排列，最后一项绑定被匹配值。类型来自已检查的归纳族，统一参数沿用被匹配值的类型。可用 `_` 忽略任意一项。绑定名的作用域限于 `motive` 的类型表达式。无索引类型只需要最后一项。

整个表达式的类型使用实际索引和值实例化返回族。每个分支使用该构造器的索引和值实例化。固定索引、嵌套模式及可达性证明复用普通值 `when` 的分支计划。被匹配的表达式只求值一次。

省略注解时，已知预期类型可通过绑定身份抽象被匹配值及彼此独立的局部索引。固定、复合或已受统一参数约束的索引沿普通分支的等式与转换处理。没有预期类型时，可综合普通共同结果类型。需要依赖返回族且无法推出时，需写明返回族。

显式返回族适用于续延期望该值类型的表达式位置。续延将分支包装为异常或循环状态出口时，检查器不会自动将返回族提升为出口类型。

## 7.5 lambda

```lym
import lym.math.nat.plus

val inc: Nat -> Nat = { x: Nat -> x + 1 }
```

### 代码名与闭包实例

同一处 lambda 可以执行多次。每次创建闭包时，它的句柄关联这段代码和当次捕获的环境。传参、赋值、存入字段或从字段读回都会保留原闭包。若捕获的是对象引用，各副本调用时都访问同一对象。例如，工厂的两次调用分别捕获左、右单元。把左回调复制到另一个字段后，更新左单元会同时改变从两个字段调用它的读数，右回调仍读右单元。 [字段复制的源码用例](../../tests/fixtures/program-contracts/open-client/surface/Aliases.lym)

上例先从左右单元读出 11 和 29。把左单元写为 47 后，从原字段和复制字段都读出 47，从右字段仍读出 29。普通源码可以依赖这种调用行为和捕获的共享关系。实例句柄的表示、具体编号与不可观察的分配顺序由实现决定。源码不提供闭包句柄的身份比较运算。[工厂与跨模块执行](../../tests/fixtures/program-contracts/open-client/README.md)

受检代码由模块和声明的全限定名定位，重载另带声明签名。匿名 lambda 由编译器按所属声明和声明内的局部序号命名，例如 `A.makeCallback::<lambda 1>`。同一发布工件在另一进程恢复时，必须定位到同一段受检代码。编辑源码并重新发布后，私有 lambda 可以重新编号。两个模块可以各自使用局部序号 0。

### lambda 的类型推断

lambda 的函数体按预期函数类型的值域检查。依赖参数按实际绑定替换，透明函数类型别名可以展开。构造器可据此推断实参。

调用泛型函数时，lambda 开头连续标注的参数也可确定载体。例如 `subst({ t: Int -> t == x }, x, y, path, eqRefl(x))` 中，`t: Int` 确定载体，`subst` 的谓词参数要求值域为 `Prop`，因此 `t == x` 是核心等式。同样的写法传给需要 `Int -> Bool` 的函数时读取可执行比较。[回归示例](../../src/toolchain/src/test/kotlin/lymc/toolchain/CheckedComparisonTest.kt)也检查了替换目标写错时的拒绝结果。

```lym
import lym.logic.*
universe u

public theorem pack<A: Sort u>(P: A -> Prop): (x: A) -> P(x) -> Exists<A, P> by proof {
    @exact({ value: A, evidence: P(value) -> Exists(value, evidence) })
}
```

预期函数类型可确定参数类型时，允许省略 lambda 参数标注，见[列表映射调用](#具名实参与类型推断)。显式标注仍由内核检查，预期结果不能覆盖错误标注或错误证明。函数类型作为 lambda 参数的标注时，要用括号包住完整类型，例如 `{ all: ((x: A) -> P(x)), x: A -> all(x) }`。

泛型程序中的裸箭头 lambda 可以捕获函数值。例如参数 `f: A -> B` 可用于 `{ x: A -> Option.some<B>(f(x)) }`。捕获的函数、输入和构造结果沿用外层的类型参数，运行时只需保存实际的函数值。把生成的闭包工厂的两个类型实参对调，会在中间表示的调用检查时被拒绝。[类型转发与 JVM 核验](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmEffectValidationTest.kt)

裸箭头 lambda 每次调用都可以分配私有对象并在有限循环中更新它们。它可以投影捕获对象的 `val` 字段，读写可变字段时则要求对象由本次调用分配。返回值和返回的闭包都检查新引用是否逃逸。有限 `for` 在私有堆中归约时，按遍历的有限性证据逐轮传递实际取项结果、字段写入和局部变量。对于具名 `#total #transparent` 函数，半开区间的上下界可以是参数。循环体可以修改私有对象和局部变量，并以 `continue`、`break` 或函数级 `return` 离开本轮。循环后的读取使用实际退出时的堆。匿名闭包内的提前退出、显式不变量和有测度的私有堆 `while` 仍各自需要相应的循环证据。 · [局部状态与循环](08-effects-purity-termination.md#82-局部状态与循环)

定理的结论也可以是依赖函数类型。下例用 `@intro` 引入参数，再证明对应的等式。

```lym
private theorem idEq<A>(): ((x: A) -> x == x) by proof {
    @intro(x)
    @exact(refl)
}
```

## 7.6 调用

`f(x, y)` 按源码顺序求值并传递实参。引用实参传递本次实际得到的引用，调用方与被调方可通过它访问同一对象。

`x.f(y)` 中类方法优先于同名扩展。若选中[扩展函数](05-declarations.md#泛型与接收者)，`x` 传给首个参数 `this`。同一个扩展也能写成 `f(x, y)`，此时从同名的可见函数中选择重载。 [导入扩展](04-source-files-packages.md#导入扩展)

`x[i]` 调用 `x.get(i)`，`x[i] = value` 调用 `x.set(i, value)`。标准 `List`、`String` 和 `Array` 接受 `Size` 下标。`x.getOrNone(i)` 用 `Option` 表达越界。 [标准索引接口](../stdlib/conditionals-and-indexing.md#标准索引接口)

`receiver().method(arg())` 先求接收者，`factory()(arg())` 先求被调函数值。若随后求 `arg()` 时抛错，处理器看到求接收者或函数值时已经写入的堆。若前一步已经抛错，这次执行就直接进入匹配的处理器。两步可有不同的异常类型，公开的 `#nothrow` 约束所有可能逸出函数的路径。

标准数组和列表的方括号访问使用可动态判定的范围前提。调用先复用针对本次实参的编译期证据。普通 `.lym` 调用缺少证据时，按源码顺序取得接收者、下标和写入值，再执行显式范围检查。检查通过才读取或写入，失败走前提声明的错误出口。`.lymx`、类型和证明中的调用须在编译时取得证据。 [调用前提](10-contracts.md#101-requires)

### 分组调用

对于声明 `fun f(a: A)(b: B, c: C)(d: D): R`，`f(x)(y, z)(w)` 按 `((f(x))(y, z))(w)` 求值。先求值 `x` 并调用 `f`，再依次求值 `y`、`z` 并调用前一步返回的函数，最后求值 `w` 并调用第二步返回的函数。若某一步抛出异常，后续组的实参不再求值。

可以在任意完整的一组后停下，例如 `val g = f(x)(y, z)`。随后调用 `g(w)` 时，前两组实参不会再次求值。捕获对象引用时，各次调用访问同一对象。合并参数组写成 `f(x, y, z, w)` 或拆开第二组写成 `f(x)(y)(z)(w)` 都会报错。

若 `f` 是[带前提或正常后置条件的分组程序函数](10-contracts.md#分组程序函数的契约)，每组都须使用位置实参。写 `val alias = g` 后，`alias(w)` 仍可在最后一组用 `using` 传证。若写成 `val alias: Action = g`，其中 `Action` 是程序回调类型，检查器会在绑定处验证 `g` 能否接受 `Action` 允许的所有调用。 [部分应用作为程序回调](10-contracts.md#部分应用作为程序回调)

每组应用都有函数语义。若编译器能确定中间函数的唯一用途是接收下一组实参，就可以省去中间函数对象。例如，JVM 后端可以把上面的连续调用编译成一次静态调用，依次求值 `x`、`y`、`z`、`w`，再检查末组前提并执行函数体。若 `y` 抛出异常，`z` 和 `w` 都不会求值。 [连续应用的直接调用](../implementation/kotlin-library.md#连续应用的直接调用)

函数形参、顶层 `val` 和局部函数值也按类型中的分组调用。例如，给定 `h: A -> B -> C`，可以连续调用 `h(x)(y)`，也可以先写 `val k = h(x)`，再调用 `k(y)`。即使先写 `val g = h`，调用 `g(x, y)` 仍会报错。 [全函数类型](06-types-and-propositions.md#全函数与参数分组) · [参数分组](05-declarations.md#参数分组) · [闭包实例](#代码名与闭包实例)

显式返回函数的声明也保留调用边界。例如，给定 `fun keep(f: Nat -> Nat -> Nat): Nat -> Nat -> Nat #total = f`，应写 `keep(f)(x)(y)`。写成 `keep(f, x)(y)` 会把 `x` 交给 `keep`，写成 `keep(f)(x, y)` 会把两个实参交给返回函数的第一组。两种写法都会报错。若 `keep` 本身声明了前提，调用 `keep(f)` 时就需满足该前提。返回函数的实参不能用于补齐这次调用的前提或推断类型实参。

返回类型是泛型参数时，调用结果保留该参数实例化后的分组。下例的 `pass(f)` 从 `f` 推断出 `A`，`pass<(Nat, Nat) -> Nat>(f)` 显式指定 `A`。两种写法都要求实参与 `A` 的分组一致。

```lym
fun pass<A>(value: A): A #total = value

fun applySeparate(f: Nat -> Nat -> Nat, x: Nat, y: Nat): Nat #total =
    pass(f)(x)(y)

fun applyTogether(f: (Nat, Nat) -> Nat, x: Nat, y: Nat): Nat =
    pass<(Nat, Nat) -> Nat>(f)(x, y)
```

若将 `applySeparate` 中的调用改为 `pass(f)(x, y)`，会给返回函数的第一组多传一个实参。改成 `pass<(Nat, Nat) -> Nat>(f)(x, y)` 则在传入 `f` 时就会报错。要改变分组，见[用 lambda 适配全函数](06-types-and-propositions.md#全函数与参数分组)。

### 构造器作为函数值

有普通字段的归纳构造器可以用作全函数。直接写可见的构造器名，按预期类型推断泛型参数，也可以显式提供类型和索引。

```lym
import lym.core.*

val bump: Nat -> Nat = Nat.Succ
val prepend: (Nat, List<Nat>) -> List<Nat> = List.cons
```

构造器的所有字段组成[同一组参数](06-types-and-propositions.md#全函数与参数分组)。例如 `prepend(1, [])` 合法，`prepend(1)([])` 会缺少第一组的第二个实参。若想先固定头元素，可写 `val push: Nat -> List<Nat> -> List<Nat> = { x -> { xs -> List.cons(x, xs) } }`。字段本身是回调时，传入的函数也要符合该字段的分组。

对于单构造器记录 `Box<A>(value: A)`，`Box.intro` 表示构造器，`Box` 仍可用作类型名。没有字段的构造器给出值。写空括号不能省略所需字段。含 `ghost` 字段的构造器在运行程序中仍须直接调用，构造器的可见性与直接调用相同。

函数的返回类型可以依赖字段。[历史记录的客户](../../tests/fixtures/proofs/indexed/client/History.lymx)用 `(i: Nat, Nat) -> Piece<Nat, i>` 保存 `Piece.at`，并用反身性核对它与 `Piece.at<Nat>` 的等式。[提供方](../../tests/fixtures/proofs/indexed/frame/History.lymx)直接写 `public val tagPiece #transparent = Piece.at<Nat>`，客户导入后仍须写 `tagPiece(6, x)`。省略类型标注、用另一个 `val` 保存、换名导出都保留这组参数。逻辑项保留构造器本身，运行时由闭包把实参按原来的字段顺序交给它。

### 具名实参与类型推断

类型和命题中也可以继续读取调用结果的字段或调用其方法，例如 `Iff<parse(input).isOk() == true, Valid<input>>`。类型实参和 lambda 参数类型沿用同一调用规则。显式 universe 参数写作 `.{...}`。

直接调用全函数、定理、归纳构造器或类型族时，可以用 `name = expression` 传入具名实参。共同计算中的直接函数调用和普通类构造也支持具名实参。位置实参可写在具名实参之前。剩余参数可由已提供的实参类型和期望结果类型共同确定。无法确定的参数须显式给出，具名实参也须与已经确定的索引一致。

```lym
inductive class Box<n: Nat>(value: Bool)

fun index(n: Nat, boxed: Box<n>): Nat #total = n
fun example(boxed: Box<4>): Nat #total = index(boxed = boxed)
fun fromExpected(): Box<4> #total = Box(value = true)
```

接口的 `.mk` 和其他记录构造器按字段名接受具名实参。给定 `plus` 和 `times` 两个自然数运算，可以从结果类型确定外层和内层构造器的类型参数。

```lym
import lym.math.nat.*

interface Add<A: Type> { fun plus(x: A, y: A): A }
interface Mul<A: Type> { fun times(x: A, y: A): A }
interface Operations<A: Type>: Add<A> as add, Mul<A> as mul {}

fun naturalOps(): Operations<Nat> #total =
    Operations.mk(mul = Mul.mk(times), add = Add.mk(plus))
```

具名标签对应构造器的直接字段。具名父记录用角色名，单个未命名的父记录用 `super`。例如，构造[幺半群](13-formal-declarations.md#继承成员与父记录)时用 `super` 传入半群，`op` 是半群的字段。每个字段都须给出一次，包含定理字段。编译器按声明顺序确定后序字段所依赖的实际值，在程序中按实参的书写顺序求值。导入构造器即可使用形参名，字段读取另按投影的可见性检查。 [跨包构造示例](../../src/toolchain/src/test/kotlin/lymc/toolchain/NamedRecordConstructionTest.kt)

具名应用在检查后是按原声明参数顺序构造的完整核心应用。参数名依据实际选中的声明解析。扩展函数中，接收者以外的参数可以具名。例如第 5 章的 [`choose`](05-declarations.md#泛型与接收者) 可写成 `flag.choose(yes = 1, no = 2)` 或 `choose(flag, yes = 1, no = 2)`。回调和类方法派发使用位置实参。

调用可根据实参和结果预期类型推断泛型参数。例如下例从接收者推出 `item: Nat`。

```lym
import lym.collections.*
import lym.math.nat.plus

fun incrementAll(xs: List<Nat>): List<Nat> =
    xs.map { item -> item + 1 }
```

### 重载与上下文实参

对重载调用，先按通常的接收者、已写实参和类型约束筛选及排序。在普通排序相同的候选中，再比较省略的 `context` 参数。显式给出的 `context` 值按普通实参检查。省略的槽按词法作用域查找。若接口声明了 [`out` 参数](13-formal-declarations.md#接口的输出参数)，仅用输入位置选择候选。选中的实际字典可以决定其他槽的输入。 [Context 参数](13-formal-declarations.md#1381-context-参数)

一个重载需要的各个槽都有候选时，以它们实际使用的最外侧词法层作为该重载的层级。层级较内的重载优先。层级相同时，先选所有槽均精确匹配的重载，其次选只需精确匹配、父投影或父视图的重载，最后考虑需要实例构造函数的重载。缺少任一必需候选的重载不可用。最佳优先级出现多个重载，或其中的上下文槽存在歧义时，编译器报告歧义。所有上下文重载都缺少候选时，可使用同等普通排序下无省略上下文的重载作为默认。上下文槽的数量、父投影或父视图的路径长度及声明和书写顺序均不参与排序。

例如 `render(Nat)` 是默认调用。外层仅提供 `Formatter` 时，选中 `render(Nat, context Formatter)`。内层再提供 `DebugFormat` 时，选中 `render(Nat, context DebugFormat)`。即使内层的调试值也能通过父视图提供 `Formatter`，该层的精确匹配仍优先。若同一最佳层同时提供两个重载分别需要的精确值，调用须显式提供上下文来消歧。

选定唯一调用后，再根据实际接收者、已写实参及已经选中的上下文实参检查所选声明的前提。已写实参按源码顺序求值。 [调用前提](10-contracts.md#101-requires) · [调用与证据](14-ebnf.md#调用与证据)

## 7.7 赋值

局部 `var` 可用 `x = expression` 重新绑定。`c.field = expression` 更新实际接收者的普通类可变字段，目标字段的类型按该对象实例化。先求值接收者，再求值右侧，右侧正常完成才写入目标位置。若右侧抛错，求值过程中已完成的写入仍然可见。两类赋值都核对目标类型和实际调用前提。堆缓冲区通过受检函数操作。 [局部状态与快照](09-state-heap-snapshots.md)

## 7.8 while

`while (condition) { … }` 每轮先求值一次条件。条件为真时执行循环体，为假时自然退出。循环体可以是块或单条语句。未承诺终止的普通 `.lym` 函数可省略全部循环规格。 [语句与循环](14-ebnf.md#语句与循环)

循环规格写在条件与循环体之间。执行完循环体或通过 `continue` 回到循环头的路径称为**回边**。

| 子句 | 适用循环 | 检查时机 |
| --- | --- | --- |
| `#invariant { P }` | `while`、`for`，可写多条 | 首次进入循环头时成立，每条回边都须重新建立。 |
| `#decreases { measure }` | 仅 `while`，至多一条 | 度量为 `Nat`。每条回边的新值都须严格小于本轮开始时的值。 |
| `#exits { P }` | `while`、`for`，可写多条 | 自然退出和每个 `break` 都须满足，循环后可使用这些性质。 |

承诺终止的 `while` 须写出 `#decreases`，并保证条件与循环体中的计算终止。即使函数没有承诺终止，显式写出的下降量仍须通过检查。循环头的规格按该处的作用域解析，循环体内的同名绑定不会改变其含义。 [终止保证](08-effects-purity-termination.md#82-局部状态与循环) · [循环契约](10-contracts.md#105-循环)

以下片段来自[完整倒计数程序](../../tests/fixtures/language/verified-loop-countdown.lym)。`before` 保存本轮开始时的值，`Succ` 分支在更新两个变量后证明下降。条件为真排除了 `Zero` 分支。 [已检查循环](../implementation/checked-while.md)

```lym
while (countdownActive(remaining))
    #invariant { mirror == remaining }
    #invariant { remaining == mirror }
    #decreases { remaining }
{
    val before: Nat = remaining
    when (remaining) {
        case Zero => {
            check { False } by proof {
                @have(impossible, false == true) { @assumption() }
                when (impossible) {}
            }
        }
        case Succ(previous) => {
            remaining = previous
            mirror = previous
            check { Lt<remaining, before> } by proof { @exact(ltSucc(previous)) }
        }
    }
}
```

## 7.9 有限 for 与解构

`for (pattern in source) { … }` 只求值一次 `source`，按普通方法调用规则取得 `source.traversal()`。每取到一项，就按 `pattern` 绑定该项并执行循环体。遍历耗尽时自然退出。循环体可以是块或单条语句。 [语句与循环](14-ebnf.md#语句与循环)

元素模式可绑定名字、用 `_` 忽略元素，或按构造器、二元组解构。绑定只在循环体中可见，退出后恢复外层同名绑定。

**当前检查器的限制。** 效果函数中只接受单个名字、`_` 以及由这两种模式组成的一层二元组，例如 `for ((key, _) in entries)`。更复杂的模式可在循环体内用 [`when`](#74-when-表达式) 匹配。

### 可选绑定与作用域

在 `for (…)` 后可依次写 `progress`、`yield`、`done`，各至多一次，随后可写 [`#invariant` 和 `#exits`](#78-while)。用 `_` 省略任意绑定。同一作用域内的绑定名须互异。

| 子句 | 绑定的内容 | 可使用的位置 |
| --- | --- | --- |
| `progress (count, position)` | 取项前已交付的项数 `count: Nat` 和当前游标的规格状态 `position` | `#invariant`、循环体、自然耗尽时的 `#exits` 证明 |
| `yield (next, step)` | 本次交付后的规格状态 `next` 和本次交付的证据 `step` | 取得元素后的循环体 |
| `done (finished)` | 本次遍历自然耗尽的证据 `finished` | 仅自然耗尽时的 `#exits` 证明 |

`count` 从零开始，每条回边递增一次。`position` 的意义由遍历决定，可以与计数不同。命名当前位置或下一位置需要遍历提供可执行的游标模型。逐项和完成证据来自遍历的公开规格或本次取项的受检结果。 [有限遍历与证据绑定](../stdlib/checked-for.md)

对 [带度量的下标遍历](../stdlib/checked-for.md#带度量的下标遍历)，`source.traversal()` 返回 `RankedTraversal<V>`。元素模式限一个名字或 `_`。可选的 `progress (_, p)` 绑定本轮初始游标，`yield (q, live)` 绑定后继和守卫为真的证据。此形式不另绑定交付数或 `done`。循环头可用 `p` 表达堆不变式与 `#exits` 命题，出口命题使用实际退出游标。当前位置是不可赋值的绑定。即使外层有同名的可变局部量，循环体和它的 `finally` 也只看到本轮的位置。循环之后只保留已证明的结论，外层同名绑定重新可见。

下例用列表遍历的当前位置表达计数不变式，`second` 使用[局部二元组解构](#72-块表达式)。

```lym
import lym.program.iteration.*

fun countItems(xs: List<Nat>): Nat {
    var count: Nat = Nat.Zero
    for (_ in xs) progress (_, position)
        #invariant { count == position }
    {
        count = Nat.Succ(position)
    }
    return count
}

fun second(): Int {
    val (_, right) = (1, 3)
    return right
}
```

### 按元素取值与回调遍历

普通函数可用 `for` 按需消费 `Iterator`。模块可以为自己的类型声明遍历方法。Prelude 为列表、文本和半开区间提供 `TraversalWithLaws`。列表和文本的游标携带当前位置及剩余列表，`NatRange` 和 `SizeRange` 分别使用 `Nat` 和 `Size` 游标。

对取项式遍历，从初始游标开始，每次取项调用一次 `next(cursor)`。`PullResult.end` 表示本次遍历自然耗尽，`PullResult.item(value, nextCursor)` 交付元素并提供后继游标。带逐项规格的 `SpecifiedPull` 提供同样的两个结果，也携带相应证明。循环体正常执行到末尾或执行 `continue` 后，从该后继游标继续取项。`break`、`return` 和异常沿各自的控制路径退出。

`next` 可以执行效果，它的接收者、前提和退出沿用普通调用规则。Prelude 的 `EffectTraversalView` 显式提供初始运行游标和游标的纯全模型。选中的 `next` 必须返回以该视图的 `positions.model` 和该次取项的游标索引的 `SpecifiedPull`。 [效果遍历视图](../stdlib/checked-for.md#带规格的接口与可见性)

命名 `progress` 的位置时，在取项前对当前游标求一次模型。命名 `yield` 的下一位置时，在实际交付分支对后继游标求一次同一模型。证明直接使用绑定的值及其与模型项的等式。省略对应位置绑定时，证明用符号模型项，无需为该位置执行模型。

容器主动调用用户代码时，使用显式接收函数实参的库接口。例如，树可以提供 `visitInOrder(visitor)` 来递归访问节点。传入的函数遵循普通调用规则。需要提前停止时，库接口可以约定由回调返回值决定继续或停止。

### 遍历的终止性

要求终止的 `for` 须证明每次可达的取项都会结束，并证明整个循环会结束。终止、成员、顺序和耗尽事实都对应本次选中的遍历及其交付项，供编译期使用。

- 普通 `for` 可使用 `Traversal` 或 `TraversalWithLaws` 提供的有限性证据，也可用 `it.take(limit)` 限制交付项数。可访问性从实际初始游标开始，每条回边使用本次取项交付的后继游标。 [遍历的有限性证据](../stdlib/checked-for.md#取项与有限性)
- 对 `RankedTraversal`，在实际游标上检查 `rank` 给出的自然数度量。每轮守卫为真时，用 `descends` 提供的证据证明真实后继上的度量严格下降。
- 对 `EffectTraversalView`，可在循环前用 `ghost val` 提供 `AccessibilityTree<C, successor, view.positions.initial>`。每次交付的 `SpecifiedPull.item` 提供实际后继的 `successor` 证据，供循环体执行到末尾和 `continue` 时使用。 [效果视图的有限性](../stdlib/checked-for.md#带规格的接口与可见性)

用户库可以用普通类型和函数定义扫描的单步操作、预算和续点，并将这些操作用于 `next(cursor)`。带预算的接口显式约定计量单位，需要续扫时返回实际续点。对原始输入的覆盖性质由本次选中的遍历视图给出。 [取项与有限性](../stdlib/checked-for.md#取项与有限性)

## 7.10 循环局部跳转

`for` 和 `while` 可以相互嵌套，也可放在块、`if` 和 `when` 分支中。每层独立检查初始状态和回边。`continue` 和 `break` 都跳过本轮剩余语句，只作用于最近一层循环。内层退出后，外层取得该路径上的局部值、堆和退出事实。 [嵌套语义](../implementation/checked-while.md)

| 路径 | 下一步 | 需证明的循环性质 |
| --- | --- | --- |
| 循环体执行到末尾或 `continue` | `while` 重新求值条件，`for` 从后继游标继续取项 | 保持不变式。若有下降量，还须严格下降。 |
| 条件为假或遍历耗尽 | 自然退出，执行循环后的代码 | 使用退出时的不变式和条件为假或遍历完成的事实证明各条 `#exits`。 |
| `break` | 直接退出本层循环，即使下降量为零也可退出 | 用该路径已建立的事实证明各条 `#exits`。 |

只有自然出口时，循环后可直接使用自然退出的事实。存在 `break` 时，用 `#exits { P }` 声明各出口共有的性质。普通取项式 `for` 的命题 `P` 使用循环外的词法作用域。带度量的遍历还可引用上述当前位置。子句附带的 `by proof { … }` 只证明自然出口，此时可用 [`progress` 和 `done` 的绑定](#可选绑定与作用域)。 [退出证明](../implementation/checked-while.md#回边与局部退出)

跳转经过 [`finally`](#712-throw-与-trycatch) 时，按清理完成后实际恢复的路径和状态检查相应义务。若要求终止，还须证明清理完成。

## 7.11 循环内的函数返回

`return value` 可以位于任意一层循环的语句块或控制流分支中。返回表达式按该分支精化后的函数返回类型检查，只求值一次。返回路径经过必要的 `finally` 清理后退出词法上所属的函数，跳过各层循环的剩余语句和循环出口的 `#exits` 检查。

普通 `#ensures` 在各个实际返回路径用该路径的事实证明，包括自然完成后返回的路径。显式 `#ensures { ... } by proof { ... }` 仍可对整函数的实际结果证明。函数调用方依据受检接口使用该后置条件。 [函数出口](../implementation/checked-while.md)

有状态函数在有限区间中可以写入对象并更新多个局部变量。具名全函数还可以在源码定理中直接使用包含循环的函数返回值。 [任意初值的四个返回等式](../../tests/fixtures/program-contracts/surface/PrivateRange.lym)

## 7.12 throw 与 try/catch

```lym
class DecodeFailure(val value: Bool) : Exception("invalid input")

fun decode(flag: Bool): Bool #throws DecodeFailure =
    if (flag) true else throw DecodeFailure(flag)

fun main(): Bool = try { decode(false) } catch {
    case failure: DecodeFailure => failure.value
}
```

`throw expression` 先求值一个 `Exception` 实例，再携带该对象离开当前正常路径。可能抛出的调用在成功时交付成功值，在失败时自动传播实际错误。调用按严格顺序求值，实参失败会跳过右侧实参与本次调用。

`try` 保护块内的计算。`catch` 按书写顺序选中第一个匹配的分支，可使用类型绑定 `case failure: E`、整体绑定和 `_`。类型绑定须为 `Exception` 或其子类，处理器的匹配范围可以重叠。部分覆盖的异常会继续向外围传播，处理器自身抛出的异常也交给外围处理。成功的保护块与恢复分支共享结果类型。 [异常类型与命名约定](08-effects-purity-termination.md#83-错误类型与调用)

`finally { ... }` 可以接在保护块或整组处理器之后。正常离开、异常传播、`return`、`break` 和 `continue` 都先在该路径到达的状态执行一次清理。待返回的值或待传播的异常在进入清理前求值。清理正常结束后，原出口带着清理后的状态继续。清理自身发起的跳转或异常优先。

没有外部预期类型时，保护块和处理器中能产生值的路径在各自的作用域中参与共同推断。例如，保护块末尾的 `0` 和处理器返回的 `Nat` 值共同得到 `Nat`。数字、列表和二元组沿用同组字面量约束，已经定型的值保留其类型。

`case failure: Parent` 可以接收子类异常，并将同一个引用绑定为 `Parent` 视图。在处理器中直接重抛该绑定或其局部别名，传播原子类对象及当时的堆状态。逸出的原载荷类型仍须满足函数的 `#throws` 声明。

`#throws Parent` 可以通过共享父类视图接收具有受检动态视图的子类载荷，保留原对象的分配身份。对于 `Parent` 载荷，形如 `case failure: Child` 的处理器使用堆中的受检动态视图识别符合动态转换规则的子类。匹配后，绑定指向原对象的 `Child` 视图。匹配失败时原载荷继续交给后续处理器。 [受检对象动态视图](09-state-heap-snapshots.md)

处理器接收失败时仍可见的外层变量状态。失败前完成的赋值生效，右侧求值失败的赋值保留原值。保护块的局部名字随作用域结束。`return`、`break` 和 `continue` 仍转到各自的词法目标。异常离开循环时不经过该循环的回边或局部出口，循环内部捕获后继续迭代仍需要回边证书。 [异常降低](../implementation/checked-exceptions.md)
