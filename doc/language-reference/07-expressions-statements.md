# 7. 表达式与语句

## 日常比较与布尔值

普通值表达式中的 `==` 返回 `Bool`。编译器先查找类型匹配的词法 `context` 比较函数 `A -> A -> Bool`，再查找可见的 `operator("==", infix)`。匹配多个词法比较函数时报告歧义。自然数、整数、文本和布尔值比较分别从 `lym.math.nat.compare`、`lym.math.int`、`lym.text` 和 `lym.logic.bool` 导入。`Char` 比较也从 `lym.text` 导入，`UInt16` 比较从 `lym.core` 导入。 [数系](../stdlib/numbers.md)

`!=` 对值相等结果取布尔否定。布尔 `&&`、`||` 按短路分支检查，右侧可使用左侧分支提供的等式证据；`!` 计算布尔否定。例如 `0 < xs.size && xs[0] == xs[0]` 的右侧索引须由实际左侧条件取得边界证明。

在 `#requires`、`#ensures`、`check`、不变式、定理命题及期望 `Prop` 的位置，`==` 表示核心 identity equality。逻辑连接词可以组合命题，布尔条件按 `condition == true` 解释。在要求可执行的前提和对应局部证据中，纯布尔操作数可直接用 `&&`、`||` 和 `!` 组成一个布尔条件。函数类型和依赖 `Pi` 的定义域、值域也属于类型或命题位置。Lambda 先按调用者提供的函数类型检查，再从已完成的核心项推断结果。

显式预期类型先决定表达式模式：`Prop` 请求命题，其余预期类型请求值；不会为选择模式而试探逻辑操作数。没有预期类型时，逻辑操作数中已知的命题类型可确定命题组合，否则使用布尔运算。布尔数据不是命题证明；`fun proposition(): Prop = false` 定义了一个命题，并不能证明它。

命题中若等式一侧已确定为 Bool 等值类型，另一侧也按该值类型检查。例如 `result == (n == 0)` 中的 Bool 结果使右侧成为可计算比较。两侧都是无其他类型约束的嵌套等式时，它们作为 Prop 对象比较；要比较两个布尔判定结果，可以先分别绑定为 Bool 局部值。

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

日常十进制数字按期望 `Nat` 或 `Int` 类型解释；无约束时默认为 `Int`，`Nat` 不接受负数。列表字面量展开为普通源码构造器，元素类型可来自标注、参数或返回类型。

定宽整数的类型标注、参数或运算的另一侧可以约束字面量类型。导入 `lym.core.*` 后，`fun step(x: Int32): Int32 = x + 1` 中的 `1` 使用 32 位表示。超出目标范围的字面量在检查时报告，已定型的值使用显式转换。普通定宽运算同宽回绕，显式受检接口处理溢出。 [核心定宽整数](../stdlib/numbers.md#核心定宽整数)

没有外部预期类型时，先用同组元素中已知的普通类型约束数字与空列表，再应用数字默认类型。例如 `n: Nat` 使 `[1, n]` 与 `[n, 1]` 都具有 `List<Nat>`；只有数字的 `[1, 2]` 默认为 `List<Int>`。结构相同的嵌套列表和二元字面量逐层收集约束，所以 `[[[]], [[1, n]]]` 可推断为 `List<List<List<Nat>>>`，`[(1, n), (n, 1)]` 可推断为 `List<Pair<Nat, Nat>>`。每个元素仍按所得类型检查，不在已定型的 `Int` 和 `Nat` 值之间隐式转换。

局部初始化器的推断适用于纯函数和效果函数，也用于解构的右侧。调用的其他实参可以为字面量提供类型约束。类型推断不执行这些实参，实际求值仍按源码顺序进行。

`[]`、`[[], []]` 等完全没有元素类型信息的表达式必须提供类型；lambda 参数和泛型调用按各自的预期类型与约束规则检查。二元组类型使用源码 `Pair<A, B>`，二元字面量与解构都检查实际字段类型。

字符字面量只包含一个 UTF-16 码元，可用 `\uXXXX` 表达代理码元。字符串支持转义和连续码元。字符串字面量产生 `String`，字符字面量产生 `Char`。 [基本类型](06-types-and-propositions.md#62-基本类型) · [日常 elaboration](../implementation/daily-elaboration.md)

## 7.2 块表达式

```lym
import lym.math.nat.plus

fun sum(): Nat = {
    val x: Nat = 1
    val y: Nat = 2
    x + y
}
```

块的最后一个表达式可以作为块值。

函数体中也可以显式 `return`。checked 纯 `.lym` 支持函数控制流的嵌套块和 if/when 分支内提前返回；未返回的分支继续执行后面的语句。每条路径都必须满足函数返回类型。局部值初始化、调用实参和 lambda 中的非局部 return 当前明确拒绝。

构造器解构可写成 `val Packet(length, values) = readPacket()`。右侧按严格规则求值一次，绑定只在块的剩余部分可见。依赖字段的类型引用本次匹配实际得到的前序字段。模式必须覆盖当前类型的全部可达构造器，重复绑定和访问未公开字段会拒绝，`_` 可略过字段。

二元组解构 `val (left, right) = pair()` 在纯函数和效果函数中都按实际 `Pair` 的字段顺序绑定。右侧调用求值一次，之后才引入新名字。`_` 省略对应字段的投影。即使写成 `val (_, _) = pair()`，右侧的求值和效果仍然发生。

## 7.3 if 表达式

```lym
import lym.math.nat.order.natGreaterEqual

fun maxOf(a: Nat, b: Nat): Nat = if (a >= b) a else b
```

else 可以省略，省略时另一分支为空，结果为 `Unit`。例如：

```lym
fun identity(flag: Bool): Bool {
    if (flag) { return true }
    check { flag == false }
    return flag
}
```

checked 路径使用 Bool 消去器检查两条路径，并保留符号条件的细化；分支后续代码保留外层词法绑定。即使条件是常量，另一分支也必须通过检查。分支局部值不会自动暴露到后续代码，丢弃纯表达式的结果也不能跳过其类型或调用前提检查。完整范围与证明示例见 [纯函数契约检查](../implementation/function-contracts.md)。

当 `predicate(x)` 返回 Bool 时，`if (predicate(x))` 的两个分支分别取得条件等于 `true` 或 `false` 的证据。证据可用于 `check`、proof 和 `#requires`，也可以沿提前退出后仍可达的路径使用。类型推断同样在各自的分支上下文中进行。

以下用注释标注分支内可用的事实。

```text
if (cond) {
    // cond == true
} else {
    // cond == false
}
```

当条件本身是命题 `P` 时，`if (P)` 运行已解析的可执行判定。两个分支分别得到 `P` 和 `Not<P>`，例如 `if (listInBounds(xs, i))` 的成功分支可以直接调用 `xs[i]`。缺少判定时在条件处报错。Bool 条件与数学关系的连接使用已核验的反射定理。需要显式控制判定算法时可以匹配相应的 `Decidable` 值。 [判定查找与前提](10-contracts.md#101-requires)

`if` 和 `while` 的 `a != b` 条件表示 `Not<a == b>`。可用否定命题自身的词法判定，也可由当前可见的等式判定和实际操作数构造。条件成立时取得不等证据，条件不成立时取得该命题的否定。

## 7.4 when 表达式

`when` 针对一个 subject 做模式匹配。每个分支写成 `case Pattern => Expr`，`->` 用于函数类型和 lambda。

```lym
import lym.collections.*

fun valueOrDefault(value: Option<Bool>, fallback: Bool): Bool = when (value) {
    case Option.none => fallback
    case Option.some(item) => item
}
```

字段中可继续使用构造子、普通变量、`_` 或 `name : Pattern` 整体别名。普通无守卫匹配的显式分支须互斥，唯一末尾 `case _` 覆盖剩余输入。带守卫的匹配按顺序尝试，守卫为假则继续；覆盖检查也包含守卫失败的路径。值分支还可用 `|` 书写备选模式。 [匹配与结构递归](13-formal-declarations.md#136-匹配与结构递归)

没有外部预期类型时，在每个模式分支的实际作用域中综合普通共同结果类型。下面的局部值不需要 `: Bool`，把返回 `flag` 的分支放在前面也能检查：

```lym
import lym.collections.*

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

块尾也参与相同约束，块内声明先在分支的实际作用域中检查。例如 `Option<Nat>` 的有值分支返回 `{ val copy = value; (copy, 0) }`、无值分支返回 `(0, Nat.Zero)` 时，共同结果为 `Pair<Nat, Nat>`。局部变量、解构及嵌套块按原规则检查，错误声明或 `check` 不会因为只看块尾而被跳过。局部声明本身已经确定的类型不被其他分支反向改写。

内层 `if` 和 `when` 的结果叶也参与外层共同约束。一个分支返回 `if (flag) 0 else 1`，另一个分支返回 `Nat.Zero` 时，前两个数字字面量接受 `Nat` 预期类型。每层条件和模式先建立自己的分支作用域。

共同结果不能泄漏分支局部类型身份。需要依赖返回族或没有足够预期类型的 lambda 时仍须提供返回类型、局部注解或调用处函数类型；这不包含自动猜测一般依赖 motive。

零字段嵌套构造子写括号，如 `Option.none()`。保留布尔字面量 `true`、`false` 在任意模式层级都表示 Bool 构造子，也接受 `true()`、`false()`；它们不会变成绑定变量。普通裸标识符才表示绑定，`_` 不产生源码名字。

固定索引仍沿用通用消去与转换证书。例如下面的入口只需写非空分支，但省略空分支的理由必须由 kernel 检查：

```lym
import lym.collections.*
universe u

fun <A: Type u, n: Nat> first(xs: Vec<A, Nat.Succ(n)>): A = when (xs) {
    case Vec.cons(head, tail) => head
}
```

不能把规划器没有解出约束当作不可达证明。`@arithmetic`、`@smt` 仍没有 checked 证书路径，不能用它们完成分支证明，见 [证明语言](11-proof-language.md)。

### 显式返回族

当返回类型依赖被匹配值时，可写 `motive`，用归纳族的索引和被匹配值表达返回类型。

```lym
fun eval(tag: Tag, expression: Expr<tag>): Value<tag> =
    when (expression) motive (index, _) { Value<index> } {
        case Expr.number(value) => value
        case Expr.flag(value) => value
    }
```

绑定项按归纳族的索引顺序排列，最后一项绑定被匹配值。类型来自已检查的归纳族，统一参数沿用被匹配值的类型。可用 `_` 忽略任意一项。绑定名的作用域限于 `motive` 的类型表达式。无索引类型只需要最后一项。

整个表达式的类型使用实际索引和值实例化返回族。每个分支使用该构造器的索引和值实例化。固定索引、嵌套模式及可达性证明复用普通值 `when` 的分支计划。计算得到的被匹配值只执行一次。 [跨模块表达式求值](../../examples/modules/dependent-motive/src/interpreter/Evaluate.lym)

省略注解时，已知预期类型可通过绑定身份抽象被匹配值及彼此独立的局部索引。固定、复合或已受统一参数约束的索引沿普通分支的等式与转换处理。没有预期类型时，可综合普通共同结果类型。需要依赖返回族且无法推出时，需写明返回族。

显式返回族适用于续延期望该值类型的表达式位置。续延将分支包装为异常或循环状态出口时，检查器不会自动将返回族提升为出口类型。

## 7.5 lambda

```lym
import lym.math.nat.operators.*

val inc = { x: Nat -> x + 1 }
```

### 代码名与闭包实例

同一处 lambda 可以执行多次。每次创建闭包时，它的句柄关联这段代码和当次捕获的环境。传参、赋值、存入字段或从字段读回都会保留原闭包。若捕获的是对象引用，各副本调用时都访问同一对象。例如，工厂的两次调用分别捕获左、右单元。把左回调复制到另一个字段后，更新左单元会同时改变从两个字段调用它的读数，右回调仍读右单元。 [字段复制的源码用例](../../examples/modules/hybrid-computation/open-client/surface/Aliases.lym)

上例先从左右单元读出 11 和 29。把左单元写为 47 后，从原字段和复制字段都读出 47，从右字段仍读出 29。普通源码可以依赖这种调用行为和捕获的共享关系。实例句柄的表示、具体编号与不可观察的分配顺序由实现决定。直接比较两个句柄是否指向同一实例，留待有具体需求时裁决。[工厂与跨模块执行](../../examples/modules/hybrid-computation/open-client/README.md)

受检代码由模块和声明的全限定名定位，重载另带声明签名。匿名 lambda 由编译器按所属声明和声明内的局部序号命名，例如 `A.makeCallback::<lambda 1>`。同一发布工件在另一进程恢复时，必须定位到同一段受检代码。编辑源码并重新发布后，私有 lambda 可以重新编号。两个模块可以各自使用局部序号 0。

### lambda 的类型推断

checked 源码中，lambda 会把预期函数类型的返回部分传给函数体；依赖参数按实际 binder 替换，透明函数类型别名也可展开。因此构造器可从 lambda 的预期结果推断参数：

```lym
import lym.logic.*
universe u

public theorem pack<A: Sort u>(P: A -> Prop): (x: A) -> P(x) -> Exists<A, P> by proof {
    @exact({ value: A, evidence: P(value) -> Exists(value, evidence) })
}
```

预期函数类型可确定参数类型时，允许省略 lambda 参数标注，例如 导入 `lym.collections` 的列表映射与 `lym.math.nat.operators` 的加法后可写 `xs.map { item -> item + 1 }`。显式标注仍由 kernel 检查，预期结果不能覆盖错误标注或错误证明。函数类型作为 lambda 参数的标注时，要用括号包住完整类型，例如 `{ all: ((x: A) -> P(x)), x: A -> all(x) }`。

裸箭头 lambda 每次调用都可以分配私有对象并在有限循环中更新它们。它可以投影捕获对象的 `val` 字段，读写可变字段时则要求对象由本次调用分配。返回值和返回的闭包都检查新引用是否逃逸。对在私有堆中归约的有限 `for`，已有实现按遍历的有限证据顺序传递各轮的实际回复、字段写入和局部变量。对于具名 `#total #transparent` 函数，半开区间的上下界可以是参数。循环体可以修改私有对象和局部变量，并以 `continue`、`break` 或函数级 `return` 离开本轮。循环后的读取使用实际退出时的堆。匿名闭包内的提前退出、显式不变量和有测度的私有堆 `while` 仍各自需要相应的循环证据。 · [局部状态与循环](08-effects-purity-termination.md#82-局部状态与循环)

依赖 lambda 在核心中出现，表层可通过 proof 或 theorem 暴露：

```lym
private theorem idEq<A>(): ((x: A) -> x == x) by proof {
    @intro(x)
    @exact(refl)
}
```

## 7.6 调用

`f(x, y)` 按源码顺序求值并传递实参。引用实参传递本次实际得到的引用，调用方与被调方可通过它访问同一对象。接收者调用由作用域内的源码函数解析。`x[i]` 调用 `x.get(i)`，`x[i] = value` 调用 `x.set(i, value)`。标准 `List`、`String` 和 `Array` 接受 `Size` 下标。`x.getOrNone(i)` 用 `Option` 表达越界。 [当前标准索引接口](../stdlib/conditionals-and-indexing.md#标准索引接口)

`receiver().method(arg())` 先求接收者，`factory()(arg())` 先求被调函数值。若随后求 `arg()` 时抛错，处理器看到求接收者或函数值时已经写入的堆。若前一步已经抛错，这次执行就直接进入匹配的处理器。两步可有不同的异常类型，公开的 `#nothrow` 约束所有可能逸出函数的路径。

标准数组和列表的方括号访问使用可动态判定的范围前提。调用先复用针对本次实参的编译期证据。普通 `.lym` 调用缺少证据时，按源码顺序取得接收者、下标和写入值，再执行显式范围检查。检查通过才读取或写入，失败走前提声明的错误出口。`.lymx`、类型和证明中的调用须在编译时取得证据。 [调用前提](10-contracts.md#101-requires)

类型和命题中也可以继续读取调用结果的字段或调用其方法，例如 `Iff<parse(input).isOk() == true, Valid<input>>`。类型实参和 lambda 参数类型沿用同一调用规则。显式 universe 参数写作 `.{...}`。

直接调用全函数、定理、归纳构造器或类型族时，可以用 `name = expression` 传入具名实参。共同计算中的直接函数调用和普通类构造也支持具名实参。位置实参可写在具名实参之前。剩余参数可由已提供的实参类型和期望结果类型共同确定。无法确定的参数须显式给出，具名实参也须与已经确定的索引一致。

```lym
inductive class Box<n: Nat>(value: Bool)

fun index(n: Nat, boxed: Box<n>): Nat #total = n
fun example(boxed: Box<4>): Nat #total = index(boxed = boxed)
fun fromExpected(): Box<4> #total = Box(value = true)
```

具名应用在检查后是按原声明参数顺序构造的完整核心应用。参数名依据实际选中的声明解析。回调和接收者派发使用位置实参。

对重载调用，先按通常的接收者、已写实参和类型约束筛选及排序。在普通排序相同的候选中，再比较省略的 `context` 参数。显式给出的 `context` 值按普通实参检查。每个省略槽独立采用词法查找。 [Context 参数](13-formal-declarations.md#1381-context-参数)

一个重载需要的各个槽都有候选时，以它们实际使用的最外侧词法层作为该重载的层级。层级较内的重载优先。层级相同时，所有槽均为精确匹配的重载优于至少有一个槽使用父视图的重载。缺少任一必需候选的重载不可用。最佳优先级出现多个重载，或其中的上下文槽存在歧义时，编译器报告歧义。所有上下文重载都缺少候选时，可使用同等普通排序下无省略上下文的重载作为默认。上下文槽的数量、父视图的路径长度及声明和书写顺序均不参与排序。

例如 `render(Nat)` 是默认调用。外层仅提供 `Formatter` 时，选中 `render(Nat, context Formatter)`。内层再提供 `DebugFormat` 时，选中 `render(Nat, context DebugFormat)`。即使内层的调试值也能通过父视图提供 `Formatter`，该层的精确匹配仍优先。若同一最佳层同时提供两个重载分别需要的精确值，调用须显式提供上下文来消歧。

选定唯一调用后，再根据实际接收者、已写实参及已经选中的上下文实参检查所选声明的前提。已写实参按源码顺序求值。 [调用前提](10-contracts.md#101-requires)

调用可根据实参和结果预期类型推断泛型参数。例如下例从接收者推出 `item: Nat`。

```lym
import lym.collections.*
import lym.collections.filter.*
import lym.math.nat.operators.*

fun incrementLarge(xs: List<Nat>): List<Nat> =
    xs.map { item -> item + 1 }.filter { item -> item > 1 }
```

## 7.7 赋值

局部 `var` 可用 `x = expression` 重新绑定。`c.field = expression` 更新实际接收者的普通类可变字段，目标字段的类型按该对象实例化。先求值接收者，再求值右侧，右侧正常完成才写入目标位置。若右侧抛错，求值过程中已完成的写入仍然可见。两类赋值都核对目标类型和实际调用前提。堆缓冲区通过 checked 函数操作。 [局部状态与快照](09-state-heap-snapshots.md) ·  · [后续位置设计](../roadmap/value-reference-semantics.md#带类型的存储位置)

## 7.8 while

以下是完整倒计数程序中的循环片段。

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

普通 `.lym` 函数的 `while` 可以省略 `#decreases`。承诺 `#terminating` 的函数需要自然数下降量。写出 `#decreases { measure }` 时，每条回边都须证明严格下降。已声明的不变式须在初始化和每条回边成立。`#exits` 声明自然退出与 `break` 都须满足的性质。 [完整倒计数](../../examples/fixtures/verified-loop-countdown.lym) · [已检查循环](../implementation/checked-while.md)

## 7.9 有限 for 与解构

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

`for (pattern in source)` 求值一次接收者，然后按普通方法调用规则取得 `source.traversal()`。普通函数可消费 `Iterator`，按需接受交付项或耗尽结果。需要证明终止的函数可用 `Traversal` 携带与实际迭代器绑定的有限性证据，也可用 `it.take(limit)` 建立交付数上界。Prelude 为列表、文本和半开范围提供 `TraversalWithLaws`。列表和文本的游标携带当前位置及剩余列表，`NatRange` 和 `SizeRange` 分别使用 `Nat` 和 `Size` 游标。模块可以为自己的类型声明遍历方法。绑定采用构造器模式和二元组模式，循环退出后恢复外层同名绑定。

普通有状态函数在有限区间中可以写入对象并更新多个局部变量。`continue` 将这次写入后的状态交给下一项，`break` 将该点的局部值及堆交给循环后的代码，`return` 交付当时求得的函数结果。具名全函数还可以在源码定理中使用同一循环的原生返回值。[任意初值的四个返回等式](../../examples/modules/hybrid-computation/surface/PrivateRange.lym)

可选的 `progress (count, position)` 在循环不变式、循环体和自然耗尽的出口证明中绑定循环头的交付数及规格状态，`_` 省略对应绑定。`count` 是 `Nat`，首项之前为零。普通落尾和 `continue` 沿实际回边提交递增后的计数，并在实际下一状态检查不变式。逐项及自然完成的证据来自方法的公开规格。 [有限遍历与证据绑定](../stdlib/checked-for.md)

`for` 和 `while` 可直接相互嵌套，也可放在循环体的块、`if` 和 `when` 分支中。每层独立检查初始状态和回边。内层退出后，外层可使用内层写入的实际值和该出口提供的事实。 [嵌套语义](../implementation/checked-while.md)

### 按元素取值与回调遍历

普通 `for` 由所在函数按需取项。循环源求值一次，取得本次遍历及其初始游标。每次取项调用一次 `next(cursor)`。`PullResult.end` 表示本次遍历自然耗尽，`PullResult.item(value, nextCursor)` 交付元素并提供后继游标。带逐项规格的 `SpecifiedPull` 提供同样的两个结果，也携带相应证明。循环体正常落尾或执行 `continue` 后，从该后继游标继续取项。`break`、`return` 和异常沿各自的控制路径退出。

`next` 可以执行效果，它的接收者、前提和退出沿用普通调用规则。Prelude 的 `EffectTraversalView` 显式提供初始运行游标和游标的纯全模型。选中的 `next` 必须返回以该视图的 `positions.model` 和实际当前游标索引的 `SpecifiedPull`。 [效果遍历视图](../stdlib/checked-for.md#带规格的接口与可见性)

命名 `progress` 的位置时，在取项前对当前游标求一次模型。命名 `yield` 的下一位置时，在实际交付分支对后继游标求一次同一模型。证明直接使用绑定的值及其与模型项的等式。省略对应位置绑定时，证明用符号模型项，无需为该位置执行模型。`done` 只从本次自然耗尽的回复取得证明。`break` 使用该出口携带的实际状态和当时已建立的事实。

终止、成员、顺序和耗尽事实按需绑定到本次实际选中的遍历及其交付项，供编译期使用。要求终止的循环须证明每次可达的取项都会结束，并证明整个循环会结束。

`#terminating` 函数中的普通 `for` 可使用 `Traversal` 或 `TraversalWithLaws` 提供的有限性证据。可访问性从所选遍历的实际初始游标开始，每条回边以本次取项交付的后继游标为下一状态。`continue` 穿过 `finally` 时，须证明清理完成，并在恢复后将该后继和实际到达的局部值交给下一轮。自然耗尽和 `break` 都结束遍历。 [登记循环与有限性](../roadmap/v043/interfaces.md#类型化遍历)

对 `EffectTraversalView`，`#terminating` 函数可在循环前用 `ghost val` 提供 `AccessibilityTree<C, successor, view.positions.initial>`。取项仍须满足普通调用的终止规则。每次交付的 `SpecifiedPull.item` 提供实际后继的 `successor` 证据，供正常落尾和 `continue` 使用。 [效果视图的有限性](../stdlib/checked-for.md#带规格的接口与可见性)

容器主动调用用户代码时，使用显式接收函数实参的库接口。例如，树可以提供 `visitInOrder(visitor)` 来递归访问节点。传入的函数遵循普通调用规则。需要提前停止时，库接口可以约定由回调返回值决定继续或停止。

用户库可以用普通类型和函数定义扫描的单步操作、预算和续点，并将这些操作用于 `next(cursor)`。带预算的接口显式约定计量单位，需要续扫时返回实际续点。对原始输入的覆盖性质由本次选中的遍历视图给出。 [取项与有限性](../stdlib/checked-for.md#取项与有限性)

## 7.10 循环局部跳转

`continue` 转到最近一层循环的回边，跳过本次迭代的剩余语句。它需要与普通落尾相同的不变式保持证明。在 `for` 中，从本次交付携带的后继游标继续。带 `#decreases` 的 `while` 在此检查严格下降。

`break` 将实际状态交给最近一层循环后的代码。主动退出可以发生在下降量为零的状态。若循环可能 `break`，可写一条或多条 `#exits { P }` 向后续代码提供所有出口共有的事实。每个主动出口须证明当时的状态满足各条性质。自然出口也检查同一组性质，可在子句后写 `by proof { ... }`，其中可使用守卫为假或完整遍历后的不变式。`for` 的 `#exits` 使用循环外的词法作用域。 [退出证明](../implementation/checked-while.md)

## 7.11 循环内的函数返回

`return value` 可以位于任意一层循环的语句块或控制流分支中。它退出词法上所属的函数，跳过各层尚未执行的语句。表达式按分支精化后的函数返回类型检查，实际返回值求值一次。

普通 `#ensures` 在各个实际返回路径用该路径的事实证明，包括自然完成后返回的路径。显式 `#ensures { ... } by proof { ... }` 仍可对整函数的实际结果证明。函数调用方使用相同的 checked 后置条件。 [函数出口](../implementation/checked-while.md)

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
