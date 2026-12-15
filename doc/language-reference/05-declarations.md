# 5. 声明

顶层声明受所在包、源文件作用域与[可见性](04-source-files-packages.md#43-可见性)约束。声明的词序见[语法骨架](14-ebnf.md#文件与顶层声明)。

| 声明 | 定义的内容 |
| --- | --- |
| [`type`、`val`](#51-类型与值) | 类型或命题的别名、具名值、只读扩展属性 |
| [`fun`](#52-函数与契约)、[`operator`](#运算符声明) | 可调用的定义及其契约、运算符语法 |
| [`inductive class`](#53-归纳数据) | 按构造子区分的值，可带递归字段或类型索引 |
| [`class`](09-state-heap-snapshots.md#对象字段与引用) | 具有独立身份的对象及其字段和方法 |
| [`theorem`、`axiom`](#54-定理与公理) | 有证明的命题、显式引入的公理 |
| [`interface`、`object`](#55-接口对象与-context) | 方法和规律的要求，以及给出实现和证明的具名实例 |

## 5.1 类型与值

`type` 声明透明的类型或命题别名。可推断的泛型参数用尖括号，显式传入的值参数用圆括号。两者同时出现时，先写泛型参数。

```lym
import lym.core.*

inductive class Tag: Type { case mark: Tag }

type Endo<A> = A -> A
type IsZero(n: Nat) = n == Nat.Zero
type At<A>(x: A) = Endo<A>
type Explicit(x: Tag) = At<Tag>(x)
type Inferred(x: Tag) = At(x)
```

`Endo<Tag>` 展开为 `Tag -> Tag`。`IsZero(n)` 是关于 `n` 的命题。给定 `x: Tag`，`At<Tag>(x)` 显式指定 `A`，`At(x)` 从 `x` 推断出 `A`，两者都展开为 `Tag -> Tag`。

顶层 `val` 必须有定义体，例如 `val origin: Nat = Nat.Zero`。普通顶层值不能声明泛型参数。顶层和局部 `val` 都可省略能够推断的类型标注。要让其他文件在证明中展开取值，须声明 [`#transparent`](04-source-files-packages.md#跨文件展开)。

数据初始化式通过纯程序检查时，普通程序可以直接读取顶层值。例如 `val bump: Nat -> Nat = { n: Nat -> Nat.Succ(n) }` 可以用作 `bump(2)`。使用 `#transparent` 只决定其他文件能否展开定义。类型、证明和依赖幽灵计算的数据只供静态使用。把这类数据再装入记录或另一个 `val`，也不能作为运行输入。顶层值不能直接执行有副作用的调用。

### 扩展属性

带接收者的顶层 `val` 声明只读扩展属性。属性名后可以写泛型参数。圆括号中必须恰有一个接收者 `this: T`。结果类型必须显式写出，结果类型和定义体均可引用 `this`。

```lym
universe u

inductive class Box<A: Type u>(value: A): Type u
val content<A: Type u>(this: Box<A>): A = this.value
```

用 `box.content` 读取属性。读取时只求值一次接收者，先查找接收者的字段和[只读计算属性](09-state-heap-snapshots.md#只读计算属性)，再按作用域和接收者类型选择扩展属性。扩展属性按 `#total` 检查，可用在程序、类型、契约和证明中，并按可见的透明定义归约。 [导入扩展](04-source-files-packages.md#导入扩展)

源类型的定义模块可为公开的归纳记录字段或只读扩展属性标注 `@coercion`。该声明将投影随源类型的公开接口发布。 [注解角色与转换规则](16-elaboration.md#1621-隐式参数与受控转换)

## 5.2 函数与契约

```lym
fun keep(flag: Bool): Bool
    #ensures { result == flag } by proof { @exact(refl) }
= flag
```

函数签名可包含[泛型参数与接收者](#泛型与接收者)、依赖参数和 `context` 参数。返回类型缺省为 `Unit`。函数体可写为 `= 表达式`、语句块或 `by proof { … }`，都须通过检查。

签名后的 `#requires` 约束本次调用，`#ensures` 约束正常出口。`result` 指实际返回值。上例的函数体直接返回 `flag`，故可用自反性证明返回保证。写法和适用位置见[函数规格](14-ebnf.md#函数与规格)与[契约](10-contracts.md)。

### 参数分组

函数可以连续声明多组值参数。每对括号对应一次应用。应用前一组得到接受下一组参数的函数，应用最后一组才执行函数体。

```lym
import lym.math.nat.plus

fun score(bonus: Nat)(win: Nat, loss: Nat)(won: Bool): Nat #total =
    bonus + (if (won) win else loss)

fun scores(): Pair<Nat, Nat> #total {
    val play = score(3)(10, 0)
    return (play(true), play(false))
}
```

`score(3)` 返回接受 `win` 和 `loss` 的函数。`score(3)(10, 0)` 返回 `Bool -> Nat`，保留已经给出的三个值。`scores()` 两次调用同一函数，得到 `(13, 3)`。

[依赖向量生成器](../../examples/program-contracts/dependent-generator/dependentgenerator/DependentGenerator.lym)把分组函数存入对象字段。调用 `following<A>(g)` 时只捕获 `g`，调用 `g.action(n)` 时才更新 `g.calls`。结果类型 `Vec<A, n>` 使用第二组的实参 `n`。

```lym source=../../examples/program-contracts/dependent-generator/dependentgenerator/DependentGenerator.lym
    g.action = following<A>(g)
    val result = g.action(n)
```

前组形参在后组的形参类型、结果类型和函数体中可见。各组形参名须互异。声明末尾的结果类型和契约属于最后一次应用，`result` 指该次应用的结果。 [分组调用](07-expressions-statements.md#分组调用) · [函数类型](06-types-and-propositions.md#64-函数类型)

前提可以引用各组的形参。普通分组全函数可声明多条前提和一条正常后置条件。普通程序函数也可把前提和正常后置条件写在末组之后。

| 声明位置 | 支持的前提 |
| --- | --- |
| `.lymx` 中的分组全函数 | [`#requires static`](10-contracts.md#分组全函数的静态前提) |
| `.lym` 中的分组 `#total` 函数 | 可混用 `#requires static` 和[允许运行判定的 `#requires`](10-contracts.md#分组全函数的运行判定) |
| `.lym` 中的普通顶层程序函数 | 可混用 `#requires static` 和 `#requires`。支持[连续调用或用局部 `val` 保存前几组](10-contracts.md#分组程序函数的契约) |

下列 `keep` 没有前提，保证对后两项实参的每种取值都成立。证明中可以直接使用这三项实参。

```lym
fun keep(a: Nat)(b: Nat, c: Nat): Nat #total
    #ensures { result == a } by proof { @exact(refl) } = a
```

分组程序函数的异常上界也属于最后一次应用。例如 `fun first(x: Nat)(y: Nat): Nat #throws Missing = x` 的 `first(x)` 返回 `fun(Nat): Nat #throws Missing`。调用者在传入 `y` 时才需要处理或声明 `Missing`。各组实参求值产生的异常另计。 [回调签名与异常上界](08-effects-purity-termination.md#回调签名与异常上界)

传齐前几组并保留其余组待用，称为部分应用。带契约的程序函数可以用局部 `val` 保存部分应用，再继续传参。要把它作为回调传递或返回，还须保留剩余分组和异常上界，并保证每次调用都能满足前提。 [部分应用作为程序回调](10-contracts.md#部分应用作为程序回调)

**当前检查器的限制。** 后续组只接受普通形参，不能引入 `ghost` 或 `context` 形参。全函数的后续组须非空。

带普通 `#requires` 的分组全函数要求各组都使用普通值形参，首组也不能有 `ghost` 或 `context` 形参。调用时暂不支持需要观察入口堆字段的前提。

分组 `ghost fun` 不接受前提和后置条件。分组程序函数不能单独声明 `#pure`，可在末组声明 `#terminating`、读写范围或异常后置条件。所有分组声明均不接受下降量、非逃逸子句或显式无异常证明。 [支持范围](capabilities.md#函数状态与契约)

### 重载与函数值

同一包内的普通顶层函数和扩展函数可以同名，计入接收者后的参数签名须各自可区分。直接调用根据实参类型和显式类型参数选出唯一声明，导入或用 `as` 改名时会带入可见的重载。整数字面量有多个可行类型时，可以先将它绑定到带类型的局部 `val`。同名函数作为独立函数值时需改用一个参数类型明确的转发函数。 [调用选择](07-expressions-statements.md#76-调用) · [Kotlin/JVM 重载](../implementation/kotlin-library.md#运行布局与跨库调用)

### 阶段与异常

顶层 `ghost fun` 隐含 `#total`，将函数的使用限定在编译期。它可以返回 `Nat`、`Bool` 等数据，也可以声明成扩展函数。普通运行代码引用这类函数时，检查器报告诊断。 [编译期函数](18-erasure-semantics.md#ghost-fun)

返回类型描述成功值。普通 `.lym` 函数默认允许 `RuntimeException` 逸出，`#throws E` 或 `#throws { E, F }` 额外公开业务错误。在返回类型之后写 `#nothrow`，保证满足前提后没有语言级异常逸出。显式证明的适用范围见[无异常保证](08-effects-purity-termination.md#84-无异常保证)。调用方按已检查的公开接口处理错误。一个声明只能写 `#throws` 或 `#nothrow` 中的一种。 [异常与终止性](08-effects-purity-termination.md)

### 泛型与接收者

泛型参数紧跟声明名，位于第一组值参数之前。`<A>` 是 `<A: Type>` 的简写。前面的参数在后续参数的类型中可见。

```lym
import lym.core.*
universe u

fun id<A>(x: A): A = x
fun chooseLeft<A: Type u>(left: A, right: A): A = left
fun keep<A>(this: List<A>): List<A> = this
fun choose(this: Bool, yes: Nat, no: Nat): Nat = if (this) yes else no
```

调用时可显式写出泛型实参，如 `id<Bool>(true)`，也可由检查器推断，如 `id(true)`。`chooseLeft` 的 `A` 可在不同的[宇宙层级](06-types-and-propositions.md#61-sort)实例化。泛型实参只用于实例化，每组圆括号对应一次[函数应用](#参数分组)。

扩展函数把接收者写成第一组的首个值参数 `this: T`。`this` 不能带 `ghost` 或 `context`。在[类方法](09-state-heap-snapshots.md#对象字段与引用)中，类已提供 `this`，不能再次声明。

| 接收者调用 | 普通调用 | 传给 `this` 的值 |
| --- | --- | --- |
| `xs.keep()` | `keep(xs)` | 列表 `xs` |
| `flag.choose(1, 2)` | `choose(flag, 1, 2)` | 布尔值 `flag` |

两种写法都只求值一次接收者，再按书写顺序求值其余实参。 [导入扩展](04-source-files-packages.md#导入扩展) · [调用与重载](07-expressions-statements.md#76-调用)

### 运算符声明

`operator` 可以标在顶层函数或[普通接口的方法签名或派生方法](13-formal-declarations.md#运算符的上下文参数)上。声明后仍可按函数名或成员名调用。前缀取右边的一个操作数，后缀取左边的一个操作数，中缀取左右各一个操作数。

| 位置 | 声明示例 | 写法 |
| --- | --- | --- |
| 前缀 `prefix` | `operator("advance", prefix, 80)` | `advance n` |
| 后缀 `postfix` | `operator("!", postfix, 90)` | `n!` |
| 中缀 `infix`、`infixl`、`infixr` | `operator("gcd", infixl, 60)`、`operator("**", infixr, 85)` | `a gcd b`、`a ** b` |

自定义[符号](03-lexical-conventions.md#复合符号)或[单词](03-lexical-conventions.md#单词运算符)须显式指定位置、结合方式和优先级。优先级为 0 至 2147483646 的整数。声明在同一文件中可写在使用处之后。前缀和后缀可分别指定优先级，例如内置前缀 `!` 的优先级是 40，表中的自定义后缀 `!` 是 90。中缀和后缀不能同名。跨文件时也须满足[导入的语法一致性](04-source-files-packages.md#导入自定义运算符)。[声明和冲突测试](../../src/frontend/src/test/kotlin/lymc/frontend/OperatorMetadataTest.kt)

内置运算符不允许重新指定优先级。显式写出的结合方式须与内置定义匹配，如 `operator("+", infixl)`。省略时，按除 `context` 之外的值形参数量选择内置语法。例如 `operator("-") fun neg(x: A): A` 表示前缀取负，`operator("-") fun sub(x: A, y: A): A` 表示中缀减法。

顺序比较可直接声明为[返回 `Prop` 的关系](13-formal-declarations.md#关系运算符与判定)。声明 `==` 或返回 `Bool` 的顺序比较时，须用顶层函数[证明布尔结果与命题的等价关系](13-formal-declarations.md#比较运算符的反射证明)。`!=` 由 `==` 取否定得到，不能单独声明。

例如，Prelude 为自然数加法提供了下列定义。表达式的分组由[运算符优先级与结合性](07-expressions-statements.md#运算符优先级与结合性)决定，选用的函数由[参数类型和可见候选](13-formal-declarations.md#139-operator)决定。

```lym source=../../prelude/lym/math/nat/Arithmetic.lymx
public operator("+", infixl) fun plus(left: Nat, right: Nat): Nat #transparent = when (left) {
    case Zero => right
    case Succ(previous) => Succ(plus(previous, right))
}
```

## 5.3 归纳数据

```lym
inductive class Tree<A: Type>: Type {
    case leaf(value: A): Tree<A>
    case branch(left: Tree<A>, right: Tree<A>): Tree<A>
}
```

构造器、参数、索引与依赖字段必须通过通用归纳检查。匹配与结构递归降低为该类型的消去器，见 [类型](06-types-and-propositions.md) 与 [形式化声明](13-formal-declarations.md)。

普通非递归单构造器数据的字段可通过接收者访问。字段可写在主构造器中，也可在 `Packet` 的显式 `case make(...)` 中声明，调用时写 `Packet.make(...)`。显式构造器沿用类型的全部统一参数，字段写在值参数列表中。依赖字段的类型使用同一接收者的前置字段。例如 `packet.values` 的类型可为 `Vec<Nat, packet.length>`。构造字段在值建立后固定，更新记录时可用相容的字段值构造新值。字段若保存引用，仍可通过该引用操作实际对象。

例如 `public inductive class String(units: List<Char>): Type` 声明了构造器 `String(units)` 和可通过 `value.units` 访问的字段。`String(units).units` 按构造器的计算规则归约为 `units`。

字段沿用构造器的可见性，也可声明更窄的 `private` 或 `internal`。可见字段的类型须能在同一可见性下表达。显式调用单构造器记录的 `Type.rec` 需要能访问全部字段。字段访问按接收者类型查找。构造器、`Type.rec` 和显式限定声明沿用普通名字解析。同名扩展函数仍由调用语法选择，字段仍按构造器位置保留实际的值和类型依赖。

普通对象使用 `class Counter(val limit: Nat, var value: Nat)` 一类声明。构造器完整初始化所有字段并分配新身份，全为 `val` 的普通类也遵循这一规则。字段类型可依赖前序稳定字段，可变字段的读写使用当前堆。 [对象字段与快照](09-state-heap-snapshots.md)

## 5.4 定理与公理

```lym
theorem identity<A: Type>(x: A): x == x by proof { @exact(refl) }
```

`theorem` 的结论须为命题，证明须通过内核核验。没有值形参时，顶层、接口及对象的定理都可以省略形参列表的 `()`。`axiom` 只能在显式的 `trusted package` 中声明，跨模块使用须显式导入。公理会计入[信任摘要](19-diagnostics-trust-build.md#192-trust-summary)，不提供计算实现。

## 5.5 接口、对象与 context

普通 `interface` 可以声明父记录、方法、值和定理。多个父记录逐个用 `as` 命名，后者可以依赖前者。无实现的方法、值和定理构成记录字段，后续字段的类型与命题可以引用前面的字段。`context val` 还为后续字段提供词法候选。方法字段按全函数签名检查，不声明前提、后置条件、效果或特殊形参。定理字段声明命题，不带 `context` 参数。

有实现的 `fun`、`val` 和有证明的 `theorem` 是[派生成员](13-formal-declarations.md#派生成员)。它们使用完整的接口值，在接口定义处检查一次。`instance val` 和 `instance fun` 还可为该接口值提供自动构造规则。

继承的成员可以直接按名字使用。例如，`Monoid` 继承 `Semigroup` 后，接口内可直接写 `op(x, y)`，接口外可写 `m.op(x, y)`。需要整个父记录时，单个未命名的父记录用 `super` 或 `m.super`，具名父记录用角色名。 [继承成员与父记录](13-formal-declarations.md#继承成员与父记录)

命名 `object` 须指定一个具体的接口类型，为每个记录字段提供相应的实现或受检证明。记录层级由实际字段的 `Sort` 决定，下限为 `Type`。 [接口与定理字段](13-formal-declarations.md)

`context` 参数和词法上下文提供编译期的局部实例选择。`withContext` 可在块内增加候选。成员选择和运算符解析须确定唯一候选。 [上下文参数](13-formal-declarations.md#138-context-参数与-lexical-context)
