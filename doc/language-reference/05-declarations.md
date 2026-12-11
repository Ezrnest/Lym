# 5. 声明

顶层声明受可见性、package 与源码作用域约束。所有函数和数学定义都进入同一 checked 路径。

## 5.1 类型与值

```lym
type Predicate(A: Type) = A -> Prop
val origin: Nat = Nat.Zero
```

`type` 是透明的类型/命题别名。顶层 `val` 是具名透明定义，必须有定义体。顶层和局部 `val` 都可以省略能够推断的类型标注。

带接收者的顶层 `val` 声明扩展属性。它需要显式结果类型，结果类型和定义体均可引用 `this`。

```lym
universe u

inductive class Box<A: Type u>(value: A): Type u
val <A: Type u> Box<A>.content: A = this.value
```

用 `box.content` 读取属性。读取先查找字段，再按作用域和接收者类型选择扩展属性，沿用接收者声明的导入与别名规则。每次读取求值接收者一次。扩展属性按 `total` 检查，读取可用在程序、类型、契约和证明中，并按其透明定义归约。

源类型的定义模块可为公开的归纳记录字段或只读扩展属性标注 `@coercion`。该声明将投影随源类型的公开接口发布。 [注解角色与转换规则](16-elaboration.md#1621-隐式参数与受控转换)

## 5.2 函数与契约

```lym
fun keep(flag: Bool): Bool
    #ensures { result == flag } by proof { @exact(refl) }
= flag
```

源码函数须提供可检查实现。`.lym` 中的修饰词公开函数保证，`.lymx` 函数按 `total` 检查。泛型、依赖参数、context、requires 与 ensures 都成为普通核心参数或证书。

同一包内的普通顶层函数可以同名，参数签名须各自可区分。直接调用根据实参类型和显式类型参数选出唯一声明，导入或用 `as` 改名时会带入可见的重载。整数字面量有多个可行类型时，可以先将它绑定到带类型的局部 `val`。同名函数作为独立函数值时需改用一个参数类型明确的转发函数。 [Kotlin/JVM 重载](../implementation/kotlin-library.md#运行布局与跨库调用)

顶层 `ghost fun` 隐含 `total`，将函数的使用限定在编译期。它可以返回 `Nat`、`Bool` 等数据，也可以声明成扩展函数。普通运行代码引用这类函数时，检查器报告诊断。 [编译期函数](18-erasure-semantics.md#ghost-fun)

返回类型描述成功值。普通 `.lym` 函数默认允许 `RuntimeException` 逸出，`#throws E` 或 `#throws { E, F }` 额外公开业务错误。在返回类型之后可写 `#nothrow` 或 `#nothrow by proof { ... }`，保证满足前提的调用没有语言级异常逸出。调用方按已检查的公开接口处理错误。一个声明只能写 `#throws` 或 `#nothrow` 中的一种。 [异常与终止性](08-effects-purity-termination.md)

```lym
import lym.collections.*
universe u

fun <A: Type u> chooseLeft(left: A, right: A): A = left
fun <A: Type> List<A>.keep(): List<A> = this
```

返回类型缺省为 `Unit`。后置条件使用 `result` 引用实际返回值。接收者是带 `this` 首参的普通函数。运算符声明为普通函数附加解析和解析后选择所需的元数据，数学含义仍来自 checked 定义。

运算符声明需写明符号和结合方式。内置符号使用语言固定的优先级，例如 `operator("+", infixl) fun combine(left: A, right: A): A`。自定义符号需提供优先级，例如 `operator("⋆", infixl, 70)`。调用函数时仍用声明中的普通函数名 `combine`。

函数和方法的内置契约写在签名之后。对象规格及具名契约的声明文法由统一设计页维护。 [现行语法](14-ebnf.md) · [具名规格设计](../roadmap/unified-contract-system.md#具名规格)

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

普通对象使用 `class Counter(val limit: Nat, var value: Nat)` 一类声明。构造器完整初始化所有字段并分配新身份，全为 `val` 的普通类也遵循这一规则。字段类型可依赖此前的稳定字段，可变字段的读写使用当前堆。后续的引用协议及记录更新写法见值与引用设计。 [对象字段与快照](09-state-heap-snapshots.md) · [值与引用声明设计](../roadmap/value-reference-semantics.md#值和引用)

## 5.4 定理与公理

```lym
theorem identity<A: Type>(x: A): x == x by proof { @exact(refl) }
```

`theorem` 需要最终核心证书。公理只能在显式 trusted package 中声明，并进入 trust summary；它不提供计算实现。

## 5.5 接口、对象与 context

`interface` 声明 `context val` 数据字段、方法和 `theorem` law，`object` 提供相应的 checked 实现。普通接口方法可声明 `#requires`、成功 `#ensures` 和错误上界。方法值携带同一实际接收者的前提证据参数和成功规格，调用方可显式传入前提证据并解包成功值。对象实现通过适配证书满足公开契约。具体方法形式见 [接口契约](../implementation/checked-interface-laws.md#带契约的方法值)。接口的 `theorem` law 字段必须公开，由对象提供 checked 证明。对象的 `theorem` 实现按成员可见性导出，接口投影继续提供接口承诺的证据。派生规律可写成参数为该接口值的普通 theorem。

context 参数是普通显式结构参数；`withContext` 与 `context val` 提供词法范围内的候选值，不进行全局 instance 搜索。成员选择和运算符解析必须有唯一、可检查的候选。

固定及符号层级接口均支持依赖前置字段的 law 和多个父接口。单父接口可通过 checked `parent` 字段访问。多条路径到达同一份祖先实现时，共享字段和 law 由同一记录提供。记录层级由实际字段的 Sort 决定，下限为普通 `Type`。 [接口访问](../implementation/interface-accessors.md) · [law 证据](../implementation/checked-interface-laws.md) · [context](13-formal-declarations.md#138-context-参数与-lexical-context)
