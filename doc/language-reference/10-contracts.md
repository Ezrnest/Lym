# 10. 函数契约与循环义务

普通函数和全函数都须满足已声明的契约。调用者负责满足前提，函数实现负责在每条适用的执行路径上履行保证。下表按检查发生的位置列出常用子句。 [表层语法](14-ebnf.md#函数与规格) · [共同执行规则](02-language-layers.md#共同执行规则)

| 检查位置 | 子句 | 检查内容 |
| --- | --- | --- |
| 进入函数体之前 | [`#requires`、`#requires static`](#101-requires) | 本次调用的实参和入口状态满足前提 |
| 执行过程中 | [`#reads`、`#modifies`](08-effects-purity-termination.md#87-对象字段的读写范围)、[`#noescape`](08-effects-purity-termination.md#89-非逃逸契约) | 每次读写在许可范围内，受保护的对象不被发布 |
| 正常返回 | [`#ensures`](#102-ensures) | 返回值 `result` 和正常退出状态满足命题 |
| 异常逸出函数体 | [`#ensures throws`](#106-异常路径) | 异常对象 `error` 和异常退出状态满足命题 |
| 递归调用和循环 | [`#decreases`](#104-递归)、[`#invariant`、`#exits`](#105-循环) | 按相应控制流检查下降、不变式和出口条件 |

后置条件只约束对应出口。要求每次调用在满足前提后都正常返回，可同时声明 `#terminating #nothrow`。见[函数效果速查](08-effects-purity-termination.md#函数效果速查)。

## 10.1 requires

```lym
fun keep(flag: Bool): Bool
    #requires { accepted: flag == true }
= flag
```

`keep` 的函数体可以用 `accepted` 证明 `flag == true`。若直接写布尔条件 `#requires { accepted: flag }`，得到的证据类型同样是 `flag == true`。

每条 `#requires` 用一对花括号声明一个条件。需要引用证据时，在条件前写 `h:`。是否命名与检查方式相互独立。把 `static` 写在花括号前，要求调用方在编译期建立证据。

| 检查方式 | 匿名证据 | 具名证据 |
| --- | --- | --- |
| 允许在适用的调用点运行判定 | `#requires { P }` | `#requires { h: P }` |
| 只允许编译期证据 | `#requires static { P }` | `#requires static { h: P }` |

有多个条件时，按建立证据的顺序逐条写 `#requires`。名字从下一条前提起可用，不能与形参或前面已绑定的证据重名。函数体和后置条件的证明也可引用它。调用者可按声明中的名字传证，例如 `keep(flag) using (accepted = h)`。 [调用证据](#传入和取得证据)

### 前提何时检查

先选择重载，再按本次接收者、实参和上下文值检查所选声明的前提。证明是否可得、运行判定能否成功都不参与重载排序。缺少必需的静态证据时，诊断指向该调用的前提。 [调用和上下文重载](07-expressions-statements.md#76-调用)

| 声明或调用位置 | 证据要求 |
| --- | --- |
| `#requires static` | 所有调用点都须提供编译期证据，无需为前提声明判定。 |
| [`ghost fun`](18-erasure-semantics.md#ghost-fun) 的前提 | 声明处只检查命题，每次调用都须静态建立前提。 |
| `.lymx` 文件、类型或证明中的调用 | 每条前提都须在编译时满足，即使被调用的全函数定义在 `.lym` 文件中。 |
| `.lym` 程序中的普通 `#requires` | 优先使用已有证据。缺少证据时，若调用方可以传播、处理或证明排除失败，则可执行声明绑定的判定。 |

允许动态判定的前提在声明处绑定判定方式。布尔条件须纯、终止且无异常，证据类型为该条件等于 `true`。命题条件需要对应的 [`Decidable<P>`](#命题判定)。一般数学假设也可用普通参数 `h: P` 表示，由调用者显式传证。

证据可以来自调用者自己的前提、条件分支、遍历或显式传入的证明。例如 `if (flag) keep(flag) else false` 中，真分支已经提供了 `flag == true`，调用无需再次判定。

### 分组全函数的静态前提

普通[分组全函数](05-declarations.md#参数分组)的 `#requires static` 可以引用各组的形参。检查器在最后一组调用处按全部实参建立证据。前几组返回的函数保留这项要求。

```lym
fun select<A>(a: A)(b: A): A #total
    #requires static { same: a == b }
    #ensures { result == b } by proof { @exact(same) }
= a

fun checked(x: Nat, y: Nat): Nat #total
    #requires static { given: x == y } {
    val partial = select(x)
    return partial(y) using (same = given)
}
```

`select(x)` 只保存 `x`。`partial(y)` 需要 `x == y`，这里由 `given` 提供。若写 `select(x)(x)`，检查器可用自反性补齐证据。函数体和后置条件的证明均可使用 `same`。前提证据在执行时擦除，不占用值实参的位置。

`using` 只能跟在最后一组之后。若缺少证据，直接调用和通过局部 `val` 调用都会报错。将 `select(x)` 标成无前提的 `Nat -> Nat` 也会被拒绝。通过已发布接口导入函数或用 `as` 改名时，最后一组仍需满足同一前提。

### 分组全函数的运行判定

在 `.lym` 中，分组 `#total` 函数可以混用普通 `#requires` 和 `#requires static`。两种前提都在最后一组调用处按全部实参检查。是否可以执行判定，取决于调用所在的位置。

| 调用位置 | 最后一组需要的证据 |
| --- | --- |
| 纯计算、类型、证明或 `.lymx` 文件 | 编译期建立全部前提 |
| `.lym` 中允许处理或传播异常的程序调用 | 静态前提仍须在编译期建立。普通前提先复用已有证据，缺少证据时按声明顺序运行判定 |

```lym
import lym.logic.bool.boolDecidableEq

public fun pick(a: Bool)(b: Bool)(c: Bool, d: Bool): Bool #total
    #requires static { b == b }
    #requires { same: a == c }
    #requires { other: b == d }
    #ensures { result == c } by proof { @exact(same) }
= a

fun staged(x: Bool, y: Bool): Bool {
    val partial = pick(x)
    val select = partial(y)
    return select(y, x)
}

fun proved(x: Bool, y: Bool): Bool #nothrow
    #requires static { p: x == y }
= pick(x)(x)(y, y) using (same = p, other = p)

fun pure(x: Bool): Bool #total = pick(x)(x)(x, x)
```

`staged` 的前两次应用分别保存 `x` 和 `y`。`select(y, x)` 先用自反性解决静态前提，再依次判定 `x == y` 和 `y == x`。第一项判定失败就抛出 `RuntimeException`，不会进入 `pick` 的函数体。再次调用 `select` 时，前两组实参不会重新求值，末组前提按本次实参重新检查。

`proved` 在最后一组用 `using` 提供两条前提的证据。`pure` 中的三条前提都由自反性建立。两处调用均无需运行判定。

直接写 `pick(x)(y)(y, x)`、通过局部 `val` 逐组调用，或从已发布接口导入 `pick` 并改名，都保留相同的分组与检查顺序。带动态前提的分组全函数要求各组使用普通值参数，调用时暂不支持观察入口堆字段。其他限制见[参数分组](05-declarations.md#参数分组)。

### 分组程序函数的契约

`.lym` 中的普通顶层程序函数可在最后一组之后写 `#requires static`、`#requires`、`#ensures` 和 [`#ensures throws`](#106-异常路径)。前几组只求值并保存已经传入的实参。每次传齐最后一组时，才按全部实参检查前提、执行函数体。调用方可在相应出口使用该次调用的后置条件。

```lym
fun choose(a: Nat)(b: Nat)(c: Nat, d: Nat): Nat
    #requires static { same: b == d }
    #requires { agree: a == c }
= b

fun saved(x: Nat, y: Nat): Nat {
    val partial = choose(x)
    val alias = partial
    val select = alias(y)
    return select(y, y)
}

fun approved(x: Nat, y: Nat): Nat
    #requires static { p: x == y }
= choose(x)(y)(y, y) using (agree = p)
```

`saved` 中，`select(y, y)` 用自反性证明 `b == d`，再判定 `x == y`。判定失败时抛出 `RuntimeException`。改成 `select(y, x)` 会缺少 `b == d` 的静态证据，编译时就会报错。`approved` 在最后一组后用 `using` 传证，无需运行判定。

即使只写正常后置条件，检查的也是末组的函数体。例如 `fun first(a: Nat)(b: Nat): Nat #ensures { result == a } = a` 允许调用者由 `first(7)(2)` 得到结果为 `7` 的保证。把函数体改为 `= b` 就无法证明该保证。函数体可抛出的异常由[末组的异常上界](08-effects-purity-termination.md#83-错误类型与调用)决定。

**当前检查器的限制。**

- 函数名须能唯一解析。各组都使用普通值形参，暂不支持接收者、方法或互递归组。跨库导入和导入改名保留分组及契约。
- 每组传齐位置实参。只有最后一组可附 `using`，暂不支持 `gives`。
- 用不写类型标注的局部 `val` 保存、复制和重复调用部分应用时，仍按每次的实际参数检查前提。前几组确定的泛型实参和依赖索引也保留下来。

### 自定义值契约

[契约库](../../prelude/lym/program/semantics/ValueContract.lymx)用 `Signature` 的参数类型和依赖结果类型标记一组调用。返回 `ContractFragment<sig>` 的函数可写成 `#name(args)`，加入一个正常后件。返回 `Contract<sig>` 的表达式可写成 `#satisfies(C)`，为这组应用声明全函数保证、一个默认静态的前提和一个正常后件。这里的 `Contract` 是 `ValueContract` 的别名，同一份定义可以直接用于 `ValueSatisfies` 和精化定理。

```lym
import lym.core.*
import lym.program.computation.Signature
import lym.program.semantics.*

public ghost fun unary(): Signature.{0} #transparent = Signature.{0}(Nat,{ _: Nat -> Nat })
public ghost fun keeps(): ContractFragment<unary()> #transparent =
    onReturn<unary()>({ x,y -> y == x })
public ghost fun identity(): Contract<unary()> #transparent =
    complete<unary()>({ _ -> True },keeps())

public fun preserve(n: Nat): Nat #total #keeps() = n
public fun same(n: Nat): Nat #satisfies(identity()) = n
public type Keep = fun(item: Nat): Nat #satisfies(identity())
public fun twice(f: Keep, n: Nat): Nat #total #ensures { result == n } = f(f(n))
public fun run(x: Nat): Nat #total #ensures { result == x } = twice(same,x)
```

`#keeps()` 约束本次调用的输入与结果。把 `preserve` 改成返回常数就无法通过。若只希望组合两个返回关系，可调用 `bothFragments<sig>(first,second)`，合成后的片段需要同时证明两项。上述 `twice` 用两条等式的传递性得到总后件。证明不会重新求值。

最后一组的普通参数按下表组成 `sig.Arg`。这些组合只出现在规格中，运行时不需要为契约另建参数包。

| 参数组 | 规格中的参数类型 |
| --- | --- |
| `()` | `Unit` |
| `(x: A)` | `A` |
| `(n: Nat, t: Tag<n>)` | `Sigma<Nat,{ k: Nat -> Tag<k> }>` |
| `(x: A, y: B, z: C)` | `Sigma<A,{ _: A -> Sigma<B,{ _: B -> C }> }>` |

例如第三行可用 `{ a -> Tag<a.first> }` 作为结果族，用 `{ a,y -> y == a.second }` 约束结果。多参数从右向左组合，后面的类型可以依赖前面的参数。每个参数都要具名，不含隐式上下文参数和 `ghost` 参数。零参数和单个 `Unit` 参数可以使用同一个值关系，调用时仍须按原签名提供实参。

片段名可以是导入别名或限定名。每组至多一份完整协议，不能再加前提。完整协议的静态条件可由上下文提供，也可以用 `using (proof)` 显式传证。分组调用保留先前已求值的实参与其证书，改变捕获的值需要重新证明。契约表达式只在逻辑中使用。需要关联调用前后状态或观察异常出口时，可用[状态契约](#有状态的自定义契约)。

[泛型、协议冲突与部分应用](../../src/toolchain/src/test/kotlin/lymc/toolchain/CustomContractTest.kt) · [独立客户和擦除](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/TotalCallbackContractJvmTest.kt)

### 具名入口片段

[入口片段](../../prelude/lym/program/semantics/ValueContract.lymx)只取决于本组的输入类型。同一个条件可以用于不同的结果类型。`#name(args) as h` 将片段的命题放在这一条前提的位置，`h` 是通过检查后的证据名。`as static h` 要求调用者在编译时提供证据。可用 `_` 省略证据名。只写 `else throw ...` 时也表示无名的运行前提。省掉这两部分的 `#name(args)` 仍表示正常后件片段。

```lym
import lym.core.*
import lym.program.semantics.*
public ghost fun exact(expected:Nat):EntryFragment<Nat> #transparent =
    onEntry<Nat>({ x -> x == expected })
public class Failed(var code: Nat): RuntimeException("guard")
public fun keep(x: Nat): Nat #nothrow #exact(0) as first else throw Failed(x)
    #ensures { result == 0 } by proof { @exact(first) } = x
public fun known(): Nat #nothrow = keep(0)
public fun tryIt(x: Nat): Nat #nothrow =
    try { keep(x) } catch { case caught: Failed => caught.code }
```

`known` 可以直接证明入口条件。`tryIt` 需要在缺证时判定实际输入，失败时保留该值作为异常载荷。后续条件可使用 `first`，调用者也可写 `using (first = proof)`。判定器及其输入遵守普通 `#requires` 的规则。组合多个参数只为检查命题，选择出的运行输入须有可执行来源。

[双参数示例](../../tests/fixtures/program-contracts/surface/EntryFragments.lym)中，`guarded` 和手写的 `same` 发布相同的判定器、实参位置和失败描述。[独立客户](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/EffectGroupContractJvmTest.kt)用两个均为 17 的输入验证了次序。先检查左侧抛出 41，先检查右侧抛出 17。两个实参在判定之前各求值一次，失败时不进入函数体。

### 有状态的自定义契约

`#satisfies(C, state = v)` 把[状态契约](../../prelude/lym/program/semantics/StateContract.lymx)用于程序函数、方法或回调。举例说，`advance()` 要求计数器加一并返回新值，`tick` 的定义和 `Tick` 的签名可以使用同一份协议。

```lym
import lym.core.*
import lym.program.computation.Signature
import lym.program.semantics.*
public class Counter(var value: Nat)
public ghost fun tickSig(): Signature.{0} #transparent = Signature.{0}(Counter,{ _ -> Nat })
public ghost fun advance(): StateContract<tickSig(),Nat,RuntimeException> #transparent =
    StateContract<tickSig(),Nat,RuntimeException>(
        { _ -> True },
        { _,before,y,after -> (after == Nat.Succ(before)) ∧ (y == after) },
        { _,_,_,_ -> False })
public fun tick(c: Counter): Nat #nothrow #satisfies(advance(), state = c.value) {
    c.value = Nat.Succ(c.value)
    return c.value
}
public type Tick = fun(x: Counter): Nat #satisfies(advance(), state = x.value) #nothrow
public fun twice(c: Counter, f: Tick): Nat #nothrow
    #ensures { c.value == Nat.Succ(Nat.Succ(old(c.value))) } {
    f(c)
    return f(c)
}
public fun entry(): Nat #nothrow = twice(Counter(0),tick)
```

`StateContract<sig,St,E>` 的三个分量分别指定一项前提、正常关系和异常关系。参数组按照[值契约](#自定义值契约)的规则组成 `x`。每次调用都在入口选定 `C`，以 `C.accepts(x)` 为前提。若入口条件依赖当前字段，可把该字段作为构造契约的实参。出口使用入口选定的契约和同一个观察式 `v` 在两个时点的值。

| 出口 | 需要证明的命题 |
| --- | --- |
| 返回 | `old(C).returned(x,old(v),result,v)` |
| 抛出 | `old(C).raised(x,old(v),error,v)` |

观察必须在入口与出口都有定义且同为 `St` 类型。异常关系接收公开异常的共同类型 `E`，其中包括默认的 `RuntimeException`。`#nothrow` 要求单独排除异常出口。协议不自动承诺终止或限制读写，可以另外声明并验证这些保证。每组只能有一份协议，不能追加前提。完整协议默认要求静态证据。给 `#satisfies(C, state = v)` 加上 [`as h` 或 `else throw ...`](#具名入口片段) 可以为原前提指定运行判定和失败行为。例如回调类型和实现都要求 `c.value == 0`，经回调调用只执行回调签名上的判定，直接调用按实现的入口检查。

[独立客户](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/EffectGroupContractJvmTest.kt)把一个计数器和异常对象交给两次调用。第二次先更新计数器再抛出。客户核对了第一次的返回值、两个别名看到的最终计数和异常对象的身份。删去更新、在第一次调用时抛出，或改抛相同消息的新对象均无法通过。[方法、签名冲突和证明重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/CustomContractTest.kt)

在[有状态的组合器](../../examples/program-contracts/composition/pipeline/Compose.lym)中，第一步返回 `Subtype<B,{ y: B -> stable(x,y) }>`。其中的证明只涉及输入和返回值。第二步使用这份证明和调用者给出的 `ready`，无需再次求值或判定。堆关系随第一次入口、中间状态和最后出口分别核验。依赖具体堆的局部证据只能用于相应的程序点，不能当作对返回值永久成立的证明传给下一次调用。

组合后件用存在量词隐藏中间值和中间状态。正常出口要求两步的返回关系都成立。第一步抛出时只要求它的异常关系。第二步抛出时需要第一步的正常关系和第二步的异常关系。两步的交界使用同一份状态，处理器重新抛出收到的那个对象。[客户证明与三条执行路径](../../examples/program-contracts/composition/issueclient/Client.lym) · [独立发布和反例](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/EffectGroupContractJvmTest.kt)

在程序逻辑中，`stateCallContract` 把协议选择、观察、请求限制和终止要求组成 `CallContract`。`stateCallPost` 在给定此句柄的 `FnSatisfies` 证据和本次实际完成的执行后，取得对应出口的关系。

### 全函数回调的静态前提与后件

显式写出 `#total` 的回调类型可以声明静态前提和多条正常后置条件。下面的 `twice` 只依赖 `Positive`，无需知道 `f` 怎样计算。

```lym
import lym.core.*
import lym.math.nat.order.*

public type Positive = fun(x: Nat): Nat #total
    #requires static { valid: Lt<0,x> }
    #ensures { Lt<0,result> }

public fun twice(f: Positive, x: Nat): Nat #total
    #requires static { start: Lt<0,x> }
    #ensures { Lt<0,result> }
= f(f(x) using (valid = start))
```

内层调用用 `start` 证明输入为正，`valid` 是回调类型公开的前提名。外层调用用内层结果为正的证明满足自己的前提，再把本次结果为正的证明交给 `twice`。如果回调只保证结果非负，就缺少第二次调用的依据。

绑定具名全函数或 lambda 时，检查器在目标前提下检查函数体或转发调用，并要求证明目标后件。只接受大于 10 的输入的函数不能传给 `twice`，即使某次传给 `twice` 的数恰好是 11。

若 lambda 有多条语句，最后一条表达式的后件可以用块内取得的事实和 `check` 证明。检查器将后件应用于实际构造的闭包，在局部绑定仍可用时证明结论，再用相同的绑定封闭证明。换一个返回值时仍须为它建立后件。

[通用组合器](../../examples/program-contracts/composition/composition/Compose.lymx)用两个 `ghost` 契约实参说明 `A → B`、`B → D` 两个回调的约束。调用者还给出 `Ready`，由第一个回调的入口和正常结果推得第二个回调的入口。组合后的后件用存在量词隐藏中间值，同时保存两个关系对同一中间值成立的证据。[客户](../../examples/program-contracts/composition/ticketclient/Client.lym)可以在证明中使用这份证据，运行时只调用两个回调各一次。

带契约的全函数回调使用普通值参数，每组非空。连续分组时，末尾的前提和后件在最后一组生效。前提只接受 `#requires static`，可省略前提或后件。调用时擦除证据，保留实际的函数应用。 [泛型、分组和跨库调用](../../src/toolchain/src/test/kotlin/lymc/toolchain/TotalCallbackContractTest.kt) · [擦除和 JVM 执行](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/TotalCallbackContractJvmTest.kt)

上述自动传证适用于程序中的嵌套调用。在独立证明中，可显式使用[全函数契约的组合定理](02-language-layers.md#用库定理组合两次调用)。如果库用 `positive()` 定义了接受条件和结果关系，回调类型可以直接引用 `positive().accepts(x)` 和 `positive().guarantees(x,result)`。客户从 `ValueSatisfies` 取得的证明须对应本次传入的函数。

### 程序回调的静态前提

程序回调类型可以声明 `#requires static`。每次调用都要用本次实参建立证据。以 `Wrap` 为例，调用者要证明两个下标相等，正常返回的类型由第一个下标决定。

```lym
public inductive class Box<k: Nat>(value: Nat): Type
public type Wrap = fun(n: Nat, other: Nat): Box<n> #nothrow
    #requires static { valid: n == other }

public fun apply(f: Wrap, x: Nat, y: Nat): Box<x> #nothrow
    #requires static { agree: x == y }
= f(x, y) using (valid = agree)
```

`valid` 是回调类型公开的前提名，`agree` 是 `apply` 已经取得的证据。即使实际绑定的函数把前提命名为 `same`，调用 `f` 时仍写 `valid`。省略 `using` 时，检查器也可复用已有的相等证据。

回调的后续前提可以引用先前绑定的证据，例如在 `Wrap` 的前提后再写 `#requires static { stable: valid == valid }`。返回类型只能引用声明返回类型时已在作用域内的名字，不能依赖后面绑定的证明。证据在运行时擦除。[跨模块传证与依赖结果](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectGroupContractTest.kt) · [运行时示例](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/EffectGroupContractJvmTest.kt)

### 程序回调的运行判定

在 `.lym` 中，程序回调可以用 `#requires` 声明可执行的前提。判定器在定义类型时选定，与失败构造一起保存在公开签名中。调用方按书写顺序建立证据。能用已有证明的条件不再运行判定器。判定失败立即抛出对应异常，后续条件和回调体都不执行。

```lym
public class Failed(var code: Nat): RuntimeException("guard")
public type Guarded = fun(x: Nat, y: Nat): Nat #nothrow
    #requires { first: x == 0 } else throw Failed(41)
    #requires { second: y == 0 } else throw Failed(y)

public fun run(f: Guarded, x: Nat, y: Nat): Nat #nothrow =
    try { f(x,y) } catch { case caught: Failed => caught.code }

public fun known(f: Guarded): Nat #nothrow = f(0,0)
```

这里 `#nothrow` 约束进入回调体后的行为。若两个实参都是 17，`run` 返回 41。若只有第二个实参为 17，则返回 17。`known` 的两份证明都能静态取得。把带运行判定的回调值转换为另一个也保留运行判定的视图时，要求执行相同的判定序列，失败构造和载荷也要匹配。使用者仍可显式写 lambda 描述额外处理。

运行判定可用本组普通形参、受检投影、字面量，以及本次调用时从实参读取的可变字段。字段也可以由公开逻辑属性给出。签名记录所属形参及对应字段。静态前提与运行判定都使用这次调用的入口值。

```lym
public class Cell(var n: Nat)
public class Failed(var code: Nat): RuntimeException("guard")
public type Start = fun(c: Cell): Nat #nothrow #requires { active: c.n == 0 } else throw Failed(41)
public fun apply(c: Cell, op: Start): Nat #nothrow =
    try { op(c) } catch { case caught: Failed => caught.code }
```

若 `op` 把 `n` 从零改成一并返回一，对同一对象连续执行两次 `apply` 会先得到一，再得到 41。第二次判定看到更新后的值，跳过回调体。`#nothrow` 约束满足前提后进入的回调体。上例也可以省略外层的 `#nothrow` 和处理器，让 `Failed` 按默认的 [`RuntimeException` 上界](08-effects-purity-termination.md#回调签名与异常上界)向外传播。 [判定与重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectCallbackContractTest.kt) · [错误句柄反例](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectCallReplayTest.kt) · [独立 JVM 客户](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/EffectGroupContractJvmTest.kt)

每条前提可以指定不同的失败类型。下例的 `apply` 把两种判定失败与回调体的 `Missing` 一并转交。`relay` 接住 `Second` 后，仍须允许 `First` 和 `Missing` 逸出。

```lym
public class First(var code: Nat): Exception("first")
public class Second(var code: Nat): Exception("second")
public class Missing(var count: Nat): Exception("missing")
public type Action = fun(x: Nat, y: Nat): Nat #throws Missing
    #requires { first: x == 0 } else throw First(41)
    #requires { second: y == 0 } else throw Second(y)

public fun apply(f: Action, x: Nat, y: Nat): Nat #throws { First, Second, Missing } = f(x,y)

public fun relay(f: Action, x: Nat, y: Nat): Nat #throws { First, Missing } =
    try { apply(f,x,y) } catch { case caught: Second => caught.code }
```

`relay(f,4,17)` 抛出 `First(41)`，`relay(f,0,17)` 返回 17，两次都跳过回调体。`relay(f,0,0)` 进入回调体。若它更新计数后抛出 `Missing`，外层取得原对象及更新后的计数。[独立客户](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/CallbackExceptionBoundJvmTest.kt)通过再次写入核对对象身份。[重放反例](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectCallReplayTest.kt)检查删去异常上界中的一项仍会被拒绝。

### 程序回调的正常后件

在 `#nothrow` 程序回调类型中，可以写入逐次调用的值后件。下面的 `twice` 允许 `f` 写入计数器，只对正常返回的值作出承诺。

```lym
public type Keep = fun(x: Nat): Nat #nothrow #ensures { result == x }

public fun twice(f: Keep, n: Nat): Nat #nothrow #ensures { result == n } =
    f(f(n))
```

两次应用各自使用实际输入和实际返回值。把内层改成 `f(0)`，就无法证明任意 `n` 都满足最后的后件。传入具名函数或 lambda 时，绑定处必须证明回调的后件。客户可以把 `f` 存入局部 `val` 或继续转发。放弃后件的类型转换不能反向用于恢复后件。

在实际调用后可以就地检查返回值，或把检查结果命名后交给下一条证明。例如，在上面的 `twice` 中可以分开写两次调用。

```lym
val first = f(n)
val kept = check { first == n } by proof { @assumption() }
val second = f(first)
check { second == first } by proof { @assumption() }
check { n == first } by proof { @exact(eqSym(first,n,kept)) }
return second
```

这类检查在调用正常返回的位置核验。前一次的等式只能用于那次的实际输入和输出。具名证据可在后续 `check` 中显式引用。验证此处的返回条件无需给 `Keep` 加上 `#terminating`。供下一次调用传入静态证据的形式见下文。[检查与快照重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectCallbackContractTest.kt) · [依赖结果和别名执行](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/CallbackReplyJvmTest.kt)

返回的闭包可以捕获传入的程序回调。例如，设 `Stage` 为 `fun(x: Nat): Nat #nothrow`，则工厂可以写成

```lym
public fun compose(f: Stage,g: Stage): Stage #nothrow = { x -> g(f(x)) }
```

[独立客户](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/EffectGroupContractJvmTest.kt)先得到 `step`，再调用 `compose(step,step)`。两次构造只登记闭包。对最后的闭包输入一个值，才依次执行四次回调。每次登记和调用都核对实际传入的句柄及其不抛出保证。[重放检查](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectInterfaceReplayTest.kt)会拒绝在发布材料中交换两个同型捕获。

工厂直接返回 lambda 时，返回类型还可以声明逐次调用的 `#ensures` 和 `#terminating`。例如，两个回调都保证共享计数器 `c.n` 增加一次，组合后的 `step` 就能保证增加两次。对 `step(step(n))`，外层的 `old(c.n)` 指内层完成时的计数。独立客户可以证明总计增加四次。创建另一个闭包不会使先前取得的句柄失效。只有不抛出保证的闭包仍不足以推出调用终止。需要在两步之间传递静态前提、区分两次异常时，可以使用[两组参数的组合器](#有状态的自定义契约)。

当回调既有前提又有稳定的值后件，后件还可以为下一次调用提供静态证据。例如，导入 `lym.math.nat.order.*` 后可以写

```lym
public type Positive = fun(x: Nat): Nat #nothrow
    #requires static { valid: Lt<0,x> }
    #ensures { Lt<0,result> }

public fun twice(f: Positive, x: Nat): Nat #nothrow
    #requires static { start: Lt<0,x> }
    #ensures { Lt<0,result> } = f(f(x) using (valid = start))
```

内层返回的正数证明随该次结果进入外层调用。把内层结果先保存到局部 `val` 也可以。绑定 lambda 时要在返回处给出或推出这个证明。具有相应后件的具名全函数也可以直接绑定。

具名 `#nothrow` 程序可以传递同样的证据。例如，`twice(step, 1)` 可以使用下面的函数。

```lym
public fun step(x: Nat): Nat #nothrow #requires static { Lt<0,x> }
    #ensures { Lt<0,result> } = Nat.Succ(x)
```

这项规则也适用于静态确定的绑定方法和部分应用。保存方法时只求值一次接收者。若后件为 `result == x`，则每次应用分别代入该次的 `x`。只有在各返回点能直接建立的值证明才会随结果传递。当前具名程序要求入口有静态前提，且无运行判定、入口堆观察或显式后件证明脚本。需要用完整执行过程证明的后件仍在出口核验。公开签名区分携带证据的结果与用户自行返回的 `Subtype`，后者保留其数据类型。

这里要求返回类型属于 `Type`，值后件不依赖入口证明本身。可以另写不涉及 `result` 的堆后件，如 `#ensures { c.calls == Nat.Succ(old(c.calls)) }`。检查器对每次应用分别核对堆变化，不能把某一时刻的字段值当作永久成立的事实。运行时擦除证明，保留每次调用及其写入。

调用方的证明以传入句柄的契约为条件。建立绑定时，检查器核对实际函数、捕获、前提和结果保证。重放时，即使同时移除私有函数的后件和对应证明，也无法保留原回调保证。运行时只执行实际的回调和副作用。[绑定、跨库调用与证书重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectCallbackContractTest.kt) · [JVM 计数器](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/EffectGroupContractJvmTest.kt)

### 回调入口和出口的字段观察

回调的 `old` 在每次应用时重新取值。下例的 `c` 是外层传进来的同一个对象，第二次应用以第一次应用的出口堆为起点。

```lym
public class Counter(var value: Nat)

public fun twice(c: Counter, f: fun(x: Nat): Nat #nothrow
    #ensures { c.value == Nat.Succ(old(c.value)) }, n: Nat): Nat #nothrow
    #ensures { c.value == Nat.Succ(Nat.Succ(old(c.value))) } = f(f(n))

public fun run(c: Counter, n: Nat): Nat #nothrow
    #ensures { c.value == Nat.Succ(Nat.Succ(old(c.value))) } =
    twice(c, { x -> { c.value = Nat.Succ(c.value); x } }, n)
```

回调也可以直接接收被观察的对象。多个形参类型相同，不能据此交换它们的身份。检查器将公开字段与真实的捕获或实参对应，在每次调用中重新核对分配位置和对象描述。后件只约束所写出的观察，不能据此推出其他位置没有写入，也不蕴含终止。

这类后件要求可核查字段布局。若要在回调体内使用动态条件，仍须显式包装。 [逐次更新和错用别名反例](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectCallbackContractTest.kt) · [独立发布与执行](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/EffectGroupContractJvmTest.kt)

### 程序回调的异常后件

回调可用 `#ensures throws` 约束抛出的 `error` 和抛出时的字段状态。`old` 在每次进入回调时重新取值。正常后件只在正常分支成立，异常后件只在异常分支成立。`#nothrow` 与异常后件冲突。

```lym
import lym.core.*

public class Count(var value: Nat)
public fun retry(c: Count, issue: RuntimeException, f: fun(stop: Bool): Nat #throws RuntimeException
    #ensures { c.value == Nat.Succ(old(c.value)) }
    #ensures throws { if (stop) ((error == issue) ∧ (c.value == Nat.Succ(old(c.value)))) else False }
): RuntimeException #nothrow
    #ensures { result == issue } #ensures { c.value == Nat.Succ(Nat.Succ(old(c.value))) } =
    try { f(false); f(true); issue } catch { case caught: RuntimeException => caught }
```

第一次调用的异常后件归约到 `False`，因此到达处理器的异常只能来自第二次调用。第二次可以正常返回，也可以在写入后抛出 `issue`。两种情况下都能证明计数增加两次。若第一次也传 `true`，处理器可能只看到一次写入。

第二次调用也可以传入运行时才知道的 `stop`。从 `if (stop) P else False` 可同时推出 `stop == true` 和 `P`，因此调用方能在异常后件中说明触发异常时的参数值。反过来，若一条后件写成 `if (stop) False else P`，满足它的出口必有 `stop == false`。两个分支都可能成立时，不能直接使用其中一个分支的结论。见[条件定理](../../prelude/lym/logic/bool/Conditional.lymx)和[传播与重放用例](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectCallbackContractTest.kt)。

回调可以读取一个对象的数组内容并改写另一对象的计数。若 `#reads {x.contents,h.n}`、`#modifies {h.n}` 且两者的分配可以区分，调用方可用实际读写上界证明 `x.contents` 在返回和抛出时都保持。每次调用先在当前堆确定数组，再根据该次调用的保证推导下一次的入口。允许改写数组后，先前的结论需要单独的后件。将原值写回同一槽位也需要写权限。[第二次抛出、原异常和独立客户](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/NominalObservationJvmTest.kt) · [带存储记录的读范围](../../src/toolchain/src/test/kotlin/lymc/toolchain/NominalObservationTest.kt)

调用方也可直接向外抛出，并分别写出 `#ensures throws { error == issue }` 和两次更新的后件。回调工作体以返回值区分正常结果和用户异常。验证器用实际句柄、参数和本次入口的正常退出证明排除工作体额外失败，再对返回值中的两条路径分别检查。这里无需假定调用一定终止。签名允许多种异常时，`error` 按共同异常上界使用。运行时保留实际异常对象。 [错用异常和漏写反例](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectCallbackContractTest.kt) · [独立客户核对异常身份](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/EffectGroupContractJvmTest.kt)

### 程序回调的读写和终止保证

```lym
public class Cell(var value: Nat, var other: Nat)
public type Edit = fun(c: Cell): Nat #nothrow #terminating
    #reads {c.value} #modifies {c.value}
public fun run(c: Cell, op: Edit): Nat #nothrow = op(c)
public fun use(c: Cell): Nat #nothrow =
    run(c, { x -> { x.value = 2; x.value } })
```

`Edit` 允许修改实参的 `value`，访问 `other` 会被拒绝。读写范围可分别指定，也可引用外部已绑定的接收者。省略一项或用通配符表示对这一项没有限制，`#modifies {}` 禁止写入入口已有位置。允许丢弃保证。把可写回调转为只读回调、把未承诺终止的回调值转为必终止回调，都需要额外依据。

访问范围也可以从形参沿不可变记录的数据字段或对象的公开 `val` 字段选择接收者，再选可变字段或下标。例如 `#modifies {b.xs[i]}` 只允许改写从 `b` 取出的数组的第 `i` 项。回调形参上的 `#reads {p.left.n,p.right.n} #modifies {p.left.n}` 允许读取两侧，写入只允许在左侧。把一份只允许写右侧的契约传进来，即使两边的字段类型一致，检查也会失败。各个后件按同一组入口位置分别证明，不能凭不同的字段名推出所存引用互异。 [记录选择与回调访问](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectAccessTest.kt)

可变字段保存普通记录时，还可从入口读到的那份记录逐层选择对象。设 `p.store` 存放长度 `n` 和数组 `data: MutableArray<A,n>`。`#reads {p.store,p.store.data}` 允许读取存储记录和其中的数组。`#reads {p.store.data}` 只许可后者。若函数先把 `p.store` 换为 `next`，旧权限仍指向入口的数组，读取新数组须另有 `next.data` 的权限或证明两者同址。选择单个下标或区间仍须按选中的实际长度证明界限。普通参数和回调使用相同的路径规则。[存储替换、下标与跨库回调](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectAccessTest.kt)

若存储记录的字段是私有的，库可以定义逻辑函数选择接收者。例如 `ghost fun items<A: Type>(s: Storage<A>): MutableArray<A,capacityOf<A>(s)>` 可以在库内返回私有数组字段。客户用 `items<A>(s).snapshot()` 表述后件，用 `#modifies {items<A>(s)[i]}` 描述单槽写入。检查器按接收者的类型参数和这个接收者本身重建已检查的纯定义调用。选择函数只能接收这一个值实参。由 `ghost fun` 得到的引用不能用于执行读写，客户仍须调用库公开的程序。[私有表示与逻辑选择](../../src/toolchain/src/test/kotlin/lymc/toolchain/NominalObservationTest.kt)

若签名用 `p.ref.n` 或 `p.store.data[i]` 指定范围，终止和出口证明可以使用从入口字段选出的对象位置。调用者在使用这些保证时，须按本次调用的堆提供该位置的分配证据。这个条件不要求程序在运行时预读字段，也不授予对指向其他对象的同类型字段的权限。位置证明本身不保证数组内容保持。[跨库调用与替换后的实际写入](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/NominalObservationJvmTest.kt)

检查器对实际绑定的程序建立访问与终止证据。可在本地展开的简单函数体能直接参与证明。只有公开接口时，调用外部程序须使用已发布的保证。重放还会把被捕获的对象和实参与实际程序逐一核对，单独删去私有工作体的保证和证明不能保留原回调签名。[绑定、独立客户和重放反例](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectCallbackContractTest.kt)

给 `run` 也加上 `#terminating` 时，外层证明会使用 `op` 在实际句柄、实参与当前堆上的完成保证。这个条件在每次调用时分别实例化。若只保留 `#nothrow` 或后件，调用可能永远不返回，外层不能据此承诺终止。正常返回和异常退出都属于完成。局部创建的回调还要从实际登记的工作体取得证据。[连续调用、异常和局部选择](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectCallbackContractTest.kt) · [独立 JVM 客户](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/EffectGroupContractJvmTest.kt)

程序回调还可用 [`#noescape`](08-effects-purity-termination.md#89-非逃逸契约) 保护实参或捕获对象。访问范围与禁止发布是独立的保证。将 `#noescape(c)` 加在回调类型和外层程序上时，每次调用都要确认保护的是外层承诺的那个对象。

给 `run` 声明 `#reads {c.value} #modifies {c.value}` 时，`op(c)` 的读写上界恰好满足这两项约束。若再以另一个参数 `d` 调用 `op(d)`，外层也须许可 `d.value`，或证明这些访问已在现有范围内。调用前保存的 `val alias = c` 仍指向同一对象。没有调用的参数无需提供访问证明。

把 `op` 转交给另一函数时，调用方可以用该函数的写范围证明独立对象的观察保持。检查器要为实际转交的闭包提供相应的访问证明。直接传递回调参数时使用该参数的契约，在调用前构造闭包时使用该闭包绑定到的实现。若另一参数可能就是被写对象，不能仅凭名字不同断言它保持原值。[跨库转发、本地构造和别名反例](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/NominalObservationJvmTest.kt)

这种证明以实际传入的句柄满足其公开范围为条件。单独检查一个开放入口，没有已登记的回调实参时，无法得到无条件的链接证明。局部创建回调时，登记本身保持程序堆，回调体的访问在实际调用时核验。即使中间登记了其他闭包，调用仍须使用选中闭包的捕获。把回调传给另一个声明了访问范围的函数时，链接证明在当前登记表中核验该回调的范围。再次转发仍保留同一份要求。[创建与调用证明](../../prelude/lym/program/semantics/callable/LinkedNativeFactoryAccess.lymx)

下标和半开区间也可以写在回调类型中。下面的回调只能改动这次传入的数组中下标为 `i` 的槽。把 `put(a, i)` 改为 `put(a, j)` 时，需重新证明 `a[j]` 在调用方的许可范围内。对数组字段声明 `#modifies { b.contents[i..<2] }` 时，`b` 和下界 `i` 可以来自捕获或本次实参。绑定的工作体要证明区间有序且上界不超过实际长度，写入时仍须证明槽位在区间内。

```lym
public type Put = fun(a: MutableArray<Nat,2>, i: Index<2>): Unit
    #nothrow #reads {} #modifies { a[i] }
public fun apply(a: MutableArray<Nat,2>, i: Index<2>, put: Put): Unit
    #nothrow #reads {} #modifies { a[i] } = put(a, i)
```

### 部分应用作为程序回调

当带契约的分组程序函数已经接收了前几组实参，可以用程序回调类型标注局部 `val`，也可以把部分应用传给接受回调的函数，或从函数返回。检查器按目标回调类型核验所有后续调用。创建回调时保留已求值的实参，调用时不会重算它们。

```lym
type Action = fun(Nat): Nat #nothrow

fun same(a: Nat, b: Nat)(later: Nat): Nat #nothrow
    #requires static { agree: a == b }
= later

fun make(x: Nat): Action #nothrow = same(x, x)

fun use(f: Action, x: Nat): Nat #nothrow = f(x)
fun run(x: Nat): Nat #nothrow {
    val saved = same(x, x)
    return use(saved, 7)
}
```

`same(x, x)` 的前提对任意 `later` 都由自反性成立。`make` 可以返回它，`run` 也可以把 `saved` 传给 `use`。若改为 `#requires static { agree: a == later }`，`Action` 允许传入任意自然数，因而两处都缺少所需证据。此时仍可直接写 `same(x, x)(x)`。

| 检查项 | 转为程序回调的条件 |
| --- | --- |
| 参数分组 | 已传入至少一组，剩余各组与目标类型逐组匹配。还剩两组时，应返回接受下一组的回调，不能合并为一次调用。 |
| 前提 | 对目标签名允许的每次调用，须能用已捕获的实参、本次形参和目标签名提供的证据建立实现的全部前提，包括普通前提。直接绑定不增加运行判定。 |
| 参数与结果类型 | 可实例化类型参数和 `<n: Nat>` 这样的值索引参数。需要保留的索引须能在捕获的作用域中解释。回调结果可以依赖回调形参。 |
| 异常 | 末组的[回调异常上界](08-effects-purity-termination.md#回调签名与异常上界)须覆盖函数声明的异常范围。即便函数体恰好没有抛出异常，也不能据此缩小公开上界。 |

检查器保留同一捕获值的重复引用和直接传入的自然数字面量。例如，前提为 `a == 4` 时，前一组直接传入 `4` 可以保留证明所需的值。创建处的局部分支事实不会自动带入回调。

原函数仍须证明自己的 `#ensures`。转换后，调用方按回调类型公开的前提传证，只能依赖该类型提供的保证。要直接使用原函数的前提名或后置条件，可保留未标注类型的局部绑定后直接调用。

### 直接绑定与显式包装

具名程序函数、部分应用和绑定方法直接转为回调时，目标允许抛出异常也不能代替入口证明。例如下面的 `Action` 接受任意自然数，直接返回 `cell.inspect` 会被拒绝。要在每次调用时判定前提，可以让 lambda 显式调用该方法。

```lym
class Missing(): Exception("missing")
type Action = fun(Nat): Nat #throws Missing

class Cell(var value: Nat) {
    fun inspect(n: Nat): Nat #throws Missing #requires { this.value == n } = n
}

fun guarded(cell: Cell): Action #nothrow = { n -> cell.inspect(n) }
```

创建闭包时只保存 `cell`。调用时按当时的 `cell.value` 判定，失败抛出 `RuntimeException`，并且没有进入 `inspect`。若接收者来自有效果的表达式，先用 `val` 保存它，再让 lambda 捕获该值，避免重复求值。[绑定与重放测试](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectGroupContractTest.kt) · [JVM 执行](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/EffectGroupContractJvmTest.kt)

### 传入和取得证据

```lym
fun verify(flag: Bool): Unit #total #requires { accepted: flag } #ensures { flag == true } = unit
fun keep(flag: Bool): Bool #total #requires { accepted: flag } = flag

fun example(flag: Bool): Bool {
    verify(flag) gives (checked: flag)
    return keep(flag) using (accepted = checked)
}
```

`verify` 正常返回后，`gives` 为本次调用的后置条件命名，`using` 将该证据传给 `keep`。省略两者时，检查器也可自动复用已建立的事实。连续调用两次 `keep(flag)` 时，第一次正常返回后，第二次可复用同一值的前提证据。若在两次调用之间把 `flag` 赋为另一个值，须为新值建立前提。

在程序块中，可以给调用语句或 `val` 初始化式最外层的全函数调用加 `gives`。证据只在本次调用正常返回后的作用域内可用。判定失败时，异常处理器无法引用它。`gives` 要求有可实例化的公开值证书。普通有状态调用的执行后置条件仍由[入口定理](#102-ensures)处理。

对于[分组全函数](#分组全函数的静态前提)，只有最后一组完成后才能用 `gives`。例如，若 `left(n)(m)` 保证 `result == n`，则可以写 `val f = left(n)`，再写 `val y = f(m) gives (h: y == n)`。直接写 `left(n) gives (h)` 会被拒绝，此时只得到了等待 `m` 的函数。[分组与多后件测试](../../src/toolchain/src/test/kotlin/lymc/toolchain/CallEvidenceTest.kt) · [跨库执行](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmCallEvidenceTest.kt)

| 调用后缀 | 含义 |
| --- | --- |
| `using (h)` | 为唯一的前提提供证据。 |
| `using (accepted = h)` | 按前提名传证，可用逗号分隔多个映射。未指定的前提仍按普通规则检查。 |
| `gives (h)` | 为本次调用的完整值后置条件命名。多条后件按声明顺序组成右结合的合取，可用 `h.left` 和 `h.right` 取得两部分。 |
| `gives (h: C)` | 核对 `C` 与本次实参及结果实例化后的值后置条件是否定义相等。在上下文中能另外证明 `C` 还不够。 |

两者合用时，顺序是 `f(a) using (p) gives (h)`。`val x = f(a) gives (h: Q(x))` 可用 `x` 或 `result` 引用本次返回值。调用成功后，`x` 绑定返回值，`h` 绑定后置条件的证据，两者须使用不同的名字。若需在当前程序点直接证明一个命题，可以写 [`val h = check { P }`](12-flow-proof-primitives.md#121-局部-check)。

### 运行判定与失败

实参从左到右各求值一次。静态前提在调用处核验。需要运行的判定在实参求值后按声明顺序执行，后续前提可引用已建立的具名证据。只有全部前提都满足时才进入函数体。

判定失败默认抛出 `RuntimeException`。在普通前提的花括号之后可写 `else throw payload`，例如 `#requires { valid: actual == 4 } else throw GuardFailure(17)`。失败分支只属于这条前提。匿名条件也可指定失败分支，`#requires static` 不能指定失败分支。调用者须允许该异常逸出、处理异常或证明失败不可达，即使被调函数声明了 `#nothrow` 或 `#total`。

定制的载荷构造须纯、终止且无异常。声明了 `#reads` 或 `#modifies` 的调用者也可执行这种构造，构造时的可变字段读写限于新分配的对象。在使用准备堆的程序中，显式指定载荷时完整调用的前提失败上界为 `Exception`。普通类构造器在本次调用的堆上分配对象，处理器收到该对象。已有证据或判定成功时，跳过载荷构造。

### 依赖可变状态的前提

运行前提可读取当前堆中的可变字段，例如 `#requires { Valid(cell.count) }`。实参前提和堆前提按声明顺序判定。实际读取计入公开读范围和完整调用的读范围。

- **扩展方法。** `#requires { Valid(this.count) }` 检查本次调用时接收者的字段。绑定方法保留接收者，每次调用都要重新核对。即使方法体可能发散，失败也发生在进入方法体之前。
- **虚方法。** 有状态的具体虚方法可声明运行前提。直接调用和绑定方法调用都在实参求值后按公开槽的前提取得证据，再执行实际接收者的实现。
- **直接自递归。** 每次递归重新检查堆前提。例如入口要求 `cell.count == 4` 时，外层先写入 3 再递归，内层判定失败，处理器仍观察到 3。承诺终止的递归还须证明下降。只承诺访问范围的递归可持续运行，所有可达前缀都须遵守范围。独立编译的调用方使用提供方签发的入口和权限证据。

`#requires static { matches: cell.value == expected }` 可为普通直接调用声明堆前提。证据对应实际接收者、实参和函数体入口堆，函数体可以使用 `matches`。共享堆和封闭私有堆均可根据实际读写建立字段事实。

使用读取结果时，检查器把该值与本次读取的位置及堆版本绑定。经过读取、不同位置的写入或其他调用时，检查器用实际位置和已核验的写范围证明该事实仍成立。库端放宽范围后，调用方重新核验依赖这项保证的前提。

对字段读回的值做 `when` 时，分支可以使用该次读取与所选构造器的等式。静态堆前提使用本次调用时仍有效的字段值，重放时核对读请求、字段和接收者。 [字段匹配与独立调用](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectFieldPostTest.kt)

有状态虚方法的静态堆前提也使用实际入口的证据。通过父视图直接调用时，动态选中的覆写接收这一证据。静态观察用于规格，方法体的实际读写仍受公开范围约束。

通过 `val inspect = receiver.inspect` 推断方法值时，保存当时的接收者及其静态前提。调用先求值方法值，再按顺序求值实参，最后核验实际入口。对接收者变量重新赋值不会改变绑定的方法值。对原对象的写入会影响调用时可用的前提证据。方法值的转换须保留原调用要求。 [绑定方法的堆前提](../../src/toolchain/src/test/kotlin/lymc/toolchain/ThinLibraryInterfaceTest.kt)

### 命题判定

编译器先查匹配的词法 `context`。词法范围缺少候选时，才查默认判定。最佳词法候选有歧义时，诊断定位到本次判定。

在 `if` 条件或布尔表达式中，如果关系来自接口成员，检查器会在直接给出的 `Decidable` 之后、顶层默认判定之前查找[接口判定方法](13-formal-declarations.md#关系运算符与判定)。`.lym` 的普通 `#requires` 在声明处绑定运行判定，仍要求可用的顶层默认判定。只需静态证据的关系前提可写 `#requires static { x <= y }`。

顶层默认判定是返回 `Decidable<P(…)>` 的全函数，用 `@decisionFor(P)` 指明关联。命题 `P` 或其直接名义类型实参的定义包可以声明该接口，也可以通过 `public import` 重导出。公开接口随该命题或类型进入自动查找，包内和私有接口按可见性使用。多个可用默认判定同时匹配本次命题时，编译器报告歧义。

第三方可定义普通函数返回 `Decidable<P>`。调用者可把该值显式传给 `context decision: Decidable<P>`，也可以直接匹配该值，在分支中使用所得证据。普通导入不会登记默认判定。

## 10.2 ensures

```lym
fun keep(flag: Bool): Bool
    #ensures { result == flag } by proof { @exact(refl) }
= flag
```

`result` 是本次正常返回值的别名。每条正常返回路径都要证明 `#ensures`，包括处理器恢复后返回的路径。检查器针对实际函数体建立可复用的定理，获得证书后才能导出后置条件。命名证据的方式见 [`gives`](#传入和取得证据)。

**当前检查器的限制。** 对[普通程序函数](../../src/frontend/src/main/kotlin/lymc/elab/EffectProgramElaboration.kt)，显式的 `by proof` 只适用于不包含堆观察的正常值后置条件。[全函数](../../src/frontend/src/main/kotlin/lymc/elab/PureProgramElaboration.kt)可并列写多条正常后置条件，各自可以提供证明。检查器按声明顺序把它们合为右结合的合取，放在同一份后置条件定理中。声明和回调类型可以混用[自定义片段](#自定义值契约)与普通后件，每项都必须成立。

对已签发普通后置条件的纯调用，局部值绑定保留关于本次实际结果的证据。证明项 `f.ensures(args)` 使用同一公开签名和前提取得该次调用的后置条件。 [跨源码包的安全下标](../../examples/safe-indexing/lym.project)

程序中调用有后件的全函数时，证明使用该次求值的实参。设 `inc(a)` 保证 `result == Nat.Succ(a)`。若先保存 `inc(c.n)`，再令 `c.n = inc(a)`，返回保存值时可证明 `result == Nat.Succ(old(c.n))` 和 `c.n == Nat.Succ(a)`。这两次调用分别依据读取时的值，第一次调用的后件不会随字段写入而改变。参见[跨库证明和反例](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectFieldPostTest.kt)。

普通计算入口可以发布只依赖实参与返回值的后置条件。例如 `observe(f,n)` 先调用可能修改共享对象的 `f(n)`，随后返回 `n`。独立客户端可在自己的 `#ensures` 中使用该次返回的等式。

入口定理接受这次调用的执行证明，其中包含实际入口、起始状态、返回值和退出状态。自动规则要求对外部请求的每个可能回复证明后续保证。依赖具体堆或递归工作体的性质还需要相应的机器证明。[普通回调与效果](../../tests/fixtures/program-contracts/models/valuepost/Entry.lym) · [入口后置条件](../../prelude/lym/program/semantics/EntryValuePost.lymx)

### 入口与退出时的状态

后置条件中的 `old(e)` 在函数入口解释整个 `e`，其余部分在对应出口解释。普通顶层函数通过准备堆执行时可观察可变字段。若入口时 `c.value` 为 3，函数将它改为 4 后退出，下面两种写法取得不同的值。

| 表达式 | 观察方式 | 例中的值 |
| --- | --- | --- |
| `old(c.value)` | 在入口读取字段 | 3 |
| `old(c).value` | 在入口取得引用，在退出时读取该对象的字段 | 4 |

`result` 只在正常后置条件中可用，`error` 只在异常后置条件中可用。异常退出状态包含抛出前已完成的写入。编译器根据实际请求的应答和完成轨迹生成证书，由内核核验。

堆观察在显式类型实参中沿用同一规则。例如 `And<c.value == result, c.value == old(c.value)>` 与用 `&&` 写出的后件使用相同的受检观察。`Eq<Nat, a.getIndexed(i), result>` 取得实际数组和带类型下标对应的槽位。证明内声明的同名局部绑定按词法作用域解析。 [字段后件复验](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectFieldPostTest.kt) · [数组证明重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectTerminationTest.kt)

以数组槽位为输入的纯模型函数遵循同一规则。`model(old(buffer.slots)[i])` 从实际退出堆读取入口数组的第 `i` 个槽位。`model(buffer.slots[i])` 则读取退出时选中的数组。用调用范围证明模型稳定时，需分别证明位置选择和选中槽位的值保持。由多个槽位区间组成的写范围可以保留区间间隙中的槽位。

### 调用后的字段保持与别名

普通直接调用完成后，调用方的堆后置条件可使用库方该次正常或异常退出的堆条款。有绑定本次执行的写范围证书时，调用方也可证明范围之外的字段保持。编译器按本次实参、入口堆、退出堆和结果载荷实例化证书，并核对条款使用的字段位置证据。即使缺少嵌套引用的入口位置证明，仍能单独使用无需该证明的写范围证书。例如从记录取出源数组，复制到刚分配的目标数组时，可由目标与原对象的分配证据证明原对象的字段保持。这一步只能在实际到达的出口使用，不能据此声称调用终止或取得要求额外前提的结果保证。库方修改所依赖的公开条款后，调用方重新检查这些义务。 [字段保持](08-effects-purity-termination.md#87-对象字段的读写范围)

直接写 `#ensures { result == x.value }` 可以用被调函数对同一字段的逻辑观察来证明。转发回调时，`#ensures { o.count == old(o.count) }` 可以使用被调函数的写范围。若实际写入对象和 `o` 可能是同一对象，单靠形参名字不同无法证明保持。[字段与别名反例](../../src/toolchain/src/test/kotlin/lymc/toolchain/NominalObservationTest.kt)

程序的堆后件可沿对象的公开 `val` 字段选择接收者。若 `v.owner` 是固定的引用，`#modifies {v.owner.slot}` 允许改写引用指向的槽。`old(v.owner.slot)` 读取同一接收者在入口的槽值。即使 `v.other` 也是只读字段，两个字段仍可能引用同一对象，不能直接推出另一槽保持，也不能直接推出它获得新值。[独立客户](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/NominalObservationJvmTest.kt)从公开接口验证写后读，分别用相同和不同的对象执行。

程序的堆后件也可从形参沿不可变记录的数据字段取得引用。每一步都按实参重建投影，所以 `i` 的界和 `b.xs` 的长度来自同一份记录。下例的 `old` 保存入口数组内容，同一引用在出口的快照则反映实际写入。

```lym
import lym.core.*
import lym.collections.array.*
public inductive class Box<A: Type>(n: Size, xs: MutableArray<A,n>, ys: MutableArray<A,n>)
public inductive class Wrap<A: Type>(v: Box<A>)
public fun write<A: Type>(b: Box<A>, i: Index<b.n>, value: A): Unit #nothrow #terminating
    #ensures { b.xs.snapshot() == old(b.xs.snapshot()).updatedIndexed(i,value) } {
    b.xs.setIndexed(i,value)
}
```

多层记录也可逐层选择。调用者用 `Box<A>(n,x,y)` 构造实参时，取得的是 `x` 的更新事实。交换两个引用后，除非另有证据证明它们相同，不能继续用这个后件断言 `x` 已更新。这些记录投影本身只取普通数据字段。 [独立客户与别名执行](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/NominalObservationJvmTest.kt)

后件还可以先从形参读出一个可变字段，再从该值直接取得引用，或沿记录字段选择引用。例如，下面的调用把新对象的位置和字段值一起交给调用者。用旧引用替代这里的 `owner.ref` 将无法证明同一结论。

```lym
import lym.core.*
public class Cell(var n: Nat)
public class Owner(var ref: Cell)
public fun replace(owner: Owner,x: Nat): Unit #nothrow #terminating
    #ensures { owner.ref.n == x } {
    val next = Cell(x)
    owner.ref = next
}
public fun relay(owner: Owner,x: Nat): Nat #nothrow #terminating
    #ensures { (owner.ref.n == result) ∧ (result == x) } {
    replace(owner,x)
    return owner.ref.n
}
```

`owner.ref.n` 在出口选择对象并读取其字段。`old(owner.ref).n` 选择入口的对象，再在出口读它的字段。两者都需要证明所选对象在读取时有正确的分配位置。`old(owner.ref.n)` 则在入口选择对象并读取它当时的值。调用者必须为本次入口实际选到的引用交出分配证据。先替换引用再调用时，证据和旧值跟着变化。例如 `#ensures { p.ref.n == Nat.Succ(old(p.ref.n)) }` 可在两次连续调用中推出总共增加二。这个后件允许改变 `ref`，还要限制对象身份时须另写 `#ensures { p.ref == old(p.ref) }`。若还要证明两次选到的对象分别保留互相冲突的值，需要额外的别名条件。 [新旧对象和别名反例](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectFieldPostTest.kt)

一个后件内的后续观察可以依赖前一次读到的值，包括按 `owner.store.n` 决定 `owner.store.data.snapshot()` 的长度。容量变化时可以把长度与快照装入同一个依赖记录再比较。 [跨库重放和伪造依赖反例](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectInterfaceReplayTest.kt) · [更换存储并核对数组身份](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/NominalObservationJvmTest.kt)

两个对象参数可以是别名。`#ensures { dst.target == old(src.source) }` 引用调用入口堆的源值。在先读源字段再写目标字段的程序中，检查器分别核对读的位置、实际回复和目标字段的类型。

返回新对象时，后置条件可读取 `result` 的可变字段，包括继承的字段。检查器按实际分配位置、字段注册和退出堆核验所声明的值。例如工厂可用 `#ensures { Valid(result.count) }` 检查发布时的状态。独立调用方以本次实际返回的引用取得签发的字段事实。 [薄接口重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/ThinLibraryInterfaceTest.kt)

程序后件可以包含连续的条件，例如 `P -> Q -> R`。当调用方已在当前证明中建立 `P` 和 `Q`，就能逐个应用并得到 `R`。若两个形参实际引用同一个对象，经实例化的两个前提完全相同，可以复用同一份证据。缺任意一项都不能直接取得结论。[连续应用与反例](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectFieldPostTest.kt)

共享对象也可用同一个谓词声明调用前提和两类后置条件。经别名恢复 `Valid(cell.count)` 后，如果实际选中的虚方法只获准写 `cell.visits`，调用方可用公开写范围和实际字段保持证据证明 `Valid(cell.count)` 在正常和异常退出时都成立。方法的公开写范围扩大到包含 `count` 时，调用方须重新证明该条件。

## 10.3 局部证明与控制流

[`check { P }`](12-flow-proof-primitives.md#121-局部-check) 返回 `P` 的证明。`val h = check { P }` 用 `h` 绑定它，单独写 `check { P }` 则留下匿名事实。两种写法都可以附加 `by proof { … }`。省略证明块时，自动推导使用定义相等、值绑定和逻辑结构。比如已知合取时可以取出两项，分别证得两项也可以建立合取。

`Bool` 条件与模式守卫提供实际分支的等式，命题条件提供肯定或否定证据。分支汇合后的事实须在每条可达路径上成立。数学关系的推导使用对应的已核验定理。

局部状态更新后，调用前提以新的实际值建立。可变字段作为实参时，证据针对该次读取的值。即使通过别名修改字段，下一次调用也要针对新读取值取得证据。保存在 `val` 中的旧快照仍可使用它自己的证据。安全索引前提须同时对应本次调用的列表和索引。

`ghost val saved = cell.value` 在当前堆建立只供证明使用的快照。`check { saved == expected } by proof { @exact(refl) }` 可在核验该次快照的实际值后使用定义相等。有局部堆证明的有限工作体可以在编译时建立完成证据，公开的终止承诺由 `#terminating` 声明。 [局部快照与重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/ThinLibraryInterfaceTest.kt)

[更换依赖存储](../../examples/program-contracts/replacement/cells/Store.lym)先尝试安装候选记录，再由 `finally` 安装最后一份记录。前一个调用只写存储字段时，检查器可以用备用数组在入口处的实际位置证明清理后的内容。若前一个调用也可写备用数组，这条保持性就需要额外依据。使用之前的容量和另一份记录的数组会在类型检查时失败。

在调用前后分别保存 `xs.snapshot()` 时，中间的 `check` 可以使用被调函数的写范围证明两次快照相同，即使函数出口没有声明这条等式。核验沿用首次观察的数组身份，按实际写入上界检查它是否会受影响。把被调函数的范围从 `#modifies {}` 放宽至 `#modifies {xs}` 后，需要另有保持性证明。[中间快照及反例](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectAccessTest.kt)

## 10.4 递归

每次递归都按本层实参实例化前提和依赖索引。可在调用前用 `if` 判断新实参，或用 `using` 提交针对新实参的证明。递归下降的具体要求见[结构递归、度量与良基关系](08-effects-purity-termination.md#81-结构递归)。

函数自身的后置条件不能在函数体中提前假设。需要归纳的 `#ensures` 应使用显式归纳，并量化适当的参数。

[有状态的互递归](08-effects-purity-termination.md#互递归)允许成员采用不同数量的参数，结果类型可依赖实参。对带 `#terminating #nothrow`、静态前提和 `Nat` 下降量的成员，先核对调用前提，再检查下降。调用返回后可以继续访问之前获准的位置。[异签名互递归样例](../../tests/fixtures/program-contracts/surface/MeasuredHeapPeers.lym)中的两个成员都返回 `Vec<n>`。其中 `left` 调用 `right` 时保持同一度量，展示了按成员次序下降的规则。在 `right` 的末尾匹配 `n` 时，零分支检查 `Vec<Zero>`，后继分支检查 `Vec<Succ(k)>`。分支另保留入口值与构造器的等式，用于证明传给 `left` 的 `k` 小于本次入口度量。该等式和静态前提都不作为运行参数传递。相关限制见[互递归](08-effects-purity-termination.md#互递归)。

同一调用者可在一个堆上依次调用采用不同异常上界的递归组。各组的完成定理须能在调用者的异常类型、当前堆和实际登记表中使用。处理器接收本次逸出的异常及包含已完成写入的堆。独立客户端可使用已发布成员的接口取得该定理，成员的私有工作体可以保持不透明。 [异常类型的解释](../../prelude/lym/program/linking/ExceptionCarriers.lymx)

## 10.5 循环

以下为 [倒计数示例](../../tests/fixtures/language/verified-loop-countdown.lym) 的循环头片段。

```lym source=../../tests/fixtures/language/verified-loop-countdown.lym
    while (countdownActive(remaining))
        #invariant { mirror == remaining }
        #invariant { remaining == mirror }
        #decreases { remaining }
```

| 控制流位置 | 待证明的条件 |
| --- | --- |
| 首次到达循环头 | 所有已声明的 `#invariant` 成立。 |
| 循环体执行到末尾或通过 `continue` 返回循环头 | 更新后的状态仍满足不变式。`while` 若声明了 `#decreases`，度量须严格下降。 |
| 守卫为假或遍历自然耗尽 | 满足所有 `#exits`。有限 `for` 可使用完整遍历的证据。 |
| `break` 离开本层循环 | 满足所有 `#exits`，此时没有自然耗尽的证据。 |
| `return` 或异常越过循环 | 按实际控制流检查函数返回或异常路径，不承担本层回边或 `#exits` 义务。 |

`while` 参与终止保证时必须有下降量。`break` 穿过 `finally` 时，出口命题使用清理后交给循环出口的状态。若清理改变了控制流，按新的转移检查契约。 [while](../implementation/checked-while.md) · [for](../stdlib/checked-for.md)

有下降量的循环可以在不变式中引用函数的固定类型参数和值索引。例如对 `<A: Type,n: Size>`，可以同时维护 `#invariant { y == x }` 和 `#invariant { natLe(i,n.toNat) }`。前者比较类型为 `A` 的当前值与初值，后者将变化的计数与固定界限联系起来。两者都要在实际回边重新建立。 [泛型不变式与独立重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/StableMutableStateTest.kt)

`#invariant { counter.count == current }` 可以把实际堆中的字段与局部变量关联。进入循环时须由该次读取或已有事实建立等式。每条 `continue` 或自然回边须在本轮全部写入后重新建立等式。

循环可以单独要求保持入口快照。例如 `#invariant { src.snapshot() == before }` 约束每轮回调之后的数组。即使外层函数没有声明数组后件，检查器也会在该次调用的入口确定读写范围。若回调只允许写入能证明独立的计数器，原数组仍可用于下一轮。若放宽为还可改写 `src`，则须另证写后内容。[每轮两次调用、扩大写范围的反例和独立重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/MeasuredLoopHeapPostTest.kt)

在 [`sumMapped`](../../tests/fixtures/program-contracts/surface/SumMapped.lym) 中，循环同时维护输入数组的快照、累计值和已处理的项数。匹配到 `Zero` 时，可以把关于剩余项数的不变式用于零值分支。此时证明的 `subtotal.processed == n.toNat` 与 `acc.count == plus(initialCount,subtotal.processed)` 一起推出最终计数。函数返回时还要证明累计结果正确，且未修改的 `acc.spare` 等于入口值。三个条件针对同一次执行的退出状态。

写入 `acc.sum` 和 `acc.count` 后，数组快照依然可用，因为这两个字段属于普通对象，而数组存储属于另一处分配。两个数组参数则可能指向同一数组。若要在写入 `b[i]` 后继续使用 `a` 的旧快照来描述当前内容，必须证明这次写入没有改变所观察的内容。 [快照与别名检查](../../src/toolchain/src/test/kotlin/lymc/toolchain/MeasuredLoopHeapPostTest.kt)

同时观察同一对象的多个字段时，更新一个字段要保留其他仍被观察的字段。按语义，即使省略下降量，不变式也约束每个可达的循环头，`break` 后的语句照常检查。[多个字段](../../tests/fixtures/program-contracts/surface/FramedFieldInvariants.lym) · [可持续运行的循环](../../tests/fixtures/program-contracts/surface/UnmeasuredFieldInvariant.lym)

**当前检查器的限制。** 普通程序中的 `while` 若在不变式中观察堆字段，所在函数须承诺终止，循环须声明 `#decreases`。仅涉及局部值的不变式不受这一限制。 [循环检查](../../src/frontend/src/main/kotlin/lymc/elab/EffectProgramElaboration.kt)

没有终止承诺时，普通循环可省略手写不变式和下降量。函数内新建对象的位置由该次分配建立。若循环退出后读取字段并在 `#ensures` 中约束返回值，证明使用实际退出堆和此时成立的不变式。例如上面倒计数示例中 `countToZero` 的 `#ensures { result == Zero }` 对每次正常返回成立，无论有没有声明终止。

## 10.6 异常路径

### 异常来自哪里

| 出现异常的位置 | 可以使用的契约 |
| --- | --- |
| 求值实参 | 后续实参、前提判定和函数体都未执行，不能使用被调函数的出口保证。 |
| 运行前提判定 | 函数体尚未执行，不能使用其 `#ensures throws`。处理器接收前提失败抛出的异常。 |
| 函数体内，异常被内部处理后正常返回 | 要证明 `#ensures`。调用者可用返回保证满足后续调用的前提。 |
| 异常从函数体逸出 | 要证明已声明的 `#ensures throws`。此路径没有 `result`。 |

处理器可用失败时仍成立的事实和模式绑定的异常对象。前提判定失败时没有该前提的成功证据。从异常推出其他性质需要相应的定理。

### 恢复与无异常保证

```lym
class Failure() : Exception("failed")

fun read(flag: Bool, failure: Failure): Bool #throws Failure
    #ensures { result == true }
= if (flag) true else throw failure

fun recovered(flag: Bool): Bool #nothrow
    #ensures { result == true }
= try { read(flag, Failure()) } catch { case failure: Exception => true }
```

`recovered(false)` 的返回值来自处理器。若处理器改为返回 `false`，就无法证明后置条件。

以下规格片段表示显式证明无异常的形式。证明目标是 `outcome.isOk() == true`，因此可按正常返回接口使用成功值。当前检查器对显式证明的限制见[无异常保证](08-effects-purity-termination.md#84-无异常保证)。

```lym
fun certified(failure: Failure): Bool #nothrow by proof { @exact(refl) }
    #ensures { result == true }
= read(true, failure)
```

### 异常后置条件

在证明异常出口的堆后件时，直接调用可使用被调函数的公开 `#nothrow` 保证。检查器将[同一次调用的无异常证明](../../src/toolchain/src/test/kotlin/lymc/toolchain/NominalObservationTest.kt)用于当前实参和入口状态。该保证仅排除函数体抛出的异常。调用前的动态判定仍可能失败，后续语句也可能抛出异常。仅检查到达的出口时，不要求函数另有终止保证。这里的自动组合适用于无需额外回调或虚调用凭据的具名程序。

普通顶层函数和非虚实例方法可用 `#ensures throws` 约束函数体逸出的异常。调用方可在非递归直接调用中使用该保证。分组函数在最后一组使用全部实参实例化该保证。

异常上界须覆盖所有公开异常。省略 `#throws` 时使用默认的 `RuntimeException`。命题中的 `error` 具有该上界类型。每个异常出口都须证明该命题。`#nothrow` 不能与 `#ensures throws` 并用。当前检查器要求自动建立异常后置条件，不接受条款后的显式 [`by proof`](#102-ensures)。处理器在接收本次调用的异常时可以使用证据，所捕获的仍是原异常对象。

```lym
fun reject(message: String): Bool #throws Exception
    #ensures throws { error.message == message }
= throw RuntimeException(message)

fun recover(message: String): String #nothrow =
    try { reject(message); "accepted" } catch {
        case caught: Exception => {
            check { caught.message == message } by proof { @assumption() }
            caught.message
        }
    }
```

命题可以读取稳定字段。异常后置条件涉及可变状态时，使用本次进入函数体时的堆与异常退出堆。

共同执行入口支持在写入一个可变字段后立即抛出异常。普通函数可声明 `#ensures throws { (error == selected) ∧ (cell.count == v) }`。公开定理对每次实际异常退出都成立，使用该次抛出的对象及退出堆中同一字段的值。

在直接调用的单一同型处理器入口，第一条匿名 `check` 可以使用这项后置条件，同时核对捕获的实例和该字段的值。处理器随后写入同一字段时，后续断言须对新状态另行取证。仅声明异常上界的回调仍能传递异常和写入后的堆。其接口只承诺该上界。 [普通源码示例](../../tests/fixtures/program-contracts/surface/RaisedFieldPost.lym)

显式堆模型的窗口契约约束实际读写位置和两个出口的堆。原有别名可观察函数抛出异常前已完成的写入。 [堆窗口契约](../stdlib/scoped-buffers.md#单对象窗口契约) · [实现对应](../implementation/function-contracts.md)

### 显式返回 Result

显式返回 `Result` 的普通函数仍以整个返回数据作为 `result`。处理器可以对一次真实的显式结果匹配使用失败定理。例如先绑定实际结果并保持它与验证函数的等式，在错误分支将该等式细化后交给已证定理。失败载荷本身不提供该等式。保守验证失败只证明该次判定失败，不能从单向可靠性反推下标越界。 [异常实现](../implementation/checked-exceptions.md)

## 10.7 为普通程序发布独立定理

证明模块可以导入已发布的程序，并为该程序的公开计算入口签发定理。命题可以通过 `LinkedComputation` 描述一次运行的实际入口状态、退出状态和登记表。提供方公开 `recordEntry(m,n)`，证明包证明每次完成运行都保留开始时已登记的闭包。该结论使用 `EntryRuns` 与 `RegistryGrowth`。 [公开计算入口](../../examples/program-contracts/user-proofs/provider/act/Entries.lymx) · [证明包](../../examples/program-contracts/user-proofs/proof-author/laws/Updates.lymx)

最终客户导入程序和证明包各自签发的接口，按定理的真实参数应用具名结论。以下定理使用两个实际接收者的等式，并组合准备状态与登记表保持两项保证。

```lym source=../../examples/program-contracts/user-proofs/client/thirdparty/Use.lymx
public theorem sameEntryAndGrowth(first: Meter,second: Meter,n: Nat,same: first == second):
    And<SamePreparation(recordEntry(first,n),recordEntry(second,n)),IssuedRowsSurvive(recordEntry(first,n))> by proof {
    @exact(And(sameReceiver(first,second,n,same),issuedRowsSurviveUpdate(first,n)))
}
```

这些结论绑定实际公开计算。改用同签名的 `clearEntry` 时，客户须为新的命题取得证据。 [独立证明项目](../../examples/program-contracts/README.md#第三方为已发布的工作体证明定理)

### 带参数和前提的程序入口

当预期类型是 `LinkedComputation` 时，逻辑项可以引用已有受检入口的程序。入口绑定实际泛型参数、静态值索引、接收者和各实参，随后按声明顺序取得入口观察和前提证明。可以用 `using` 按名交证。以下[提供方](../../tests/fixtures/proofs/worker-evidence/contract/nested/Choice.lym)把静态索引取为实际参数 `n`，并给出该次应用所需的等式。

```lym source=../../tests/fixtures/proofs/worker-evidence/contract/nested/Choice.lym
public ghost fun entry<A: Type>(flag: Flag, item: A, n: Nat, fail: Bool, issue: RuntimeException):
    LinkedComputation<Unit,RuntimeException,A> #transparent =
    caller<A,n>(flag,item,n,fail,issue) using (slot = eqRefl(n))
```

- 对有运行判定的前提，逻辑引用同样须给出证据。此处取得通过入口判定后的计算。判定失败发生在进入这段计算之前，仍须在外层调用中核对。计算的错误类型由实际工作体和登记表决定。
- 前提观察可变字段时，必须在已有该接收者和该字段的当前观察的作用域中引用。例如，全函数在静态前提中观察两个对象的字段，就可以在后件中使用这两项观察。检查器按接收者和字段选取隐藏实参，不能在普通参数列表里另填值。[入口观察与实际写入](../../src/toolchain/src/test/kotlin/lymc/toolchain/EffectFieldPostTest.kt)
- 跨库引用需要提供方在发布接口中保留这一计算入口。公开名称和签名相同仍不足以替换其实现附件。当前直接入口适用于固定层级的调用，支持带泛型的直接工作体和非虚方法。需要对泛型工作体本身登记递归组或循环、额外的泛型派发表项或虚派发时，不能直接使用这个入口。

[总正确性](../../prelude/lym/program/semantics/EntrySafety.lymx)用 `EntryWpAt` 同时约束同一入口和初态下的请求、可推进性、终止及两类出口。[组合定理](../../prelude/lym/program/semantics/TotalContracts.lymx)中的 `performWp` 使用实际请求、应答和后态。上例的 `actual` 假设这次字段写入在入口状态可完成，只允许这次写入，并证明正常返回原值和抛出原异常时都保留写入后的状态。[独立客户](../../tests/fixtures/proofs/worker-evidence/contract/used/Choice.lymx)将该结论用于自然数实例。改变写入位置、返回值或异常对象均不能沿用原证据。

两次调用顺序组合时，`composeTerminatingCalls` 要求两个实际句柄各自满足契约。第一次成功后，须根据实际返回值和后态证明第二次调用的准入、访问范围和终止要求。第一次抛出异常时，组合直接采用这次异常和它的后态，不要求第二次调用能够执行。

[两次调用的客户证明](../../tests/fixtures/proofs/total-calls/twice/Compose.lymx)把同一句柄第二次调用的入口前提收紧为堆未变，终止保证限定在参数与初值相同时。客户用第一次调用的后件分别证明这两个条件。独立复核还须取得[登记环境中的实际句柄证明](../../tests/fixtures/proofs/total-calls/selectedhandler/Handler.lymx)。
