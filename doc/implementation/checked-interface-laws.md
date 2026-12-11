# Checked interface law 与 lexical context 调用

泛型接口可以把方法、数据和 theorem law 组合为同一个 checked
record。实例必须提供 law 的有效证书；通过普通接口参数、限定成员名或 lexical context
调用方法时，使用同一个对象及其访问函数。没有增加公理、特殊名字放行或 kernel/runtime 规则。

```lym
public interface Retraction<A: Type> {
    public fun project(x: A): A
    public theorem stable(x: A): project(project(x)) == project(x)
}

public object Keep: Retraction<Bool> {
    public fun project(x: Bool): Bool = x
    public theorem stable(x: Bool): project(project(x)) == project(x)
        by proof { @exact(refl) }
}

public fun <A: Type> twice(context ctx: Retraction<A>, x: A): A =
    ctx.project(ctx.project(x))

public theorem collapse<A: Type>(context ctx: Retraction<A>, x: A):
    twice(ctx, x) == ctx.project(x) by proof { @exact(ctx.stable(x)) }

public fun main(): Bool = withContext(Keep) { twice(true) }
```

## 证明与执行使用的结构

接口字段按源码顺序形成依赖 telescope。law 的命题可以引用前面已经声明的方法、数据及
law；这些名字是当前记录的字段绑定，不会误取同名全局声明。law 必须属于 `Prop`，并成为
构造器必须接收的证明字段。方法和 law 的访问函数均由现有 record recursor 生成，并接受
普通核心检查；law 返回类型中的先前字段被替换成同一接收者上的 checked 访问函数。

对象按字段顺序代入自己的实际实现。每个方法体先核对其声明类型，再核对接口要求；每个
proof member 先证明自己的声明，再把得到的 theorem 与该对象实际方法对应的接口 law
核对。仅证明另一条真命题不能满足接口约束。缺少字段、错误证书、与接口不同的命题都会
拒绝对象，整个 check 不产生可运行程序。对象的公开方法也定义为该对象的访问函数，避免
另存一套可执行方法和一套被证明的方法。

`Retraction.stable<A>(ctx, x)` 和 `ctx.stable(x)` 都读取 `ctx` 内的证明；
`Keep.stable(x)` 是实例实际验证过的 theorem。包含 `False` law 的接口本身可以是合法类型，
但不能凭该接口声明产生 `False` 证明或构造无证书的对象。

接口方法可使用 `#throws ReadFailure`、`#throws {ReadFailure, FormatFailure}` 或 `#nothrow`。错误上界进入方法字段的 checked 回调类型。实例的实际方法可以证明无逸出或采用更窄的上界，字段适配继续核对成功值与每种错误。调用方直接调用、使用限定名或传递方法值时都依据同一字段类型。方法实现的 `#nothrow by proof` 证明它自己的结果确实成功。 [带契约的读取接口](../../examples/modules/checked-read-callback/src/reader/Api.lym)

逐声明证据对这种完整接口和它的 proof-field/accessor 使用 `CHECKED_DEFINITION`；
这表示结构约束及访问定义已检查，**不是无条件的 `VERIFIED_THEOREM`**。
对象 law 在实际证书及接口要求均通过后才记为 `VERIFIED_THEOREM`。接口默认 body、没有
任何字段的接口以及没有显式目标接口类型的对象均报错。
失败前已经取得的真实产物只保留为诊断证据，模块有错误时禁止运行。

## 带契约的方法值

接口和对象的普通方法可以声明 `#requires` 与成功 `#ensures`。检查器把前提接在普通实参之后，作为方法值的显式依赖证明实参。公开保证进入成功值的 `Subtype`，实现用现有的成功路径证明构造该值。可能抛出的回调沿用方法声明的错误上界，成功分支携带该 `Subtype`。实现可提供较窄的错误集。

读取回调从实际接口记录投影。跨模块接收者用同一记录的字段建立索引前提，将读取结果解包后取得成功证明，并用该证明满足下一次调用。普通函数适配可以写 checked 包装，为目标函数允许的输入提供前提、处理错误并提取值。带契约的运算符、词法 context 参数、方法自有泛型参数和显式 `#nothrow by proof` 目前给出定位诊断。 [跨模块读取](../../examples/modules/checked-read-callback/src/client/Main.lym)

实现可以声明较弱的前提和较强的保证。若方法类型不同，检查器在公开前提下生成实现前提的证书，再从实际成功值中取得实现的保证，建立公开后置条件。包装保留同一接收者并执行一次实现。错误按公开上界传播。适配沿用普通契约义务的证明搜索。需要额外推理时，可在实现处写 checked 包装并给出证明。 [非定义相等的读取实现](../../examples/modules/checked-read-callback/src/reader/Api.lym)

UCS 为字典方法与名义 `ref interface` 方法定义统一的契约精化规则。字典 law 继续绑定实际字典及其实现。引用协议按实际接收者派发，字典与引用协议间的显式适配须核对绑定对象、调用契约及对应证据。 [行为精化](../roadmap/unified-contract-system.md#行为精化与调用适配) · [引用协议路线](../roadmap/value-reference-semantics.md#对象身份与引用视图)

## 符号层级

接口可以在形参和字段中使用源码声明的层级，例如 `universe u` 配合
`interface KeyOrder<K: Type u>`。记录与访问函数沿用其实际字段所需的层级，结果至少位于
`Type 0`。同一个接口可用 `Keep.{0}<Bool>` 和 `Keep.{1}<Type>` 实例化。对象在
所选层级的构造器 telescope 上核对全部字段，方法和 law 都读同一份记录。
泛型库函数可使用 `context selected: Keep.{u}<A>`。层级取自实际接口和参数，无法确定时可显式给出。

## 父接口记录

单父接口可写作 `interface Tagged<Tag: Type, A: Type>: Retraction<A>`。
编译器按所给参数实例化父接口，并在子记录的第一个字段存放该类型的 checked 值。子接口自己
新增的字段和 law 可以引用这个 `parent` 绑定；实现子接口的对象用 `context val parent` 提供值。

派生 `ref interface` 的身份由父协议视图投影得到。类构造协议视图时，为同一对象取得受检父视图。JVM 核验父适配使用实际接收者或其单地址父类视图，然后用原生接口继承保留同一引用。已有协议实现的类继续使用其公开协议；后代开放方法的覆写仍由实际对象选择。 [引用协议](../language-reference/09-state-heap-snapshots.md#普通类的父视图)

```lym
public interface Tagged<Tag: Type, A: Type>: Retraction<A> {
    public fun tagged(x: A): A
    public theorem agrees(x: A): tagged(x) == parent.project(x)
}

public object TaggedKeep: Tagged<Nat, Bool> {
    public context val parent: Retraction<Bool> = Keep
    public fun tagged(x: Bool): Bool = parent.project(x)
    public theorem agrees(x: Bool): tagged(x) == parent.project(x)
        by proof { @exact(refl) }
}

public theorem inherited<Tag: Type, A: Type>(ctx: Tagged<Tag, A>, x: A):
    ctx.parent.project(ctx.parent.project(x)) == ctx.parent.project(x)
    by proof { @exact(ctx.parent.stable(x)) }
```

`ctx.parent` 与 `Tagged.parent<Tag, A>(ctx)` 调用同一个 checked 访问函数。继承多层时，
可重复使用 `.parent`。父方法与父 law 都在投影得到的同一个记录上选取。子接口可以只含
父字段；每个子对象都必须提供参数正确且具备完整方法与 law 的父记录。子接口和对象重复
声明继承到的成员会报错。跨模块调用方法和 law 时，正常导入和可见性规则继续生效。
公开命题和函数契约按接收者类型或 lexical context 实际选中的成员检查可见性。私有成员
可以在同一文件中的函数实现或证明体里使用。公开契约可以引用公开包装函数。

多父接口实例化各父记录的 telescope，按祖先声明和定义相等的实参共享字段。生成的受检访问函数从共享字段重建父记录，模块接口保留这些访问函数的透明定义。独立父接口的同名成员可以用 `as` 选定，位置构造器按字段顺序提供实际成员。引用协议的 JVM 视图则为同一实际接收者核对每个父接口适配。 [继承语义](../language-reference/13-formal-declarations.md#1385-共享父接口与实例推断)

## Lexical context 的范围

顶层 source `fun`、`theorem`、`axiom` 的普通调用可省略所有标记为 `context` 的参数。
elaborator 从当前函数或 theorem 的 context 参数、显式 `withContext` 引入的接口值和
可见的 `context val` 字段查找候选。匹配使用候选已检查的实际类型及调用中已有的依赖索引。
如果某个映射参数已经确定比较记录，词法候选也必须与该记录定义相等。
词法搜索还纳入可见的父接口投影。最近的适用词法层优先。同层先查精确类型，再查父视图，定义相等的字典在最终匹配组内合并。多个不同字典仍匹配时报告歧义，显式传入参数可以消歧。
词法查找缺少候选时，使用 `withContext(instance build, …) { … }` 启用的纯全函数合成实例。规则的 `context` 参数递归求解，搜索以目标路径检测循环并受预算限制。
命名 `withContext(selected = Keep)` 同时允许在 body 中显式使用局部名 `selected`。
普通局部接口值和计算得到的接口值也可显式引入，例如 `withContext(makeOrder()) { ... }`。
计算值在块内共享，数据执行按本次块的激活求值。

例中的 `twice(true)` 可以从当前唯一 context 推断类型参数及对象；在没有 lexical context
时，即使 `Keep` 已声明或被导入，也会拒绝调用。函数、定理应用和 operator resolution
最终都由普通 checked 应用/投影组成，context 解析本身不增加 trust entry。
`withContext(TaggedKeep)` 按具名对象的可见 `context val` 导出规则提供其 `parent` 投影。导出的上下文值使用对象已检查的字段，词法查找在调用方决定其可见性。具名对象的字段初始化作用域与调用方的局部绑定相互独立。
如果最佳层仍有多个同等匹配的不同父接口值，需要显式传入所选父记录。 [上下文参数](../language-reference/13-formal-declarations.md#1381-context-参数)

当前有以下边界：

- 继承成员可直接访问或以 `as` 选定父接口。覆盖、接口默认方法和派生 theorem body 仍待实现。
- 对象必须显式指定已检查的目标接口类型，并满足该接口的实际字段与 law。
- `object` 需要具体的目标接口实例。泛型函数可以接受或构造接口值。一般 `max` / `imax` 方程与泛型 `object` 仍待实现。
- 成员依赖遵守源码顺序。前向字段查找和对象自身递归仍待实现。
- 接口方法自身 context 参数的省略插入仍待实现。
- context 省略用于完整 source 声明调用；不把高阶函数值或 bare `@apply` 自动搜索扩展成
  全局实例系统。完整对象的函数/证明 payload 仍不保证可由运行器显示，方法结果可正常执行。
