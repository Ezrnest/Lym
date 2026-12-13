# Checked `.lym` 局部状态

普通 `.lym` 的 `fun` 现在支持有初值的局部 `var` 及对该变量赋值。
赋值先在更新前的状态中检查右侧，再更新当前值；变量类型保持固定。源码仍生成普通
checked core 函数，`run` 执行证明引用的同一定义，不添加可变存储内核规则或信任入口。

```lym
public fun advance(n: Nat): Nat #ensures { result == Nat.Succ(Nat.Succ(n)) } {
    var current: Nat = n
    current = Nat.Succ(current)
    val saved: Nat = current
    current = Nat.Succ(current)
    check { saved == Nat.Succ(n) }
    return current
}
```

`val saved` 保存当时的值。已有 `check`、调用后置条件和证明别名也保留它们当时的实际
core term；更新 `current` 不会把关于旧值的证书改写成关于新值的证书。后续调用的
`#requires` 按更新后的值重新检查。旧值证明可以继续用于不可变快照。

## 固定索引与循环状态

效果程序分别记录局部变量的声明类型、声明处的词法深度和当前值的槽位。每次进入新作用域时，检查器按新增绑定数调整类型中的自由变量索引。赋值只更新值槽。分支汇合时，各条入边都要为同一个实例化类型提供值。

有下降量的循环在构造不变式时，同时收集命题和局部类型所依赖的固定值，以及确定这些固定值的类型所需的更早绑定。即使不变式没有直接提到 `map`，只要循环携带 `RunningSum<map>`，就要保留这个索引。`EffectLoopArguments` 用依赖对 `Sigma` 表达固定输入与后续槽位的依赖。代入本次循环的固定输入后，各可变槽位之间独立，仍使用普通积传递状态。

独立核验在实际的 Core 作用域中重建各槽位的类型，核对循环初值、回边和出口，以及对应的投影与证明。运行时布局也按核验时的作用域解析。同一控制点若有多次出现，各次的布局必须一致。异常恢复、清理以及单独提取的无度量循环仍要求携带闭合类型。 [固定索引与重放测试](../../src/toolchain/src/test/kotlin/lymc/toolchain/StableMutableStateTest.kt)

## 控制流与词法作用域

`if`、`when` 和语句位置的嵌套块继续使用现有 checked 消去与 continuation。
每条分支把外层已经存在的变量槽位传给后续代码；分支中的局部 `val`/`var` 和 pattern
名字不会泄漏。pattern 与外层变量同名时，它是新的不可变绑定，不能借该名字修改外层槽。
嵌套分支与提前返回仍按各自路径检查。合法的 guard/check/调用事实可以在该路径的
continuation 内以内部匿名证据保留；不会因此导出分支局部源码名字。

带契约的普通语句块在实际返回边上证明本次返回值满足后置条件。同一出口的多条保证合为一个命题，外层函数用相应投影发布各条保证。局部 `check`、带不变式的循环入口与回边、正常返回与异常保证都可以产生独立的内核定理。定理的参数来自该处仍需要的值和证明，调用点须提供这些参数。保存工件后可重放这些证书，源代码中的证明搜索只看可见的公开事实。

两个分支写入同一个局部变量时，纯函数可以用汇合处的输入参数检查一次后续语句。各入边把实际值传给同一个后继。如果后置条件需要特定分支的事实，检查器在对应入边的上下文中分别证明它。连续的独立分支可以共用后继，变量遮蔽、旧值和局部事实仍以原来的词法作用域为准。

段证书按所属函数、控制流边的种类和该类边的序号命名，源文件中移动行号不改变名字。循环的入口、回边、严格下降、带退出保证的 `break` 和自然退出都有各自的证明。归档按定理单独保存证明项。修改相邻分支后，核验器可在当前环境读取并重放原分支的证书；已改分支的旧证明仍须匹配当前命题。项目的源码编辑检查目前按文件调度。

点名重放通过安装版的内部 `lym-maintenance replay` 入口。它检查当前源码或指定的已签发依赖，报告实际核验的证明、公理与采信的公开声明。[重放命令](../../tools/README.md#维护入口)

当前支持推断局部变量类型，也支持显式类型。显式类型不能直接引用其它可变变量，
应先建立不可变 `val` 快照；赋值不会重新解释或改变变量的类型。
赋值给参数、`val`、未知名字，或把错误类型的值写入变量，均产生错误且没有 checked
program/运行结果。局部声明沿用现有禁止覆盖已有名字的规则。

### 局部变量的作用域

- 值表达式块可以更新自己声明的变量，但不能写外层变量。调用实参、初始化表达式或
  lambda 中的块不会悄悄丢弃对外层状态的写入，而是明确拒绝。
- lambda 不提供可变引用捕获；读取外层变量须先建立不可变快照。lambda 自己的参数
  可以与外层名字相同，它仍按普通词法绑定解释。
- 对象字段和数组槽位的更新沿用共享堆语义。多个引用指向同一对象时，段证明须根据公开的读写范围核对实际更新后仍可使用的事实。 [共享堆执行与保持证明](checked-core-execution.md)
- `while` 复用局部槽和控制流续接。递减量及不变式语义见 [已检查循环](checked-while.md)。

## 给循环使用的 flow 接口

实现位于 `CheckedSourceFrontend`，状态与源码名字分离：

```text
MutableLocalSlot(id: ESymbol, name: String, type: ETerm)
MutableLocalState(slot: MutableLocalSlot, value: ETerm)
BridgeEnv.mutableLocals: Map<ESymbol, MutableLocalState>  // key = slot.id
LocalInfo.mutableSlot: ESymbol?
```

`declareMutableLocal` 建立新槽。`withMutableValues` 更新已存在槽的值，供已检查赋值或
循环头状态重绑使用；它不创建新的 core binder，调用者必须先在环境中绑定新状态参数，
并负责值的类型检查。`resumeMutableState(scope)` 仅更新接收环境已有的槽，保留该路径的
实际证据为内部别名。分支 refinement 同步替换槽类型和值，槽 ID 始终稳定。

`translateFunctionDefinitionBlock(..., onFallthrough: ((BridgeEnv) -> ETerm)? = null)` 在每条
正常离开路径调用回调，传入细化后的最终环境。`PureContinuation` 保存终点并跨嵌套
`if`/`when` 传播；`expected` 继续沿现有路径细化。循环实现可以在回调中构造下一状态、
不变式保持和严格下降证书；循环体禁止提前返回等规则由循环入口检查。
