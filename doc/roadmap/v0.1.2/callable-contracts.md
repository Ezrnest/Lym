# 函数契约与高阶组合

[版本计划](README.md) · [可变索引与对象状态](dependent-state.md) · [容器验收](array-list.md)

一个库应当能只凭回调的公开契约证明 `twice` 或 `fold`，客户再用自己的闭包实例化这个证明。现有 [CallContract、FnSatisfies 与 refineFnContract](../../../prelude/lym/program/semantics/FunctionContract.lymx) 已给出入口、前缀、出口、终止及精化的语义基础。v0.1.2 要把这些能力贯通到源码函数类型、实际调用与公开工件。

## 一次应用的契约

沿用[参数分组与函数签名](../functions-and-decisions.md)。每组有自己的参数及依赖关系、成功返回类型族和契约。实例化泛型、替换依赖参数、取别名、返回函数及跨库恢复都须保留组边界。`A -> B -> C` 要求两次应用，`(A, B) -> C` 要求一次应用。两者在后端可以有相同的直接调用布局。

对签名 `S`，契约 `C = (P, QN, QX, E, G)` 约束同一次实际调用。设 `H₀` 为进入函数体时的堆，`a` 包含已求值的接收者和实参。

| 组成 | 源码条款 | 核验要求 |
| --- | --- | --- |
| 入口 `P` | `#requires`、`#requires static` | 在 `H₀` 上建立前提，后续条件可使用先前绑定的证据 |
| 正常出口 `QN` | `#ensures` | 在实际正常后堆上使用入口观察和本次 `result` |
| 异常出口 `QX` | `#ensures throws` | 保留逸出异常的身份、载荷和实际后堆。该分支没有 `result` |
| 效果上界 `E` | `#reads`、`#modifies`、`#throws` | 核对每个可达前缀的真实访问和最终逸出的异常。写后恢复也发生过写入 |
| 其他保证 `G` | `#noescape`、`#pure`、`#terminating`、`#nothrow`、`#total` | 按发布通道检查非逃逸，分别建立纯性、终止和无异常保证。`#total` 要求后三项同时成立 |

所有可调用值共享这套关系，包括普通函数、泛型与依赖函数、lambda、扩展和绑定方法、虚方法及部分应用。进入类型、命题或定义相等归约的全函数还须有受检的逻辑计算表示。声明透明性单独控制跨模块展开。

### 求值、绑定与判定

1. 按源码顺序求值接收者和本组实参，各一次。绑定方法保存本次接收者的身份，部分应用保留已传值。尾部规格约束最后一组，保存前缀时不预读未来的堆。
2. 按公开调用视图依次建立前提。静态前提必须有证明。普通前提优先复用有效证据，缺少证据时只在允许的程序位置调用相应判定器。抽象命题须显式提供可执行的判定依据才能动态检查。
3. 堆相关判定须与命题一致，有限完成，不逸出语言异常，不产生可观察写入或外部交互。实际读取计入调用者的效果。证据依赖的位置必须稳定到函数体入口。
4. 实参或前提判定失败时保留已发生的效果、失败顺序与实际异常。此次没有进入函数体，不能使用它的出口保证。进入后才解释该次 `old`，正常和异常后件分别交给实际后继。

验收时用同一个部分应用先后调用两次，在中间经别名改变对象。第二次须依据新状态检查前提。带值索引和动态前提的分组函数也须可作为回调传递。参见[现行调用规则](../../language-reference/10-contracts.md)与[跨库分组调用测试](../../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/GroupedLibraryJvmTest.kt)。

## 精化与具名契约

目标写法中，`twice` 看不到 `f` 的实现。

```text
type PositiveTransform =
    fun(x: Nat): Nat
        #total
        #requires static { x > 0 }
        #ensures { result > 0 }

fun twice(f: PositiveTransform, x: Nat): Nat
    #total
    #requires static { x > 0 }
    #ensures { result > 0 }
= f(f(x))
```

入口的 `x > 0` 允许第一次调用。第一次实际返回的后件允许第二次调用，第二次的后件给出最终结论。接受对所有自然数有定义且保证正结果的实现。拒绝只允许 `x > 10` 的实现，也拒绝只保证结果非负的接口。

实际函数用于公开签名时，先核对分组、参数和依赖结果类型，再在相同接收者、实参与合法入口上证明以下条件。

- 公开前提蕴含实现前提。
- 实现的正常和异常后件分别蕴含公开后件。
- 实际读取、写入、逸出异常和发布行为落在公开上界内，并兑现所需的纯性、终止和非逃逸保证。

函数赋值、覆写、回调传参、返回闭包和跨模块替换共用这些条件。经父视图调用时执行父视图的公开判定，以精化证据建立实现前提，实际工作体只调用一次。动态派发须覆盖允许的实现，不能循环借用尚未建立的终止承诺。用[绑定虚方法](../../../examples/program-contracts/bound-slot/virtualcontainer/BoundSlot.lym)和[两个回调实例](../../../tests/fixtures/program-contracts/surface/TwoCallbackEntries.lym)检查接收者与捕获。同签名闭包之间不得互借证据。

具名规格优先用受检的逻辑定义或 `ghost` 函数构造。沿用普通名字解析、导入、泛型和可见性规则。`#sorting(xs, order)`、`#satisfies(C)` 为目标写法。是否增设 `contract` 声明语法另行核定。

| 构造 | 合成规则 |
| --- | --- |
| `ContractFragment(S)` | 先实例化并合成，再补缺省值。前提保持顺序，后件在同一出口共同成立。省略写范围保留未指定状态，`#modifies {}` 明确禁止写入入口已有位置 |
| `Contract(S)` | 完整契约确定公开入口。追加条件须有精化证明，不能靠附加前提排除已有合法调用 |
| 访问与异常上界 | 一个集合中的成员取并集。多份上界同时约束同一次执行，不能靠取并集放宽其中任一承诺。首期无法归一化时要求写出明确的单一上界 |

例如排序规格可组合长度保持、元素与重复次数保持、有序性三个片段。各算法分别证明同一份公开契约。更多组合条件见[统一契约系统](../unified-contract-system.md)。

## 效果与契约多态

`Effect` 是完整契约中可独立比较和组合的效果投影。先支持显式静态参数、结构化推断、范围包含和上界求解。复杂的依赖关系由作者提供组合定理。仅有效果上界不能推出终止性。

以下目标写法把固定输入和输出的契约简记为 `Contract<A, B>`。外层构造闭包，内层每次调用才执行 `f` 与 `g`。

```text
fun compose<A, B, D, F: Contract<A, B>, G: Contract<B, D>>(
    f: (fun(x: A): B #satisfies(F)),
    g: (fun(y: B): D #satisfies(G))
): (fun(x: A): D #satisfies(composeContract(F, G))) =
    { x -> g(f(x)) }
```

`composeContract` 必须证明 `f` 的每个可达正常结果及其后堆足以满足 `g` 的入口条件。`f` 抛出时跳过 `g`。`g` 抛出时保留两次已发生的效果。若有动态判定或调用适配，还要计入相应的读取和失败分支。创建闭包时产生的效果单独计入外层。

### 遍历与回调

同一遍历函数可用 `fun(x: A): B #effects(E)` 描述回调上界。遍历自身的读取、分配、写入和每次实际回调都要计入组合。若目标位置依赖前次返回或后堆，就在每一步重新实例化范围，再核对[外层的入口范围](dependent-state.md#入口范围与模型稳定性)。

- **全函数。** 对可在逻辑中应用的 `f`，证明 `map` 保持长度，且每个结果元素等于对相应输入应用 `f` 的结果。带状态的调用使用实际返回关系，证明不得重跑回调。
- **状态回调。** 设每次成功调用都使独立计数器加一。由循环不变式证明处理完 `k` 项时计数为入口值加 `k`。每次回调的 `old` 都取自该次入口。后续写入可能使前一步关于当前堆的事实失效。
- **异常与终止。** 使用已完成前缀和失败调用的真实后堆证明异常后件。有限输入仍需要每个实际进入的回调和判定都能完成，才能推出遍历终止。见[原地转换的异常验收](array-list.md#原地转换中途失败)。

下面给出带状态回调的目标写法。要求容器的表示与计数器字段相互独立，这项条件须由封装规律或显式分离证据建立。

```text
fun forEachCounted<A>(
    xs: ArrayList<A>,
    counter: Counter,
    action: (fun(x: A): Unit
        #terminating #nothrow
        #reads { counter.value }
        #modifies { counter.value }
        #ensures { counter.value == Nat.Succ(old(counter.value)) })
): Unit
    #terminating #nothrow
    #reads { xs.storage, counter.value }
    #modifies { counter.value }
    #ensures { counter.value == old(counter.value) + old(xs.size).toNat }
```

若 `counter.value` 初始为 10，输入有三项，则回调依次以 10、11、12 为入口计数，遍历的后件得到 13。将回调换成只保证“计数不减少”的实现，调用方就没有逐次加一的依据，须拒绝该替换。
