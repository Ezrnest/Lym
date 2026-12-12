# 17. 证明义务

证明义务是检查器要求建立的性质。它由声明、调用或控制流产生，每项证据都须对应相关程序点的实际值与状态。判断缺少哪项证据时，先看义务出现在哪里，再核对该处的实参、路径和堆。

## 声明与调用

| 来源 | 需要建立的性质 |
| --- | --- |
| [定理](05-declarations.md#54-定理与公理) | 在声明的参数和前提下，证明给出的结论。 |
| [调用前提](10-contracts.md#101-requires) | 按本次实参和入口状态实例化 `#requires`。`#requires static`、证明和类型中的调用以及 `.lymx` 中的调用须在编译期取得证据。允许动态判定的程序调用还须处理或允许判定失败的路径，除非已证明它不会失败。 |
| [正常返回](10-contracts.md#102-ensures) | 每条正常返回路径都要用实际的 `result` 和退出堆建立 `#ensures`，包括捕获异常后恢复并返回的路径。 |
| [异常逸出](10-contracts.md#106-异常路径) | 用实际的 `error` 和退出堆建立 `#ensures throws`。抛出前已发生的写入仍计入退出堆。 |
| [无异常保证](08-effects-purity-termination.md#84-无异常保证) | 前提成立后，`#nothrow` 要求没有语言级异常逸出。已证终止但仍有潜在失败路径时，须证明本次执行的 `outcome.isOk() == true`。 |
| [读写范围](08-effects-purity-termination.md#87-对象字段的读写范围) | 在每个可达的执行前缀上遵守已声明的 `#reads` 和 `#modifies`。写入后再恢复原值也算写入。 |
| [接口规律](13-formal-declarations.md#1382-formal-interface-与-formal-object) | 由 `object` 为实际提供的方法和字段证明接口中声明的各项规律。 |

## 局部状态与控制流

| 来源 | 需要建立的性质 |
| --- | --- |
| [局部事实](12-flow-proof-primitives.md#121-局部-check) | `check` 证明当前程序点的命题。后续使用该事实时，相关值和状态须仍与证据相符。 |
| [依赖匹配](11-proof-language.md#113-归纳与分情况) | 为分支中的索引等式、沿等式的类型转换和不可达性提供核心证书。 |
| [递归](10-contracts.md#104-递归) | 每次递归调用都要满足新实参对应的前提。按声明的终止方式检查结构下降、度量下降或良基关系。 |
| [循环入口与回边](10-contracts.md#105-循环) | 在初始化和每条回边上建立声明的 `#invariant`。带 `#decreases` 的 `while` 在每条回边证明严格下降，包括由 `continue` 形成的回边。 |
| [循环出口](07-expressions-statements.md#710-循环局部跳转) | 自然退出和 `break` 要满足相应的 `#exits`。有限 `for` 只有在自然耗尽时才提供完整遍历证据。异常越过循环时携带实际错误和状态，无须证明该循环的回边或局部退出条件。 |

## 义务未完成时

检查器可以利用局部事实、自反性和可见定理构造证据。自动推导失败时，可在支持的位置写出 [`by proof` 块](11-proof-language.md)，或先用 [`check`](12-flow-proof-primitives.md) 建立所需的中间事实。`lymc goal` 可[查询已到达的证明目标](19-diagnostics-trust-build.md#查询声明与证明目标)。

搜索不能临时引入公理。提交给内核的证书不得含有未解占位。若仍有未完成的义务，整个程序无法通过检查或运行。已通过检查的单个声明仍可提供诊断信息。 [逐声明证据](../implementation/declaration-evidence.md)
