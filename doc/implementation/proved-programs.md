# 程序、通用规格与执行

这些程序使用同一套 `.lym` 函数、规格、证明和 checked 执行。通用定理约束任意输入；闭合入口另外验证实际结果等式。所有程序使用普通源码库机制。

| 程序 | 核心规格 |
| --- | --- |
| [安全索引](../../tests/fixtures/language/daily-safe-index.lym) | 真实位置内容、可选与默认分支 |
| [带累加器的反转](../../tests/fixtures/language/packages/examples/prototype/verifiedListAccumulator/verified-list-accumulator.lym) | 与结构递归定义的等价及往返性质 |
| [自然数归并排序](../../tests/fixtures/language/daily-natural-sort.lym) | 闭合结果证书、重复值及边界回归 |
| [可选列表插入](../../tests/fixtures/language/pattern-list-insert.lym) | 整体与字段同时使用、剩余分支、与 `Option.map` 插入的一般等价 |
| [十进制解析](../../tests/fixtures/language/packages/examples/dailyParseResults/daily-parse-results.lym) | 安全下标、首个非法 UTF-16 码元和原始位置 |
| [循环倒计时](../../tests/fixtures/language/verified-loop-core.lym) | 循环不变量、下降与独立层级的数据分量 |

程序回归同时运行空输入、边界和泛型实例，复核 trust summary 与实际候选证书；错误实现使用原通用规格拒绝。定义、定理和运行入口不按历史 API 名册冻结。

严格绑定、调用顺序、闭包和递归激活另有执行次数检查。结果等式不证明数据阶段的执行次数，见 [执行边界](checked-core-execution.md) 与 [共享](checked-source-sharing.md)。
