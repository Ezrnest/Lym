# 效果映射夹具

`Effect(map)` 约束映射器每次调用终止、无异常并返回 `map(x)`。回调可更新与输入数组和累计器分离的日志。下列源码保留了值后件、回调身份及具体访问范围的不同组合。

- [EffectfulMappedSamples.lym](../surface/EffectfulMappedSamples.lym) 对不同槽位各调用一次，核对返回值、累计器以及日志变化。
- [StoredFactoryArgument.lymx](review/StoredFactoryArgument.lymx) 用公开工厂定理恢复实际回调、捕获、登记表增长与调用范围。
- [IssuedScan.lym](review/IssuedScan.lym) 和 [StoredFold.lym](review/StoredFold.lym) 从对象字段多次读回同一签发实例。固定其捕获与登记证据，才能据此证明每轮更新。
- [Fold.lym](review/Fold.lym) 用实际数组回复及回调后件证明累计和、调用数和备用字段保持。[独立客户](review/StoredFoldClient.lym)转发这些后件。
- [Scan.lym](review/Scan.lym) 刻画入口回调缺少签发信息时的范围和终止义务。 [签发与范围定理](../../../../prelude/lym/program/semantics/callable/ScopedClosure.lymx)
