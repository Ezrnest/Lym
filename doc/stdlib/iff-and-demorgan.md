# 等价与 De Morgan 规律

构造性 Iff 由两个方向的函数组成。Iff 的组合和命题相容性保持原始前提，不用命题本身的等式替代逻辑等价。

`lym.logic.classical.iff` 与 `lym.logic.classical.demorgan` 提供显式排中律下的经典等价。包含一般 Sort 前件的蕴含规律保留空类型、数据和高层级类型的情况，不增加 Nonempty 或 choice 前提。

若需要从 Iff 获得 Prop 等式，必须显式使用命题外延性；函数等式还可能需要函数外延性。各原则独立分包，见 [逻辑公理](logic-axioms.md)。

这些规律由源码证明并交给 kernel 检查，不依赖固定外部文件范围或声明名册。
