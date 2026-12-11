# 逻辑、公理与信任

基础逻辑使用普通归纳命题和受检定理。下表由工具链随附的五个 `trusted package` 分别提供。每个包独立签发，源码显式导入所需的包或声明。

| 包 | 原则 | 条件与计算边界 |
| --- | --- | --- |
| `lym.logic.classical` | `excludedMiddle(P): Or<P,Not<P>>` | 位于 Prop，不提供普通数据决定器 |
| `lym.logic.choice` | `typeChoice<A: Sort u>(witness: Nonempty<A>): A` | 显式非空证据，无计算归约 |
| `lym.logic.extensionality` | `propExt(P,Q,equivalence): P == Q` | 需要真实 Iff 证据 |
| `lym.logic.extensionality.function` | 依赖函数外延性 `funExt` | 独立 Sort/层级，逐点等式证据 |
| `lym.quotient` | `quotSound` | 给定 `R(a, b)`，得到 `quotMk(a) == quotMk(b)` |

构造性库包含 True、False、And、Or、Not、Iff、Exists、Nonempty 和相应消去规律。Exists/Nonempty 位于 Prop；不能从任意存在性证明提取运行数据。

## 选择与外延性

`lym.logic.choice.laws` 基于真实 Subtype 定义 `indefiniteDescription`、`choose` 与 `chooseSpec`。值与性质来自同一对象，派生规律有实际证书，不额外声明规格公理。

命题外延性和函数外延性独立导入。逐点相等、Iff、命题等式与函数等式各有不同类型；不能悄悄降低目标或增加未声明的原则。函数外延性目前作为显式公理提供，未由商类型推导。

包含非计算公理的 transport 不保证可归约为数据。经典可证明性与可执行性分别检查，结果认证不能用另算值替换不透明候选。

## 报告与检查

信任摘要逐项记录所到达模块的实际公理。一条导入也会带入它的传递依赖，包含由下游薄接口携带的公理。它按模块保守汇总。

[现场检查](../implementation/stdlib-check.md) 核对实际 checked 产物和信任证据；空 summary 表示没有额外用户公理，仍依赖 kernel/bootstrap 与源码解释的实现。

商类型的计算原语列入 `kernelRules`。写 `import lym.quotient.quotSound` 后，商等式公理列入 `trustSummary`。 [商类型](../language-reference/06-types-and-propositions.md#610-通用商类型) · [公理源码](../../prelude/lym/quotient/Sound.lymx)
