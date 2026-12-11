# Bool 运算与命题反射

`lym.logic.bool` 提供 checked `boolNot`、`boolAnd`、`boolOr`、`boolXor`。它们按构造器分支定义，程序与证明使用同一核心定义。

`BoolProp<b>` 表示 `b == true`。反射定理在 Bool 计算和 Prop 证据之间建立联系：

| 结果 | 命题意义 |
| --- | --- |
| `boolAnd(a,b) == true` | `And<a == true, b == true>` |
| `boolAnd(a,b) == false` | `Or<a == false, b == false>` |
| `boolOr(a,b) == true` | `Or<a == true, b == true>` |
| `boolOr(a,b) == false` | `And<a == false, b == false>` |
| `boolNot(a) == true` | `a == false` |
| `boolNot(a) == false` | `a == true` |

`boolAndTrueIff` 等返回这些关系的 Iff 证据。条件分支取得计算结果等式后，可调用反射定理满足真实 requires，不能凭变量名称注入命题事实。

`lym.logic.decidable` 中的 decide 接收显式决定证据；`decideTrueIff`、`decideFalseIff` 连接决定结果与原命题。命题本身的等式另外位于 `lym.logic.bool.extensionality`，依赖显式 `propExt`；构造性 Iff 不需要该原则。

[计算条件程序](../../tests/fixtures/language/verified-computed-guard.lym) 展示反射、真实调用前提和安全访问的组合。公理与可计算性见 [逻辑边界](logic-axioms.md)。
