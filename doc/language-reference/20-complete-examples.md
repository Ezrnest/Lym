# 20. 程序与证明实例

以下项目使用随附的 Prelude。从仓库根目录执行命令，沿用[安装说明](../getting-started.md#从源码安装)设置的 `$checker`、`$lymc` 和 `$lym`。检查项目会核验其中的声明与证明。运行某个目标只展示该组输入的结果。

| 项目 | 可检查的性质 | 运行目标 |
| --- | --- | --- |
| [Horner 求值](#horner-多项式求值) | 递归求值与按幂次求和等价 | `horner` |
| [安全下标](#跨模块安全下标) | 前提与返回保证跨包复用 | `first`、`second` |
| [转账与回滚](#异常后置条件) | 正常和异常出口各自的状态 | `outcomes`、`admissions` |

## Horner 多项式求值

[系数表](../../examples/math/src/horner/Horner.lym)按次数递增排列。空表的值为零，非空表的值为首项加上 `x` 乘以余下系数表的递归结果。定理 `hornerCorrect` 对任意自然数 `x` 和自然数系数表证明两种求值方式等价。

```lym source=../../examples/math/src/horner/Horner.lym
public theorem hornerCorrect(coefficients: List<Nat>, x: Nat):
    horner(coefficients, x) == sumOfTerms(coefficients, x, 1) by proof {
    @rewrite(scale(coefficients, x, 1))
    @exact(eqSym(plus(horner(coefficients, x), 0), horner(coefficients, x),
        plusZeroRight(horner(coefficients, x))))
}
```

```sh
out=$(mktemp -d)
"$lymc" horner --project examples/math --jar "$out/horner.jar"
"$lym" "$out/horner.jar"
```

预期输出为 `result: [155, 3, 0]`。前两项对同一系数表 `[3, 2, 5, 1]` 分别取 `x = 4` 和 `x = 0`，最后一项使用空表。 [等式与重写](11-proof-language.md#112-等式与计算) · [其他数学示例](../../examples/math/README.md)

## 跨模块安全下标

[项目清单](../../examples/safe-indexing/lym.project)将 `first` 和 `second` 分别映射到 [`demo.first` 和 `demo.main`](../../examples/safe-indexing/demo/Main.lym)。下标从零开始，两者读取的列表都是 `[true, false]`。

| 声明 | 调用者可用的保证 |
| --- | --- |
| [`elementAt`](../../examples/safe-indexing/verified/access/Index.lym) | 已知 `listInBounds(xs, index)` 时，返回值满足 `listAtValue(xs, index, result)`。 |
| [`readFlag`](../../examples/safe-indexing/verified/flags/Flags.lym) | 把上述保证用于 `List<Bool>`，对外保留相同的下标前提和结果关系。 |
| [`flagAt`](../../examples/safe-indexing/verified/api/Proofs.lym) | 用 `readFlag.ensures` 把该关系作为定理提供给其他包。 |

```sh
"$checker" check --project examples/safe-indexing
```

两个入口分别证明结果为 `true` 和 `false`。下标合法只能说明读取有定义，具体值还取决于读取位置和列表内容。 [查询证明目标](19-diagnostics-trust-build.md#查询声明与证明目标) · [运行命令](../../examples/README.md#跨模块安全下标)

## 异常后置条件

[`transfer`](../../examples/program-contracts/transactions/transactions/Transactions.lym) 先扣除源账户的金额，再依据 `fail` 决定继续入账或抛出异常。

| 路径 | 源账户 | 目标账户 | 异常 |
| --- | --- | --- | --- |
| `transfer` 正常返回 | 已扣款 | 已入账 | 无 |
| `transfer` 扣款后抛出 | 已扣款 | 保持入口余额 | 抛出传入的 `issue` |
| `transferOrRollback` 捕获上述异常并恢复 | 恢复入口余额 | 保持入口余额 | 以 `Option` 返回捕获的对象 |

[`forward`](../../examples/program-contracts/transactions/transactionclient/TransactionClient.lym) 使用包装函数的契约证明失败时目标账户余额不变。余额恢复来自处理器执行的写入。 [异常路径](10-contracts.md#106-异常路径) · [项目与运行命令](../../examples/program-contracts/README.md#异常事务泛型容器与环形链表) · [更多示例](../../examples/README.md)
