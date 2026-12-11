# 20. 程序与证明实例

## Horner 多项式求值

系数按次数递增排列。`horner([a, …], x)` 把首项 `a` 与递归结果乘以 `x` 后相加，空系数表返回零。定理 `hornerCorrect` 证明，对于任意自然数 `x` 和自然数系数表，Horner 求值等于将各项按对应幂次相加。 [定义与证明](../../examples/math/src/horner/Horner.lym)

从仓库根目录运行以下命令，样例入口返回 `[155, 3, 0]`。

```sh
./gradlew :toolchain:installJvmDist :runtime-jvm:installDist
out=$(mktemp -d)
src/toolchain/build/install/lymc/bin/lymc horner --project examples/math --jar "$out/horner.jar"
src/runtime-jvm/build/install/lym/bin/lym "$out/horner.jar"
```

## 跨模块安全下标

[安全下标项目](../../examples/safe-indexing/lym.project) 分别定义读取操作、可调用的规格和应用入口。`readFlag` 需要下标有效的证据，可用其返回值规格证明 `first` 和 `second` 两个项目目标的结果分别为 `true` 与 `false`。 [应用源码](../../examples/safe-indexing/src/demo/Main.lym) · [运行命令](../../examples/README.md#跨模块安全下标)

## 异常后置条件

`transfer` 先扣除源账户的金额，再依据 `fail` 决定继续入账或抛出异常。它的 `#ensures throws` 约束异常为传入的 `issue`，源账户已经扣款，目标账户余额保持入口值。`transferOrRollback` 捕获异常后恢复源账户余额。客户端的 `forward` 调用该函数，并以它的契约证明失败时目标账户余额不变。 [提供方](../../examples/program-contracts/transactions/src/transactions/Transactions.lym) · [客户端](../../examples/program-contracts/transactions/src/transactionclient/TransactionClient.lym) · [异常路径](10-contracts.md#106-异常路径)

更多例子见[示例目录](../../examples/README.md)。
