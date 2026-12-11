# 程序契约与独立模块

本组示例展示对普通程序编写契约、使用调用的公开保证，以及分别发布程序与证明。每个程序目录都有自己的 `lym.project`。从仓库根目录按[快速入门](../../README.zh-CN.md)安装工具并设置 `$lymc` 和 `$lym`。

## 异常事务、泛型容器与环形链表

选一个项目运行。`--project` 指定所在目录，第一项参数是该项目的运行目标。

```sh
examples=examples/program-contracts
out=$(mktemp -d)
"$lymc" outcomes --project "$examples/transactions" --jar "$out/transfer.jar"
"$lym" "$out/transfer.jar"
```

| 项目 | 目标 | 展示内容 |
| --- | --- | --- |
| [异常事务](transactions/lym.project) | `outcomes` | `transfer` 分别声明正常与异常退出的契约。正常转账后余额为 `14` 和 `12`。异常路径保留实际异常对象，并区分扣款后抛出及显式回滚。 [契约](transactions/src/transactions/Transactions.lym) · [客户](transactions/src/transactionclient/TransactionClient.lym) |
| [泛型容器](containers/lym.project) | `container` | 客户组合依赖索引、泛型容器的公开规格和字典中的证明，得到 `(1, (false, true))`。 [容器](containers/src/containerlib/Container.lym) · [客户](containers/src/containerclient/Main.lym) |
| [双向环形链表](ring/lym.project) | `ring` | 根据插入后的公开保证证明链表仍成环、备用字段保持原值。客户返回 `true`。 [节点](ring/src/rings/Nodes.lym) · [客户证明](ring/src/ringclient/Entry.lymx) |
| [带前提的绑定虚方法](bound-slot/lym.project) | `guarded` | 通过父类型绑定实际接收者，证明回复等于接收者的 `accepted`，并检查读写范围。返回 `[19, 19, 1, 27, 4]`。 [工作体](bound-slot/src/virtualcontainer/BoundSlot.lym) · [客户](bound-slot/src/scoped/BoundSlotClient.lym) |

### 高阶工厂与生成器

这三个项目以不同的依赖签名演示工厂返回的闭包。使用上面的命令格式，分别选项目和目标。

| 项目 | 目标 | 观察结果 |
| --- | --- | --- |
| [跨层级工厂](universe-factory/lym.project) | `compare` | 同一泛型工厂分别捕获两个层级的值，客户获得 `(11, 29)`。 |
| [依赖回复](ranked-reply/lym.project) | `sample` | 客户用低层回复中的请求编号构造高层观察，得到 `(29, 7)`。 |
| [字段中的依赖生成器](dependent-generator/lym.project) | `sample` | 从字段读取闭包并递归生成 `Vec<A,n>`，返回三个 `17` 和调用计数 `4`。 |

## 第三方为已发布的工作体证明定理

[程序提供方](user-proofs/provider)发布 `record` 的公开计算入口。独立[证明作者](user-proofs/proof-author)证明同一接收者的准备过程相同，以及写入保留已登记行。[客户](user-proofs/client)同时使用两份已发布接口，在自己的模块中组合这两条结论，并链接提供方的 JVM 实现。

```sh
example=examples/program-contracts/user-proofs
out=$(mktemp -d)
sha256() {
  python3 -c 'from hashlib import sha256; from pathlib import Path; import sys; print(sha256(Path(sys.argv[1]).read_bytes()).hexdigest())' "$1"
}
"$lymc" publish-jvm --project "$example/provider" --interface "$out/act.lymlib" --jar "$out/act.jar"
act=$(sha256 "$out/act.lymlib")
"$lymc" publish --project "$example/proof-author" --library "$out/act.lymlib" "$act" --output "$out/laws.lymlib"
laws=$(sha256 "$out/laws.lymlib")
"$lymc" observe --project "$example/client" --library "$out/act.lymlib" "$act" \
  --library "$out/laws.lymlib" "$laws" --jvm-library "$out/act.jar" "$(sha256 "$out/act.jar")" \
  --jar "$out/observe.jar"
"$lym" "$out/observe.jar"
```

输入 `29` 时，客户对记录操作观察到 `(29, 29)`，对清除操作观察到 `(29, 0)`。

## 完整契约快排

[快排项目](quicksort/lym.project)使用半开区间对数组原地排序。交换、分区与递归排序各自声明相应的结果与访问范围。客户在同一数组的别名上观察结果，区间外的哨兵值保持不变。

```sh
out=$(mktemp -d)
"$lymc" sort --project examples/program-contracts/quicksort --jar "$out/quicksort.jar"
"$lym" "$out/quicksort.jar"
```

[独立发布和回归验证](../../tests/installed-toolchain/program-contracts/README.md)使用这些展示源码，另行核对删源客户、错误输入和编译产物。
