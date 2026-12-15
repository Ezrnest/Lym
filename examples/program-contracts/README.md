# 程序契约与独立模块

[English](README.en.md)

从仓库根目录执行，使用安装说明中设置的 `$lymc` 和 `$lym`。独立运行的示例只依赖随附的 Prelude。 [从源码安装](../../doc/getting-started.md#从源码安装)

## 两个全函数的组合

[组合器](composition/composition/Compose.lymx)要求一份证明，确保第一个回调的结果满足第二个回调的前提。[出票与读票](composition/tickets/Tickets.lymx)通过有效标记衔接。[客户](composition/ticketclient/Client.lym)从公开后件证明票号恰好加一，输入 41 得到 42。

```sh
project=examples/program-contracts/composition
out=$(mktemp -d)
"$lymc" sample --project "$project" --jar "$out/main.jar"
"$lym" "$out/main.jar"
```

## 带状态和异常的组合

[状态组合器](composition/pipeline/Compose.lym)先接收状态对象和两个回调，稍后收到输入才开始调用。[客户](composition/issueclient/Client.lym)从公开契约证明成功时票号加一、计数加二。失败时根据哪个回调抛出，计数加一或加二。处理器按原异常对象的身份返回 1 或 2。

```sh
project=examples/program-contracts/composition
out=$(mktemp -d)
"$lymc" effects --project "$project" --jar "$out/main.jar"
"$lym" "$out/main.jar"
```

初始计数为 10。输出 `[(42, 12), (1, 11), (2, 12)]` 依次对应正常完成、两步都设置为失败、只有第二步设置为失败。第一步抛出时不会调用第二步。

## 一次调用与句柄发布

[单次调用](composition/actions/Once.lym)的 `once` 在成功和抛出时都保证计数增加一次。失败时[客户](composition/consumer/Once.lym)还会核对原异常的身份。`counted` 通过局部别名调用回调，并用 `#noescape(f)` 约束句柄的发布。结果为 `[[6, 6, 7, 7], [1, 6, 7, 7]]`。第二行开头的 1 表示捕获了原异常。

```sh
out=$(mktemp -d)
"$lymc" once --project examples/program-contracts/composition --jar "$out/main.jar"
"$lym" "$out/main.jar"
```

## 一份排序协议，两种算法

[排序协议](sorting/sortlaw/Sorting.lymx)使用 Prelude 的[全预序和排列关系](../../prelude/lym/collections/sorting/Order.lymx)。有序性由实际比较器决定，保留、交换和复合给出元素未增未减的证据。[插入排序](sorting/insertion/Insertion.lymx)把元素插到有序后缀中。[选择排序](sorting/selection/Selection.lymx)每轮扫描选出最小元素，利用排列保持长度的定理证明下一轮恰少一个元素。两者各自证明 `#satisfies(sorting(o))`。

[第三方证明](sorting/analysis/Counts.lymx)只导入规格和 Prelude。任意布尔测试在重排前后的命中次数相同，因此成员关系保持。传入等值测试即可计数重复元素。[客户](sorting/sortdemo/Main.lym)用升序和降序运行两个实现，还覆盖空列表和单元素。首组的两个结果都是 `[1, 1, 1, 2, 3, 3]`。

```sh
project=examples/program-contracts/sorting
out=$(mktemp -d)
"$lymc" check --project "$project"
"$lymc" runSort --project "$project" --jar "$out/main.jar"
"$lym" "$out/main.jar"
```

## 异常事务、泛型容器与环形链表

按表选择项目目录和运行目标。

| 示例 | 项目目录 | 运行目标 | 用途 |
| --- | --- | --- | --- |
| [异常事务](transactions/lym.project) | `transactions` | `outcomes` 或 `admissions` | 检查转账的准入条件，并观察正常完成、扣款后抛出异常及显式回滚时的余额。 |
| [定长缓冲区](buffer/lym.project) | `buffer` | `buffer` | 由逻辑属性命名私有数组槽位和标记字段，使用回调原地更新，通过别名读回，并证明任意长度和元素类型都能同下标写后读，输出 `[4, 9, 7]`。 |
| [泛型容器](containers/lym.project) | `containers` | `container` | 调用方用泛型容器的规格和策略携带的证明，核验写入和读回的值。 |
| [双向环形链表](ring/lym.project) | `ring` | `ring` | 在环中插入节点，证明链表仍成环且备用字段保持原值。 |
| [带前提的绑定虚方法](bound-slot/lym.project) | `bound-slot` | `guarded` 或 `slots` | 通过父类型绑定虚方法，使用实际接收者的契约检查返回值与修改范围。 |

```sh
project=examples/program-contracts/transactions
target=outcomes
out=$(mktemp -d)
"$lymc" check --project "$project"
"$lymc" "$target" --project "$project" --jar "$out/main.jar"
"$lym" "$out/main.jar"
```

### 高阶工厂与生成器

沿用上述命令，选择对应的项目和目标。

| 示例 | 项目目录 | 运行目标 | 用途 |
| --- | --- | --- | --- |
| [跨层级工厂](universe-factory/lym.project) | `universe-factory` | `compare` | 同一个泛型工厂在两个宇宙层级构造闭包，调用各自的闭包取回它捕获的值。 |
| [依赖回复](ranked-reply/lym.project) | `ranked-reply` | `sample` | 调用捕获数据的闭包，证明回复里的请求编号等于调用时传入的编号。 |
| [字段中的依赖生成器](dependent-generator/lym.project) | `dependent-generator` | `sample` | 从字段读取闭包并递归生成向量，返回与输入 `n` 同长度的 `Vec<A,n>` 及调用计数。 |

## 清理时更换容量和存储

[仓库对象](replacement/cells/Store.lym)将容量和相同长度的可变数组一起替换。[客户](replacement/use/Main.lym)在替换前抛出、替换后抛出或正常返回。每行依次给出是否捕获原异常、当前容量、按数组引用身份识别的存储。前三行没有清理，后三行在 `finally` 安装容量为 3 的记录。

```sh
out=$(mktemp -d)
"$lymc" main --project examples/program-contracts/replacement --jar "$out/replacement.jar"
"$lym" "$out/replacement.jar"
```

预期结果为 `[[1, 0, 0], [1, 2, 2], [0, 2, 2], [1, 3, 3], [1, 3, 3], [0, 3, 3]]`。

## 第三方为已发布的工作体证明定理

第三方为已发布的程序证明定理，调用方组合两条关于记录操作的定理，分别使用接收对象相等与已登记闭包得到保留的结论。

核验和运行客户需要[程序提供方](user-proofs/provider)与[证明作者](user-proofs/proof-author)已发布的接口。将 `ACT_INTERFACE`、`LAWS_INTERFACE` 设为接口文件路径，对应的 `_SHA256` 变量设为发布者提供的摘要。运行时还需提供方的 `ACT_JVM` 和 `ACT_JVM_SHA256`。 [库接口与发布指南](../../doc/implementation/kotlin-library.md#分别发布接口与实现)

```sh
project=examples/program-contracts/user-proofs/client
"$lymc" check --project "$project" \
  --library "$ACT_INTERFACE" "$ACT_INTERFACE_SHA256" \
  --library "$LAWS_INTERFACE" "$LAWS_INTERFACE_SHA256"

out=$(mktemp -d)
"$lymc" observe --project "$project" \
  --library "$ACT_INTERFACE" "$ACT_INTERFACE_SHA256" \
  --library "$LAWS_INTERFACE" "$LAWS_INTERFACE_SHA256" \
  --jvm-library "$ACT_JVM" "$ACT_JVM_SHA256" --jar "$out/observe.jar"
"$lym" "$out/observe.jar"
```

## 完整契约快排

在可变数组上原地排序指定区间，组合交换、分区与递归的契约来证明区间内有序且保留元素重数。示例通过数组别名观察区间外的哨兵值。

```sh
project=examples/program-contracts/quicksort
out=$(mktemp -d)
"$lymc" check --project "$project"
"$lymc" sort --project "$project" --jar "$out/quicksort.jar"
"$lym" "$out/quicksort.jar"
```
