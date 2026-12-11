# 程序契约与独立模块

[English](README.en.md)

从仓库根目录执行，使用安装说明中设置的 `$lymc` 和 `$lym`。独立运行的示例只依赖随附的 Prelude。 [从源码安装](../../README.zh-CN.md#从源码安装)

## 异常事务、泛型容器与环形链表

按表选择项目目录和运行目标。

| 示例 | 项目目录 | 运行目标 |
| --- | --- | --- |
| [异常事务](transactions/lym.project) | `transactions` | `outcomes` 或 `admissions` |
| [泛型容器](containers/lym.project) | `containers` | `container` |
| [双向环形链表](ring/lym.project) | `ring` | `ring` |
| [带前提的绑定虚方法](bound-slot/lym.project) | `bound-slot` | `guarded` 或 `slots` |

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

| 示例 | 项目目录 | 运行目标 |
| --- | --- | --- |
| [跨层级工厂](universe-factory/lym.project) | `universe-factory` | `compare` |
| [依赖回复](ranked-reply/lym.project) | `ranked-reply` | `sample` |
| [字段中的依赖生成器](dependent-generator/lym.project) | `dependent-generator` | `sample` |

## 第三方为已发布的工作体证明定理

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

```sh
project=examples/program-contracts/quicksort
out=$(mktemp -d)
"$lymc" check --project "$project"
"$lymc" sort --project "$project" --jar "$out/quicksort.jar"
"$lym" "$out/quicksort.jar"
```
