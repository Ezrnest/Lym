# 19. 诊断、信任与命令

## 19.1 命令

下面列出常用形式。`lymc` 的轻量版可检查源码、查询声明和证明目标。生成 JVM 产物需要 JVM 版编译器，执行已链接的 JAR 使用 `lym`。[安装与命令路径](../getting-started.md#从源码安装)

```text
lymc check [SOURCE | --project DIR] [--json] [--work] [--reads] [--cold]
lymc Main.lym
lymc TARGET [--project DIR]
lymc publish --output API SOURCE
lymc publish-jvm --interface API --jar LIBRARY SOURCE
lymc link-jvm INPUT SHA256 --jvm-library LIBRARY SHA256 --jar APP
lymc lookup NAME [SOURCE | --project DIR]
lymc goal LINE COLUMN SOURCE [--project DIR]
lym APP.jar [-- ARGUMENT...]
```

单文件编译默认选择 `main`，在当前目录生成与源码同名的 JAR。项目编译按清单选择入口和依赖。程序实参在运行时传给产物的 JVM 入口。项目可在清单中选择已发布的 LymStdlib 版本。 [项目入口](../implementation/project-cli.md) · [发布与链接](../implementation/kotlin-library.md#分别发布接口与实现)

单文件编译可成对使用 `--convert-to NAME` 与 `--conversion-proof THEOREM`。写出产物前，编译器独立核验转换。 [执行转换](18-erasure-semantics.md#183-等式证明支持的执行转换) · [编译导出](../implementation/project-cli.md#导出-kotlin-和-jvm-产物)

`--cold` 使用新的编译会话，关闭本机工件读取和发布。`check --reads` 记录本次定型查询的候选及实际展开的等式。 [模块复用与诊断](../implementation/project-cli.md#模块复用)

`check --json` 的 `kernelRules` 列出生效的 kernel 原语规则。导入的公理由 `trustSummary` 记录。

### 查询声明与证明目标

以下命令使用[快速上手](../getting-started.md#从源码安装)设置的 `$checker`，从仓库根目录查询[安全下标项目](../../examples/safe-indexing/lym.project)。

```sh
"$checker" check --project examples/safe-indexing
"$checker" lookup verified.access.elementAt --project examples/safe-indexing
"$checker" goal 11 9 verified/access/Index.lym --project examples/safe-indexing
```

- `check` 检查整个项目。项目通过检查后，`lookup` 可按公开名称查询声明的类型、来源与公理依赖。若同名函数有多个重载，可用诊断列出的完整声明身份再次查询。用单引号包住含 `$` 的身份，以免 shell 展开它。
- `goal` 的行、列从 1 开始。使用 `--project` 时，源码路径相对于项目目录。这里指向 [`elementAt` 的 `@exact`](../../examples/safe-indexing/verified/access/Index.lym#L11)。局部的 `valid` 证明下标合法，当前目标还要求证明返回值来自该位置。
- 同一位置有多个分支时，查询逐个显示已形成的目标与局部绑定。后续动作失败时，仍可查询检查器已经到达的位置。若没有目标，先核对位置是否在证明动作内，再处理阻止检查器到达该处的前序错误。[查询范围](../implementation/declaration-lookup.md)

### 根据诊断定位规则

| 诊断涉及 | 优先核对 |
| --- | --- |
| 名字不可见或重载歧义 | [包与导入](04-source-files-packages.md#42-包与导入)、[实参类型与上下文候选](07-expressions-statements.md#76-调用)。带前提的候选仍按普通重载规则选择。 |
| 无法推断类型或层级 | [类型实参和层级](06-types-and-propositions.md#61-sort)。核对实际参数与预期结果能否唯一确定省略项。 |
| 调用前提未满足 | [前提检查](10-contracts.md#101-requires)。先确定是否需要静态证据，再核对证据所指的实参和状态。 |
| 证明目标未关闭 | [证明动作](11-proof-language.md#111-目标与局部事实)与[局部事实](12-flow-proof-primitives.md)。核对引理的结论、重写方向和剩余前提。 |
| 检查通过但导出失败 | [运行时依赖](18-erasure-semantics.md#181-ghost-边界)与[入口类型](capabilities.md#执行与库)。核对入口可达的计算是否都有运行表示。 |

## 19.2 Trust summary

公理须显式声明和导入。`trustSummary` 按公理列出模块及其导入闭包中的受信条目。公理依赖的记录独立于声明的可见性。

源码声明的 `theorem` 须有经内核核验的证明体。自动搜索失败时，证明义务保持未完成。Prelude 和普通库在发布时检查内部证明。客户导入已选定的发布物时，按签名使用定理，导入的定理不计为公理。

模块级信任摘要是公理依赖的保守汇总。普通定义的可计算性须另行检查。不透明选择和经典决定证据本身不提供运行实现。

## 19.3 检查报告

Prelude 的逐声明 Core 证据由安装版维护验证生成。普通检查报告用 `trustSummary` 汇总显式公理及传递信任依赖，用 `trustedInterfacePublications` 按模块记录外部接口的发布身份。随附 Prelude 由工具链固定。只有独立复核才逐项报告目标证明实际用到且尚缺证据的依赖。 [标准库证据](../implementation/stdlib-check.md) · [声明和证明目标查询](../implementation/declaration-lookup.md)
