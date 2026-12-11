# 19. 诊断、信任与命令

## 19.1 命令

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

包含未解类型或层级约束、歧义候选、失败前提或错误证明的源码会收到可定位的诊断。程序编译要求源码检查通过。

## 19.2 Trust summary

公理只能显式声明和导入。summary 保留导入闭包中的实际可信条目，不将整个标准库折叠为一个 trusted 标签。声明可见性不能隐藏公理依赖。

checked theorem 必须有通过 kernel 的证明体；无法生成证书的搜索不成功，不临时创造 theorem、simp 或 arithmetic postulate。

summary 是保守的模块汇总，不声称是每条定理的最小公理依赖集。普通定义的可计算性也必须另行检查：不透明选择或经典决定证据不自动提供运行实现。

## 19.3 现场证据

Prelude 的逐声明 Core 证据由安装版维护验证生成。普通检查报告列出本次源码的结果、信任摘要和所采信的公开接口。 [标准库证据](../implementation/stdlib-check.md) · [声明和证明目标查询](../implementation/declaration-lookup.md)
