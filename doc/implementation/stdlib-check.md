# 标准库现场检查

程序检查和编译直接使用工具链随附的 Prelude。维护者在仓库根目录用 `./gradlew buildPrelude` 核对构造性 Prelude 发行清单中的源码。任务调用安装版工具链的内部入口，编译器识别源码变化并管理本地快照复用。 [Prelude 模块](logical-bootstrap.md#prelude-模块)

普通库使用 `lymc check --source-root ROOT FILE` 检查指定文件所在包及实际导入的包，或使用 `lymc check --project DIR` 按项目清单检查指定范围。项目可在清单中选择已签发的 LymStdlib 版本。 [定向源码检查](../../src/toolchain/src/test/kotlin/lymc/cli/check/LogicCheckTest.kt#L157 "checkingASourceIncludesItsPackageAndImportsWithoutUnrelatedPackages") · [项目检查](logical-bootstrap.md#项目检查与编译)

`./gradlew checkInstalledToolchain` 在新进程中从随附源码重新检查构造性 Prelude，核对清单、逐声明 Core 证据和信任摘要。它还分别导入选择、排中律、命题外延、函数外延和商等式五个模块，检查每个客户只引入自身使用的公理。安装版编译并运行显式导入的自然数和整数运算符，核对正负除数及自然数截断减法。随后发布测试用的 LymStdlib 扩展，检查独立客户的 JVM 编译、链接及启动。报告保存在 `build/reports/installed-toolchain/evidence.json`。 [安装版验证](../../tools/README.md#选择回归测试)

## 发行源码范围

仓库 `prelude/` 下的 `.lym` 与 `.lymx` 源码全部由两份发行清单覆盖。构造性 Prelude 和显式导入源码各有一份清单，当前验收数量见报告中的 `preludeSourceInventory`。安装版验收比对实际源码树、两份清单及归档内的逐文件字节，检查未列出的源码、缺失的清单项及重复归属。 [构造性源码](../../src/toolchain/src/main/resources/META-INF/lym-prelude-sources) · [显式导入源码](../../src/toolchain/src/main/resources/META-INF/lym-opt-in-sources)

## 状态与证据

Prelude 报告保留源文件身份、声明实际对应的 Core 类型与种类、是否持有本地证明，以及传递依赖的显式公理。原语规则另列在 `kernelRules`。维护入口的 `--source` 或 `--package` 在整份清单检查完成后筛选报告。`--package` 使用完整包名。用户项目经 `lymc check --json` 查看显式公理、传递信任依赖和外部接口的发布身份。

LymStdlib 由独立发布方检查和签发。安装版验证用临时发布的 `0.1.0-fixture` 检查版本选择、接口与 JVM 摘要及独立客户的运行结果。LymStdlib 的实际算法和定理由独立库仓库验收。在配套的标准库仓库，可用一次发布完成验收和安装。令 `LYM` 指向本工具链源码根目录，`lymc` 和 `lym` 沿用[安装指南](../getting-started.md#从源码安装)中的变量。

```sh
release="$LYM_TOOLCHAIN/extensions/LymStdlib/0.1.2"
python3 tools/stdlib.py --compiler "$lymc" --launcher "$lym" --compare-collections "$LYM" --cold --output "$release"
```

脚本先比对[容器源码](../../examples/verified-collections/README.md)，再独立检查扩展的客户、反例与信任摘要。验收通过后才写入新目录。只做临时验收可省略 `--output "$release"`。复查已有工件时将 `--cold --output "$release"` 换为 `--verify "$release"`，可追加 `--case containers` 单独检查容器客户。 [独立库版本选择](../stdlib/README.md#扩展库) · [本地证明复验](../../tools/README.md#维护入口)
