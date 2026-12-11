# 当前验证工具

检索源码与文档优先用 `rg`，运行仓库的 Python 工具使用 `python`。

## 选择回归测试

层级、定义等价和 Prop 消去用 `./gradlew :kernel:test`，词法和语法用 `./gradlew :frontend:test`。分别在 `semantics`、`compiler` 和 `toolchain` 的 `test` 任务中验证安装事务、中端和检查器入口。`./gradlew :foundationTest` 直接读取 v0.1.0 的生产源码，检查项目之间和项目内包之间的依赖方向。`src/reference` 留存参考执行和单次运行认证的源码及测试，v0.1.0 的 Gradle 构建和验收不装配这个项目。

根工程的 `:check` 运行依赖边界测试与七个子项目的测试。用 `./gradlew :模块:test --tests <类或方法>` 定向复验；JVM 跨模块源码回归属于 `:backend-jvm:integrationTest`。运行器独立核对链接索引和归档内容，跨库用例分别发布提供方与调用方。 共享源码夹具和独立验收脚本见[测试目录](../tests/README.md)。

`:assemble` 在 `src/toolchain/build/distributions` 下生成检查器和 JVM 编译器的发行包，在 `src/runtime-jvm/build/distributions` 下生成独立运行器。三份发行物使用同一个版本清单。`:build` 同时执行装配和检查。`./gradlew buildPrelude` 通过已安装的逻辑检查器验证发行清单中的源码。[工具链版本](../lym-toolchain.properties) · [项目命令](../doc/implementation/project-cli.md)

v0.1.0 交付运行 `timeout 900 ./gradlew releaseCheck --rerun-tasks --continue`，整轮墙钟上限为 15 分钟。安装版检查将检查器和 JVM 编译器随附的 Prelude 清单及源码与发行输入核对，再由内部维护入口关闭工件复用，重新检查实际随附的源码并核对 Core 证据与信任摘要。完整 Prelude 与单独发行的 LymStdlib 按发行方案验收。 [性能与资源验收](../doc/implementation/performance-validation.md)

`./gradlew checkInstalledToolchain` 核对安装库内容和实际入口，属于 `releaseCheck`。它在临时目录重放泛型恒等函数的后件，发布库的薄接口与 JVM JAR，移走提供方源码，再按证明选定客户入口、编译并独立链接。独立运行器核对结果中的 `(7, false)` 和原样传入的字符串列表。

未设置 `LYM_STDLIB_SOURCE_RELEASE` 时，任务使用 `0.1.0-fixture` 检验扩展发布、版本选择和跨库调用。正式验收核对 [LymStdlib 0.1.0 输入记录](lym-stdlib-release-inputs.json)中的各文件 SHA-256。相邻源码树的验收输入逐文件相符时，可以直接使用它。

```sh
stdlib_release=$(cd ../LymStdlib && pwd) &&
  LYM_STDLIB_SOURCE_RELEASE="$stdlib_release" ./gradlew checkInstalledToolchain
```

完整发行检查也使用同一个 `LYM_STDLIB_SOURCE_RELEASE` 运行 `releaseCheck`。验收核对清单、提供方和原版 `separate-power` 的文件摘要，签发幂与数论的薄接口和 JVM 库，再移除发布目录及其源码。两个客户使用独立的状态目录，报告须选中同一薄接口文件与模块接口身份。独立运行器核对 `32` 和 `[21, 21, 21, 0, 1]`。身份反例分别检查版本、薄接口摘要、JVM 文件摘要，以及同样导出 `natPow` 但对应另一份接口的有效 JVM 库。 [纯循环版 gcd](../examples/math/target/src/euclidtarget/Euclid.lym)

`build/reports/installed-toolchain/evidence.json` 保存 Prelude 证据、扩展检查、实际工件摘要和阶段耗时。验收真实库时，确认 `installedLymStdlib.sourceKind` 为 `release`，版本、源码提交及输入摘要与固定记录一致，并核对 `check`、`euclid.check`、`publishedDescriptor` 和 `rejections`。完整 LymStdlib 仍由其发布者按实际版本验收。 [验收固定的扩展库输入](lym-stdlib-release-inputs.json)

## 文档和示例

在仓库内运行 `python tools/check_docs.py`，可检查 Markdown 中的本地链接、标题锚点和源码行号。逐字引用的 Lym 示例可在代码块的 `lym` 后标注 `source=相对路径`，命令会比对完整源文件中的对应行。 [快速入门](../README.md)

`./gradlew checkInstalledToolchain` 核对三份安装物的版本和许可证，并验证公开命令、独立库和启动行为。 [安装版验证脚本](check_installed_toolchain.py)

## 维护入口

本地静态证明复验使用轻量发行包 `lymc-checker` 内的维护入口。先执行 `./gradlew :toolchain:installDist`，再指定需要复验的定理和本地源码。

```sh
src/toolchain/build/install/lymc-checker/libexec/lym-maintenance replay demo.same Same.lymx --dependencies
```

依赖报告列出本次重放的本地证明及采信的公开声明。普通库客户通过公开 `check` 使用签发的接口。 [标准库证据](../doc/implementation/stdlib-check.md)
