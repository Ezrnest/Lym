# 测试素材与独立验收

| 目录 | 内容 |
| --- | --- |
| [`fixtures/language/`](fixtures/language/) | 类型、证明、索引和库接口的通用夹具。[`packages/`](fixtures/language/packages/) 是共享包的源码根。 |
| [`fixtures/program-contracts/`](fixtures/program-contracts/) | 堆状态、调用、链接和证明重放使用的源码项目、变体及反例。 |
| [`fixtures/proofs/`](fixtures/proofs/) | 检查器、JVM 集成测试和独立证明审计共用的源码。[`formalization/`](fixtures/proofs/formalization/) 包括 Fold 和 Tree 的提供方与客户。 |
| [`installed-toolchain/`](installed-toolchain/) | 安装版专用的[程序契约脚本](installed-toolchain/program-contracts/)和[集合库验收素材](installed-toolchain/collections/)。 |
| 各模块的 `src/test`、`src/integrationTest` | Kotlin/JVM 测试、断言和模块独用的 `resources/`。 |

集合库的反例各自保留源码。[诊断清单](installed-toolchain/collections/Rejections.json)按预期消息分组。新增 `Rejected*.lym` 时把相对路径列入对应组，脚本在发布前核对每个反例恰有一项诊断。

## 共享资源按测试任务选取

同一份源码只维护一处。共用的测试程序放入 `tests/fixtures/`，需要验证展示项目时直接使用 [`examples/`](../examples/)。[任务清单](suites/)中每行是一条相对路径或 Gradle 文件匹配模式。`fixtures/` 对应本目录的共享夹具，`examples/` 对应仓库的展示项目。保留目录层级，避免不同项目中的同名包和文件相互覆盖。

| 任务 | 资源清单 | 读取方式 |
| --- | --- | --- |
| `:toolchain:test` | [toolchain.txt](suites/toolchain.txt) | Gradle 测试类路径，另含模块自身的测试资源 |
| `:backend-jvm:integrationTest` | [jvm.txt](suites/jvm.txt) | Gradle 集成测试类路径，保留项目清单和源码根 |
| `:checkInstalledToolchain` | [installed.txt](suites/installed.txt) | `:prepareInstalledResources` 将选中的文件同步到 `build/verification/installed-toolchain/`，验收脚本从该目录取材 |

Kotlin 测试通过 [`testResource`](support/kotlin/lymc/testing/TestResources.kt) 取得文件或目录，例如 `testResource("fixtures/proofs/formalization/provider")`。需要改写或删除源码时，先把文件复制到测试的临时目录。安装版验收也在各自的临时项目中发布和重放。单独运行[证明审计](../tools/README.md#单独验收安装版证明附件)时，脚本直接读取共享源码。

按包或项目发现源码时，清单保留完整目录。按文件读取的程序契约和证明夹具只列出实际使用的文件，包括测试运行时拼出的文件名。新增夹具时检查对应任务清单，已有匹配模式覆盖时无需再列。运行 `./gradlew :toolchain:processTestResources :backend-jvm:processIntegrationTestResources :prepareInstalledResources` 可检查选取结果。未更改的资源组应显示 `UP-TO-DATE`。

## 选择验收用例

程序契约夹具的 [`rejected/`](fixtures/program-contracts/rejected/) 存放须被拒绝的程序，[`surface/`](fixtures/program-contracts/surface/) 存放表层语言回归，[`models/`](fixtures/program-contracts/models/) 存放计算模型及其证明的共享包。简化的快排 JVM 夹具与展示用的完整快排分别有自己的入口。

维护者按[验证工具](../tools/README.md)选择受影响的测试。带 `--rejections` 的验收还检查指定反例及诊断。面向初次使用者的项目及运行命令见[示例目录](../examples/README.md)。
