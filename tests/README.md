# 测试素材与独立验收

| 目录 | 内容 |
| --- | --- |
| [`fixtures/language/`](fixtures/language/) | 类型、证明、索引和库接口的通用夹具。`fixtures/language/src/` 是其中共享包的源码根。 |
| [`fixtures/program-contracts/`](fixtures/program-contracts/) | 堆状态、调用、链接和证明重放使用的源码项目、变体及反例。 |
| [`installed-toolchain/program-contracts/`](installed-toolchain/program-contracts/) | 使用已安装工具链的独立验收脚本。脚本读取既有展示源码或测试夹具，并在临时目录签发、重放、链接和运行。 |
| 各模块的 `src/test`、`src/integrationTest` | Kotlin/JVM 测试、断言和只由所属模块使用的素材。 |

`fixtures/program-contracts/rejected/` 存放须被拒绝的程序，`surface/` 存放表层语言回归，`src/` 存放核心计算模型及其证明的共享源码包。简化的快排 JVM 夹具与展示用的完整快排分别有自己的入口。

维护者按[验证工具](../tools/README.md)选择受影响的测试。带 `--rejections` 的验收还检查指定反例及诊断。面向初次使用者的项目及运行命令见[示例目录](../examples/README.md)。
