# 测试素材与独立验收

| 目录 | 内容 |
| --- | --- |
| [`fixtures/language/`](fixtures/language/) | 类型、证明、索引和库接口的通用夹具。[`packages/`](fixtures/language/packages/) 是共享包的源码根。 |
| [`fixtures/program-contracts/`](fixtures/program-contracts/) | 堆状态、调用、链接和证明重放使用的源码项目、变体及反例。 |
| [`installed-toolchain/program-contracts/`](installed-toolchain/program-contracts/) | 使用已安装工具链的独立验收脚本。脚本读取既有展示源码或测试夹具，并在临时目录签发、重放、链接和运行。 |
| [`installed-toolchain/formalization/`](installed-toolchain/formalization/) | v0.1.1 首个跨包验收。签发幺半群和折叠定理，移出提供方源码后检查泛型策略调用及客户证明重放。 |
| 各模块的 `src/test`、`src/integrationTest` | Kotlin/JVM 测试、断言和只由所属模块使用的素材。 |

程序契约夹具的 [`rejected/`](fixtures/program-contracts/rejected/) 存放须被拒绝的程序，[`surface/`](fixtures/program-contracts/surface/) 存放表层语言回归，[`models/`](fixtures/program-contracts/models/) 存放计算模型及其证明的共享包。简化的快排 JVM 夹具与展示用的完整快排分别有自己的入口。

维护者按[验证工具](../tools/README.md)选择受影响的测试。带 `--rejections` 的验收还检查指定反例及诊断。面向初次使用者的项目及运行命令见[示例目录](../examples/README.md)。
