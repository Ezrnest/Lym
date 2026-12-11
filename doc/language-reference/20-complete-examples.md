# 20. 程序与证明实例

从仓库根目录安装 v0.1.0 编译器和运行器，检查并运行 Horner 求值示例。示例中的一般性质由源码定理及其前提给出。 [完整数学示例](../../examples/math/README.md)

```sh
./gradlew :toolchain:installJvmDist :runtime-jvm:installDist
out=$(mktemp -d)
src/toolchain/build/install/lymc/bin/lymc horner --project examples/math --jar "$out/horner.jar"
src/runtime-jvm/build/install/lym/bin/lym "$out/horner.jar"
```

## v0.42 历史用例

下列实例保留为迁移与对照用例。运行条件见[历史示例入口](../../examples/README.md#进阶示例)。

- [泛型列表反转](../../examples/fixtures/src/examples/prototype/verifiedList/verified-list.lym)：内容反转、长度与往返性质。
- [带累加器的反转](../../examples/fixtures/src/examples/prototype/verifiedListAccumulator/verified-list-accumulator.lym)：递归变化参数、不变量与算法等价。
- [安全索引](../../examples/fixtures/daily-safe-index.lym)：真实位置前提、默认分支与内容规格。
- [归并排序](../../examples/fixtures/daily-natural-sort.lym) 认证闭合入口的排序结果，并覆盖重复值和边界输入。
- [十进制解析](../../examples/fixtures/src/examples/dailyParseResults/daily-parse-results.lym) 检查首个无效码元的原始位置。
- [循环倒计时](../../examples/fixtures/verified-loop-core.lym) 核验不变量、下降与完整退出。

## 跨包程序与宿主实参

- [四文件安全索引](../../examples/modules/verified-index/src/demo/Main.lym) 使用跨包的前提证据和后置条件。运行时传入 `--source-root examples/modules/verified-index/src`。 [完整命令](../implementation/source-modules.md#四文件已证明程序)
- [源码入口验证文本](../../examples/fixtures/checked-text-entry.lym) 检查文本实参是否包含首个码元，在成功分支持证读取。空字符串返回 `Option.none`。 [宿主调用](../implementation/checked-core-execution.md#在源码入口验证实参)

其余实例、运行条件和当前边界见 [示例入口](../../examples/README.md) 与 [程序说明](../implementation/proved-programs.md)。
