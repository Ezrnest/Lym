# 嵌套字段的跨进程增量检查

提供方的 `child` 写入入口 `head.next` 所指对象。客户的 `parent` 同时拥有指针槽和该对象值槽的写权限，两个位置均在客户入口冻结。程序分别观察两个原对象的值。[冻结预期](../../../../doc/implementation/module-artifacts.md)

从仓库根目录运行，使用 JDK 28。脚本在独立临时目录内生成源码副本和本地缓存，每次检查与链接均启动新进程。

```sh
./gradlew :toolchain:installJvmDist :runtime-jvm:installDist
python3 tests/installed-toolchain/program-contracts/incremental-fields/check.py \
  src/toolchain/build/install/lymc/bin/lymc --lym src/runtime-jvm/build/install/lym/bin/lym
```

在 JDK 28、512 MiB 堆下，`check --work --json` 报告的三个计数依次为定型尝试、生成并核验的契约条件、本地缓存发布。

| 操作 | 提供方 | 客户 | 独立 JVM |
| --- | ---: | ---: | --- |
| 空缓存 | 3 / 2 / 1 | 2 / 3 / 1 | `[9, 5]` |
| 无编辑 | 0 / 0 / 0 | 0 / 0 / 0 | |
| 仅改变客户返回顺序 | 0 / 0 / 0 | 2 / 1 / 1 | `[5, 9]` |
| 提供方增加一次获准的指针读取 | 3 / 2 / 1 | 0 / 0 / 0 | `[9, 5]` |
| 保持契约并把提供方写入值改为 8 | 3 / 2 / 1 | 0 / 0 / 0 | `[8, 5]` |

仅修改客户时，客户重放一个声明组。两次提供方改动都恢复客户整模块，安装器在本次提供方环境中重新核验保存的证明。独立 JVM 返回 `[8, 5]`，可以观察到客户已链接新工作体。

扩大提供方 `#modifies`，或在客户调用前给 `head.next` 赋值，都会使子调用超出客户入口冻结的写范围。两种变异在启用恢复和 `--cold` 下都在 `model.child` 的调用范围义务处拒绝。客户对指针槽本身的赋值符合其写权限。

## 失效与并发发布

```sh
./gradlew :toolchain:test --tests lymc.toolchain.ModuleReplayCacheTest
```

- 修改提供方的透明方程时，客户未展开该方程则定型 1 次、重放 2 组。改变客户实际展开的一个方程时，客户定型 2 次、重放 1 组。原等式不成立时检查拒绝该证明。
- `sameRef -> []` 使客户采用内置引用身份运算，首次计数为 1 / 0 / 1，再查为 0 / 0 / 0。加入同名公开函数后，客户按该函数的形参类型检查并拒绝 `Cell` 与 `Nat` 不匹配。另一个用例往原先为空的导入候选桶加入同名候选后报告歧义。
- 工件损坏时记录拒绝原因并从源码重建。目标绑定失败、取消或过时请求退出时清理暂存记录。并发回归核对源码未改、等待提交锁时取消、旧发布保留，以及重新发起请求后提交成功。[本机工件专项测试](../../../../src/toolchain/src/test/kotlin/lymc/toolchain/ModuleReplayCacheTest.kt)

安装版 `publish-jvm` 的进程间锁验证从可返回 `7` 的旧库开始。阻塞期间修改提供方源码，过时发布被拒绝，独立客户仍可用旧接口和旧 JAR 得到 `7`。重新发布后，独立客户链接新工件得到 `9`。[提交边界](../../../../doc/implementation/logical-bootstrap.md#跨进程模块恢复)
