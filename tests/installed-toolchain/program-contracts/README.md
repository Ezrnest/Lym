# 契约程序的独立验收

这些脚本从仓库中的[展示项目](../../../examples/program-contracts/README.md)和[测试夹具](../../fixtures/program-contracts)读取输入，在临时项目中发布模块、隔离提供方源码、检查客户及运行 JVM 产物。

在仓库根目录使用 JDK 28。已经安装工具时，直接设置下面三个路径。

```sh
./gradlew :toolchain:installJvmDist :toolchain:installDist :runtime-jvm:installDist
lymc=src/toolchain/build/install/lymc/bin/lymc
lym=src/runtime-jvm/build/install/lym/bin/lym
maintenance=src/toolchain/build/install/lymc-checker/libexec/lym-maintenance

python3 tests/installed-toolchain/program-contracts/check_published.py "$lymc" "$lym" \
  --maintenance "$maintenance" --case transactions --case containers --case ring \
  --case universe-factory --case ranked-reply --case dependent-generator --case bound-slot \
  --case proof-package --case replacement --case once --rejections --output build/hybrid-customers

JAVA_OPTS=-Xmx512m python3 tests/installed-toolchain/program-contracts/quicksort/check.py "$lymc" --lym "$lym"
python3 tests/installed-toolchain/program-contracts/incremental-fields/check.py "$lymc" --lym "$lym"
```

- `check_published.py` 的 `--case` 可重复，`--rejections` 要求对应的文件、声明及诊断均匹配预期。
- `replacement` 在正常与异常出口都核对清理时最后装入的容量和数组。客户若在异常路径采用中间数组或省去允许的写入，重查失败。
- `once` 检查回调返回和抛出后的计数以及异常身份。客户若忽略抛出前的写入，或把调用参数固定为不抛出，同样失败。
- 快排脚本默认核对三层独立发布、实际数组操作、证明擦除及非递减回边。也可以通过 `--only swap`、`ranges`、`recursive-ranges`、`decrease`、`partition-loop` 或 `order` 选择专项。
- 增量脚本用独立进程核对缓存复用、实现替换与访问范围变化。 [增量夹具和结果](../../fixtures/program-contracts/incremental-fields/README.md)
