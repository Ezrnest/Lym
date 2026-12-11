# 内核与编译流水线对照

在仓库根目录用 Python 3.11 及以上版本运行。内核与归纳子命令独立选择，各自使用一个新的或空的输出目录。JVM 端使用工程要求的 JDK 28 Valhalla 和安装包自带的 Kotlin 编译器，Lean 夹具已在 Lean 4.31.0 验证。可用 `--jdk-bin` 选择 JDK，默认从 PATH 取 `java`。每个子命令均支持 `--build-only`，仅核对夹具可编译并记录环境。

## 内核与归纳基准

从 JVM 编译器的安装目录获取公开内核 API 和实际包含 Kotlin 编译器的 JAR。`--lym-install` 指向含 `lib/` 和 `lym-toolchain.properties` 的安装目录。复测旧内核时，可指定对应版本的安装目录和新的结果目录。各组在空闲机器上顺序运行，避免其他构建或计时进程共享资源。

```sh
./gradlew :toolchain:installJvmDist
lym_install=src/toolchain/build/install/lymc
python tools/benchmarks/compare.py kernel --lym-install "$lym_install" \
  --lean-bin "$LEAN_BIN" --output "$RESULTS/kernel"
python tools/benchmarks/compare.py induction --lym-install "$lym_install" \
  --lean-bin "$LEAN_BIN" --output "$RESULTS/induction"
```

| 子命令 | 计时边界 | 样本与核对 |
| --- | --- | --- |
| `kernel` | 新的 Lym 查询上下文或 Lean kernel 调用，对预构造项执行类型检查或 WHNF | 局部绑定、β 转换、WHNF 和声明别名四组。每种深度 16、64、128 各预热 8 批，再记录 7 批，每批 128 次查询。转换和别名组同时检查错误项会被拒绝。 |
| `induction` | 在含自然数和次序关系的环境上，分别登记同一证明项和按名字单独构造的八种命题 `∀ n, n ≤ succ^d n`（d 从 0 到 7），每批 128 个名字 | 每批从共同环境开始。两端先核对有效证明注册成功，并分别拒绝错误基础情形和错误归纳步。预热 8 批，记录 7 批。证明项预构造，Lean 的声明也预构造，Lym 使用 `checkTheorem` 注册。 |

## 报告

`manifest.json` 记录平台、JDK、运行顺序、安装包内容摘要、实际使用的 Kotlin 编译器 JAR、夹具摘要及适用的 Lean 版本。夹具构建产物仅存在于临时目录。

`samples.csv` 逐行保留原始测量。内核和归纳组分别以 Lym、Lean、Lean、Lym、Lym、Lean 的顺序启动六个进程。`summary.csv` 先取每个进程的中位数，再取这些中位数的中位数，同时保留各进程的结果。


## 随附 Prelude 冷检查

在 macOS 或 Linux 的仓库根目录运行 `./gradlew :measureColdPrelude`。任务复制 v0.1.0 检查器安装目录，再用构建指定的 Java、512 MiB 堆和隔离的用户目录调用内部 Prelude 检查入口。检查范围是安装包随附清单的全部源码，冷模式关闭本机工件读取和发布。计时从启动检查器到子进程退出。构建、安装目录复制和报告核对在计时之外。

每次运行在 `build/reports/prelude-cold/run-*/` 保存安装快照、检查证据 `prelude.json`、进程指标 `process.json`、诊断、GC 日志和 JFR 采样。进程报告记录安装快照与随附源码清单的摘要，以及墙钟、用户态和内核态 CPU 秒数、峰值常驻内存。检查证据沿用安装版验收的校验规则，核对清单覆盖和实际 Core 证据。
