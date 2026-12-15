# 项目目标的原生绑定

普通 `#pure` 函数提供已检查的参考定义。源码调用和证明都使用这个函数名。执行目标可为它选择一个原生后端。类型检查、证明检查和定义相等使用参考定义和工具链的内核规则。

## 声明和选择

宿主集成包显式声明绑定。下面的 `<sha256>` 用实际 JAR 的小写 SHA-256 替换。

```lym
trusted package host
import app.encode

native encoder for app.encode
    using jvm "encoder.jar" "<sha256>" "example.Encoder#encode"
    assumes encoderEquivalent
```

JAR 路径相对声明文件。入口是该 JAR 中公开类声明的 `public static` 方法。后端从已验证摘要的同一份字节加载类。JAR 提供自身需要的应用类，JVM 提供平台类。编译器检查入口签名，方法体在执行时调用。`Nat` 和 `Int` 对应 `BigInteger`，`String` 对应 `String`，`Bool` 对应 `boolean`。已检查的证明参数擦除。结果必须符合声明的类型和表示，包括 `Nat` 的非负范围。当前绑定支持这些类型之间的单态纯函数。

一次项目检查中，相同规范化路径和摘要的绑定共用一份已核对的 JAR。归档和全部条目展开后的总量各限 32 MiB。检查器一次索引所有基础类，在实际选择的类上读取公开静态方法。重复基础类会使整个绑定失败，即使重复的是依赖类。`META-INF/` 下的版本条目和 `module-info.class` 不参与类选择，但其内容仍计入展开总量。检查结束后只为导出保留原始归档和选定的描述符。运行器独立核对实际加载的归档、类与方法。 [绑定检查](../../src/toolchain/src/main/kotlin/lymc/toolchain/CheckedNativeTarget.kt) · [运行时装载](../../src/runtime-jvm/src/main/kotlin/lymc/launcher/JvmNativeHost.kt)

项目的执行目标通过 `use-native` 选择绑定。例如，同一个入口可以声明为两个目标。

```text
source src
run reference src/app/Main.lym main
run accelerated src/app/Main.lym main
use-native accelerated host.encoder
```

清单目标可以显式选择后端。目标内每个参考函数选择一个绑定。调用可以发生在分支、局部闭包和高阶函数中。选中的绑定缺失、签名不符或摘要变化会产生诊断。目标通过 Kotlin/JVM 编译。有绑定时，选中的调用点转入已核对的宿主方法，其余调用执行受检源码编译出的实现。

## 目标公理集

绑定的 `assumes` 给宿主等价假设命名。假设覆盖满足参考函数前提的所有输入，声明宿主实现经过约定的参数及结果转换后符合参考定义、纯度和终止约定。

执行保证对应可复用的执行目标。目标的公理集覆盖执行器可能采用的宿主绑定，包括分支或间接调用中可能使用的绑定。目标报告保守列出目标声明选择的全部绑定及源码公理。关于源码函数的证明继续沿用自身的依赖。

`lymc check --json` 报告执行目标及其宿主假设。每条原生等价假设关联参考定义、宿主入口和固定摘要。更换宿主工件或参考定义会得到新的目标身份。

导出原生目标时，已解析的调用携带工件摘要、实际 JVM 签名和入口。独立转换核验对照选中的绑定、实际操作数和结果。导出物包含编译器实际核验过的 JAR 字节，加载绑定时按同一摘要校验这些字节，再通过隔离类加载器调用。

[项目清单](project-cli.md) · [内核规则](../kernel-rule-spec.md)

## JVM 整数常量

`Nat` 和 `Int` 在 JVM 上使用 `BigInteger`。有符号 64 位范围内的常量由 `BigInteger.valueOf` 从机器整数直接构造。超出这个范围时，编译器把有符号值的二补码字节编码为 Base64，分块写入类文件，避免单个字符串常量的长度限制。首次访问时，JVM 初始化持有该值的辅助类并解码一次。

同一次应用或库编译中，跨包函数和类方法按数学值共享大整数常量。例如正数在 `Nat` 和 `Int` 位置可以共用同一份数据。独立编译的库各自持有常量。类文件、归档大小和可用内存仍受目标环境限制。定宽整数沿用各自的范围检查和机器表示。 [JVM 代码生成](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/kotlin/KotlinJvmMethods.kt) · [跨包发布和执行测试](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmIntegerConstantTest.kt)

## 内置数组表示

以下保留历史参考执行与单次运行认证的数组实现记录。v0.1.0 的编译和发行边界见[编译与执行架构](architecture.md#编译转换核验)。

源码目标可将 `Array<A,n>` 的有限序列表示为一次执行独有的连续槽位。`tabulate` 按递增下标检查实际 `Index<n>` 并调用回调，填完后把槽位交给执行器。局部绑定与函数调用继续传递同一份槽位。`get` 直接读取已有槽位，来自参考执行的值可在首次内置访问时转换。`updated` 复制槽位后替换单项。

执行器在内核需要核心项时，从实际槽位重建参考序列。构造器消去可以取得槽位的参考构造器视图。中间数组只用于内置操作且最终返回标量时，认证核对实际返回的标量。当前返回值显示也通过内核识别结果类型，因此显示整个数组时会转换该值。

prelude 在直接具有内置实现的参考定义上标记 `@intrinsic`。构建和恢复 prelude 时核对注册的操作、已检查的声明、签名与数组布局。内核继续归约参考定义，执行器按该声明身份选择内置操作。`tabulate` 的受检签名直接使用 `Size` 作为数组和回调下标的共同长度索引。它的源码定义取底层 `Nat` 做结构递归，构造器将尾部长度 `k` 提升为 `Size(Succ(k.toNat))`。

认证使用实际读出的值或按槽位重建的值。含对象堆的执行核对整个参考后堆和退出值。原生槽位的资源限制独立于数学数组的长度。超过 `Int.MAX_VALUE - 8` 时，执行层报告系统容量 `Error`。实际 JVM 分配、复制或宿主调用抛出的 `OutOfMemoryError` 原样传递。语言的 `try/catch` 处理语言级异常。 [数组语义](../language-reference/09-state-heap-snapshots.md#定长数组)

`Size` 的参考构造器保存一个任意精度的 `Nat`。JVM 原生执行用 32 位整数保存可表示的载荷，物化超出 `Int.MAX_VALUE` 的 `Size` 时报告系统 `Error`。核心项保留相同的构造器和精确自然数值，证书按参考定义核验。

JVM 源码生成器在已核验的表达式中识别已物化的 `Size` 所投影的自然数，以及能直接表示的自然数字面量。两个这样的值做相等或次序比较时，直接比较整数。`Succ(a) ≤ b` 生成 `a < b`，即使 `a` 是最大容量，也无须物化后继。结果立即构造成 `Size` 的后继、加法、截断减法也使用整数。两个非负整数的差不会溢出，负差截为零。两数之和最多为 `2^32 − 2`，符号位可以检出所有越界情况，报错时用 `Long` 还原精确和。操作数按原顺序各求值一次。一般 `Nat` 计算仍使用精确表示，物化 `Size` 时检查容量。见[字节码与边界回归](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/NativeSizeJvmTest.kt)。

共同堆的数组模型在参考对象体中保存不可变序列。LymStdlib 的 `lym.program.array` 提供通用槽位投影，用受检下标读取元素或生成更新了单个槽位的新序列。 [共同计算的回调证明](../../prelude/lym/program/semantics/IndexedWorker.lymx)
