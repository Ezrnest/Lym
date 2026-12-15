# Kotlin 库编译

## 分别发布接口与实现

只发布逻辑接口时使用 `lymc publish --output FILE SOURCE...`。发布可执行库时，`publish-jvm` 一次写出薄接口和 JVM 库。两者都支持 `--project DIR`。提供方公开受检签名、契约和显式透明的计算方程，默认发行物省去证明项与私有 Core 工作体。

~~~sh
lymc publish-jvm --interface Api.lymlib --jar api.jar Api.lym
lymc check Client.lym --library Api.lymlib "$logicSha"
lymc Client.lym --library Api.lymlib "$logicSha" --jvm-library api.jar "$jvmSha"
~~~

`logicSha` 和 `jvmSha` 分别取自发布命令输出的 `interface-sha256` 和 `sha256`。接口文件携带编译客户所需的 JVM 入口名，编译时无需读取库 JAR。导出证明时，`--publication` 取发布命令输出的 `publication`，它只覆盖名称表之前的逻辑内容。以上应用编译直接生成可运行的 `Client.jar`。如需稍后选择库实现，先生成待链接工件，再传入它的 `sha256` 和选中的实现。

~~~sh
lymc Client.lym --library Api.lymlib "$logicSha" --link-input Client.link
lymc link-jvm Client.link "$clientSha" --jvm-library api.jar "$jvmSha" --jar Client.jar
lym Client.jar
~~~

`link-jvm` 省略 `--jar` 时只核对链接。运行约定由提供方签发，宿主通过普通的类型化 JVM 库入口调用。兼容的私有实现更换后，已有客户可以复用定型和证明并重新链接。 [独立 JVM 库](logical-bootstrap.md#独立-jvm-库) · [公开接口和 ABI](architecture.md#数据与运行布局) · [私有实现更换复验](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmLibraryTest.kt#L944 "relinksTheCompiledClientAfterPrivateLibraryReplacement")

库方法绑定到公开接口身份和完整的声明身份。两个参数类型分别为 `Nat` 与 `Int` 的同名函数可以具有相同的 JVM 描述符。它们的规范化签名不同，导出方法名和链接要求也各自独立。客户即使用别名导入，也按实际选中的声明链接。 [重载跨库执行](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmOverloadIntegrationTest.kt)

JVM 库的签发记录以公开接口身份和各导出的 ABI 为准。客户端由受检导入生成物理调用签名，链接器将它绑定到所选的实现。旧版按闭合工作体的降低摘要发布的 JVM 库需要按当前公开接口重新签发。

JVM 库签发记录按完整属性名排序后写入，避免不同进程枚举类或依赖的先后次序改变 JAR 摘要。读取时依旧按键核对字段，并拒绝重复键。

JVM 库的 JAR 文件和所有条目展开后的总量各限 64 MiB。展开总量包括清单、签发记录、许可证和类文件。发布时先核对展开总量，再检查临时归档的实际大小，任一超限都不会替换目标。读取时对实际输入重新执行这两项检查。 [库发布和读取](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/application/GeneratedJvmLibrary.kt) · [限额测试](../../src/backend-jvm/src/test/kotlin/lymc/backend/jvm/JvmLibraryArchiveTest.kt)

独立客户端可凭薄接口构造公开异常并处理已签发的异常类型。处理器看到提供方抛出的同一对象及抛出前的写入。 [跨库异常复验](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmLibraryTest.kt#L2371 "aPublishedExceptionConstructorAndCatchUseTheSameProviderObjectAfterAWrite")

## 运行布局与跨库调用

独立 JVM 库的归档绑定实际模块接口身份。公开入口的物理签名记录所属类、方法、参数与结果的布局。调用方从受检接口取得签名，链接器核对目标归档的对应实现及传递依赖。目标或接口身份不匹配时，链接在生成应用前失败。[公开运行 ABI](architecture.md#数据与运行布局)

逻辑接口相同的两个 JAR 也可能使用不同的运行表示。特别是泛型记录内部的列表、盒装数组等字段，其元素的共享类也参与 ABI 核对。旧版若为这些元素生成了模块私有类，需要一并重新签发提供方和中间依赖。

泛型运行类和函数值使用已检查的参数、结果和运行载荷。证明、`ghost` 实参及纯逻辑数据按阶段规则擦除。泛型数组按当前发布约定保持对象身份与别名。[阶段与擦除](../language-reference/18-erasure-semantics.md) · [运行布局](architecture.md#数据与运行布局)

泛型类直接保存形如 `(A,A) -> A` 的函数字段时，构造者可能已经知道 `A = Nat`，另一库中的访问者仍只知道 `A`。对可由类声明确定调用表示的字段，安装时从类的开放参数环境取得共享函数接口。JVM 在构造和写入时适配到该接口，读取时按本次实例适配回来。稳定字段和可变字段使用同一规则。仅把函数存成对象再转换到另一接口会导致运行时类型错误。[跨库写回、别名与保存旧函数](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/PartialIndexedStateJvmTest.kt)

### 连续应用的直接调用

源码的每组括号各自完成一次应用。对 `f(a)(b, c)(d)`，若受检 JVM 目标中可见的中间步骤只创建下一层函数，生成器可把参数依次交给同一个静态方法。全函数的直接入口沿用原参数和保留的局部槽位，跳过已擦除的证明参数。即使后续实参包含条件分支，生成器也可以在分支汇合后直接调用。各实参仍在原指令处求值，抛出异常时会跳过后续实参和函数体。带运行前提的分组全函数在最后一组完成时检查前提。 [全函数入口](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/kotlin/DirectApplications.kt) · [程序函数转发](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/kotlin/KotlinJvmEffects.kt)

独立发布时，薄接口区分声明中的参数组与显式返回的函数。例如 `fun f(a: Nat)(b: Nat): Nat` 声明了两组，`fun g(a: Nat): (fun(Nat): Nat)` 只声明了一组。调用 `g(a)` 可能先修改状态或抛出异常，客户必须在求值 `b` 之前取得它返回的函数。生成器只为明确声明的分组提供跨库直调。程序函数的薄接口还记录已核验的连续回调返回层数。导入时会逐层核对回调类型和异常上界。这个记录允许继续应用，调用方自身的 `#nothrow` 仍须单独证明。

- 对返回闭包的分组函数，发布方保留原入口供部分应用使用。发布方核对每个中间步骤只构造或转发函数后，再导出全参静态方法。带契约的程序分组已有接收全部参数的受检入口，直接沿用它。
- 客户编译 `f(a)(b)` 时可只凭薄接口生成两个方法的签名桩。完整应用可以调用全参入口。泛型实参可直接传入擦除后的 `Object` 槽位，结果按受检类型转换。需要改变实参位置或引入额外转换时保留闭包路径。全参签名超过 JVM 的 255 个参数槽位时只提供原入口。

导出方法位于包的 `$Fns` 类中。原入口和全参入口的 JVM 参数描述符不同时，可以用同一个方法名重载。只有所属类、基础方法名和擦除后的参数列表都相同时，才需要消歧。唯一的非部分应用入口优先保留原名。其余入口可用 `$p` 标记部分应用，或用 `$Nat`、`$Int` 等类型提示区分。提示缺失或重复时，按规范声明顺序分配 `$1`、`$2` 等编号。链接器按签发记录核对入口，全参部分的 `directMethod`、`directDescriptor`、`directGeneric` 和 `directHint` 都参与 ABI 身份计算。 [命名规则](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/application/JvmExportNames.kt) · [分组调用字节码测试](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/GroupedLibraryJvmTest.kt)

例如，客户先保存 `val g = f(next())`，再分别调用 `g(x)` 和 `g(y)`。若两处都能使用全参入口，生成代码在绑定处将 `next()` 的结果保存到局部变量。两次调用复用这个值，分别执行一次函数体，省去中间闭包。即使运行时跳过两次调用，`next()` 也仍在绑定处执行一次。

在控制流图中，生成器沿局部别名和后续各组调用检查所有使用点，包括分支、循环体和异常处理器。若中间值还被存入字段、作为实参传出或随控制流边传递，生成器保留其函数值。在全函数表达式中，各层绑定保存已求值的实参。按函数值读取绑定时，生成器才为该绑定保留原入口及所需的捕获。跨库直调与原入口均可在不重新编译客户的情况下链接到兼容实现。

签发记录中的 `directDescriptor` 和 `directGeneric` 一起参与导出 ABI 摘要。读取 JVM 库时检查摘要以及类中实际公开的静态方法。若出现 `public JVM ABI digest differs`，应核对归档和签发记录是否来自同一次发布。出现 `public interface or ABI differs` 则说明所选实现无法满足客户的链接要求。用匹配的逻辑接口和工具链重新发布提供方，随后可对同一份客户工件重新运行 `link-jvm`。 [独立编译与链接测试](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/GroupedLibraryJvmTest.kt)

测试沿生成字节码中从程序入口可达的调用检查闭包分配和调用，同时执行成功、失败与复用路径。 [全函数](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/SaturatedPureJvmTest.kt) · [程序函数](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/DirectEffectApplicationJvmTest.kt) · [运行前提](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/DynamicGroupJvmTest.kt)

## Kotlin 调用与重新编译

Kotlin 客户按发布库中的有类型 JVM 入口调用，实际载荷由公开 ABI 确定。Lym 客户可以先用薄接口编译，部署时重新链接兼容实现。当公开接口身份保持一致，已受检的客户调用可以继续使用，运行采用本次链接选择的实现。升级工具链后用源码重新签发不兼容的接口及实现。[替换实现的回归](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmLibraryTest.kt) · [模块恢复](module-artifacts.md)

## 跨用户目录使用逻辑接口

将薄接口连同文件摘要交给独立客户即可检查公开契约和定理。仅当需要执行时另提供配套 JVM 归档及摘要。独立证明作者还可凭公开计算入口签发自己的定理；消费这些定理的项目导入程序和证明各自的接口。[三方示例](../../examples/program-contracts/README.md#第三方为已发布的工作体证明定理)
