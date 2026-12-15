# checked 源码绑定的计算共享

程序语义由同一 checked core 定义表达。源码局部绑定、Pair 解构、可变局部变量的初值与每次赋值，保留其实际 RHS 的核心项，并在词法剩余程序外包一层普通 let。即使值随后没有使用，该 let 仍记录源码的严格计算边界。被丢弃的普通表达式语句同样保留 producer，不能仅在检查后删除；源码参数和 Pair 分量按从左到右的顺序计算。

引用位置使用普通的 self-let：`let use : A = rhs in use`。它在内核中定义相等于 `rhs`；外层 producer let 的 binder 不参与类型、规格或证明。因此已有局部事实、分支细化和后置条件仍通过原有的 substitution / definitional equality 检查，不引入 local definition 上下文或新的 kernel 规则。

结构递归与模式匹配的别名分析只剥离本次编译登记的 self-let 包装，以识别原函数参数、构造器字段和索引别名；不会通过归约任意调用放宽递归资格。一般匹配的实际 recursor 主体保留完整共享项，分支中的依赖规格和局部别名按原变量精化。固定索引消去分别接收实际主体和这一逻辑别名，并先由 kernel 复核二者定义相等；最终项仍由原有 kernel 规则检查。

结构递归的匹配目标必须是已严格求值的函数形参或其上述别名。此时 recursor 使用该形参，函数开头的 producer 则移入各 case 的调用激活内，按当前构造器、索引和变化参数替换其类型与 RHS。递归 motive 在所有广义参数和索引约束之后增加普通 `Unit -> R`；入口和每次源码递归调用分别应用 `unit`。因此 IH 即使共享函数值，两次源码调用仍会分别执行局部计算；`val result = recurse(tail)` 后重复使用 result 则只执行一次。这些均是普通 lambda、应用和 let，不需要 runtime 或 kernel 的特殊递归规则。

若 checked recursor 的所有 case 都没有递归字段，就没有可供合法源码递归调用的 IH；这类匹配保留参数精化，但不添加激活函数，prefix producer 留在匹配外并严格执行一次。判断只依据已检查的归纳元数据，不按类型名识别。真正含递归字段的载体继续使用上述每次调用的激活边界。

采用 `#decreases` 的自递归与有限互递归在调用中出现待计算的实参时，先用普通依赖 lambda 按调用顺序绑定实参，再计算本次下降索引或秩，并以同一批值调用递归体。下降与前提的证明在实际实参上检查，依赖的形参类型在 lambda 内引用先绑定的值。

compiler 另外向 `CheckedCoreProgram` 传递 bind hint 到 use hint 的对应表。这些名字仅是非受信任求值器的执行提示：producer 先计算 RHS，随后当前词法 activation 中的 use 复用结果。提示不授予类型或等式证明；最终候选结果仍必须取得原入口与结果之间的内核等式证书。

每个绑定的提示在一次编译中唯一；同一段代码的不同函数、回调或循环调用分别激活。闭包保留其创建时的共享环境。分支内 producer 只包住所选分支及其 continuation；赋值创建新的 SSA producer，先前快照的 use 继续指向原来的值。Pair 解构先建立单个 Pair producer，再建立两个投影绑定。

`for` 的 iterable、范围或文本转出的有限序列，以及 checked 循环的结果也有 producer。它们位于进入循环的剩余程序外层，生成的 callback / helper global 继续接收同一共享 activation。索引视图即使经等式证明后融合，也先分别计算原接收者和实际视图调用，防止丢掉等价包装函数中的严格表达式。循环体局部变量与每次状态更新的 producer 则位于回调内部。let 的 hint 随表达式替换、分支细化、核心 lowering 和 universe 实例化保留；内核始终只处理普通 let 的语义。

`CheckedSourceSharingTest` 通过原生调用接口替换测试程序的 producer，在代表性入口核对其调用参数的顺序和次数。各入口另经 checked 求值并复核结果证书和空 trust summary，覆盖重复引用、未使用绑定、Pair、闭包、回调、泛型实例化、分支、值块、赋值、遍历快照及结构或固定索引递归中的多层别名。

## 内核替换中的共享

[作用域变换](../../src/kernel/src/main/kotlin/lymc/core/CoreOps.kt)在一次遍历中按输入对象和绑定深度复用已重建的子项。即使函数体很短，一次代入也可能把同一个延迟计算复制到两个位置。例如按位倍加的 `add(half, half)` 需要在多次代入和层级实例化后仍保留两处 `half` 之间的共享。不同绑定深度分别变换，结果不跨调用复用。共享只影响重复工作。归约、类型检查和资源计量继续使用原有规则。

[替换测试](../../src/kernel/src/test/kotlin/lymc/core/CoreTelescopeSubstitutionTest.kt)区分同层和跨层引用。[弱头归约测试](../../src/kernel/src/test/kotlin/lymc/core/LymKernelWhnfSharingTest.kt)用非数值的共享调用链检查计算量和错误结论的拒绝。

## 比较记录中的计算结果

例如检查多项式证明时，只需要比较两个记录的正规形字段。逐一比较两个记录的实参还会展开原式中的半环计算。内核保留已有的结构和闭包判等。若仍然无法判定，且两个饱和字段访问都能从单构造子的具体记录直接选择字段，就让原来的弱头归约先计算两次投影。这个选择只决定比较顺序。投影结果仍须定义相等，开放接收者仍可使用通常的应用比较。[投影识别](../../src/kernel/src/main/kotlin/lymc/core/ClosureConversion.kt) · [定义相等](../../src/kernel/src/main/kotlin/lymc/core/LymKernel.kt)

## v0.1.0 纯全程序的局部绑定

在新的受检纯全程序路径中，外层 Core let 和 SIR let 共同记录严格求值边界。数据局部引用保留 SIR 的词法槽位，并在 Core 中表达为 `let _ : A = #slot in rhs`。引用携带实际生产者的 binder，类型检查按现有 ζ 规则归约至该生产者的初始化项。安装器从相应的 Core 外层 let 取得类型和初始化项，按当前词法深度重建并逐项核对这一引用。即使有两个相同的初始化项，引用也须使用正确的词法槽位。

运行转换核验要求保留数据绑定的初始化及其局部槽位。纯全程序的 Core 规范化用于检查本次应用的结果；严格求值顺序与共享由受检的 SIR 和运行转换表达。
