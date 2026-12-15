# 项目与命令行

在仓库根目录执行以下命令安装 v0.1.0 编译器和独立运行器。

~~~sh
./gradlew :toolchain:installJvmDist :runtime-jvm:installDist
~~~

启动器分别位于 `src/toolchain/build/install/lymc/bin/lymc` 和 `src/runtime-jvm/build/install/lym/bin/lym`。将两者所在目录加入 `PATH`，用 JDK 28 运行。根工程的 `:assemble` 生成 `lymc-checker`、`lymc` 和 `lym` 三种发行包。`:build` 同时运行基础测试与模块测试。 [轻量检查器安装](logical-bootstrap.md#构建和使用)

## 项目检查与目标

将 `lym.project` 放在项目根目录。

~~~text
source "src"
dependency helper project "../helper"
run app "src/app/Main.lym" main
~~~

~~~sh
lymc check --json
lymc app
lym app.jar
~~~

无文件参数的 `lymc check` 和直接给出目标名的编译从当前目录向上查找最近的清单。`--project DIR` 可指定查找起点。项目只有一个运行目标时，可以用 `lymc --project DIR` 选中它。目标与子命令同名时，把 `--project DIR` 放在目标名前。

清单每行写一条指令，用空白分隔字段。带空格的字段用双引号，双引号内用 `\"` 和 `\\` 表示引号和反斜线。空白后的 # 开始行注释。相对路径以声明它的清单为基准。

- `source` 列出项目内互不重叠的源码根。默认检查各根下全部源码。`check "src/app"` 可指定初始检查目录。编译器按完整包检查所选源码，并沿导入查找依赖。包名与相对源码根的目录匹配。
- `dependency NAME project DIR` 声明一个源码项目依赖。`dependency stdlib LymStdlib "VERSION"` 选择已发布的 LymStdlib 版本。依赖图中显式选择的版本须一致。 [扩展库安装](../stdlib/README.md#扩展库)
- `run` 声明目标名、入口文件和启动函数。入口文件属于项目检查范围。启动函数按该文件中的源码名称选择，可以是私有函数。若文件中有多个同名重载，可另写一个唯一命名的启动函数，在函数体中调用目标重载。`use-native TARGET BINDING` 为目标选择公开宿主绑定。 [原生绑定](native-execution.md)

## 导出 Kotlin 和 JVM 产物

~~~sh
lymc Main.lym
lymc Main.lym --main solve --jar solve.jar
lymc Main.lym --emit-kotlin kotlin-src
lymc Main.lym --classes classes
lymc app --project . --jar app.jar
~~~

单文件编译默认选择 `main`，输出与源码同名的 JAR。项目编译默认输出 `<目标>.jar`。编译多个文件时须指定输出。单文件可以用 `--source-root DIR` 补充源包根目录。Kotlin 源码、类目录和 JAR 均来自独立核验的降低结果。

`--main` 可使用唯一公开名称，也可传入[声明查询](declaration-lookup.md)给出的完整身份。精确选择仍检查可见性和入口签名。用 `publish-jvm` 发布整库时，同名的公开函数各有独立的链接符号。

单文件编译可成对使用 `--convert-to` 和 `--conversion-proof`。编译器在原入口的参数上下文中核验等式，然后生成所选实现。产物沿用原入口的参数布局和返回约定。 [执行转换](../language-reference/18-erasure-semantics.md#183-等式证明支持的执行转换)

命令行入口接受零参数或一个 `List<String>`。例如 `lym app.jar -- 12 --flag ""` 将三个字符串原样传给列表入口。省略参数时传空列表。无参数入口收到额外参数时在进入工作体前失败。运行器可以单独安装并运行已经链接好的 JAR。 [应用入口核验](../../src/backend-jvm/src/main/kotlin/lymc/backend/jvm/validation/CheckedJvmCommandLine.kt)

## 宿主调用

进程内调用使用普通的已签发 JVM 库入口。宿主按签发的 JVM 参数和返回类型调用，字符串、数组及其他集合沿该入口的调用约定传递。库可先发布接口后选实现，应用也可在编译时直接完成链接。 [发布与延迟链接](kotlin-library.md#分别发布接口与实现)

## 模块复用

检查用 `--library FILE SHA256` 选择已签发的接口。`check --json` 报告诊断、公开声明、信任摘要和到达的模块。`check --work` 还报告重新检查、会话内复用、快照恢复和发布的情况。`--cold` 关闭本机工件读取和发布。`check --reads` 重新观察实际定型查询的候选及展开的等式，以 JSON 输出时放在 `dependencyReads`。 [本机逻辑工件](logical-bootstrap.md#跨进程模块恢复) · [本地证明复验](../../tools/README.md#维护入口)

## 策略检查预算

`--tactic-budget GENERATION,OUTPUT,EXECUTION` 指定每次外层源码策略调用的额度。三个值均为正整数，默认依次为 `65536,4096,16384`。

```sh
lymc check --project . --tactic-budget 32000,4096,8000
lymc check --project . --tactic-trace --json
```

源码检查、源码查询、编译和发布共用同一选项。源码的整模块恢复和定理组复用都按实际策略额度区分。随附 Prelude 及工具链的可选逻辑包沿用自身的默认检查额度。已签发接口按原有规则导入，链接使用已编译工件。 [语言预算规则](../language-reference/11-proof-language.md#预算和诊断)

### 查看策略执行记录

`check --tactic-trace` 重新检查输入源码，输出每次外层源码策略调用的位置、结果和实际扣除的生成、输出、执行额度。这个请求不复用或写入客户的检查结果，可复用随附 Prelude。加 `--json` 后记录在 `tacticTrace` 数组中。检查失败时仍能看到失败前发生的尝试。未指定该选项时不生成此字段。

单次调用的 `events` 按执行顺序记录动作和当时的目标。目标文字有长度限制。嵌套计划沿用外层调用的记录。对 `matchRules`，`groups` 按请求顺序列出规则组及其所有成员，`rules` 列出匹配后留下的定理。对 `apply`，`rules` 标出尝试的证据。回退保留被放弃的尝试及其开销。单条动作记录不能证明该证据被最终采用，实际依赖须查看[证明复核](../../tools/README.md#维护入口)。

`save` 和 `restore` 事件的 `savedBranch` 是本次调用中的句柄编号。后者记录恢复后的目标。在恢复的分支上耗尽外层额度时，诊断中的 `in restored branch #` 使用同一编号。`peakSavedBranches` 统计调用中同时保留的未消耗句柄数量峰值，包括活动子计划。各分支可共享目标树，这个数不能直接换算成内存字节。

### 查看词法实例查找

```sh
lymc check --project . --context-trace --json
```

`--context-trace` 让检查器重新细化客户源码，报告实际执行的词法查找。此次请求不复用或写入客户的缓存，可复用随附 Prelude。省略 `--json` 时按行打印。JSON 中的 `contextTrace` 只在启用该选项时出现，可与 `--tactic-trace`、`--reads` 合用。失败时保留已执行的搜索。

每条记录给出调用位置、查找目标 `target`、到达该目标的构造函数路径 `via`、查找结果 `result` 和候选名称 `choices`。`kind` 区分省略的上下文实参 `argument` 和命题条件的判定 `decision`。输出参数用 `_` 表示。前提查找先于请求它的构造函数返回。复用同一上下文中的推断结果不会重复计数。

每个目标的 `scopes` 按从内到外的次序列出实际访问的词法层。

| 字段 | 计数含义 |
| --- | --- |
| `depth` | 词法深度。内层先查，命中后不再检查外层。 |
| `bindings` | 在这一层检查类型的可见上下文值数量。 |
| `parentEdges` | 实际沿记录父字段投影的次数。同一记录经两条路径到达时分别计数。 |
| `rules` | 逐条检查结果接口的已启用构造规则数。 |
| `attempts` | 结果接口相符并开始推断的规则数。加上 `parentEdges` 即这一层花掉的尝试额度。 |
| `candidates` | 进入该层候选比较的结果数，包含随后合并的定义相等路径。 |

`exact`、`parent`、`instance` 分别表示直接命中、父投影或父视图、通过构造函数取得值。`missing` 表示查找结束且没有候选，`ambiguous` 表示有冲突，`cycle` 和 `exhausted` 分别是循环和额度耗尽，其他中断记为 `failed`。路径在同一候选内以 `=` 相连时，说明这些候选定义相等。例如，[`b.direct = b.deep.super`](../../src/toolchain/src/test/kotlin/lymc/cli/check/LogicCheckTest.kt) 中第二条路径经过未命名的父记录，结果类别为 `parent`。跟踪包含重载试探。即使某次查找成功，调用仍须通过输出类型检查和重载选择。

## 查询当前位置的证明目标

~~~sh
lymc goal 10 9 src/maps/Update.lym --project .
~~~

`--project` 用于选择源码检查范围。文件参数可以相对该目录，也可以是绝对路径。行列从 1 开始。查询显示该位置实际到达的局部绑定和最内层目标，同一位置处理多个分支时显示各分支实际形成的目标。即使证明最终失败，仍可查询已经到达的位置。 [声明和证明目标查询](declaration-lookup.md)
