# Lean 4 设计参考

整理于 2026-12-15，覆盖 2025 至 2026 年的主要变化，以 [Lean 4.37.0 正式版](https://github.com/leanprover/lean4/releases/tag/v4.37.0)为对照。实验功能随版本标注，[Lean 的后续计划](#lean-的后续计划)单列。本文供设计讨论使用，Lym 现行规则见[语言参考](../language-reference/README.md)，后续计划见[路线图](../roadmap/README.md)。

Lean 已用自身实现[解析器、定型器、编译器等工具链组件](https://lean-lang.org/doc/reference/latest/Lean-as-a-Library/)，也能在可执行程序上陈述和证明规格。比较新功能时，尤其值得追问**证明约束的是哪段程序**。例如，[两次追加](#两次追加)共用同一个函数体，换掉存储实现后，适用的定理也会改变。

| 正在设计什么 | 优先对照的问题 |
| --- | --- |
| [递归与控制流](#递归与控制流) | 能否先证明返回值满足规格，再单独证明终止？ |
| [函数契约](#函数契约) | 前提何时成为调用义务？异常发生时能使用哪一份状态？ |
| [共享对象与访问范围](#共享对象与访问范围) | 两个别名连续追加，第二次失败后能看到什么？ |
| [验证条件与证明自动化](#验证条件与证明自动化) | 怎样共享分支后的证明，同时保留每条路径的事实？ |
| [模块与独立复核](#模块与独立复核) | 如何分别确认命题、证明、所用实现和运行产物？ |
| [编译与通用编程](#编译与通用编程) | 哪些优化只改变布局，哪些可能改变可观察行为？ |
| [数值与数学库](#数值与数学库) | 数学定理怎样应用到可执行算法？哪些等式允许改写？ |
| [AI 与开发工具](#ai-与开发工具) | 如何试验多个证明方案并独立验收选中的结果？ |

## 递归与控制流

[4.17](https://lean-lang.org/doc/reference/latest/releases/v4.17.0/) 引入 `partial_fixpoint`。以“从给定下标起搜索第一个满足条件的数”为例，三种写法提供的推理依据不同。

| Lean 定义方式 | 可用的推理依据 |
| --- | --- |
| 结构递归或良基递归 | 定义时建立终止性，可用递归方程推理。 |
| `partial def` | 可编译执行，逻辑中函数体不透明，不能直接展开递归步骤。 |
| `partial_fixpoint` | 对满足条件的尾递归函数或返回特定单子类型的函数建立不动点方程。在 `Option` 等适用情形下还可得到部分正确性定理。 |

若搜索永远找不到目标，单凭展开方程无法推出存在返回值。将搜索移到数组上，可分别检查返回的下标是否满足条件、搜索过程是否只读允许的区间、区间内存在解时能否保证返回。前两项可以在没有终止承诺时分别讨论。[Lean 递归规则](https://lean-lang.org/doc/reference/latest/Definitions/Recursive-Definitions/) · [Lym 函数效果](../language-reference/08-effects-purity-termination.md#函数效果速查) · [执行前缀的设计](../roadmap/unified-contract-system.md#入口出口和执行前缀)

[4.25](https://lean-lang.org/doc/reference/latest/releases/v4.25.0/) 支持用余归纳谓词描述无限步关系。[4.32](https://lean-lang.org/doc/reference/latest/releases/v4.32.0/) 默认启用新的 `do` 展开器，`do←` 允许被调用的高阶函数决定何时执行传入的代码块，并把局部更新、提前返回等控制效果传到外层。对照 [Lym 的回调与控制流设计](../roadmap/unified-computation-design.md#证明怎样沿程序组合)时，可以让包装函数分别执行回调零次、一次和两次，核对捕获值、写入次数和真正到达的出口。

## 函数契约

Lean [4.24](https://lean-lang.org/doc/reference/latest/releases/v4.24.0/) 已可在 `mvcgen` 证明中给出循环不变量。[4.35](https://lean-lang.org/doc/reference/latest/releases/v4.35.0/) 以实验性的 `vcgen` 接替它，[4.36](https://lean-lang.org/doc/reference/latest/releases/v4.36.0/) 又加入异常后件。到 4.37，内嵌契约仍属实验功能。[契约展开器](https://github.com/leanprover/lean4/blob/v4.37.0/src/Lean/Elab/Tactic/Do/Contract.lean)把带规格的 `f` 展开为普通定义和标有 `@[spec]` 的定理 `f.spec`，由 `vcgen` 生成证明义务。

| Lean 写法 | 含义 | Lym 对照点 |
| --- | --- | --- |
| `given` | 引入规格的逻辑变量，可用前提把它与入口状态关联。 | [入口观察与 old](../language-reference/10-contracts.md#入口与退出时的状态) |
| `requires` | 给出应用规格定理所需的前提。 | [静态传证和运行判定](../language-reference/10-contracts.md#前提何时检查) |
| `ensures`、`throws` | 分别描述正常和异常结果。状态参数由所选程序语义决定，未声明的异常层默认要求不抛出。 | [正常后件](../language-reference/10-contracts.md#102-ensures)与[异常后件](../language-reference/10-contracts.md#异常后置条件)分别约束出口，另有 `#nothrow`。 |
| `assert`、`invariant`、`decreasing` | 在程序中标出断言、循环不变量和下降条件。 | [局部 check](../language-reference/12-flow-proof-primitives.md#121-局部-check)及[循环回边与出口](../language-reference/10-contracts.md#105-循环) |

**同名的前提会产生不同的调用行为。** Lean 的 `requires` 本身不会给普通调用插入运行检查。Lean 还可以用依赖参数要求调用者传证，或在程序中显式判定。Lym 的普通 `#requires` 在允许动态判定的位置优先使用已有证据，缺少证据时可执行声明绑定的判定。`#requires static` 要求所有调用点静态建立前提。

以要求 `cell.count == 4` 的绑定方法为例。第一次调用成功后，用别名把计数改为 3，再调用同一方法。旧证据应当失效，运行判定应在进入方法体前失败，处理器应能读到 3。即使方法体承诺无异常，调用准备期间的失败也要单独处理。[依赖可变状态的前提](../language-reference/10-contracts.md#依赖可变状态的前提) · [运行判定与失败](../language-reference/10-contracts.md#运行判定与失败)

## 共享对象与访问范围

Lean 的 [`Array`](https://lean-lang.org/doc/reference/latest/Basic-Types/Arrays/) 具有值语义，引用唯一时可以原地更新。[`IO.Ref` 与 `ST.Ref`](https://lean-lang.org/doc/reference/latest/IO/Mutable-References/) 支持真正共享的可变单元。引用底层的读取和交换是[不透明原语](https://github.com/leanprover/lean4/blob/v4.37.0/src/Init/System/ST.lean#L176-L189)。把显式状态上的定理用于引用实现时，需要说明读取、写入、别名和失败行为之间的对应关系。

### 两次追加

[Lym 的独立 ArrayList 客户](../../examples/verified-collections/array-list-client/src/app/Main.lym)在 `appendTwice` 中只写了三行操作。

```lym source=../../examples/verified-collections/array-list-client/src/app/Main.lym
    val alias = xs
    xs.add(x)
    alias.add(y)
```

正常退出时，入口序列依次追加了 `x` 和 `y`。异常退出时，序列可能保持原样，也可能只追加了 `x`。把正常后件中的顺序写反会得到[拒绝例](../../tests/installed-toolchain/collections/array-list/RejectedAppend.lym)。若修改 `add` 使它可以在追加完成后抛出，第二次失败时就可能已经追加了两项，原来的异常后件会失效。

下面的 Lean 对照用固定长度上限模拟追加失败，使用同一份 `add` 与 `appendTwice`。令初值为 `#[1]`，依次追加 2、3。上限分别为 3、2、1 时，引用实现捕获异常后读到的数组依次为 `#[1, 2, 3]`、`#[1, 2]`、`#[1]`。显式状态实现另有对任意初值、上限和元素成立的出口定理。

<details>
<summary>展开可独立检查的 Lean 例子</summary>

保存为 `TwoAppends.lean`。用 Elan 执行 `lean +leanprover/lean4:v4.31.0 TwoAppends.lean`。此例只依赖 `Std`，不使用后续版本的契约语法。

```lean
import Std

namespace TwoAppends

structure Store (m : Type → Type) (α : Type) where
  read : m (Array α)
  write : Array α → m Unit
  full : m Unit

variable {α : Type} {m : Type → Type} [Monad m]

def add (xs : Store m α) (limit : Nat) (x : α) : m Unit := do
  let a ← xs.read
  if a.size ≥ limit then xs.full else xs.write (a.push x)

def appendTwice (xs : Store m α) (limit : Nat) (x y : α) : m Unit := do
  let alias := xs
  add xs limit x
  add alias limit y

def byRef (a : Array α) (limit : Nat) (x y : α) : IO (Array α) := do
  let r ← IO.mkRef a
  let xs : Store IO α := ⟨r.get, r.set, throw (IO.userError "full")⟩
  try
    appendTwice xs limit x y
  catch _ =>
    pure ()
  r.get

#eval byRef #[1] 3 2 3
#eval byRef #[1] 2 2 3
#eval byRef #[1] 1 2 3

abbrev M (α : Type) := EStateM Unit (Array α)

def stateOps : Store (M α) α where
  read := fun a => .ok a a
  write := fun b _ => .ok () b
  full := fun a => .error () a

theorem exitStates (a : Array α) (limit : Nat) (x y : α) :
    match (appendTwice stateOps limit x y).run a with
    | .ok _ s => s = (a.push x).push y
    | .error _ s => s = a ∨ s = a.push x := by
  simp only [appendTwice, add, stateOps, EStateM.run, bind, EStateM.bind]
  by_cases h : a.size ≥ limit
  · simp [h]
  · by_cases h2 : limit ≤ a.size + 1 <;> simp [h, h2]

#print axioms exitStates
end TwoAppends
```

</details>

**反例。** 只把定理正常分支的 `(a.push x).push y` 改为 `(a.push y).push x`。三次 `#eval` 的输出不变，证明则留下两种追加顺序相等的未解目标。原定理的 `#print axioms` 只列出 `propext` 和 `Quot.sound`。

三次 `#eval` 只检查给定输入上的 `IO.Ref` 行为。`exitStates` 证明的对象是 `stateOps`，没有证明两种存储实现等价。例子也没有模拟扩容、分配成本或并发。Lym 中这些问题可以分别查阅[集合库的模型、增长定理和 JVM 探针](../../examples/verified-collections/README.md)与[结构化并发设计](../roadmap/long-term.md#结构化并发)。

### 原地排序的访问范围

[Lym 快速排序](../../examples/program-contracts/quicksort/sortengine/Sort.lym)声明只读写 `[lo, hi)`。设 `lo > 0`，在排序前临时改写槽位 0 并在返回前恢复。即使最终数组满足排序、重数和区间外内容保持的要求，这次写入也已经违反范围。再把恢复前的路径改成抛出或无限循环，可以检查验证器是否只在正常出口核对权限。[槽位模型](../language-reference/08-effects-purity-termination.md#88-数组的槽位模型) · [并发中的契约与权限](../roadmap/unified-contract-system.md#并发中的契约与权限)

## 验证条件与证明自动化

[官方程序验证教程](https://lean-lang.org/doc/tutorials/latest/vcgen/)从程序的最弱前置条件解释出发。给定期望的出口性质，反推入口需要什么，再用已登记的规格定理处理调用。对 [`Std.WP`](https://lean-lang.org/doc/reference/latest/The--vcgen--tactic/Overview/) 而言，程序也可以是另一门语言的语法树。要把结论应用于实际执行，还需建立这种解释与执行语义的关系。例如 [Aeneas 与 SymCrypt](https://www.microsoft.com/en-us/research/blog/verifying-rust-cryptography-in-symcrypt-from-standards-to-code/) 将 Rust 的可变借用转换为 Lean 模型中的值变换，证明针对转换所得的模型。

| 开发问题 | Lean 可查的机制 | 可在 Lym 中比较的结果 |
| --- | --- | --- |
| 库作者如何扩展自动化？ | [4.22 的 grind](https://lean-lang.org/doc/reference/latest/releases/v4.22.0/) 组合等式、定理实例化和算术推理。[4.28](https://lean-lang.org/doc/reference/latest/releases/v4.28.0/) 加入自定义规则属性和符号执行框架。 | 用[第三方策略](../roadmap/v0.1.1/proof-automation.md#跨包策略的公开边界)证明交换半环的等式。去掉乘法交换律后，观察未解目标、规则来源和搜索预算。 |
| 如何选择计算或符号推理？ | [4.30 的 cbv 与 sym](https://lean-lang.org/doc/reference/latest/releases/v4.30.0/) 分别支持计算归约和交互式符号推理。[`bv_decide`](https://lean-lang.org/doc/reference/latest/releases/v4.36.0/) 处理位向量等问题。 | 对[定宽算术](../stdlib/numbers.md#核心定宽整数)分别测试具体输入和含变量的命题，核对生成的证据、内核检查耗时及错误输入的诊断。 |
| 多条路径如何共用后续证明？ | [4.37 的 vcgen +jp](https://github.com/leanprover/lean4/blob/v4.37.0/src/Lean/Elab/Tactic/VCGen/JoinPoint.lean) 在汇合点收集各条来路的条件和实参，只为共享的后续代码建立一次证明。 | 连续多个 `if` 修改同一字段，再读取它。改变其中一条路径的写入，检查错误后件能否被拒绝。随分支数增加记录目标数、证明大小及[重放成本](../implementation/compiler-sessions.md#发布重放与独立复核)。 |

证明可以共享，运行时的回调仍须按实际路径执行。对照[绑定共享](../implementation/checked-source-sharing.md)时，可以让两个分支返回相同的值，却写入不同字段，防止仅按返回值合并状态。

## 模块与独立复核

[4.27](https://lean-lang.org/doc/reference/latest/releases/v4.27.0/) 将新模块系统列为稳定功能。采用 [`module`](https://lean-lang.org/doc/reference/latest/Source-Files-and-Modules/) 的文件可以分别控制公开名字和定义体的可见性。对库客户而言，能调用、能在证明中展开和能用公开定理推理是三种不同能力。

[4.35 的 Lake 工具](https://lean-lang.org/doc/reference/latest/releases/v4.35.0/)支持独立核对命题和重放证明。发布可执行库时，还要把证明关联到客户实际调用的实现。

| 核对对象 | Lean 入口 | Lym 对照 |
| --- | --- | --- |
| 指定命题和允许的公理 | `lake comparator` 将提交的定理与独立给出的题面比较，并检查公理与证明。 | [复核普通定理](../../tools/README.md#独立复核普通定理)时固定目标和附件摘要，查看不透明依赖及公理路径。 |
| 导出的证明 | `lake check` 导出并重放，`--paranoid` 额外调用随附的多个检查器。 | [复核公开计算入口](../../tools/README.md#复核公开计算入口)时，区分已补齐的定理和仍待核对的工作体。 |
| 最终运行的实现 | 上述证明检查只覆盖所核声明，无法单独证明编译器及目标代码正确。 | [编译转换核验](../implementation/architecture.md#编译转换核验)和[客户重新链接](../../examples/verified-collections/README.md#复用已编译的客户)另有证据。 |

设计接口替换时，可以保持 JVM 方法描述符不变，分别更换私有实现和削弱公开后件。前者在接口兼容时考察客户能否复用，后者考察依赖旧保证的证明和链接能否失效。[模块接口设计](../roadmap/module-interfaces.md)

## 编译与通用编程

[4.22](https://lean-lang.org/doc/reference/latest/releases/v4.22.0/) 切换到新编译器，[4.30](https://lean-lang.org/doc/reference/latest/releases/v4.30.0/) 完成 LCNF 后端并提供借用标注。这里的借用影响引用计数和调用约定。判断两个任务能否并行改写同一个数组，仍需另行说明它们可访问的位置及权限。[Lean 的借用推断](https://lean-lang.org/doc/api/Lean/Compiler/LCNF/InferBorrow.html) · [Lym 的 JVM 布局特化](../roadmap/compiler-refactoring.md#jvm-布局特化)

- **运行成本。** 对比只保留一个引用、保留旧值、两个别名共享对象三种情形。分别观察写后读值、对象身份、复制量和分配量。区分源码上的值更新与后端复用存储的条件。[集合运行成本](../../examples/verified-collections/README.md#运行成本)
- **构建成本。** [4.25](https://lean-lang.org/doc/reference/latest/releases/v4.25.0/) 引入 Lake 远程缓存，[4.32](https://lean-lang.org/doc/reference/latest/releases/v4.32.0/) 提供实验性增量编译，[4.36](https://lean-lang.org/doc/reference/latest/releases/v4.36.0/) 跨命令保留类型类缓存。比较[冷热会话](../implementation/performance-validation.md#冷热会话)时，可替换提供方的一条公开规律，核对冷查、会话复用和跨进程恢复所得的结论。
- **标准库与外部交互。** [4.37 的 HTTP 服务端](https://github.com/leanprover/lean4/blob/v4.37.0/src/Std/Http.lean) 将纯协议处理与异步 I/O 分开。设计流式解析接口时，可先验证同一输入在不同分块下的解析结果，再检查读取失败、提前退出和资源释放。[Lym 宿主交互方向](../roadmap/long-term.md#jvm-字节码编译)

## 数值与数学库

[4.33](https://lean-lang.org/doc/reference/latest/releases/v4.33.0/) 为 `Float` 和 `Float32` 引入逻辑模型，编译执行继续使用原生运算。Lean 的 `DecidableEq Float` 按位模式判等，`==` 用 IEEE 数值比较。Lym 的 [`Float64`](../stdlib/numbers.md#binary64-值与比较) 将 NaN 归一化，`==` 判定逻辑等式，`float64NumericEqual` 提供数值比较。

**移植时可先比较正零和负零。** 两者按数值相等，符号位却不同。仅凭数值比较的结果做等式改写会破坏取符号位的结论。测试还可覆盖不同 NaN 载荷、次正规数和正好处于两个可表示值中间的舍入。模型定理、具体实现与模型的一致性测试、算法的累计误差界分别回答不同问题。

[Hex](https://github.com/leanprover/hex) 的计算库可脱离 Mathlib 使用。已有对应证明的组件将算法与 Mathlib 数学对象之间的定理放在独立的理论库中，例如行列式、多项式分解和 LLL 格基约化。对照 [Lym 数学库](../roadmap/v0.1.1/math-library.md)时，可以让一个客户只导入计算接口，另一个客户导入证明并把算法结果用于数学推导。再替换比较器或代数实例，检查原证明是否仍适用于实际运算。

## AI 与开发工具

[Lean Beam](https://github.com/leanprover/lean-beam) 通过 CLI 和 MCP 复用语言服务的上下文。Agent 可以在源码某个位置试验多条策略、查看未解目标，再保存选定的结果。[4.36](https://lean-lang.org/doc/reference/latest/releases/v4.36.0/) 已随工具链分发 Beam，接口仍在演进。单个目标的策略建议可以对照 [4.33 的 try?](https://lean-lang.org/doc/reference/latest/releases/v4.33.0/)。

对应 [Lym 的目标查询](../language-reference/19-diagnostics-trust-build.md#查询声明与证明目标)与[策略分支恢复](../language-reference/11-proof-language.md#保存和恢复分支)，可在同一目标上独立试验两条路线。失败分支引入的局部证据不能留给成功分支。依赖变化后重新核验选中的证明，分别报告搜索成本和核验成本。

## Lean 的后续计划

[Lean FRO 路线图索引](https://lean-lang.org/fro/roadmap/)可用于追踪计划变化。[第三年度计划](https://lean-lang.org/fro/roadmap/y3/)覆盖 2025 年 8 月至 2026 年 7 月。下列方向取自[第四年度上半年计划](https://lean-lang.org/fro/roadmap/y4-1/)（2026 年 9 月至 2027 年 2 月），部分已有原型或阶段性交付。

| 方向 | 计划和跟踪入口 |
| --- | --- |
| 语言与验证 | 完善 `do` 内嵌验证和 `vcgen`，提高 `SymM` 的扩展能力，整合 `grind` 和 `bv_decide`，使失败更快且有诊断。继续推进独立检查与构建分离。 |
| 编译器和标准库 | 设计栈上对象、递归汇合点、唯一性标注和数组优化，计划在 2027 年初开始相关实现。基础库逐步稳定，高级接口和 I/O 继续演进。 |
| 互操作与开发环境 | 优先发展从 Python 调用 Lean 的 [Nerodia](https://github.com/leanprover/nerodia)，目前 API 有限。继续完善 Beam 和格式化工具，让作者在 Workbench 中用 Verso 从同一份源码生成交互网页和 PDF，并查看数学项目的依赖图。 |
| 数学与 AI 协作 | [Tau Ceti](https://taucetiproject.github.io/TauCeti/) 由人制定数学目标、Agent 写证明并参与审查。[Hex](https://github.com/leanprover/hex) 由规格驱动算法与证明开发。[Palomar](https://palomar-registry.org/) 记录固定版本的命题、依赖和评审。 |

更新这份参考时，可先查[正式发布标签](https://github.com/leanprover/lean4/releases)与[版本说明](https://lean-lang.org/doc/reference/latest/releases/)，再对照对应标签下的源码。在线手册可能仍在描述候选版。复跑例子时记录所用工具链，并分别说明实际执行、已证明的结论和仍需建立的对应关系。
