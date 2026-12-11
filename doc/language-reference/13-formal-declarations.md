# 13. 形式化声明与证明

`.lym` 与可选的 `.lymx` 共用数学定义、规格和证明的声明语法。成功项必须没有未解 wildcard，并由 kernel 复核；源码语法和自动化没有额外逻辑权威。

## 13.1 文件骨架

```lym
package demo
import lym.core.*
import lym.logic.*
universe u
```

层级名只在本文件作用域中使用，导入声明在调用时重新实例化。

## 13.2 顶层声明总览

支持 type、val、fun、inductive class、interface、object、theorem 和 rulegroup。axiom 需要显式 trusted package。

顶层 `val` 与局部绑定共用推断和检查规则。省略类型时从值推断；提供类型时该类型参与泛型、构造器和字面量检查。未解决的类型参数或错误内容必须拒绝。

```lym
val enabled = true
val identity = { value: Bool -> value }
val selected: Bool = identity(enabled)
fun main(): Bool = selected
```

普通顶层声明默认 `internal`，`theorem` 默认 `public`。可见性不改变证明检查或隐藏公理依赖，详细规则见 [名字与模块](04-source-files-packages.md)。

`rulegroup` 按声明顺序保存一组已检查定理，可由其他文件导入、取别名或重新导出。

```lym
import collections.laws as laws

public rulegroup lookupRules { laws.lookupEmpty, laws.lookupInsertOther }
```

规则组至少包含一个成员，每个成员使用组所在文件可见的定理名。同一文件的定理须先通过检查，外部定理来自实际检查过的依赖。成员的可见性必须覆盖规则组的可见性。通过不同别名重复列出同一定理会报错。规则组保存成员的声明身份，成员变化时重新检查规则组及其依赖方。

在顶层 total 函数的可见性修饰符之前写 `@tactic`，将返回 `lym.proof.plan.ProofPlan` 的函数登记为可从证明块直接调用的策略，例如 `@closeWith(given)`。 [自定义 tactic](11-proof-language.md#115-自定义-tactic)

## 13.3 类型与命题

```text
Nat
Vec<A, n>
(x: A) -> P(x)
Prop
Type u
Sort u
```

函数类型、依赖 Pi、匿名类型 lambda、归纳应用和等式都是普通核心项。Prop 位置的等式是 identity equality；值位置的等式由 checked 比较器返回 Bool。逻辑组合使用 And、Or、Not 和 Iff，不自动获得经典原则。

类型族参数也可内联为匿名谓词。例如：

```lym
import lym.logic.*

type HasReflexiveWitness(A: Type) = Exists<A, { x: A -> x == x }>
```

构造器和析构器根据预期类型补齐参数，失败时要求显式实参或标注，不用全局搜索猜测依赖谓词。

## 13.4 函数与契约

普通函数与 `total` 函数共用 checked 路径。`#requires` 变成证明参数，`#ensures` 约束实际成功结果，`check` 形成局部证书。局部赋值和受检查循环也使用该路径，见 [契约](10-contracts.md)。

## 13.5 归纳定义

```lym
inductive class Vec<A: Type, n: Nat>: Type {
    case nil: Vec<A, Nat.Zero>
    case cons<k: Nat>(head: A, tail: Vec<A, k>): Vec<A, Nat.Succ(k)>
}
```

参数、索引和字段依赖由通用归纳检查处理。构造器、recursor 和返回族的层级不能凭名称特例放行。

`case` 声明写短名，类型确定规范名 `Vec.nil` 和 `Vec.cons`。构造表达式使用类型限定名，也可用逐项显式导入取得短名。这条规则适用于同文件、有预期类型及只有一个显式 `case` 的情形。主构造器声明 `inductive class Point(x: Nat, y: Nat)` 提供 `Point(...)`。

顶层 `mutual { ... }` 可以共同声明两个或多个带显式 `case` 的归纳族。各族共享统一参数序列和层级实参，可声明各自的索引。构造器字段可以正向引用同组的归纳族，归纳族的头部须独立定型。每个族的生成消去器接收全组的返回族和构造器分支，并对跨族递归字段提供相应的归纳假设。组内族和构造器均公开时，各族的消去器也可由独立客户导入。 [互归纳源码及跨包核验](../../src/toolchain/src/test/kotlin/lymc/toolchain/MutualInductiveTest.kt)

独立无索引归纳族可以通过 `Family.nestedRec` 消去形如 `List<Tree<A>>` 的递归字段。当前容器须是一个受检的无索引归纳族，只接受一个统一参数，构造器分别为空和由一个元素加剩余容器组成的非空构造器。容器的身份和构造器次序由内核读取。

对 `Tree<A>` 的调用依次提供树的动机、孩子列表的动机、树构造器分支、空列表分支、非空列表分支和待消去的树。树的节点分支取得整个孩子列表的归纳结果。非空列表分支依次取得当前孩子、该孩子的归纳结果、剩余列表及剩余列表的归纳结果。消去器沿用普通消去器的可见性，用于证明与 ghost 定义。 [树的定义和证明](../../tests/installed-toolchain/formalization/provider/trees/Tree.lymx)

## 13.6 匹配与结构递归

值与证明的 when/cases/induct 使用同一消去和转换证书。固定、复合或依赖索引需要实际等式，必要时通过 `eqElim` 生成依赖转换。无法解出约束不构成删除分支的理由。

### 13.6.1 嵌套构造子模式

匹配针对单个 subject。普通无守卫匹配的顶层使用构造子模式、构造子别名或唯一末尾 `_`；字段中可以继续使用构造子模式、普通变量、`_` 或整体别名。同一外层构造子的不同内层分支可以分别书写：

```lym
import lym.collections.*
import lym.text.*

fun resolveConfig(value: Result<Option<Nat>, ParseFailure>, fallback: Nat): Result<Nat, ParseFailure> = when (value) {
    case Result.ok(Option.some(number)) => Result.ok<Nat, ParseFailure>(number)
    case Result.ok(Option.none()) => Result.ok<Nat, ParseFailure>(fallback)
    case Result.err(error) => Result.err<Nat, ParseFailure>(error)
}
```

值 `when`、证明 `when`、`@induct` 和 `@intro` 的嵌套解构使用同一套构造器及字段绑定规则。

嵌套构造子写为 `Constructor(...)`，零字段构造子也写括号，如 `Option.none()` 或 `Zero()`。字段位置的普通裸标识符绑定变量，大小写和可见全局名字不影响解析。保留的布尔字面量 `true`、`false` 在字段位置匹配 Bool 构造子，也可写成 `true()`、`false()`。`unit` 在表达式及模式中均是无需导入的字面量，例如 `case Option.some(unit)` 匹配对应字段中的 `Unit` 值。显式构造器名为 `Unit.unit`。带限定名的嵌套构造子不能省略括号。顶层的零字段构造子可省略括号，例如 `case Option.none`。

模式短名在当前匹配位置已确定的归纳族中解析。嵌套位置使用外层字段实例化后的类型，同名构造子只在该族内参与选择。每层检查所选构造子的可见性和字段数。模式可以只写可见字段，也可以写出全部字段；省略的隐式字段仍参与核心项的类型依赖和索引精化。隐式字段、`_` 及嵌套中间值不会引入源码可访问的生成名字。

`name : Pattern` 绑定实际整体并继续拆解右侧模式。例如 `Option.some(xs : List.cons(head, tail))` 同时提供 `xs`、`head`、`tail`；`Vec.cons(_, tail : Vec.cons(_, _))` 保留可递归调用的非空尾向量。右侧只能是构造子或 `_`，冒号不是类型注解；字段中的 `name : _` 与直接 `name` 覆盖相同。普通无守卫 `when` 与证明分支的顶层别名须附带构造子。带守卫的值匹配和有序 `catch` 还可用顶层 `name : _`。别名不执行额外生产者，也不获得额外递归资格。同一模式的别名、字段及显式归纳假设不得重复命名。

别名右侧的零字段构造子也可按顶层形式书写，如 `empty : List.nil`。普通字段中的裸名字只表示绑定。别名绑定同一个逻辑值，其保证限于值语义。

计算值也可在分支中绑定整体。例如 `when (produce(packet))` 的 `case whole : Packet.make(a, b)` 分支可将 `whole`、`a`、`b` 交给要求 `whole == Packet.make(a, b)` 的函数。消去器提供精化后的值，调用前提由普通证书检查。

显式字段绑定只在该分支内可见，可以遮蔽外层同名变量；同一条模式中重复绑定同一个名字会报错。后序字段的类型使用前序字段的实际值，内层匹配后的局部事实与目标沿用精化上下文。普通共同结果类型在各模式分支的实际作用域中综合，不依赖首分支位置。数字、列表和二元组沿用字面量组约束；不兼容结果类型拒绝。分支局部类型身份不能逃逸；需要依赖返回族或不足以综合的 lambda 时仍须提供预期类型，见 [when 表达式](07-expressions-statements.md#74-when-表达式)。

显式构造器可写 `private case`、`internal case` 或 `public case`。成员的有效可见性同时受所属归纳类型约束。公开类型可保留私有构造器，由同一源码文件中的 checked 函数建立和拆解该值。 [作用域缓冲区](../stdlib/scoped-buffers.md)

### 13.6.2 覆盖与分支次序

普通无守卫匹配要求覆盖完整，显式分支须互斥。带守卫的值匹配和有序 `catch` 各有自己的顺序规则。覆盖检查深入内层；只写 `Result.ok(Option.some(number))` 和 `Result.err(error)` 会遗漏 `Result.ok(Option.none())`。字段变量和 `_` 覆盖该字段的全部值。

重复分支与重叠分支均拒绝，不按源码顺序选择优先项。例如 `Result.ok(_)` 与 `Result.ok(Option.some(number))` 重叠，不能同时出现。互斥分支换序不改变结果或证明目标的归属。

唯一末尾 `case _ => body` 处理显式模式未覆盖的剩余输入；它不绑定字段，也不能通过 `with` 命名归纳假设。非末尾、重复或不存在剩余可达输入的兜底拒绝。显式分支的重叠仍拒绝，不能把它们与末尾兜底一起解释成任意有序匹配。只有兜底的匹配仍检查归纳 subject，并保留其严格执行。

依赖索引中的分支省略必须有 kernel 可检查的不可达证据。构造子或索引表达式看起来不同、规划器无法解出约束，都不能成为删除分支的理由；命题索引也不能绕过这条规则。

对于兜底或未限制字段的模式生成的路径，索引消去可用已经证明的矛盾关闭不可达构造子。显式点名不可达构造子仍报错。若剩余路径都由反证关闭，则末尾兜底是冗余分支。

### 13.6.3 结构递归与边界

值 `when` 的 `case Constructor(x) if predicate(x) => body` 先匹配构造器，再检查 `Bool` 守卫。守卫按源码次序尝试，假时继续尝试后续行，覆盖检查包含守卫全假的路径。显式的无守卫行保持互斥。每次到达守卫只执行一次，真假等式分别可用于当前分支和续选路径。 [纯值守卫回归](../../src/frontend/src/test/kotlin/lymc/elab/IndexedEliminationTest.kt)

同一分支可用 `case A(x) | B(x) if predicate(x) => body` 列出若干顶层构造器模式。各备选须绑定相同的名字，其依赖类型须可转换。两个模式同时匹配时使用第一个成功的绑定来检查守卫，同一源码分支的守卫只试一次。完全被更早模式遮蔽的备选项会报错。只有值 `when` 允许模式守卫和备选模式。

结构下降只认可真实构造器递归字段及其不可变别名。嵌套模式保留已有递归资格，但任意内层绑定不会自动取得下降资格。变化参数、索引和每次调用前提重新检查；`@induct` 的归纳假设仍对应实际 recursor 的递归字段。

`@induct` 分支的 `with` 名字按实际 recursor 的递归字段顺序绑定归纳假设，字段模式写 `_` 也可以显式命名对应假设。`_` 自身不引入源码变量或归纳假设名字；少写的 `with` 名字不能按可见数据字段重新排序。例如两个递归字段中第一个写 `_` 时，`with leftIH, rightIH` 的第二个名字仍对应第二个递归字段，不能用第一个名字代替它。

函数可用显式 `Nat` 度量证明非结构调用的下降。互递归、高阶字段递归和一般良基递归按各自的终止性规则检查。匹配对象每次激活求值一次，只有选中的分支体执行。 [终止性](08-effects-purity-termination.md)

## 13.7 Proof block

```lym
theorem same<A: Type>(x: A): x == x by proof { @exact(refl) }
```

proof block 用 `when` 分情况，使用 `@exact`、`@assumption`、`@apply`、`@intro`、`@have`、`@show`、`@destruct`、`@induct`、`@rewrite`、`@subst`、`@simp` 和 `@calc` 等动作。动作维护子目标和证书骨架，最终仍是普通核心证明。详细规则见 [证明语言](11-proof-language.md)。

## 13.8 Context 参数与 Lexical Context

context 使结构和规律的传递保持显式且可检查，不采用全局实例搜索。

### 13.8.1 Context 参数

```lym
import lym.math.algebra.Add

fun <A: Type> combine(x: A, context operation: Add<A, A, A>): A = x + x
```

`context` 参数在核心调用中仍为显式实参。位置调用可以给出全部上下文实参，也可以整体省略，由词法查找补入。参数所需的类型先根据接收者、已写实参和适用的结果约束求解。依赖先前实参的上下文类型使用已确定的实际值实例化。最终仍无法确定搜索输入时，调用须显式提供实参。

对一个省略的槽，编译器由内到外找第一层具有适用候选的词法上下文。每层先考虑类型定义相等的值，再考虑经受检类的父视图转换可取得所需类型的对象引用。同层选定匹配方式后，只合并结果定义相等的候选。同层同等匹配的不同值构成歧义。父视图转换保留对象身份及来源值的词法层级。

### 13.8.2 Formal interface 与 formal object

`interface` 声明方法和规律。规律用 `theorem` 给出命题，可以依赖已声明的方法。`object` 为同一个接口实例提供各方法的实现及相应的规律证明。

接口可用显式声明的符号层级，例如 `universe u` 与 `interface KeyOrder<K: Type u>`。对象指定诸如 `KeyOrder.{0}<Nat>` 的实际接口类型。编译器按实例化后的字段与 law 检查对象及成员。

接口方法须为无默认体的纯全函数签名。`context val` 字段声明普通值的类型，不带默认值。后序字段和 law 可通过字段名引用该值，也可在需要同类型的 `context` 实参时按词法规则选用它。law 声明命题，具体 `object` 提供证明。 [接口示例](../../prelude/lym/program/iteration/Iterable.lymx)

普通接口可在冒号后指定一个已检查的记录类型作为父记录。父记录作为最先声明的 `context val parent` 字段，通过 `.parent` 读取实际构造时提供的值。客户可通过该字段访问父记录的运算和规律，或将它显式传给其他函数及 `withContext`。

`object` 指定一个具体接口实例，不带自身的类型形参。对象按接口字段顺序检查初始化和证明，已经初始化的 `context val` 也为后序成员提供词法候选。`.mk` 按同一字段顺序构造字典。

### 13.8.3 withContext scope

```lym
import lym.math.algebra.Add

fun <A: Type> doubleWith(operation: Add<A, A, A>, value: A): A =
    withContext(operation) { value + value }
```

普通值条目从左到右各求值一次。所得绑定在后续条目和块体中参与词法查找。同一个 `withContext` 的各条目在块体中属于同一词法层，书写顺序只影响求值及后续条目可见的绑定。嵌套的 `withContext` 为内层。计算得到的接口值在块内共享，其运算和 law 来自同一记录。已有的 context 参数也可以再次引入。选择遵守类型、依赖索引、可见性和导入约束。离开块后恢复外层可见候选。

### 13.8.4 上下文值的执行阶段

`withContext(name = value)` 在块内保存具名值，并将该值加入上下文候选。`context` 形参的名称不决定擦除。实际运算所依赖的数据须保留，类型和证明部分遵循相应的阶段规则。 [执行阶段](18-erasure-semantics.md)

### 13.8.5 字典实参的解析

接口值可以显式传给 `context` 形参，也可以从调用点的词法上下文取得。省略一组 `context` 实参时，从调用的接收者、已写实参和预期类型确定所需接口，并按[词法查找规则](#1381-context-参数)选择候选。所需类型无法推断、缺少候选或存在歧义时须显式给出相应实参。`withContext(instance …)` 不参与字典合成。 [隐式参数与受控转换](16-elaboration.md#1621-隐式参数与受控转换)

## 13.9 Operator

operator 元数据将 token 与普通 checked 函数或结构成员连接。候选根据参数类型、词法上下文和可见性选择，不能单靠返回类型区分重载。未知或歧义候选都应报错。
