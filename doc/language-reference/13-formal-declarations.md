# 13. 形式化声明与证明

`.lym` 与可选的 `.lymx` 共用数学定义、规格和证明的声明语法。定型后不能留下未解占位符。内核核验最终的声明和证明项。

[规则组](#规则组) · [归纳定义](#135-归纳定义) · [嵌套模式](#1361-嵌套构造子模式) · [覆盖检查](#1362-覆盖与分支次序) · [证明块](#137-proof-block) · [上下文参数](#1381-context-参数) · [接口与实例](#1382-formal-interface-与-formal-object)

## 13.1 文件骨架

```lym
package demo
import lym.core.*
import lym.logic.*
universe u
```

层级名只在本文件作用域中使用，导入声明在调用时重新实例化。

## 13.2 顶层声明总览

各类顶层声明的用途见[第 5 章](05-declarations.md)。下文说明声明在类型检查和证明中的用法。

普通顶层 `val` 与局部绑定共用推断和检查规则。省略类型时从值推断。提供类型时，该类型参与泛型、构造器和字面量检查。[扩展属性](05-declarations.md#扩展属性)须显式声明结果类型。

```lym
val enabled = true
val identity = { value: Bool -> value }
val selected: Bool = identity(enabled)
fun main(): Bool = selected
```

普通顶层声明默认 `internal`，`theorem` 默认 `public`。可见性不改变证明检查或隐藏公理依赖，详细规则见 [名字与模块](04-source-files-packages.md)。

### 规则组

`rulegroup` 把一个或多个已检查的定理按声明顺序命名。默认可见性为 `internal`。成员按声明所在文件的名字解析规则绑定，成员的可见范围须覆盖整组。普通函数、公理、另一规则组和重复定理都不能作为成员。两个别名指向同一定理时也算重复。

```lym
package laws
universe u

public theorem same<A: Type u>(x: A): x == x by proof { @exact(refl) }
public rulegroup generic { same }

public theorem use(n: Nat): n == n by proof { @solve(generic) }
```

导入 `laws.generic as chosen` 后可以写 `@solve(chosen)`。如果各成员都是等式或逻辑等价规则，也可用 `@simpOnly(chosen)`。组保留成员的原声明身份，别名和公开重导出不会重新绑定成员。只导入组时，调用者无法直接通过 `same` 引用成员。规则组没有逻辑类型或展开方程。用法见[应用规则与搜索](11-proof-language.md#应用规则与搜索)及[策略参数](11-proof-language.md#115-自定义-tactic)。

### 策略声明

在顶层全函数的可见性修饰符之前写 `@tactic`，将返回 `lym.proof.plan.ProofPlan` 的函数登记为可从证明块直接调用的策略，例如 `@closeWith(given)`。 [自定义 tactic](11-proof-language.md#115-自定义-tactic)

## 13.3 类型与命题

```text
Nat
Vec<A, n>
(x: A) -> P(x)
Prop
Type u
Sort u
```

函数类型、依赖函数、匿名类型函数、归纳类型的应用和等式都由核心项表示。在命题位置，`==` 表示核心等式 `Eq`。在值位置，可执行的比较函数返回 `Bool`。逻辑组合使用 `And`、`Or`、`Not` 和 `Iff`，不自动引入经典逻辑公理。 [等式与逻辑](06-types-and-propositions.md#66-等式类型)

类型族参数也可内联为匿名谓词。例如：

```lym
import lym.logic.*

type HasReflexiveWitness<A> = Exists<A, { x: A -> x == x }>
```

构造器和析构器根据预期类型补齐参数，失败时要求显式实参或标注，不用全局搜索猜测依赖谓词。

## 13.4 函数与契约

函数体可以使用已建立的 `#requires` 前提。`#ensures` 约束正常出口，`#ensures throws` 约束异常出口。程序中的 `check` 在当前程序点建立局部事实。各项证据都须对应实际的值和状态。 [函数契约](10-contracts.md) · [程序中的证明](12-flow-proof-primitives.md)

## 13.5 归纳定义

```lym
inductive class Vec<A: Type, n: Nat>: Type {
    case nil: Vec<A, Nat.Zero>
    case cons<k: Nat>(head: A, tail: Vec<A, k>): Vec<A, Nat.Succ(k)>
}
```

参数、索引和字段依赖由通用归纳检查处理。构造器、消去器和返回族的层级均按[归纳类型规则](15-lcc-core-calculus.md#158-归纳类型)检查。

`case` 声明写短名，类型确定规范名 `Vec.nil` 和 `Vec.cons`。构造表达式使用类型限定名，也可用逐项显式导入取得短名。这条规则适用于同文件、有预期类型及只有一个显式 `case` 的情形。主构造器声明 `inductive class Point(x: Nat, y: Nat)` 提供 `Point(...)`。

顶层 `mutual { ... }` 可以共同声明两个或多个带显式 `case` 的归纳族。各族共享统一参数序列和层级实参，可声明各自的索引。构造器字段可以正向引用同组的归纳族，归纳族的头部须独立定型。每个族的生成消去器接收全组的返回族和构造器分支，并对跨族递归字段提供相应的归纳假设。组内族和构造器均公开时，各族的消去器也可由独立客户导入。 [互归纳源码及跨包核验](../../src/toolchain/src/test/kotlin/lymc/toolchain/MutualInductiveTest.kt)

独立无索引归纳族可以通过 `Family.nestedRec` 消去形如 `List<Tree<A>>` 的递归字段。递归出现须保持原族的层级和统一参数。容器本身须是可大消去的独立无索引归纳族，只接受一个统一参数，并且恰有空构造器和由一个元素加剩余容器组成的非空构造器。内核读取实际容器的身份和构造器次序。

对 `Tree<A>` 的调用依次提供树的动机、孩子列表的动机、树构造器分支、空列表分支、非空列表分支和待消去的树。树的节点分支取得整个孩子列表的归纳结果。非空列表分支依次取得当前孩子、该孩子的归纳结果、剩余列表及剩余列表的归纳结果。嵌套消去器用于证明与 `ghost` 定义。只有族自身的普通消去器和实际遍历的每个容器消去器均公开，才会导出 `Family.nestedRec`。容器隐藏一个构造器时，外层族仍可公开普通消去器。完整应用中的动机与分支参数可以沿用受检消去器给出的类型，直接写容器名仍需相应的导入。证明块中的 `@induct` 可以从当前目标和带类型的假设生成这份调用。 [列表形嵌套归纳](11-proof-language.md#列表形嵌套归纳)

## 13.6 匹配与结构递归

值和证明中的 `when` 以及归纳证明中的 `@induct` 共用消去和转换规则。固定、复合或依赖索引需要实际等式，必要时通过 `eqElim` 生成依赖转换。无法解出约束不构成删除分支的理由。

在互归纳组中，`when` 只覆盖当前族。匹配前须能使用该族的消去器。匹配跨族字段时，再根据字段所属的族检查内层分支。[路径示例](../../tests/fixtures/proofs/formalization/client/client/Paths.lymx)中，`Right.back(k, Left.zero())` 先选择右族的构造器，再检查左族字段。证明 `Left<0>` 的对象等于 `Left.zero` 只需这一支，`Right<false>` 可以空匹配。

效果分支可匹配允许大消去的数据族，包括带直接自递归和跨族字段的类型。[有状态路径](../../tests/fixtures/proofs/worker-evidence/mutual-match/nested/Follow.lym)先求值一次 `inspect(m, r)`，再依次按 `Route`、`Link` 和内层 `Route` 选择分支。字段中的另一族可以带索引。效果匹配当前不接收带高阶递归字段的构造器或显式 `motive`。

[带索引的消息](../../tests/fixtures/proofs/worker-evidence/indexed-match/nested/Receive.lym)用 `Message<Nat, true, Label.at(n)>` 作为效果匹配的主体。各分支共用同一个外层返回类型。可以写全分支，也可省略能从索引前提推出矛盾的构造器。当前至少要写出一个分支。字段按构造器自己的类型进入分支，外层 `n` 保持原值。此处不能用整体别名取得原主体与所选构造器的等式。[队列](../../tests/fixtures/proofs/worker-evidence/indexed-coverage/nested/Queue.lym)同时用就绪标记和状态排除三个构造器。验证不了矛盾时仍需给出相应分支。纯值与证明的索引匹配见[返回族](07-expressions-statements.md#74-when-表达式)。

生成的核心项仍调用整组消去器。其他族采用常值命题 `(P: Prop) -> P -> P` 和它的恒等证明，相应的递归结果不进入用户分支。整组的消去层级限制仍然有效。需要跨族归纳假设时使用 [`@induct`](11-proof-language.md#归纳分支的视图)。

### 13.6.1 嵌套构造子模式

一次匹配只检查一个被匹配的值。普通无守卫匹配的顶层使用构造子模式、构造子别名或唯一末尾 `_`；字段中可以继续使用构造子模式、普通变量、`_` 或整体别名。同一外层构造子的不同内层分支可以分别书写：

```lym
import lym.core.*

fun resolveConfig(value: Result<Option<Nat>, Bool>, fallback: Nat): Result<Nat, Bool> = when (value) {
    case Result.ok(Option.some(number)) => Result.ok<Nat, Bool>(number)
    case Result.ok(Option.none()) => Result.ok<Nat, Bool>(fallback)
    case Result.err(error) => Result.err<Nat, Bool>(error)
}
```

值 `when`、证明 `when`、`@induct` 和 `@intro` 的嵌套解构使用同一套构造器及字段绑定规则。

嵌套构造子写为 `Constructor(...)`，零字段构造子也写括号，如 `Option.none()` 或 `Zero()`。字段位置的普通裸标识符绑定变量，大小写和可见全局名字不影响解析。保留的布尔字面量 `true`、`false` 在字段位置匹配 Bool 构造子，也可写成 `true()`、`false()`。`unit` 在表达式及模式中均是无需导入的字面量，例如 `case Option.some(unit)` 匹配对应字段中的 `Unit` 值。显式构造器名为 `Unit.unit`。带限定名的嵌套构造子不能省略括号。顶层的零字段构造子可省略括号，例如 `case Option.none`。

模式短名在当前匹配位置已确定的归纳族中解析。嵌套位置使用外层字段实例化后的类型，同名构造子只在该族内参与选择。每层检查所选构造子的可见性和字段数。模式可以只写可见字段，也可以写出全部字段；省略的隐式字段仍参与核心项的类型依赖和索引精化。隐式字段、`_` 及嵌套中间值不会引入源码可访问的生成名字。

`name : Pattern` 绑定实际整体并继续拆解右侧模式。例如 `Option.some(xs : List.cons(head, tail))` 同时提供 `xs`、`head`、`tail`；`Vec.cons(_, tail : Vec.cons(_, _))` 保留可递归调用的非空尾向量。右侧只能是构造子或 `_`，冒号不是类型注解；字段中的 `name : _` 与直接 `name` 覆盖相同。普通无守卫 `when` 与证明分支的顶层别名须附带构造子。带守卫的值匹配和有序 `catch` 还可用顶层 `name : _`。别名不执行额外生产者，也不获得额外递归资格。同一模式的别名、字段及显式归纳假设不得重复命名。

别名右侧的零字段构造子也可按顶层形式书写，如 `empty : List.nil`。普通字段中的裸名字只表示绑定。别名绑定同一个逻辑值，其保证限于值语义。

计算值也可在分支中绑定整体。例如 `when (produce(packet))` 的 `case whole : Packet.make(a, b)` 分支可将 `whole`、`a`、`b` 交给要求 `whole == Packet.make(a, b)` 的函数。消去器提供精化后的值，调用前提由普通证书检查。

显式字段绑定只在该分支内可见，可以遮蔽外层同名变量；同一条模式中重复绑定同一个名字会报错。后序字段的类型使用前序字段的实际值，内层匹配后的局部事实与目标沿用精化上下文。普通共同结果类型在各模式分支的实际作用域中综合，不依赖首分支位置。数字、列表和二元组沿用字面量组约束；不兼容结果类型拒绝。分支局部类型身份不能逃逸；需要依赖返回族或不足以综合的 lambda 时仍须提供预期类型，见 [when 表达式](07-expressions-statements.md#74-when-表达式)。

显式构造器可写 `private case`、`internal case` 或 `public case`。成员的有效可见性同时受所属归纳类型约束。公开类型可保留私有构造器，由同一源码文件中的受检函数建立和拆解该值。 [作用域缓冲区](../stdlib/scoped-buffers.md)

### 13.6.2 覆盖与分支次序

普通无守卫匹配要求覆盖完整，显式分支须互斥。带守卫的值匹配和有序 `catch` 各有自己的顺序规则。覆盖检查深入内层；只写 `Result.ok(Option.some(number))` 和 `Result.err(error)` 会遗漏 `Result.ok(Option.none())`。字段变量和 `_` 覆盖该字段的全部值。

重复分支与重叠分支均拒绝，不按源码顺序选择优先项。例如 `Result.ok(_)` 与 `Result.ok(Option.some(number))` 重叠，不能同时出现。互斥分支换序不改变结果或证明目标的归属。

唯一末尾 `case _ => body` 处理显式模式未覆盖的剩余输入；它不绑定字段，也不能通过 `with` 命名归纳假设。非末尾、重复或不存在剩余可达输入的兜底拒绝。显式分支的重叠仍拒绝，不能把它们与末尾兜底一起解释成任意有序匹配。只有兜底的匹配仍检查被匹配值的归纳类型，并对该值求值。

依赖索引中的分支省略必须有内核可检查的不可达证据。构造子或索引表达式看起来不同、规划器无法解出约束，都不能成为删除分支的理由；命题索引也不能绕过这条规则。

对于兜底或未限制字段的模式生成的路径，索引消去可用已经证明的矛盾关闭不可达构造子。显式点名不可达构造子仍报错。若剩余路径都由反证关闭，则末尾兜底是冗余分支。

### 13.6.3 结构递归与边界

值 `when` 的 `case Constructor(x) if predicate(x) => body` 先匹配构造器，再检查 `Bool` 守卫。守卫按源码次序尝试，假时继续尝试后续行，覆盖检查包含守卫全假的路径。显式的无守卫行保持互斥。每次到达守卫只执行一次，真假等式分别可用于当前分支和续选路径。 [纯值守卫回归](../../src/frontend/src/test/kotlin/lymc/elab/IndexedEliminationTest.kt)

同一分支可用 `case A(x) | B(x) if predicate(x) => body` 列出若干顶层构造器模式。各备选须绑定相同的名字，其依赖类型须可转换。两个模式同时匹配时使用第一个成功的绑定来检查守卫，同一源码分支的守卫只试一次。完全被更早模式遮蔽的备选项会报错。只有值 `when` 允许模式守卫和备选模式。

结构下降只认可真实构造器递归字段及其不可变别名。嵌套模式保留已有递归资格，但任意内层绑定不会自动取得下降资格。变化参数、索引和每次调用前提重新检查；`@induct` 的归纳假设仍对应消去器的递归字段。

在逻辑定义中，递归字段可以是返回本族的函数。例如 `below: (y: A, r(y, x)) -> AccessibilityTree<A, r, y>` 允许对 `below(y, edge)` 做结构递归。必须传齐字段自身的实参。消去器提供的归纳假设先接收同一组 `y, edge`，再接收递归调用的其余形参和前提。[可达性树的递归](../../tests/fixtures/proofs/recursion/edges/Descend.lymx)沿真实子树计算。相同类型的外部函数、包在另一个函数调用中的子树、重新构造的树都没有这项下降资格。当前这种高阶字段下降限于逻辑位置。

`@induct` 分支的 `with` 名字按消去器的递归字段顺序绑定归纳假设，字段模式写 `_` 也可以显式命名对应假设。`_` 自身不引入源码变量或归纳假设名字；少写的 `with` 名字不能按可见数据字段重新排序。例如两个递归字段中第一个写 `_` 时，`with leftIH, rightIH` 的第二个名字仍对应第二个递归字段，不能用第一个名字代替它。

函数可用显式 `Nat` 度量证明非结构调用的下降。互递归、高阶字段递归和一般良基递归按各自的终止性规则检查。匹配对象每次激活求值一次，只有选中的分支体执行。 [终止性](08-effects-purity-termination.md)

## 13.7 Proof block

```lym
theorem same<A: Type>(x: A): x == x by proof { @exact(refl) }
```

顶层定理、接口规律和对象中的证明都可以省略空形参列表。`theorem same: true == true` 与 `theorem same(): true == true` 声明相同的命题。两种写法都可以直接用 `same` 引用证明。函数仍须写形参列表。

证明块用 `when` 分情况，用 `@` 开头的动作变换目标、引入局部事实或提交证明项。每个分支都要完成相应的子目标。动作及其适用条件见[证明语言](11-proof-language.md)，各类目标的来源见[证明义务](17-proof-obligations.md)。

## 13.8 Context 参数与 Lexical Context

`context` 允许调用者省略可由词法作用域唯一确定的参数。搜索不会遍历全局实例。[`lymc check --context-trace`](../implementation/project-cli.md#查看词法实例查找) 可显示每次查找经过的词法层、父路径与规则前提。

### 13.8.1 Context 参数

以下片段取自[树遍历示例](../../tests/fixtures/language/checked-tree-iteration/app/Main.lymx)。`selectedOrder` 接受一个遍历接口实例并直接返回它。

```lym source=../../tests/fixtures/language/checked-tree-iteration/app/Main.lymx
private fun selectedOrder(context ops: SpecifiedIterable.{0, 0, 0, 0}<Tree, Nat>):
    SpecifiedIterable.{0, 0, 0, 0}<Tree, Nat> = ops
```

`context` 参数在核心调用中仍为显式实参。位置调用可以给出全部上下文实参，也可以整体省略，由词法查找补入。先根据接收者、已写实参和适用的结果约束求解查找输入。没有标记[输出参数](#接口的输出参数)的接口以全部参数为输入。依赖先前实参的上下文类型使用已确定的实际值实例化。最终仍无法确定搜索输入时，调用须显式提供实参。

直接调用带 `context` 的定理也遵守上述规则。例如[折叠定理](../../tests/fixtures/proofs/formalization/provider/algebra/Monoid.lymx)的首个参数是 `context ctx: Monoid<A>`。在[导入方](../../tests/fixtures/proofs/formalization/client/customer/Fold.lymx)中，`withContext(NatAddition) { monoidFoldAppend(prefix) }` 与 `monoidFoldAppend(NatAddition, prefix)` 产生同一个证明项。结论中量化的后续参数仍由该证明项接受。

对一个省略的槽，编译器由内到外找第一层具有适用候选的词法上下文。每层先考虑类型定义相等的值，再考虑沿接口父记录投影或受检类的父视图转换取得的值，最后考虑本层来源携带的和显式启用的实例构造函数。同层选定匹配方式后，只合并结果定义相等的候选。同层同等匹配的不同值构成歧义。父视图转换保留对象身份及来源值的词法层级。

### 13.8.2 Formal interface 与 formal object

`interface` 可以声明方法、值字段和规律。规律用 `theorem` 给出命题，可以依赖前面声明的字段和方法。`object` 为同一个接口实例提供字段值、方法实现和规律证明。

接口可用显式声明的符号层级，例如 `universe u` 与 `interface KeyOrder<K: Type u>`。对象指定诸如 `KeyOrder.{0}<Nat>` 的实际接口类型。编译器按实例化后的字段与规律检查对象及成员。

作为构造参数的方法字段只写纯全函数签名，值字段只写 `val` 或 `context val` 及其类型。后续成员的类型和命题可以按名字引用它们。例如，`val zero: Nat` 后面可以声明 `val indexed: Tag<zero>`。对于记录 `p`，投影 `p.indexed` 的类型是 `Tag<p.zero>`。子记录也可以按继承规则直接访问这两个字段。

只有加上 `context` 的值字段才为后续成员提供词法候选。例如，`val zero: Nat`、`val one: Nat` 和 `context val chosen: Nat` 同时在作用域中，省略的 `context` 实参若需要 `Nat`，这三个字段里只有 `chosen` 参与选择。 [接口示例](../../prelude/lym/program/iteration/Iterable.lymx)

#### 派生成员

带函数体的 `fun`、带初始化表达式的 `val` 和带证明的 `theorem` 定义公开的派生成员。下例中，构造 `s: Source<A>` 只需要一个值、一个操作和一条规律。有了 `s` 就可以计算 `s.twice(x)` 和 `s.doubled`，并用 `s.applied(x)` 证明结果。

```lym
universe u
public interface Source<A: Type u> {
    val item: A
    fun op(x: A): A
    theorem fixed(x: A): op(x) == x
    fun twice(x: A): A = op(op(x))
    val doubled: A = twice(item)
    theorem applied(x: A): twice(x) == x by proof {
        @rewrite(fixed(op(x)))
        @exact(fixed(x))
    }
}
```

实现中的 `this` 指向完整的接口值，也为本地上下文查找提供来源。局部名字优先于同名成员。例如 `twice(item)` 等价于 `this.twice(this.item)`。通过继承取得派生成员时，先选定实际的父记录，再把它作为接收者。若不同角色给出不同的接收者，须写明角色。对有参数的方法，`s.twice` 可以作为函数值传递。

派生值和方法按透明全函数检查，派生定理的证明须通过核验。派生成员不占记录字段，`.mk` 和 `object` 都不能为其提供替代实现。接口仍须有至少一个实际字段或父记录。`context val` 只声明字段。字段类型和独立规律可依赖此前的字段，不能依赖尚未构造的整个自身。 [构造、继承与跨库复核](../../src/toolchain/src/test/kotlin/lymc/toolchain/DerivedMemberTest.kt)

#### 继承成员与父记录

普通接口可在冒号后指定一个或多个已检查的记录类型作为父记录。`Monoid<A>` 继承 `Semigroup<A>` 的运算和结合律。声明单位律时可以直接写 `op`。

```lym source=../../tests/fixtures/proofs/formalization/provider/algebra/Monoid.lymx
universe u

public interface Semigroup<A: Type u> {
    fun op(left: A, right: A): A
    theorem associativity(a: A, b: A, c: A): op(op(a, b), c) == op(a, op(b, c))
}

public interface Monoid<A: Type u>: Semigroup<A> {
    val identity: A
    theorem leftUnit(value: A): op(identity, value) == value
    theorem rightUnit(value: A): op(value, identity) == value
}
```

接口体内先查找局部绑定和本接口中已声明的成员，再查找继承成员，最后才考虑同名的全局声明。接口外用接收者访问成员。例如，给定 `m: Monoid<A>`，可以用 `m.op(x, y)` 调用运算，用 `m.op` 传递这个函数，也可以用 `m.associativity(x, y, z)` 取得结合律的证明。

单个未命名的直接父记录对应构造器的第一个字段 `super`。接口体内用 `super`，接口外用 `m.super` 读取构造时传入的整个 `Semigroup<A>`。`m.super.op(x, y)` 显式选择父记录上的运算。编译器不生成 `parent` 别名。`val parent` 仍可声明同名的普通字段。

多个父记录逐个用 `as` 指定角色名。单个父记录也可命名。具名父记录只用角色名读取，角色名与其他字段名不得重复。父记录按声明顺序占据构造器开头的字段，后面的类型和规律可以引用前面的角色。两个角色的类型相同也可以取不同的值。

成员查找沿可见的父角色递归进行。每条路径在当前记录找到该成员后即停止向上查找。路径长度不影响选择。只有候选指向同一字段声明且该字段的接收者定义相等时，才合并为一个成员。否则诊断列出冲突路径。例如，`addition` 和 `multiplication` 都是幺半群父角色时，若两个接收者定义不等，就要写 `s.addition.op` 或 `s.multiplication.op`。查找只沿父角色进行。若普通字段的值也是记录，访问它的成员须显式写出该字段。

#### 共享父记录

[环的声明](../../tests/fixtures/proofs/polynomial/algebra/Ring.lymx)把取负运算及逆元律放在第二个父记录中。类型参数 `base` 指定这些规律使用哪个幺半群。

```lym source=../../tests/fixtures/proofs/polynomial/algebra/Ring.lymx
public interface Inverses<A: Type u, base: Monoid<A>> {
    fun neg(x: A): A
    theorem leftInverse(x: A): base.op(neg(x), x) == base.identity
    theorem rightInverse(x: A): base.op(x, neg(x)) == base.identity
}
```

```lym source=../../tests/fixtures/proofs/polynomial/algebra/Ring.lymx
public interface Ring<A: Type u>: Semiring<A> as semiring, Inverses<A, semiring.addition> as additive {}
```

构造 `Ring.mk<A>(s, inverseLaws(g))` 时，加法群的父记录 `g.super` 必须和半环的加法记录 `s.addition` 定义相等。若还须借助一条命题等式，调用方需要先显式搬运相应证据。两个角色各自存储完整字典时，编译器不会按同名字段推断共享关系。 [客户示例](../../tests/fixtures/proofs/polynomial/client/Ring.lymx)

[预期类型已确定](16-elaboration.md#1621-隐式参数与受控转换)时，普通实参、结果和依赖类型中的索引都可以直接给出子记录。查找省略的 `context` 参数时，编译器还需要先选出提供记录的词法候选。下例从 `r` 取得 `r.semiring.addition`。这里半环的 `multiplication` 是同型的普通字段，不参与父投影。需要乘法时可直接写 `withUnit(r.semiring.multiplication, x)`。

```lym source=../../tests/fixtures/proofs/polynomial/client/Ring.lymx
public fun inherited<A: Type u>(r: Ring<A>, x: A): A #transparent =
    withContext(r) { withUnit(x) }

public theorem inheritedParent<A: Type u>(r: Ring<A>, x: A):
    inherited(r, x) == withUnit(asAddGroup(r).super, x) by proof { @exact(refl) }
```

每一步都使用实际接收者，其类型可以依赖同一接收者的早先字段。同一词法层的所有父路径同级，较短的路径没有优先权。结果定义相等时合并，冲突时诊断列出来源及路径。[跨包回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/ContextParentTest.kt)

#### 对象构造

`object` 指定一个具体接口实例，不带自身的类型形参。对象按接口字段顺序检查初始化和证明。使用 [`.mk` 具名构造](07-expressions-statements.md#具名实参与类型推断)时，可以按名字指定父记录、单位元和两条单位律。下面的 `Monoid<Nat>` 同时确定了 `Monoid.mk` 与 `Semigroup.mk` 的载体。

```lym source=../../tests/fixtures/proofs/formalization/provider/algebra/Monoid.lymx
public val NatAddition: Monoid<Nat> #transparent =
    Monoid.mk(
        super = Semigroup.mk(op = plus, associativity = plusAssoc),
        identity = 0,
        leftUnit = plusZeroLeft,
        rightUnit = plusZeroRight
    )
```

没有类型形参和值形参的 `fun zero(): Nat` 与 `val zero: Nat` 对应同一个值字段。对象可以用其中任一种写法实现它，按名字和实例化后的受检类型匹配。

对象体中的词法候选由该对象自己的 `context val` 声明提供。普通 `val` 和无参 `fun` 都不会自动成为候选，即便接口同名字段写了 `context`。读取记录的字段也不会把它加入调用处的词法候选。[值字段、词法选择与跨包证明回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/InterfaceValueTest.kt)

### 13.8.3 withContext scope

同一个示例在局部作用域内提供了遍历接口实例。

```lym source=../../tests/fixtures/language/checked-tree-iteration/app/Main.lymx
    val ops = withContext(treeOps(false)) { selectedOrder() }
```

`treeOps(false)` 的结果是该层唯一匹配的候选。调用 `selectedOrder()` 时，检查器将这个值补作 `ops` 实参。显式调用可写成 `selectedOrder(treeOps(false))`。

普通值条目从左到右各求值一次。所得绑定在后续条目和块体中参与词法查找。同一个 `withContext` 的各条目在块体中属于同一词法层，书写顺序只影响求值及后续条目可见的绑定。嵌套的 `withContext` 为内层。计算得到的接口值在块内共享，其运算和规律来自同一记录。已有的 `context` 参数也可以再次引入。选择遵守类型、依赖索引、可见性和导入约束。离开块后恢复外层可见候选。

### 13.8.4 上下文值的执行阶段

`withContext(name = value)` 在块内保存具名值，并将该值加入上下文候选。`context` 形参的名称不决定擦除。实际运算所依赖的数据须保留，类型和证明部分遵循相应的阶段规则。 [执行阶段](18-erasure-semantics.md)

### 13.8.5 字典实参的解析

接口值可以显式传给 `context` 形参，也可以从调用点的词法上下文取得。省略一组 `context` 实参时，从调用的接收者、已写实参和预期类型确定所需接口，并按[词法查找规则](#1381-context-参数)选择候选。所需类型无法推断、缺少候选或存在歧义时须显式给出相应实参。显式实参跳过查找。

#### 接口的输出参数

普通接口的参数可以写 `out`。以 `Reader<C, A>` 为例，给出容器类型 `C` 即可查找，选中的字典决定取值类型 `A`。

```lym
universe u, v
public interface Reader<C: Type u, out A: Type v> { fun read(x: C): A }
public fun fetch<C: Type u, A: Type v>(x: C, context reader: Reader<C, A>): A #transparent = reader.read(x)
public fun counts(): Reader<Nat, Nat> #transparent = Reader.mk<Nat, Nat>({ x: Nat -> Nat.Succ(x) })
public fun run(x: Nat): Nat #transparent {
    val y = withContext(num = counts()) { fetch(x = x) }
    return y
}
```

此处 `x` 确定输入为 `Nat`。即使局部变量 `y` 没有类型标注，编译器也能从 `num` 推断出 `A = Nat`。如果同层还有一个 `Reader<Nat, Bool>`，则两个直接候选冲突。即使写成 `fetch<Nat, Nat>(x)` 或用返回类型要求 `Nat`，也须显式选择，例如 `fetch(x, num)`。内层只有 `Reader<Nat, Bool>` 时，输出与 `Nat` 冲突会在调用处报错。

输出可以有多个，也可以是值索引。输入的类型不能依赖先前的输出。只用于输出参数类型的层级随输出确定。直接值、父投影和构造函数遵守同样的输入限制。确定候选后，用其完整类型推断后续实参、上下文与结果，核对已有约束。若连输入也不能确定，即使作用域内只有一个字典也须补足信息。 [跨包与索引示例](../../src/toolchain/src/test/kotlin/lymc/toolchain/OutputParameterTest.kt)

#### 实例构造函数

在公开接口内，`instance val` 或 `instance fun` 把派生定义同时登记为该接口的自动构造规则。例如，在前面的 `Source<A>` 中加入下列定义，其中 `Target<A>` 只有一个类型为 `A` 的字段。

```lym
instance val target: Target<A> = Target.mk(doubled)
```

有 `context s: Source<A>` 时，省略的 `Target<A>` 实参可以由 `s.target` 提供。`instance fun result(): Target<A> = Target.mk(doubled)` 也能表达这条规则，显式调用写作 `s.result()`。二者选用一种即可。普通派生成员仍由调用者显式选择。构造规则的来源固定为当前接收者，其他约束与顶层自动构造函数一致。

来源记录的定义方可以用 `public instance fun` 声明自动构造函数。下面的 `read()` 要求 `Target`，当词法上下文提供 `s: Source` 时，编译器可以补入 `build(s)`。

```lym
public interface Source { val n: Nat }
public interface Target { val n: Nat }
public fun read(context t: Target): Nat #transparent = t.n
public instance fun build(context s: Source): Target #transparent = Target.mk(s.n)
public theorem use(context s: Source): read() == s.n by proof { @exact(refl) }
```

自动构造函数恰有一个普通的 `context` 值形参，来源必须是本包在同一模块定义的公开记录。函数必须是无前置条件的纯全函数，结果类型不能依赖实际的来源值。导入来源记录即可使用其规则，包括通过别名导入。直接写函数名仍须令该名称可见。普通函数即使签名相同也须显式启用。[跨包、重查和拒绝示例](../../src/toolchain/src/test/kotlin/lymc/toolchain/AttachedInstanceTest.kt)

自动构造函数的泛型参数由已选来源的完整类型和结果记录的输入位置共同确定。例如，`Reader<C, out A>` 只按 `C` 查找。若有 `Source<C, A>` 到 `Reader<C, A>` 的自动构造函数，编译器可以从已选来源得到 `A`。同一层若有 `Source<Nat, Bool>` 与 `Source<Nat, Nat>`，即使调用处要求返回 `Nat`，仍须显式选择来源。只出现在结果的 `out` 位置的参数不能据此推断。[联合推断与跨包校验](../../src/toolchain/src/test/kotlin/lymc/toolchain/InstanceInputTest.kt)

自动构造函数还可以在来源前接收一个普通参数 `n: Nat`。它必须直接出现在结果记录的非 `out` 参数位置。自动调用只从目标提取自然数字面量，既不反解表达式，也不把任意索引当作运行时数据。例如在接口内写 `instance fun ofNat(n: Nat): OfNat<A, n> = OfNat.mk(value = fromNat(n))`，其中 `fromNat` 是同一接口的方法。目标 `OfNat<A, 2>` 和已选接收者 `s` 对应 `s.ofNat(2)`。跨库执行时用普通形参传递 `2`。这些方法名由库作者选择。[跨库示例](../../src/toolchain/src/test/kotlin/lymc/toolchain/DerivedNumeralTest.kt)

`withContext(instance f)` 在本层启用一个可见、能唯一解析的纯全函数。启用本身不执行函数。它只能有一组值形参，全部为普通 `context` 参数，允许零个，不接受幽灵参数和前置条件。各前提和结果须直接写成受检记录类型。结果须独立于这些前提，其输入位置须包含所有泛型参数。匹配时先从所需记录的输入推断泛型和层级，再按声明顺序递归查找前提，后续前提可依赖已选的实际字典。生成的是普通函数应用。

例如，下列[半环与加法群的投影函数](../../tests/fixtures/proofs/polynomial/algebra/Ring.lymx)都能提供所需的加法幺半群。

```lym source=../../tests/fixtures/proofs/polynomial/algebra/Ring.lymx
public fun semiringAddition<A: Type u>(context s: Semiring<A>): Monoid<A> #transparent = s.addition
public fun groupAddition<A: Type u>(context g: AddGroup<A>): Monoid<A> #transparent = g.super
```

[构造规则回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/ScopedInstanceTest.kt)把 `r` 保存在普通字段里，在同一层显式启用 `unwrap`、`ringSemiring`、`ringGroup`、`semiringAddition` 和 `groupAddition`。从 `unwrap` 的结果构造的两条加法路径定义相等，可以合并。若将 `groupAddition` 改为 `semiringProduct`，则报出两条不同路径。同层直接提供的值优先于规则，内层可用的规则优先于外层直接值。只有缺少匹配结果或前提时，才继续尝试其他规则或外层。

如果一个前提有多个定义不等的等优候选，且后续前提依赖这个值，查找在此报告歧义。不能用某个候选试探后续前提，再据此改选外层字典。例见[子群与同态](../roadmap/v0.1.1/math-library.md#子群同态与转换)。

一次省略实参的查找最多同时保留 32 个目标。每条父投影路径最长为 32 步，每步投影及每次试探结果记录族相符的规则各占一次额度，合计至多 256 次。重复活动目标按类型定义相等判定。循环和超出额度均中止查找。离开块后恢复原有规则。单独为命题条件选择 `Decidable` 仍按原有判定规则处理。 [隐式参数与受控转换](16-elaboration.md#1621-隐式参数与受控转换)

## 13.9 Operator

[`operator` 声明](05-declarations.md#运算符声明)将符号或单词关联到可调用的定义。解析时先依照[优先级与结合性](07-expressions-statements.md#运算符优先级与结合性)确定操作数的分组。定型时再根据参数类型、词法上下文和可见性选择定义。仅靠返回类型不能区分重载。没有适用候选或存在歧义时，调用被拒绝。

### 运算符的上下文参数

普通接口可直接把运算符标在方法签名上。下面的 `x + y` 按两边的类型查找 `Add<A, B, R>`，由选中的字典确定结果类型和层级。调用等价于 `op.plus(x, y)`，其中 `op` 是找到的字典。

```lym
universe u, v, w
public interface Add<A: Type u, B: Type v, out R: Type w> {
    operator("+") fun plus(x: A, y: B): R
}
public interface Sum<A: Type u>: Add<A, A, A> {
    theorem comm(x: A, y: A): x + y == y + x
}
```

接口可以给运算符方法写签名，也可以给出固定的派生实现。两者都使用接口自身的类型参数和普通操作数。只写签名的方法不能带契约，后续定律可以直接使用这些已声明的方法或可见的父角色。派生实现可以引用 `this`，构造时无需提供它，也不能替换它。跨包使用时须让声明运算符的成员可见，例如 `import operations.Add` 或 `import operations.Add.plus`。仅导入 `operations.Sum` 不引入 `operations.Add` 的符号。若同层两个字典的输入相同，即使结果类型不同也有歧义。可用 `withContext(op) { x + y }` 缩小范围，或直接写 `op.plus(x, y)`。[接口运算符跨库测试](../../src/toolchain/src/test/kotlin/lymc/toolchain/InterfaceOperatorTest.kt)

前缀、后缀和单词中缀也按同一规则查找字典。若接口声明了 `operator("!", postfix, 90) fun bang(x: A): A`，给定该接口的上下文值 `op`，`x!` 表示 `op.bang(x)`。前缀否定 `!p` 仍按布尔值或命题检查。[跨库重导出示例](../../src/toolchain/src/test/kotlin/lymc/toolchain/ImportedOperatorTest.kt)

顶层运算符函数遵循[位置调用](#1381-context-参数)的规则。若值形参数量恰好等于操作数数量，每个操作数都显式传入。否则，省略所有 `context` 形参后必须恰好剩下前缀或后缀的一个操作数，或者中缀的两个操作数。比较运算的后件按显式操作数的位置检查，不能用省略的上下文值代替左边或右边。[顶层运算符跨库测试](../../src/toolchain/src/test/kotlin/lymc/toolchain/ContextOperatorTest.kt)

### 关系运算符与判定

顺序比较可以返回 `Prop`。下面的 `LE` 只要求提供一个关系，反向比较由它定义。在假设、定理或静态前提中，`x ≤ y` 和 `y >= x` 表示同一个命题。只有要执行比较的程序才需要判定。

```lym
import lym.logic.*

universe u

public interface LE<A: Type u> {
    operator("<=") fun le(x: A, y: A): Prop
    operator(">=") fun ge(x: A, y: A): Prop = le(y, x)
}

public interface Checked<A: Type u>: LE<A> {
    @decisionFor(le)
    fun run(x: A, y: A): Decidable<le(x, y)>
    @decisionFor(ge)
    fun reverse(x: A, y: A): Decidable<ge(x, y)> = run(y, x)
}

public fun choose<A: Type u>(context o: Checked<A>, x: A, y: A): A =
    if (x <= y) x else y
```

`@decisionFor(le)` 中写关系的成员名。判定方法的结果须为该关系按顺序应用全部操作数后的 `Decidable`。例如 `run` 不能返回 `Decidable<le(y, x)>`，也不能省略一个操作数并把它固定为另一个。

先选择运算符和接收者，再按[判定规则](10-contracts.md#命题判定)查找算法。按词法层从内到外检查可见的判定方法，每层先查直接接收者，再查父角色。判定类型必须匹配本次调用的具体命题。同一个类型上的整除关系和通常序可以同时存在，通常序的判定无法用来执行整除比较。定义相等的判定合并，同层同级有多个不同判定时报歧义。缺少判定时仍可证明关系，不能将它用作分支条件或布尔值。[跨库和拒绝测试](../../src/toolchain/src/test/kotlin/lymc/toolchain/RelationOperatorTest.kt)

### 比较运算符的反射证明

`==` 必须返回 `Bool`。它和返回 `Bool` 的 `<`、`<=`、`≤`、`>`、`>=`、`≥` 必须声明为顶层可执行全函数，并证明后件 `#ensures { Iff<result == true, P> }`。左侧必须是实际返回值与 `true` 的等式，右侧的命题 `P` 不能引用 `result`。

- 对 `==`，`P` 须按形参顺序表示核心等式 `left == right`。写成 `left == left` 或 `right == left` 都会被拒绝。
- 对顺序比较，`P` 须引用两个操作数。例如自然数的 `<` 对应 `Lt<left, right>`，`>` 对应 `Lt<right, left>`。传递性等规律需要另外证明。

以下定义把 `natLess` 的布尔结果与自然数上的小于关系联系起来。调用方可在[命题位置](07-expressions-statements.md#日常比较与布尔值)直接写 `i < n`，也可先[保存判定结果](07-expressions-statements.md#保存判定结果)再分支。

```lym source=../../prelude/lym/math/nat/order/Basic.lymx
public operator("<", infix) fun natLess(left: Nat, right: Nat): Bool #transparent
    #ensures { Iff<result == true, Lt<left, right>> } by proof {
        @exact(natLeBoolIff(Succ(left), right))
    }
= natLeBool(Succ(left), right)
```
