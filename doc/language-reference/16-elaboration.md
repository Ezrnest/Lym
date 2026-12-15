# 16. Elaboration 与核心检查

定型（elaboration）将源码翻译成带显式实参和证明证据的核心项。翻译须解决全部类型与层级约束，所得项由内核继续检查。

## 16.1 表示与阶段

声明按实际模块依赖建立检查环境。局部检查上下文区分不可变绑定、各路径所到达的可变状态及递归资格。项的逻辑含义和运行中的求值共享分别处理。 [核心演算](15-lcc-core-calculus.md) · [实现架构](../implementation/architecture.md)

## 16.2 类型与调用

定型时，检查器结合表达式本身能推断出的类型和使用位置要求的类型。对于依赖调用，确定一个实参后，用该值替换后续形参类型和结果类型中的相应参数。

| 需要确定的内容 | 依据 | 信息不足时 |
| --- | --- | --- |
| [类型与宇宙层级](06-types-and-propositions.md#61-sort) | 实参和预期结果类型 | 写出 `f.{u}<A>(x)` 中的层级或类型实参 |
| [字面量和匿名函数](07-expressions-statements.md#lambda-的类型推断) | 同组元素、调用签名和预期类型 | 标注绑定或参数的类型 |
| [`context` 参数](13-formal-declarations.md#1381-context-参数) | 已确定的参数类型和调用点可见的词法候选 | 显式给出所需实例 |
| [调用前提](10-contracts.md#前提何时检查) | 选定声明后，按实际参数和入口状态取得证据 | 用 `using` 传证，或在允许的位置执行前提判定 |

自然数索引可以按构造器匹配。若形参类型为 `Vec<A, Nat.Succ(n)>`，实参类型为 `Vec<Nat, 3>`，调用可以推断出 `A = Nat` 和 `n = 2`。预期返回类型也能提供这种约束。每层 `Nat.Succ` 只取一次前驱，剩余数字仍用紧凑值表示。零没有前驱，普通函数 `f(n)` 也不会按此规则反解。推断出的各个实参仍须满足整个签名。[自然数索引回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/NaturalLiteralTest.kt)

同一归纳族的层级实参须相等。若形参要求 `Box.{max(u,v)}`，实参类型为 `Box.{2}`，单凭这个实参不能确定两个层级。另一个实参若确定 `u = 1`，则可推断 `v = 2`，两个实参的先后次序不影响结果。若 `u = 2`，仍须显式指定层级。最大值为零时两项均为零。若上界是调用方的符号表达式，推断也会保留它。例如已知 `max(u,v) = w + 1` 和 `u = w`，则 `v = w + 1`。`imax(u,v)` 在右侧为零时恒为零，不能据此推断左侧。只有条件足以确定层级时才会填入它。

设 `t = imax(w + 1, w)`。若已知 `max(w,v) = t` 或 `imax(w,v) = t`，则可以推断 `v = t`。当 `w = 0` 时，`v` 必须为零。当 `w` 为正时，`w` 严格小于 `t`，只有 `v` 能达到 `t`。若条件改为 `imax(v,w) = t`，则 `v = t` 和 `v = w + 1` 都满足等式，须显式指定。即使形参和实参的层级表达式都写成 `imax`，也不能直接按位置匹配两个操作数。

一个调用的多个约束可以共同确定层级。例如 `w`、`z` 是两个独立的调用方参数，`u ≤ w`、`v ≤ z` 且 `max(u,v) = max(w,z)`，则可推断 `u = w`、`v = z`。将 `z` 置零时 `u` 必须达到 `w`，而增加 `z` 时 `u` 不能降低。对 `v` 同理。若把两处 `z` 都换成 `w`，则 `u = 0, v = w` 和 `u = w, v = 0` 都可行。又如 `imax(w,v) = w` 可以推出 `v = w`，因为 `v` 为零恰好需要 `w` 为零，而这样的层级表达式至少为 `w`。

若某次调用还缺层级实参，诊断中的 `?1`、`?2` 按被调声明的层级参数顺序编号。调用方的 `w`、`z` 保留原名。出现 `argument 1` 时查看声明的第一个参数，具名实参的书写顺序不改变这个编号。`expected result` 指预期返回类型提供的条件。`Category level 2` 指该类型的第二个层级实参。例如 `imax(?2, ?1) = max(w, z)` 和 `?1 = w` 会在 `w = 0, z = 1` 时矛盾。只补写第二个层级实参无法消除该冲突。

[允许累积的 Sort](06-types-and-propositions.md#61-sort) 位置按方向提供约束。实参的实际层级给形参提供下界，预期结果给返回层级提供上界。例如函数接收 `A : Type u` 和 `Box.{u}`，传入 `Nat` 与 `Box.{1}` 时，后者确定 `u = 1`，前者可向上累积。若只有直接类型实参提供下界，定型器可取这些实参所需层级的最大值。若回调的匿名函数省略了参数类型，定型器会先检查其他实参能否确定层级，再按上述下界推断回调所需的参数类型。具体调用仍须通过内核检查。

定型使用解析时已按[统一优先级与结合性](07-expressions-statements.md#运算符优先级与结合性)分组的操作数。尝试不同调用候选不会改变分组。值位置的比较计算出 `Bool`。在命题位置，`==` 表示核心等式 `Eq`，顺序比较直接使用返回 `Prop` 的[关系运算符](13-formal-declarations.md#关系运算符与判定)，或采用布尔运算符的[反射证明](13-formal-declarations.md#比较运算符的反射证明)中代入实参后的关系，普通布尔条件 `b` 解释为 `b == true`。类型位置和依赖函数的结果类型保留相应的命题上下文。 [布尔值与命题](07-expressions-statements.md#日常比较与布尔值)

先比较候选的普通适用性，再按词法 `context` 为同等候选排序。唯一候选进入实际调用，随后插入前提证据并检查完整的核心应用。 [调用和上下文重载](07-expressions-statements.md#76-调用) · [日常表达式](../implementation/daily-elaboration.md)

### 16.2.1 隐式参数与受控转换

当 `b : Box<4>` 时，`index(boxed = b)` 由普通类型统一解出省略的 `n = 4`。补出的参数、由词法查找选出的实例和前提证据最终都成为显式的核心项。 [具名调用](07-expressions-statements.md#76-调用) · [字典的选择顺序](13-formal-declarations.md#1385-字典实参的解析)

给定一个接口值，若普通实参、结果或依赖类型索引所需的父记录类型已确定，定型器可以沿[可见的父角色](13-formal-declarations.md#继承成员与父记录)插入投影。直接满足预期类型的值原样使用。多条投影路径给出定义不等的值时，需要显式选择父记录。没有预期类型时，值保留自身类型。

当泛型形参已经指明接口族时，定型器可以从实参的父记录推断类型参数。实参可以是局部绑定、导入的值、字段路径或函数调用。普通调用、类型索引和命题中的调用共用这条规则。例如，给定 `readBase<A: Type>(b: Base<A>): A` 和 `c: Child<Nat>`，如果可见路径都指向同一类型 `Base<Nat>`，那么 `readBase(c)` 可以推断出 `A` 为 `Nat`。推断只取共同的父记录类型。检查调用时还须核对各路径的实际父值，并用选中的值检查后续的依赖实参。[跨库推断、遮蔽与歧义](../../src/toolchain/src/test/kotlin/lymc/toolchain/ContextParentTest.kt)

有状态调用同样遵循源码中的求值顺序。例如 `apply({ x -> x }, next(cell))` 中，若 `apply` 要求 `A -> A` 和 `Base<A>`，`next` 返回 `Child<Nat>`，定型器可从返回类型推断 `A` 为 `Nat`。这一步只能使用不依赖本次返回值的父类型。执行时只调用一次 `next`，从实际结果逐层读取父记录，再交给 `apply`。[两层继承与计数器回归](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/JvmScopedInstanceTest.kt)

以[环的声明](../../tests/installed-toolchain/polynomial/algebra/Ring.lymx)为例，设 `s: CommSemiring<A>`，`g: AddGroup<A>`。若泛型调用的预期类型尚未确定，可像第一行一样写出类型实参。

| 位置 | 源码 | 所需的父记录类型 | 显式写法 |
| --- | --- | --- | --- |
| 函数实参 | `square<A>(s, x)` | `Semiring<A>` | `square<A>(s.super, x)` |
| 函数结果 | `return g` | `Monoid<A>` | `return g.super` |
| 依赖类型索引 | `Inverses<A, g>` | `Monoid<A>` | `Inverses<A, g.super>` |

词法上下文查找所需的接口输入须由已知约束确定。查找按词法层依次尝试直接值、[父投影或父视图](13-formal-declarations.md#1382-formal-interface-与-formal-object)和显式启用的实例构造规则。接口声明中的 [`out` 形参](13-formal-declarations.md#接口的输出参数)由所选字典的完整类型确定。已有的输出约束须与之相容。

源类型的定义模块可以用 `@coercion(role)` 标注公开的归纳记录字段或只读扩展属性。投影随公开类型接口发布，调用者取得类型的接口后即可使用。扩展属性仍按纯全函数检查。标注 `type` 的扩展属性随接口发布透明定义，调用方可以归约载体类型。

| 角色 | 在什么位置尝试 | 投影必须给出什么 |
| --- | --- | --- |
| `type` | `x: H` 需要类型，而 `H` 是一个结构值 | 该值表示的类型，例如 `H.carrier` |
| `call` | `φ(x)` 的调用头 `φ` 还没有函数类型 | 可按普通规则调用的函数，例如 `φ.toFun` |
| `value` | 实参和形参的类型皆已确定，直接检查不相容 | 符合形参类型的值，例如子群元素 `x` 的 `x.value` |

以下两个片段共用同一作用域。为展示三种投影，`Subgroup` 只保留成员谓词，`GroupHom` 只保留函数。

```lym
import lym.core.Subtype

universe u, v

public inductive class Subgroup<G: Type u>(contains: G -> Prop): Type u

@coercion(type)
public val carrier<G: Type u>(this: Subgroup<G>): Type u =
    Subtype<G, this.contains>

public inductive class GroupHom<G: Type u, K: Type v>(
    @coercion(call) toFun: G -> K
): Type max(u, v)
```

Prelude 的 [`Subtype`](../../prelude/lym/core/Subtype.lymx) 的 `value: A` 字段标有 `@coercion(value)`。给定 `H: Subgroup<G>` 和 `φ: GroupHom<G, K>`，可以直接写下列调用。

```lym
fun applyToMember<G: Type u, K: Type v>(
    H: Subgroup<G>, φ: GroupHom<G, K>, x: H
): K #total = φ(x)
```

编译器把 `x: H` 检查为 `x: H.carrier`，把函数体检查为 `φ.toFun(x.value)`。若预期另一个子群的元素，构造值仍须给出符合该子群的成员条件的证明。

`type` 和 `call` 各允许同一源类型登记一个默认投影。编译器从本次实际源类型的接口直接读取对应角色。值转换按实际源类型和已知预期类型所属的类型族查找。若投影的目标取决于源类型参数，例如 `Subtype<A, P>` 投影到 `A`，则在该源类型的登记中代入实际类型参数，再核对完整的目标类型。若预期类型尚待确定，由普通类型约束先确定它。增加无关导入或其他类型上的转换声明，转换查找的候选集合保持相同。

调用者需要选用额外映射时，可把它包装成 [`Coercion<S, T>`](../../prelude/lym/core/Coercion.lymx)。其 `convert` 字段是从 `S` 到 `T` 的纯全函数。若 `natEmbedding: Coercion<Nat, Int>`，则 `withContext(natEmbedding) { takeInt(n) }` 可以在该块内把 `n: Nat` 传给接受 `Int` 的函数。查找只读取当前词法作用域中与源类型、目标类型相符的规则。

`withContext(coercion f)`、`withContext(typeCoercion f)` 和 `withContext(functionCoercion f)` 在块内分别启用值转换、类型转换和调用头转换。`f` 须为纯全的一元函数。

普通检查优先。每个位置最多插入一步，多个定义不等的适用映射报歧义。想明确指定映射时，可以直接写出字段、属性或转换函数。转换保留为受检核心应用，遵守可见性、执行阶段和源码求值顺序，每个源表达式只求值一次。依赖索引之间的搬运仍须提供等式证据。 [等式与搬运](../stdlib/equality-and-transport.md) · [执行阶段](18-erasure-semantics.md)

## 16.3 归纳与控制流

构造器参数根据预期归纳族与字段类型推断。值匹配和证明匹配共用归纳元数据及索引等式，依赖转换通过 `eqElim` 生成可检查的证书。

局部赋值用新的不可变状态表示。每个分支保留退出后要继续执行的计算。循环的执行定义与初始化、不变式保持、下降及退出证据共同描述各条路径。结构递归使用归纳假设，带 `Nat` 度量的自递归须为每次自调用提供下降证据。两次独立的源码调用仍各自求值。 [终止性](08-effects-purity-termination.md) · [共享](../implementation/checked-source-sharing.md)

转换异常控制流时，正常和异常路径分别传递实际值和局部状态。可能失败的直接调用在内部使用 `Result`，回调在核心函数的返回处保留独立的异常类型表示。错误载荷遵循已检查的接口上界，与构造子分支和控制流进入同一个受检核心定义。 [异常实现](../implementation/checked-exceptions.md)

## 16.4 证明装配

证明动作变换证明目标并构造证据。只有全部子目标关闭、占位项求解且所得核心项通过内核检查后，证据才能用于关闭原目标。 [证明语言](11-proof-language.md)

## 16.5 Snapshot 与资源

模块检查可复用与本次源码、依赖和检查环境相匹配的已核验定义。复用保留声明类型、定理证据、契约、异常接口、依赖索引和共享信息。 [编译会话](../implementation/compiler-sessions.md#会话边界) · [本机模块工件](../implementation/module-artifacts.md)
