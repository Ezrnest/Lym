# 16. Elaboration 与核心检查

定型（elaboration）将源码翻译成带显式实参和证明证据的核心项。翻译须解决全部类型与层级约束，所得项由内核继续检查。

## 16.1 表示与阶段

声明按实际模块依赖建立检查环境。局部检查上下文区分不可变绑定、各路径所到达的可变状态及递归资格。项的逻辑含义和运行中的求值共享分别处理。 [核心演算](15-lcc-core-calculus.md) · [实现架构](../implementation/architecture.md)

## 16.2 类型与调用

elaboration 结合综合类型和预期类型，解出普通参数、层级、lambda 参数、字面量元素类型与 lexical context。每个实参按本次实际参数实例化后检查，结果约束随剩余 telescope 更新。

同一归纳族的层级实参须相等。若形参要求 `Box.{max(u,v)}`，实参类型为 `Box.{2}`，单凭这个实参不能确定两个层级。另一个实参若确定 `u = 1`，则可推断 `v = 2`，两个实参的先后次序不影响结果。若 `u = 2`，仍须显式指定层级。最大值为零时两项均为零。这条推断规则只用于族实例的等式，允许向上累积的 `Sort` 检查仍按[类型与层级](06-types-and-propositions.md)处理。

值和命题使用明确上下文：值相等返回 Bool，命题相等是核心 Eq；Bool 在命题位置提升为与 true 的等式。类型位置和依赖函数的 codomain 保留命题上下文，不能由无关试探翻译改变解释。

先比较候选的普通适用性，再按词法 `context` 为同等候选排序。唯一候选进入实际调用，随后插入前提证据并检查完整的核心应用。 [调用和上下文重载](07-expressions-statements.md#76-调用) · [日常表达式](../implementation/daily-elaboration.md)

### 16.2.1 隐式参数与受控转换

当 `b : Box<4>` 时，`index(boxed = b)` 由普通类型统一解出省略的 `n = 4`。普通隐式参数由已给实参和预期类型求解，无法确定时须显式给出。需要数学结构的参数按词法规则合成字典，`requires` 等证明义务按实际参数取得证据。三者最终都产生显式受检的核心项。 [具名调用](07-expressions-statements.md#76-调用) · [字典的选择顺序](13-formal-declarations.md#1385-字典实参的解析)

词法上下文查找所需的接口类型须由普通类型约束确定。`out` 输出形参和显式启用的实例构造规则不参与源码定型。

源类型的定义模块可以用 `@coercion(role)` 标注公开的归纳记录字段或只读扩展属性。投影随公开类型接口发布，调用者取得类型的接口后即可使用。扩展属性仍按纯全函数检查。标注 `type` 的扩展属性随接口发布透明定义，调用方可以归约载体类型。

| 角色 | 在什么位置尝试 | 投影必须给出什么 |
| --- | --- | --- |
| `type` | `x: H` 需要类型，而 `H` 是一个结构值 | 该值表示的类型，例如 `H.carrier` |
| `call` | `φ(x)` 的调用头 `φ` 还没有函数类型 | 可按普通规则调用的函数，例如 `φ.toFun` |
| `value` | 实参和形参的类型皆已确定，直接检查不相容 | 符合形参类型的值，例如子群元素 `x` 的 `x.value` |

假设 `Subgroup<G>` 保存成员谓词 `contains: G -> Prop`，群同态保存底层函数。下面仅列出与转换有关的字段和属性。

```lym
universe u, v

@coercion(type)
public val <G: Type u> Subgroup<G>.carrier: Type u =
    Subtype<G, this.contains>

public inductive class GroupHom<G: Type u, K: Type v>(
    @coercion(call) toFun: G -> K
): Type max(u, v)
```

基础库 `Subtype` 的 `value: A` 字段标有 `@coercion(value)`。给定 `H: Subgroup<G>` 和 `φ: GroupHom<G, K>`，可以直接写下列调用。

```lym
fun <G: Type u, K: Type v> applyToMember(
    H: Subgroup<G>, φ: GroupHom<G, K>, x: H
): K = φ(x)
```

编译器把 `x: H` 检查为 `x: H.carrier`，把函数体检查为 `φ.toFun(x.value)`。若预期另一个子群的元素，构造值仍须给出符合该子群的成员条件的证明。

`type` 和 `call` 各允许同一源类型登记一个默认投影。编译器从本次实际源类型的接口直接读取对应角色。值转换按实际源类型和已知预期类型所属的类型族查找。若投影的目标取决于源类型参数，例如 `Subtype<A, P>` 投影到 `A`，则在该源类型的登记中代入实际类型参数，再核对完整的目标类型。若预期类型尚待确定，由普通类型约束先确定它。增加无关导入或其他类型上的转换声明，转换查找的候选集合保持相同。

调用者需要选用额外映射时，可把它包装成 `Coercion<S, T>`。其 `convert` 字段是从 `S` 到 `T` 的纯全函数。例如 `natEmbedding: Coercion<Nat, Int>`，则
`withContext(natEmbedding) { takeInt(n) }` 可以在该块内把 `n: Nat` 传给接受 `Int` 的函数。查找只读取当前词法作用域中与源类型、目标类型相符的规则。

`withContext(coercion f)`、`withContext(typeCoercion f)` 和 `withContext(functionCoercion f)` 在块内分别启用值转换、类型转换和调用头转换。`f` 须为纯全的一元函数。

普通检查优先。每个位置最多插入一步，多个定义不等的适用映射报歧义。想明确指定映射时，可以直接写出字段、属性或转换函数。转换保留为受检核心应用，遵守可见性、执行阶段和源码求值顺序，每个源表达式只求值一次。依赖索引之间的搬运仍须提供等式证据。 [等式与搬运](../stdlib/equality-and-transport.md) · [执行阶段](18-erasure-semantics.md)

## 16.3 归纳与控制流

构造器参数根据预期归纳族与字段类型推断。值匹配和证明匹配共用归纳元数据及索引等式，依赖转换通过 `eqElim` 生成可检查的证书。

局部赋值使用不可变核心状态，分支保存词法 continuation。循环通过源码 runner、初始化/保持/下降/退出证明表达。结构递归使用归纳假设，带 `Nat` 度量的自递归使用源码强递归函数与每次自调用的下降证据。源码数据调用保留独立激活。 [终止性](08-effects-purity-termination.md) · [共享](../implementation/checked-source-sharing.md)

异常降低沿正常与失败路径传递实际值和局部状态。直接可能失败的调用使用 `Result`，回调在核心函数的返回处保留独立的异常类型表示。错误载荷遵循已检查的接口上界，与构造子分支和控制流进入同一 checked 核心定义。 [异常实现](../implementation/checked-exceptions.md)

## 16.4 证明装配

证明动作变换证明目标并构造证据。只有全部子目标关闭、占位项求解且所得核心项通过内核检查后，证据才能用于关闭原目标。 [证明语言](11-proof-language.md)

## 16.5 Snapshot 与资源

模块检查可复用与本次源码、依赖和检查环境相匹配的已核验定义。复用保留声明类型、定理证据、契约、异常接口、依赖索引和共享信息。 [编译会话](../implementation/compiler-sessions.md#会话边界) · [本机模块工件](../implementation/module-artifacts.md)
