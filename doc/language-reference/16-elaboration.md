# 16. Elaboration 与核心检查

后续契约合成、精化义务及其 lowering 的设计见 [UCS 检查边界](../roadmap/unified-contract-system.md#阶段与工件)。

## 16.1 表示与阶段

`TypeAst` 保留解析结构和位置。前端类型表示处理声明、参数 telescope、层级与构造器；`ETerm` / `ELevel` / `ESymbol` 表达待解约束和显式依赖项。`LymTerm` 是提交 kernel 的核心项，不含未解 term metavariable。

声明索引按实际模块依赖顺序建立。局部上下文记录不可变词法绑定、各路径的可变状态及递归资格。源值的逻辑含义与执行共享身份分别管理。 [实现架构](../implementation/architecture.md)

## 16.2 类型与调用

elaboration 结合综合类型和预期类型，解出普通参数、层级、lambda 参数、字面量元素类型与 lexical context。每个实参按本次实际参数实例化后检查，结果约束随剩余 telescope 更新。

值和命题使用明确上下文：值相等返回 Bool，命题相等是核心 Eq；Bool 在命题位置提升为与 true 的等式。类型位置和依赖函数的 codomain 保留命题上下文，不能由无关试探翻译改变解释。

先比较候选的普通适用性，再按词法 `context` 为同等候选排序。唯一候选进入实际调用，随后插入前提证据并检查完整的核心应用。 [调用和上下文重载](07-expressions-statements.md#76-调用) · [日常表达式](../implementation/daily-elaboration.md)

### 16.2.1 隐式参数与受控转换

当 `b : Box<4>` 时，`index(boxed = b)` 由普通类型统一解出省略的 `n = 4`。普通隐式参数由已给实参和预期类型求解，无法确定时须显式给出。需要数学结构的参数按词法规则合成字典，`requires` 等证明义务按实际参数取得证据。三者最终都产生显式受检的核心项。 [具名调用](07-expressions-statements.md#76-调用) · [字典的选择顺序](13-formal-declarations.md#1385-共享父接口与实例推断)

接口形参用 `out` 声明搜索的输出。例如 `interface SetLike<S: Type, out A: Type>` 在结构类型 `S` 已知后，由唯一实例给出元素类型 `A`。加法接口可同样由操作数类型确定候选及其输出。若候选的输出或实际运算不同，报告歧义。预期结果类型须与选定实例的输出统一。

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

原有的 `withContext(coercion f)`、`withContext(typeCoercion f)` 和 `withContext(functionCoercion f)` 仍可在当前块显式启用纯全的一元函数。

普通检查优先。每个位置最多插入一步，多个定义不等的适用映射报歧义。想明确指定映射时，可以直接写出字段、属性或转换函数。转换保留为受检核心应用，遵守可见性、执行阶段和源码求值顺序，每个源表达式只求值一次。依赖索引之间的搬运仍须提供等式证据。 [等式与搬运](../stdlib/equality-and-transport.md) · [执行阶段](18-erasure-semantics.md)

## 16.3 归纳与控制流

构造器参数根据预期归纳族与字段类型推断。值匹配和证明匹配共用归纳元数据及索引等式，依赖转换通过 `eqElim` 生成可检查的证书。

局部赋值使用不可变核心状态，分支保存词法 continuation。循环通过源码 runner、初始化/保持/下降/退出证明表达。结构递归使用归纳假设，带 `Nat` 度量的自递归使用源码强递归函数与每次自调用的下降证据。源码数据调用保留独立激活。 [终止性](08-effects-purity-termination.md) · [共享](../implementation/checked-source-sharing.md)

异常降低沿正常与失败路径传递实际值和局部状态。直接可能失败的调用使用 `Result`，回调在核心函数的返回处保留独立的异常类型表示。错误载荷遵循已检查的接口上界，与构造子分支和控制流进入同一 checked 核心定义。 [异常实现](../implementation/checked-exceptions.md)

## 16.4 证明装配

proof action 在 `EProofState` 上产生目标变换与 certificate skeleton。所有 proof hole 关闭并解决 wildcard 后，`ECertificateBuilder` 装配完整 `ETerm`，lowering 为 `LymTerm`，最后调用 kernel 检查。失败证明或未解约束不能变成普通运行程序。

## 16.5 Snapshot 与资源

会话复用与当前源码、依赖和基础 checked 环境相匹配的模块增量。单文件检查重新检查当前入口，清单项目也可以复用入口。复用保留已检查定义、别名、定理事实、契约、异常接口、索引与共享元数据。

已安装工具链的清单项目也可从当前账户发布的工件恢复模块。运行和结果认证各有独立的执行状态。 [编译会话](../implementation/compiler-sessions.md#会话边界) · [本机模块工件](../implementation/module-artifacts.md)
