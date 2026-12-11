# 6. 类型与命题

## 6.1 Sort

```text
Prop       // Sort 0，命题 sort
Type       // Type 0，即 Sort 1
Type u     // Sort (u + 1)
Sort u     // 可包含命题层级的 sort
```

示例：

```text
Int       : Type 0
Bool      : Type 0
Nat       : Type 0
String      : Type 0
UInt16    : Type 0
Int32     : Type 0
Int64     : Type 0
Float64   : Type 0
x > 0     : Bool  // 日常自然数比较
x == y    : Bool  // 值位置；命题位置为核心等式
```

`.lym` 支持数值与具名 universe。`universe u, v` 位于 imports 后、声明前；层级名与普通变量名分开，作用域为当前文件。`Type u : Type (u + 1)`，不能令 `Type 0 : Type 0`。

```lym
universe u, v

public fun <A: Type u> identity(x: A): A = x
public type Function(A: Sort u, B: Sort v) = A -> B
public theorem identityLaw<A: Type u>(x: A): identity(x) == x by proof {
    @exact(refl)
}

public fun typeIdentity(): Type 0 = identity.{1}<Type 0>(Bool)
```

层级表达式包括非负整数、已声明名字、`u + 1`、`max(u, v)`、`imax(u, v)` 与括号。`imax` 用于依赖函数的 impredicative sort：右侧为 `0` 时结果是 `0`，否则取两侧最大值。`Sort` 必须有层级参数；无参数 `Type` 保持 `Type 0`，不会自动产生新 universe。

声明只量化其类型和定义/证明实际使用的层级，按文件 `universe` 声明顺序排列。调用的 `name.{u, v}` 显式指定这些层级，放在 `<A, B>` 类型参数之前；省略时从实参和已知结果类型求解。例如 `identity<Bool>(true)` 使用层级 `0`，`identity<Type 0>(Bool)` 使用层级 `1`。无法求解时必须显式指定，不能把未解参数默认设为 `0`。不同文件的同名 universe 不是同一个绑定。

显式 universe 也能用于函数返回类型，例如 `Box.{u, v}<A>`；其中的花括号属于层级实参，后续函数体仍使用 `= expression` 或独立的 `{ ... }`。

记录投影采用接收者已有的归纳族实例。例如，`A : Type u` 也能作为 `Type max(u,v)` 的类型实参。当接收者已在较高层级构造时，读取其字段会保留该层级。要把一个已经构造的 `List.{u}<A>` 转为 `List.{max(u,v)}<A>`，仍须在目标层级提供值。[归纳族与转换](15-lcc-core-calculus.md)

类型应用的实参位置可以用 `_` 补全。例如，已知 `m: Matrix<Bool, n, k>` 时，`val copy: Matrix<_, _, k> = m` 从初始化值补出 `Bool` 和 `n`。普通调用的显式实参也可写占位，例如 `member<Bool, _, k>(m)`。检查器使用实参和已知类型中的约束，成功时核心项保留完整实参。在形参类型这类缺少补全依据的位置，须显式给出实参。

编译时默认擦除声明的 `<...>` 参数表中的类型索引。执行需要索引对应的普通值时，编译器生成已确定的常量，或通过复用已有值、直接投影来补全。缺少来源时须显式提供相应数据。普通数据也可用于依赖类型。 [类型索引擦除](18-erasure-semantics.md#类型索引的默认擦除)

source `fun`、`val`、`type`、归纳定义、theorem 和显式 axiom 均可携带层级参数；归纳消去与透明定义展开保留实际层级，`@apply` / `@rewrite` 也会实例化引用的定理。递归调用必须保持函数的 universe、uniform 参数及其依赖，允许变化的索引和其余参数按结构递归规则处理。

对于 `A: Sort u`，`A` 上的等式使用 `Eq.{u}`。`Bool` 上的等式使用 `Eq.{1}`，命题证明之间的等式使用 `Eq.{0}`。相同源码定理可实例化到证明、普通数据和类型对象。`core/EqTools.lymx` 提供 Sort 多态的对称、传递、相容性与 `transport`，`core/EqualityInterfaces.lymx` 提供 `cast` 并公开默认判定。显式 core 调用的层级规则及 API 见 [等式与依赖值转换](../stdlib/equality-and-transport.md)。

使用符号层级时需显式声明 `universe u`，并写出所用的 `Type u` 或 `Sort u`。`Type*` 和 `Sort*` 不是层级绑定形式。一般 `max` 或 `imax` 方程可能需要调用处显式给出层级。接口、方法和 law 可复用所声明的层级。 [符号层级接口](../implementation/checked-interface-laws.md#符号层级)

真实库定义见 [List.lymx](../../prelude/lym/core/List.lymx)，运行及跨层级证明示例见 [universe-list.lym](../../examples/fixtures/src/examples/prototype/universeList/universe-list.lym)。

## 6.2 基本类型

常用类型包括 `Unit`、`Nothing`、`Bool`、`Nat`、`Size`、`Int`、`UInt16`、`Int32`、`Int64`、`Float64`、`Char` 和 `String`。命题层有 `False`。`Unit` 的唯一值是 `unit`。

`Nothing : Type 0` 是无值的程序类型，可描述没有成功值的函数。调用可传播的错误由独立的 `#throws` 子句描述。

`False : Prop` 是无证明的命题类型，用于逻辑矛盾。`Nothing` 与 `False` 都没有构造子，但前者属于程序值层，后者属于证明层；`False` 在核心前奏中注册，`Nothing` 由基础标准库定义，二者均为无构造子的归纳类型。

字符串字面量的类型是 `String`，字符字面量的类型是 `Char`。每个 `Char` 可通过 `codeUnit` 读取对应的 `UInt16`。两者的已检查参考定义随 `lym.core` 提供，文本操作由 `lym.text` 导入。

字符是 16 位 UTF-16 码元。长度、索引、切片、遍历和宿主文本互操作均使用这个单位。`textLength("林")` 为 1，`textLength("😀")` 为 2。可以用 `\uXXXX` 在字符串或字符字面量中表示任意码元，包括单独的代理码元。 [文本库](../stdlib/checked-text.md)

`Size` 用 `Size(n)` 包装任意 `n: Nat`，通过 `.toNat` 取回数学值。预期类型为 `Size` 时，非负整数字面量也可直接构造该值。加法、截断减法和比较沿用自然数定义。JVM 原生执行物化超过 `2³¹−1` 的 `Size` 时，运行器报告资源 `Error`。证明仍使用精确的自然数值。 [原生执行](../implementation/native-execution.md)

## 6.3 可选值

可选值用 `Option<A>` 表示，构造子为 `Option.none` 和 `Option.some(value)`。当 `A` 是引用类型时，`some` 携带实际引用。在 `Option<Option<Nat>>` 中，外层 `some` 即使保存内层 `none`，也与外层 `none` 匹配到不同分支。显式携带错误数据的结果可使用 `Result<A, E>`。 [可选值与错误结果](../stdlib/result-data.md)

## 6.4 函数类型

非依赖函数类型用 `A -> B`，多参数函数用右结合的 `A -> B -> C`。依赖函数用 `(x: A) -> B(x)`。嵌套形式 `(x: A) -> (y: B(x)) -> C(x, y)` 可用于类型、定理目标和 proof action 参数。前一个 binder 在后续类型与最终结果中可见。

类型标注和类型别名还允许把具名 binder 合写成 `(x: A, y: B(x)) -> C(x, y)`。定理目标和 proof action 的命题表达式使用逐层 binder。两种形式均降低为嵌套的核心 `Pi`。

```lym
type KeepFlag = (flag: Bool, evidence: flag == flag) -> Bool

theorem reflexiveFlags(): (flag: Bool) -> flag == flag by proof {
    @intro(flag)
    @exact(refl)
}
```

普通程序的回调类型见 [函数效果](08-effects-purity-termination.md#83-错误类型与调用)。后续将在依赖签名上索引 callable 契约，并以静态参数表达契约和效果多态。 [签名与契约](../roadmap/unified-contract-system.md#可调用值的契约) · [契约多态设计](../roadmap/unified-contract-system.md#具名契约和契约多态)

## 6.5 精化类型

`Subtype<A, P>` 把一个 `A` 值与其满足 `P` 的证明封装在一起。`P` 可用[匿名类型层谓词](#671-匿名-type-level-predicate)表达。程序可以通过 checked 访问函数读取值和证据。

```lym
import lym.core.Subtype
import lym.math.nat.order.Lt

type PositiveNat = Subtype<Nat, { value: Nat -> Lt<Nat.Zero, value> }>
```

函数也可用 [`#requires` / `#ensures`](10-contracts.md) 在调用边界表达这些性质。 [子类型与见证](../stdlib/miscellany-and-subtype.md)

## 6.6 等式类型

```text
a == b : Prop
```

checked 源码推断等式操作数的类型时，会逐参数展开透明函数类型别名。例如 `f: Arrow<A, B>` 与 `g: Arrow<A, B>` 中 `Arrow(A, B) = A -> B`，`f(x) == g(x)` 的等式载体可推断为 `B`；嵌套别名和依赖返回族沿用同一规则，保留一般 Sort 与独立 universe。展开只帮助类型推断，实参、返回类型及最终证明仍由 kernel 检查；不同函数本身相等仍需要相应证据。

基础构造：

```text
refl : x == x
```

在 proof block 内可用 `@rewrite(h)` 沿等式重写，用 `@subst(h)` 作依赖替换，或用 `@have` 证明中间步骤。 [等式与计算](11-proof-language.md#112-等式与计算)

`import lym.core.*` 还提供普通源码归纳定义 `HEq<A, left, B, right>`，表示可能属于不同类型的两个值相等；`A`、`B` 同属一个 `Sort u`。它只有自反构造器，不是新增公理。同类型时 `heqOfEq` / `eqOfHEq` 与普通等式互相转换，`castHEq` / `transportHEq` 说明有证明的转换保持异类型等式；相应操作和规律见 [等式与依赖值转换](../stdlib/equality-and-transport.md)。

后续引用视图中的身份判定、动态类测试与逻辑等式各有相应的证据规则。 [等式和身份设计](../roadmap/value-reference-semantics.md#等式身份比较和哈希) · [动态检查设计](../roadmap/value-reference-semantics.md#动态类检查与泛型)

## 6.7 逻辑连接词

命题位置的 `P ∧ Q`、`P ∨ Q`、`¬P` 和 `P ↔ Q` 分别降低为 `And<P, Q>`、`Or<P, Q>`、`Not(P)` 和 `Iff(P, Q)`。`&&`、`||`、`!` 在命题位置也可使用，在值位置则计算布尔结果。蕴含写作 `P -> Q`。

程序分支按条件自动获得 `flag == true` 或 `flag == false`。要从布尔比较得到数学关系，需要相应的 checked 库定理。 [布尔条件与命题](07-expressions-statements.md#日常比较与布尔值)

全称量词写为 `(x: A) -> P(x)`，存在量词写为 `Exists<A, P>`。源码 `Exists` 的载体为一般 `Sort u`，允许 witness 是证明、普通数据或类型对象；`existsMap` 支持不同 Sort 上的映射。

`Nonempty<A: Sort u>` 只记录类型有值，量词库提供最多三层显式依赖 telescope 的蕴含映射定理；这不是语言的层数限制。`Exists` / `Nonempty` 的 payload 不能直接作为任意可执行数据返回；实际可取出的可选数据使用 `Option<A: Type u>`。相关定理与查找程序见 [量词与存在见证](../stdlib/quantifiers-and-search.md)。

`ExistsUnique<A, P>` 是 `Exists<A, { x: A -> And<P(x), ((y: A) -> P(y) -> y == x)> }>` 的 checked 透明别名，仍在 Prop 中；唯一性不提供可执行 choice。`Subsingleton<A>` 是显式的任意两值相等证据，允许空类型，不隐含 Nonempty。相关基础、依赖量词交换与按键查询见 [唯一存在性](../stdlib/unique-existence.md)。

`Decidable<P>` 在 Type 中包含 `P` 或 `Not<P>` 证据；`DecidablePred` 表示显式的谓词判定函数。`DecidableEq` 由 LymStdlib 的 `lym.logic.decidable.beq` 提供，表示带证明的相等判定函数。两种别名接受一般 Sort。`decide` 读取结果为 Bool，`decisionOfBool` 则必须提供 `Iff<flag == true, P>` 证据。`BEq` 与 `LawfulBEq` 分别表示布尔比较及其正确性，有限列表量词与执行边界见 [判定与有限量词](../stdlib/decidable-programs.md)。排中律的 Prop 证明不自动成为可执行判定。`ite` / `dite` 可在一般 Sort 中选择返回值，后者给分支提供条件的证明或反证；详见 [条件与索引](../stdlib/conditionals-and-indexing.md)。

### 6.7.1 匿名 type-level predicate

需要把依赖类型族作为类型参数传给 `Exists`、`Sigma`、集合或子类型构造时，可以在类型表达式位置写匿名 type-level predicate。下面是类型参数片段：

```lym
{ x: A -> P(x) }
```

它不是运行时闭包，也不是 proof action；它只在 type / proposition elaboration 中形成一个可传给类型族参数的依赖函数。binder 的作用域仅覆盖箭头右侧，右侧必须能在期望 codomain 下检查，例如 `Exists<A, P>` 的第二个参数期望 `A -> Prop`，因此 body 必须是 `Prop`。

典型用法是把 witness predicate 直接写在别名里。此例和下一节的两个定理都取自同一个 [完整文件](../../examples/fixtures/anon-predicate-expected-type.lym)。

```lym
import lym.core.*
import lym.logic.*
import lym.math.nat.*
import lym.math.nat.order.Lt

public type PrimeAboveAlias(lower: Nat) =
    Exists<Nat, { prime: Nat -> And<Prime<prime>, Lt<lower, prime>> }>
```

该别名展开后仍只是标准库 `Exists` 的普通应用；kernel 看到的是显式 `Exists Nat (lambda prime. ...)` 形状，不获得新的 primitive。

前端根据预期类型确定构造器的谓词参数。预期类型不足以确定参数时，须提供显式类型实参或局部类型标注。

## 6.8 Expected-Type Directed Constructor / Destructor

primary constructor 家族有时需要较长的隐式 type 参数、index 参数或 predicate 参数。若当前表达式已经有明确期望类型，constructor call 可以省略这些参数，只写 visible fields：

```lym
public theorem packPrimeAboveAlias(
    lower: Nat,
    prime: Nat,
    primeProof: Prime<prime>,
    ltProof: Lt<lower, prime>
): PrimeAboveAlias(lower) by proof {
    @exact(Exists(prime, And(primeProof, ltProof)))
}
```

这里当前 goal 给出期望类型 `PrimeAboveAlias(lower)`；elaboration 先展开别名得到：

```text
Exists<Nat, { prime: Nat -> And<Prime<prime>, Lt<lower, prime>> }>
```

因此 `Exists(prime, ...)` 被解释为该 `Exists` 实例的 primary constructor，第二个字段的期望类型随 witness 实例化为 `And<Prime<prime>, Lt<lower, prime>>`；内层 `And(primeProof, ltProof)` 也由这个期望类型补齐 `And` 的两个命题参数。

析构也使用被析构对象的已知类型来补齐 constructor family 参数。对于上面的别名，分支中写 visible fields 即可：

```lym
public theorem aliasPrimeAboveToPrimary(
    lower: Nat,
    proof: PrimeAboveAlias(lower)
): PrimeAbove<lower> by proof {
    @destruct(proof, Exists(prime, And(primeProof, ltProof)))
    @exact(PrimeAbove(prime, primeProof, ltProof))
}
```

该机制只使用局部期望类型、别名展开和 constructor metadata；它不做全局 constructor 搜索，也不按 `Prime`、`Exists` 或其它标准库名字写特例。若没有明确期望类型、期望类型不是对应 owner family，或多个 constructor 解释同样可行，源码必须写显式 type 参数或给出类型标注。

主构造器与普通声明调用使用同一 universe 实例化机制。显式 `<A, P>`、依赖字段类型和期望结果共同约束层级；即使已写 `<...>`，期望结果仍能决定只出现在返回类型中的层级。字段按顺序检查，后一个字段可以依赖前面的值；未解层级和不符合字段类型的实参都会拒绝。

局部函数和证明函数也会把已知参数类型传给实参，例如 `accept: Exists<A,P> -> Q` 可调用 `accept(Exists(value, property))`；嵌套构造器逐层获得期望类型。

`@destruct(subject)` 要求 subject 的类型在别名展开后是单构造子归纳族，可像上例一样另写显式模式。`@intro(Pattern)` 先引入当前函数参数再按同一规则析构，例如 `@intro(And(left, right))`。有多个构造子的 subject 可以用 证明 `when` 分情况。

嵌套 pattern 的叶子保留外层实际字段类型、universe 和前序依赖值。例如 `@intro(Exists(item, And(member, property)))` 后可以继续用 `when (member)` 分情况；透明别名与同名局部遮蔽沿用相同规则。错误的 nested constructor family 会被拒绝，固定索引嵌套 pattern 的限制仍见第 13 章。

## 6.9 归纳类型

```lym
inductive class DemoNat: Type {
    case zero: DemoNat
    case succ(pred: DemoNat): DemoNat
}
```

带索引的归纳类型：

```lym
inductive class Vec<T: Type, len: Nat> {
    case Nil : Vec<T, Nat.Zero>

    case Cons<n: Nat>(
        head: T,
        tail: Vec<T, n>
    ) : Vec<T, Nat.Succ(n)>
}
```

只有一个有字段的构造子时，也可把字段直接写在声明头。下例换用新类型名，引用库中已有的素数和小于关系：

```lym
import lym.math.nat.*
import lym.math.nat.order.Lt

inductive class PrimeAboveWitness<lower: Nat>(
    prime: Nat,
    primeProof: Prime<prime>,
    ltProof: Lt<lower, prime>
) : Prop
```

主构造器简写中的括号列出一个或多个字段，上例的构造子名是 `PrimeAboveWitness.intro`。多构造子、空构造子和带索引的结果使用显式 `case`，空构造子的声明省略括号。

编译器为归纳类型生成 checked 构造子和消去器，匹配、结构递归及归纳证明使用这些定义。固定索引匹配可以构造用于排除冲突构造子的局部证书。构造子单射和互斥规律如需作为独立定理调用，可在库中逐条证明。

## 6.10 通用商类型

给定 `A : Sort u` 和任意关系 `R : A → A → Prop`，`Quot<A, R> : Sort u` 表示按 `R` 的自反、对称、传递闭包形成的商。关系是商类型的参数。例如自然数对 2 取模和对 3 取模形成两个不同的商。调用 `quotMk` 时可由预期商类型确定 `R`，仅知道代表元类型 `Nat` 不足以选择关系。

以下用数学记号列出规则。固定 `Q = Quot(A, R)`，取独立层级上的 `B : Sort v`。其中 `=` 是需要证明的命题等式，`≡` 表示 kernel 的定义相等。

```text
mk    : A → Q
sound : ∀ a b, R(a, b) → mk(a) = mk(b)
lift  : (f : A → B) → (∀ a b, R(a, b) → f(a) = f(b)) → Q → B
ind   : (P : Q → Prop) → (∀ a, P(mk(a))) → ∀ q, P(q)

lift(f, h, mk(a)) ≡ f(a)
```

`lift` 要求函数在相关代表元上取相等的值。经过检查后，应用在 `mk(a)` 上就能计算，计算等式可用 `refl` 证明。`sound` 从关系证据得到命题等式，不触发归约。`ind` 允许在代表元上证明商值的性质。若结果是依赖于商值的数据，必须另外证明沿 `sound` 的等式搬运后结果相容；直接匹配并取回一个任意代表元不满足这项要求。

例如库可以把多重集 `Multiset<A>` 定义为列表按排列关系取商。长度在排列下保持，因而 `card(mk(xs)) ≡ length(xs)`。交换两个不同元素所得的商值由 `sound` 证明相等。取第一个元素的 `head?` 在两个排列上会给出不同结果，不能提升为多重集运算。运行时可保存代表元，但布尔比较、哈希和序列化等可观察结果都须与代表元的选择无关。商本身不提供可判定相等；用经典选择取得代表元只适用于非计算上下文。 [mathlib 的多重集定义](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Multiset/Defs.html)

prelude 以 `@primitive("quotient") public type Quot(A: Sort u, R: A -> A -> Prop): Sort u` 声明 `Quot`。内核核验该类型族并生成引入和消去规则，供源码接口 `quotMk`、`quotLift` 和 `quotInd` 使用。商计算规则列入 `kernelRules`。库另提供 `Setoid`（等价关系及其证明）、`Quotient`（按该关系取商）、`quotMap` 和 `quotLift2`。`quotMap` 接收目标商的等式证据。 [源码商接口](../../prelude/lym/core/Quot.lymx)

使用 `sound` 时写 `import lym.quotient.quotSound`。该导入将 `quotSound` 公理计入 `trustSummary`。例如多重集用它证明交换相邻元素所得的商值相等。 [商等式公理](../../prelude/lym/quotient/Sound.lymx) · [多重集示例](../../examples/fixtures/src/fixture/quotient/Multiset.lymx)
