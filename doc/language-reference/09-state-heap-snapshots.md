# 9. 局部状态与快照

局部变量保存值，普通对象的字段保存在堆中。局部绑定取得当时的值，后置条件可用 `old` 指定在函数入口观察的内容。

| 写法 | 观察到的值 |
| --- | --- |
| `val n = c.value` | 声明处读到的值。以后给 `c.value` 赋值不会重新绑定 `n`。 |
| `val alias = c` | 当时的引用。以后读取 `alias.value` 会看到对同一对象的更新。 |
| `old(a.snapshot())` | 入口时的数组内容。若元素是引用，快照保存这些引用。 |

若要比较调用前后的字段值，应把字段访问写在 `old` 内。字段在 `old` 内外的区别见[入口与退出时的状态](10-contracts.md#入口与退出时的状态)。抛出异常不会撤销已经发生的写入。 [异常出口](10-contracts.md#106-异常路径)

## 局部绑定与显式堆

```lym
fun copyThenUpdate(flag: Bool): Bool {
    var current: Bool = flag
    val before: Bool = current
    current = false
    return before
}
```

`val` 保存本次取得的实际值，另一个变量之后的重新绑定不改变该值。保存引用时，`val` 继续指向原对象，字段读取观察当前堆。局部赋值必须满足声明类型，类型只依赖不可变绑定。赋值不改变已经建立的事实所引用的值。

分支、异常处理、清理和循环继承所在区域的局部写入范围。用作初始化式或调用实参的独立 `{ ... }` 值块可以读取外层 `var`，只可写入本次块求值中声明的局部变量。`if` 和 `try` 的控制区域沿用所在区域的局部写入范围，并将到达正常出口的局部状态交给后续语句，即使表达式同时产生初始化值。lambda 如需使用外层变量的当前值，应先用 `val` 保存快照，再捕获该不可变值。详见 [局部状态](../implementation/checked-local-state.md)。

编译期堆模型在合法堆世界中解释引用及其对象状态。堆扩张保留已有位置，字段值按所选堆版本解释。模型可比较两个堆版本、表达修改范围，并为作用域缓冲区的操作提供证据。普通程序保存历史状态时，可以使用字段读取结果或普通不可变数据。 [对象的局部访问契约](08-effects-purity-termination.md#86-对象的局部访问契约) · [作用域缓冲区](../stdlib/scoped-buffers.md) · [位置扩张定理](../../prelude/lym/program/heap/Typed.lymx)

### 依赖固定值的局部变量

在普通 `.lym` 函数中，局部 `var` 的类型可以依赖固定的参数或先前的不可变局部值。声明时确定索引，以后每次赋值都用原索引检查新值。下例的 `item` 始终具有 `Box<k>` 类型。

```lym
public inductive class Box<k: Nat>(value: Nat): Type

public fun replace(first: Nat, second: Nat): Nat #nothrow {
    val k = Nat.Succ(first)
    var item: Box<k> = Box<k>(first)
    check { item.value == first } by proof { @exact(refl) }
    item = Box<k>(second)
    check { item.value == second } by proof { @exact(refl) }
    return item.value
}
```

每次赋值会产生一个新值。上例中的两条等式各自描述当时的 `item`。第二次检查若仍写 `item.value == first`，就不能用自反性证明。

把赋值改成 `item = Box<second>(second)` 会被拒绝。`second` 和 `k` 都是 `Nat`，但这里无法证明两个索引相同。另一个可变局部变量的当前值不能直接充当固定索引。若索引也需要改变，可以让一条记录同时保存索引和依赖它的数据，每次用一条完整的新记录替换旧值。

分支汇合、循环、异常处理和 `finally` 都沿用声明时确定的索引。以 `item: Box<k>` 为例，若在 `try` 中给 `item` 赋值后抛出异常，处理器看到的是赋值后的 `Box<k>`。清理代码也可以更新它，离开清理块时必须交回同一类型的值。

`while` 无论是否声明 `#decreases`，都在循环入口、各条回边和退出边使用同一个外部索引。例如 `RunningSum<map>` 每轮可以更换累计结果和证明，所有轮次都使用入口给定的 `map`。下降量用于证明终止，省略它不会放宽类型检查。 [循环契约](10-contracts.md#105-循环) · [累计记录的定义](../../tests/fixtures/program-contracts/surface/SumMappedLaws.lym)

未声明下降量的循环也可以携带泛型值。例如 `iterate<A: Type>(initial: A, f: A -> A, count: Size)` 可令 `var value: A = initial`，每轮执行 `value = f(value)`。外层给定的类型 `A` 在各轮固定。它参与检查，运行时只需传递当前值和计数。若另有无关的类型参数 `B`，就不能把 `B` 的值赋给 `value`。[赋值反例与重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/StableMutableStateTest.kt) · [JVM 运行与回边检查](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/PartialIndexedStateJvmTest.kt)

## 对象字段与引用

普通类在主构造器的参数表中声明堆字段。`x: T` 是不保存为字段的构造参数，`val x: T` 声明稳定字段，`var x: T` 声明可变字段。类体可以声明具体成员方法、只读计算属性和只读逻辑属性。构造实参从左到右各求值一次。一次成功构造产生一个新对象。构造失败时，在失败前已发生的实参求值效果仍可观察。

```lym
public class Vault(private var value: Nat) {
    public fun peek(): Nat #nothrow = this.value
}
```

字段用其声明类与名称确定。私有构造字段仅供声明类的成员访问。稳定字段可出现在类型及命题中。可变字段的读取依赖当前堆，普通代码可用 `val observed = receiver.field` 保存本次读取的值，再在类型或证明中引用 `observed`。后续写入不改变命题中保存的观察值。

别名、实参、数组元素和闭包捕获可引用同一对象。写入只更新实际接收者的目标字段，其他别名随即观察到更新。绑定方法保存本次求值得到的接收者，之后的调用在该对象上执行。`#reads` 和 `#modifies` 分别约束读取和写入。对象发布由独立的非逃逸契约约束。 [对象字段的读写范围](08-effects-purity-termination.md#87-对象字段的读写范围) · [非逃逸契约的限制](08-effects-purity-termination.md#89-非逃逸契约)

当 `sameRef(x,y)` 判定为真时，可以证明同一堆上 `x` 和 `y` 的同一字段读数相等。如果字段是一份带容量和数组的记录，先证明两份记录相等，随后可以用位置唯一性比较按该容量取得的两次数组观察。换成另一个字段、另一个下标或写入之后的堆，都要另证保持性。[同址读取与反例](../../src/toolchain/src/test/kotlin/lymc/toolchain/NominalObservationTest.kt)

只含主构造可变字段的封闭类可在字段类型中引用自身的引用类型，例如 `class Node(var next: Option<Node>)`。修改该字段可形成环。多个结果字段可以引用同一对象。命令行按退出时的运行字段作树形展示，遇到环时报告展示失败。 [环形链表程序](../../examples/program-contracts/ring/rings/Nodes.lym)

### 只读计算属性

在普通类的类体中，`val name: T get() = expression` 声明一个只读计算属性。每次读取 `receiver.name`，先对接收者求值一次，再执行取值器。属性没有额外的存储槽。取值器也可以写成 `get() { ... }`，例如 [TreeMap 的大小](../../examples/verified-collections/tree-map/stdlib/lym/collections/treemap/TreeMap.lym)。

[ArrayList](../../examples/verified-collections/array-list/stdlib/lym/collections/arraylist/ArrayList.lym) 的三个取值器都读取当前计数。调用方可以用 `xs.isEmpty` 判空，用 `for (i in xs.indices)` 遍历本次读取取得的下标范围。随后修改列表不会改变已保存的范围，下一次读取会取得新的范围。

```lym source=../../examples/verified-collections/array-list/stdlib/lym/collections/arraylist/ArrayList.lym
    public val size: Size get() #nothrow #terminating #noescape(this) #reads {this} #modifies {}
        #ensures { result == old(this.length) } = this.count
    public val isEmpty: Bool get() #nothrow #terminating #noescape(this) #reads {this}
        #ensures { result == sizeEqual(old(this.length),0) } = sizeEqual(this.count,0)
    public val indices: RankedTraversal<AscendingIndices> get() #nothrow #terminating #noescape(this) #reads {this}
        #ensures { result == old(this.length).indices } = this.count.indices
```

取值器的结果类型写在属性名后。唯一的参数组 `get()` 必须为空。其后可写与方法相同的读集、前后条件、终止和异常保证。程序取值器缺省带有 `#modifies {}`，不能声明非空写集、`#modifies *` 或 `#effects`。读取方仍须满足取值器的读权限和前提。依赖可变状态时，可在规格中使用下面的逻辑属性描述观察结果。满足 `#total` 的取值器也可用于逻辑表达式。

属性名不能与本类的字段重名。属性不能赋值，也不能通过给 `var` 或 `ghost val` 添加取值器来声明。普通方法依然需要按原来的参数组调用。若 `box.current` 的值是自然数，`box.current()` 会报错。若 `box.transform` 是函数值，`box.transform(x)` 会先读取属性，再求值 `x`，最后应用刚取得的函数。

取值器返回[程序回调](08-effects-purity-termination.md#回调签名与异常上界)时，调用方还需要该次返回所携带的回调证据。例如，取值器可以转发已核验工厂创建的零参数回调。`box.next()` 此时调用的是读到的回调。直接返回从构造参数保存的函数值，虽然可以读取，但仅凭字段类型不能为取值器建立返回回调的证据。先把属性值存入局部变量也须满足同一要求。[跨库访问、只读边界和单次求值测试](../../src/toolchain/src/test/kotlin/lymc/toolchain/ComputedPropertyTest.kt)

### 随堆变化的逻辑属性

在封闭类的类体中，`ghost val` 给一个只读观察命名。下面的两个属性都取决于实际接收者当时的 `calls`。写入后再取属性，看到的是新的值。

```lym
public class Counter(var calls: Nat) {
    public ghost val current: Nat = this.calls
    public ghost val next: Nat = Nat.Succ(this.calls)
}

public fun advance(c: Counter): Nat #nothrow
    #ensures { c.current == old(c.next) } #ensures { result == c.current } {
    ghost val before = c.current
    val alias = c
    alias.calls = Nat.Succ(c.calls)
    check { c.current == Nat.Succ(before) } by proof { @exact(refl) }
    return c.calls
}
```

`old(c.next)` 选择本次应用的入口堆。局部 `ghost val before` 固定绑定点的值。将检查改为 `c.current == before` 就无法通过。可在定义中使用普通逻辑表达式、类型参数和直接存储字段。属性体内的 `calls` 和 `this.calls` 指同一个字段。属性没有运行字段，不能赋值或用作运行结果。
类体中的 `ghost fun` 可以给观察传入参数。以下定义在同一个堆版本上取出 `stored`，再应用普通逻辑参数。

```lym
public class Box<A: Type>(private var stored: A) {
    public ghost fun has(a: A): Prop = this.stored == a
    public fun put(a: A): Unit #nothrow #ensures { this.has(a) } {
        this.stored = a
    }
}
```

`old(box.has(a))` 观察入口，`box.has(a)` 在正常后件中观察出口。定义按函数值属性检查，支持一组非空位置参数和类的类型参数。它没有运行方法，也不能执行写入、递归观察或使用动态派发。若只需无参观察，直接声明 `ghost val`。

当前支持无继承的封闭类，定义须在给定字段值时独立成立。引用不保存为字段的构造实参、递归引用属性本身、执行带效果的程序或在定义中使用 `old` 都会被拒绝。私有属性仅在所属类内可见。[堆版本、可见性与重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/NominalObservationTest.kt) · [独立客户和 JVM 布局](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/NominalObservationJvmTest.kt)

### 数组内容的逻辑属性

当字段保存可变数组引用时，引用本身和当前数组内容是两项不同的观察。程序可以在后件里使用一个逻辑属性，给从该字段取到的数组快照命名。

```lym
public class Box<A: Type>(private var data: MutableArray<A,3>) {
    public ghost val contents: Array<A,3> = this.data.snapshot()
    public fun put(i: Index<3>,v: A): Unit #nothrow #terminating
        #reads {this.contents} #modifies {this.contents}
        #ensures { this.contents == old(this.contents).updatedIndexed(i,v) } {
        this.data.setIndexed(i,v)
    }
}
```

`#reads {this.contents}` 包含确定数组所需的字段和入口时选中的数组。写范围同样按入口确定。这里的范围覆盖整个数组，单槽更新的精确效果由后件给出。属性没有运行字段或读取方法，后件中的快照也不要求复制数组。[别名、回调与字节码](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/NominalObservationJvmTest.kt)

若存储记录同时保存长度和数组，可以通过[逻辑选择函数](10-contracts.md#程序回调的读写和终止保证)取得数组，在属性里把长度和快照装入同一个依赖记录。每次观察都在同一个堆上确定长度和数组。替换存储后，出口观察会读新数组，只有独立的复制或保持证明才能说明内容相同。公开接口保留选取方式和类型依赖。客户只用这个属性描述读写范围、后件和局部断言时，无需另行导入底层数组模块。直接书写数组类型或读写私有字段仍须通过原有的可见性检查。[依赖记录、替换与重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/NominalObservationTest.kt)

在调用 `makeMutableArray` 这类承诺 `#modifies {}` 的函数时，调用方可以分别证明旧对象的字段和它指向的数组内容保持。这些证明保留调用前的实际值。例如在调用前已改写一个槽位，返回或抛出后保持的是更新后的数组。若允许写入该数组，单靠访问范围无法证明同一结论。[两种出口与重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/NominalObservationTest.kt) · [投影保持定理](../../prelude/lym/program/semantics/callable/ReturnedObjectFrame.lymx)

使用含入口数组快照的过程保证时，要能在调用处定位本次选中的数组。若缺少位置证据，仍可验证独立于该保证的部分正确性。例如先保存长度，调用后将长度设为保存值加一，可以从这次赋值推出正常出口的长度。不能直接借用被调方的后件或终止保证。独立的访问范围证明仍然有效。[位置缺失时的正反例](../../src/toolchain/src/test/kotlin/lymc/toolchain/NominalObservationTest.kt)

含这种快照的属性可用于参数的出口契约和读写范围，也可用于正常返回对象的后件。例如 `#ensures { result.contents == old(src.snapshot()) }` 同时要求返回对象的字段选中了一个确实存在的数组，并保证其出口内容与输入数组的入口快照相同。客户接着更新这个对象时，可用选中的数组位置证明更新后的内容。不能写 `old(result.contents)`。见[依赖存储的跨库检查](../../src/toolchain/src/test/kotlin/lymc/toolchain/NominalObservationTest.kt)和[更新后返回对象的执行测试](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/NominalObservationJvmTest.kt)。

方法体内可用 `ghost val initial = this.contents` 保存当时的内容。字段和它选中的数组快照一起冻结。后续的 `check` 或循环不变式中，`initial` 保持原值，`this.contents` 则使用当前字段和当前堆。字段改指另一块存储时，不会把原数组的内容当作新数组的内容。程序仍须能定位实际选中的数组。同一次调用的多条后件可以分别描述完整快照和某个槽位的值。客户可将两条后件用于同一份出口快照，也可通过别名保存这个值。入口判定与类不变式仍需直接字段输入。见[局部快照、循环和重放](../../src/toolchain/src/test/kotlin/lymc/toolchain/NominalObservationTest.kt)。

### 私有存储的公开观察

具有私有可变字段的封闭类可以把观察写入公开后件。下面的 `Box` 允许客户证明先写入再读取会得到刚写入的值。

```lym
public class Box<A: Type>(private var stored: A) {
    public ghost val current: A = this.stored
    public fun put(value: A): Unit #nothrow #ensures { this.current == value } {
        this.stored = value
    }
    public fun get(): A #nothrow #ensures { result == old(this.current) } = this.stored
}

public fun setThenGet<A: Type>(c: Box<A>, value: A): A #nothrow
    #ensures { result == value } {
    c.put(value)
    return c.get()
}
```

`put` 的出口正好是 `get` 的入口。若将 `get` 的保证改为 `result == this.current`，则只知道读取结果等于出口时的观察。客户缺少证据排除 `get` 写入其他值，无法再证明 `setThenGet` 的后件。

公开属性的定义和依赖位置参与接口核验。对于全部由私有可变字段组成的类，客户根据构造参数和已公开的观察重建逻辑布局，仍通过提供方的构造和方法访问对象。客户不能读写 `stored`，不能为 `current` 赋值，也不能在运行时直接返回 `current`。公开透明观察会公开相应的数学关系，不能用来保密其定义。当前不支持任意改变这些关系或构造参数的兼容替换。

正常返回值的后件也可用于证明新对象的初始状态。例如 `keep(x)` 保证 `result == x` 时，`Box<A>(keep(x))` 可据此证明初始内容等于 `x`。这只给出了这次调用返回值的性质。对象在堆中的位置仍由实际构造或已证明的分配条件取得。

只读调用可以保持由多个字段计算得到的观察。若 `size` 的取值器承诺 `#modifies {}`，客户可以据此证明另一属性 `limit = capacityOf(backing)` 保持。检查器先证明本次接收者的 `backing` 没有变化，再用等式逐项替换同一函数的参数。此推导无需展开 `capacityOf` 的定义。换用另一对象的字段，或放宽允许写入的位置，就需要额外证据。见[跨库的复合观察](../../src/toolchain/src/test/kotlin/lymc/toolchain/NominalObservationTest.kt)。

### 封闭类的具名不变式

在无继承、主构造参数全为私有可变字段的类中，`#invariant` 给需要维护的命题命名。省略可见性时仅声明类可见。定义可以引用字段或先前定义的逻辑属性。公开名称可以在客户的规格中使用。

```lym
public class PairCell(private var left: Nat, private var right: Nat) {
    public ghost val first: Nat = this.left
    public #invariant aligned { this.first == this.right }

    public fun reset(n: Nat): Unit #nothrow {
        this.left = n
        this.right = n
    }
}

public fun make(n: Nat): PairCell #nothrow #ensures { result.aligned } {
    val c = PairCell(n,n)
    val alias = c
    alias.reset(Nat.Succ(n))
    return c
}
```

构造的静态前提把初始化实参代入每条命题，包括私有命题。客户需要证明这些前提，不能调用未检查的原始分配操作。公开接口保留匿名的初始化条件，私有不变式的名字和方法恢复证明留在实现内。公开类的初始化前提只能依赖公开声明。初始化证据擦除，不生成额外的条件判断或字段。

对每条不变式 `P`，方法分别证明正常和语言异常出口的 `P(入口) → P(出口)`。`#nothrow` 的异常出口已由自己的证明排除。客户使用保持定理时仍需给出同一对象在相应入口的事实。例如上面的初始事实来自 `PairCell(n,n)`。凭一个普通形参的类型不能直接断言其当前状态。

可以分步修改接收者。上例在第一次写入后暂时失去同步，第二次写入后恢复。异常处理及 `finally` 也按清理后的真实出口检查。方法也可直接写入与 `this` 属于同一类且类型实参相同的对象形参。每次写入按实际接收者和所写字段确定受影响的条件。写入另一个对象前须先恢复当前条件。两个形参可能同址，依赖两者互不影响时要给出分离证据。每个涉及的对象分别承担正常和异常出口的保持义务。对其他形参生成的义务留在实现内，客户要使用它们时，方法应显式声明相应的后件，例如 `#ensures { old(other.aligned) -> other.aligned }`。

调用其他程序或回调前，必须证明受写入影响的条件已经在该程序点恢复，或证明调用的读写范围均与该条件依赖的位置分离。若 `aligned` 只依赖 `left` 和 `right`，则更新两者之间可以按约定读取同一对象上的独立计数字段。用公开逻辑属性命名位置时，按它观察的实际字段判断。读整个对象或其中任何一个待恢复字段仍须先恢复条件。[多对象写入和移走源码后的客户](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/NominalObservationJvmTest.kt)中，客户传入同一对象的别名和读取独立字段的回调。

证明使用此时的实际堆，后续写入无法补足更早缺失的前提。分支分别检查，异常处理器和清理还需考虑受保护区域中的写入。检查点用普通堆断言核验，当前需要相关调用带有终止证据。不同接收者、提前返回、异常漏修和绕过构造入口的重放见[不变式回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/NominalInvariantTest.kt)。

例如 `f: fun(x: PairCell): Nat #nothrow #terminating #reads {x} #modifies {x}` 只接触实参所在的入口对象。下面的更新可以在两次写入之间调用 `f`。去掉同址判断、改传 `this` 或允许读取 `this` 都会使证明失败。

```lym
public fun put(other: PairCell, n: Nat,
    f: fun(x: PairCell): Nat #nothrow #terminating #reads {x} #modifies {x}): Nat #nothrow {
    if (sameRef(this,other)) { return 0 }
    this.left = n
    val r = f(other)
    this.right = n
    return r
}
```

这段方法放在上述类体内。分离检查使用受检签名中的读、写两个上界和实际对象身份。若声明类型已排除同址，可以直接调用，例如只修改独立计数器的方法。经引用字段进一步选择目标时，不能仅凭根对象分离推断整个路径分离。保留写入值还须单独证明调用不能改写该位置。两个已分配对象若在同一堆的登记表中具有不同的实际类名，则由[登记描述唯一性](../../prelude/lym/program/semantics/ProjectionFrames.lymx)推出其地址不同。源代码里的类型别名、变量名或父类视图本身均不能提供这条证明。

### 公开逻辑属性与入口判定

若公开属性直接等于一个私有可变字段，且字段类型不依赖类的参数或宇宙变量，普通前提可以在需要判定时读取该值。例如以下方法在每次调用时按当前上界检查，别名写入后不能沿用旧的判定结果。

```lym
import lym.core.*
import lym.math.nat.order.*

public class Window(private var count: Size) {
    public ghost val length: Size = this.count
    public fun admit(i: Size): Size #nothrow
        #requires { valid: Lt(i.toNat, this.length.toNat) } = i
    public fun close(): Unit #nothrow { this.count = 0 }
}
```

在证明方法的堆后件时，入口观察值经等式与该接收者在入口堆上的投影联系起来。调用方必须为这次调用建立等式。运行时读取可以直接给出读值，静态证明还可以利用紧邻写入的回读定理。例如入口前提为 `c.current == n`，一次更新保证 `c.current == Nat.Succ(old(c.current))`，则更新后可推出 `c.current == Nat.Succ(n)`。若在调用前改写 `c`，旧证据本身无法证明新入口满足前提。

转发调用可复用同一接收者仍有效的入口观察，也可用刚读写的字段值。若能由这些值证明整组前提，带运行判定的调用也会省去重复读取和判定。只要有一项还需判定，就按声明的顺序执行入口协议。可能通过别名写入的操作会中断这种复用。

判定读取绑定到实际接收者、前提和观察顺序。它不能用于直接访问或写入字段。只公开 `ghost val doubled: Size = this.count + this.count` 不会授权读取私有输入 `count`。对没有运行时来源的观察须提供静态证据。JVM 将允许判定读取的槽位和类型纳入引用接口，复用提供方的原字段，客户没有对象的本地构造布局。

### 无度量循环后的观察

堆后件约束已经到达的出口。即使循环没有终止证明，也可以在循环之前保存字段值，在循环正常退出后用保存的值写回，并据此证明方法的后件。这个规则同样适用于调用内部带循环的方法。若调用的某项保证需要尚未取得的对象位置证据，证明者可以放弃该保证，直接对所有可能到达的出口继续证明。

例如先取 `val n = c.value`，经过可能写同一对象的循环，再执行 `c.value = Nat.Succ(n)`，可以得到 `c.value == Nat.Succ(old(c.value))`。改用 `Nat.Succ(c.value)` 时需要另证循环保持了字段值。原对象的位置仍有效，位置本身不蕴含字段值未变。`#terminating` 仍须证明循环或所调用的方法终止。

### 方法自身的类型参数

普通类的非虚方法可以声明独立的类型参数。给定 `Box<A: Type>` 和方法 `choose<B: Type>(fallback: B, f: fun(A): B #throws Exception, take: Bool): B #throws Exception`，当 `flags` 的类型是 `Box<Bool>` 时，`flags.choose<Nat>(0,{ b -> if (b) 7 else 1 },true)` 固定 `A = Bool`、`B = Nat`。点号调用从接收者推断类参数，显式类型实参只对应方法自身的参数。普通实参和预期结果能确定方法参数时可省略它们。不能重复传入接收者的类型参数，也不能在同一方法中重用类参数名。[类型推断、拒绝与执行](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/PartialIndexedStateJvmTest.kt)

## 普通类的父视图

### 构造和字段视图

`open class` 可作为唯一父类。父构造实参取自子类构造参数或字面量，并按父构造器的参数类型检查。对象具有一个分配地址。父类视图保留该地址，字段访问和修改使用声明类对应的位置。子类不得用主构造字段隐藏可见的继承字段。受检泛型类的父类型按实际类型实参实例化。

### 虚方法和绑定

虚槽须有具体工作体，并声明 `#nothrow`。虚槽采用普通位置形参，可声明 `#terminating`、受检前提和访问范围。覆写须保持受检形参与返回类型，并满足继承的终止保证及适用于公开槽的契约检查。抽象类及抽象槽、显式 `#receiverUniverse`、虚槽的 `#decreases` 和 `ghost` / `context` 形参不属于受检类的声明形式。

虚调用先按接收者的静态类型选择公开方法及其契约，再按实际对象选择执行的实现。在基类方法中写 `this.method(...)` 仍遵循这条规则。绑定方法保存当时的接收者，调用时才求值实参、建立本次调用的前提，并在同一个堆上执行。

下面是[泛型容器示例](../../examples/program-contracts/bound-slot/virtualcontainer/BoundSlot.lym)中 `run` 的片段。`Marked` 继承 `Slot<Nat>` 并覆写了 `store`。

```lym source=../../examples/program-contracts/bound-slot/virtualcontainer/BoundSlot.lym
    val active: Slot<Nat> = first
    val alias: Slot<Nat> = first
    val saved: fun(n: Nat): Stored<Nat,n> #nothrow = active.store
    val observed = saved(next)
```

`active` 和 `alias` 都指向 `first`。`saved(next)` 执行 `Marked.store`，递增 `first.uses` 并写入 `first.current`。通过 `alias.current` 读到的也是 `next`。

### 直接调用父类方法

在类方法中，`super.method(...)` 从声明当前方法的类的直接父类开始查找，使用找到的第一个可见方法的实现和契约。调用保留 `this` 的对象身份，对继承字段的写入可由原有别名观察。父类方法内部的 `this.method(...)` 仍按实际对象派发。

```lym
public open class Base(var value: Nat) {
    public open fun bump(): Nat #nothrow {
        this.value = Nat.Succ(this.value)
        return this.value
    }
}
public class Counter(start: Nat): Base(start) {
    public override fun bump(): Nat #nothrow = Nat.Succ(super.bump())
}
```

调用 `Counter(4).bump()` 时，`Base.bump` 把同一对象的 `value` 改为 5，覆写的方法返回 6。即使通过 `Base` 类型的引用调用，结果也相同。父类从单独发布的 JVM 库导入时，也可以这样调用。[多层覆写与父类前提回归](../../src/backend-jvm/src/integrationTest/kotlin/lymc/backend/jvm/SuperMethodJvmTest.kt)

`super.size` 按同一查找规则读取父类的计算属性。若取得的是数值，写成 `super.size()` 会报错。若取得的是函数，`super.transform(x)` 调用取得的函数。两种写法都保留当前对象的身份和取值器的契约。

类方法中的 `super` 仅用于直接调用父类方法和读取父类计算属性，不能单独作为值，也不能绑定普通方法 `super.method`。名义对象的 `as?` 动态下转不在支持范围内。见[虚方法的递归限制](08-effects-purity-termination.md#虚方法的递归限制)。

### 引用协议与身份

`ref interface` 可声明非泛型、无父协议的引用类型。其成员是公开纯全签名，方法无类型形参、默认体和契约。实现类须为非泛型，并提供对应的受检纯方法。类可选择一个直接引用协议或一个父类。转换到已核验的协议视图保留对象地址。经引用协议类型进行方法派发不受支持。

`sameRef(left, right)` 比较分配身份，两个位置实参从左到右各求值一次。可比较同一类的两个引用、存在父子关系的类引用，以及涉及引用协议视图的引用。比较对象身份无需比较字段的值。

## 定长数组

`Array<A, n>` 是长度为 `n` 的不可变数组，`MutableArray<A, n>` 表示堆上的定长数组。两者的长度索引均为 `Size`，都提供 `.size` 与 `.indices`。`Array.updated` 返回更新后的不可变数组，原数组保存原有值。 [索引接口](../stdlib/conditionals-and-indexing.md) · [数组槽位模型](08-effects-purity-termination.md#88-数组的槽位模型)
