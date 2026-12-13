# 日常语法的 checked elaboration

数字、lambda推断、列表与Pair、接收者、安全索引、UTF-16文本、有限for与词法共享通过同一checked前端处理。

## 数字与期望类型

十进制字面量在已知 `Nat` 位置转换为普通 `Zero` / `Succ` 构造项，在 `Int` 位置和无预期类型时使用已有整数 literal。等式先确定操作数类型，再按该类型解释两侧的数字。

`SourceLiteralInference` 为一组列表元素先收集普通表达式的已知类型，再沿列表和二元字面量的结构合并同位置约束，最后才赋予数字 `Int` 默认类型。空列表不提供元素类型，也不因出现较早而阻止后面的元素提供约束。推断类型不需要先生成一份完整构造值；实际元素在降低时逐个接受核心类型检查。没有信息的空列表和冲突类型仍拒绝。

普通调用在处理实参前先使用预期返回类型约束源码类型参数。例如 `fun answer(): Nat = keep(3)` 可以先确定泛型 `keep` 的元素类型，再检查数字实参。最终函数和契约仍经过普通核心检查。

## Lambda 参数

```lym
fun transform<A: Type, B: Type>(x: A, f: A -> B): B = f(x)
fun answer(): Nat = transform(true, { flag -> if (flag) 2 else 0 })
```

调用参数的已知函数类型提供 lambda 参数类型，并向函数体传递预期返回类型。显式参数注解仍接受核心类型检查。省略注解但缺少可确定的函数类型时，诊断要求提供类型信息。

若实参包含可推断的 lambda，而函数的结果参数尚未解出，elaboration 可用已翻译 lambda 的实际核心类型补充约束。未解 wildcard 仍须在声明提交前解决。

调用先收集已知实参与 lambda 参数标注的类型约束，再处理数字和列表的默认类型，因此后面的 `n: Nat` 标注也能决定前面 `[1, 2]` 的元素类型。嵌套调用按实际参数的期望类型检查；不先把同一个调用独立翻译一次再重做，以免提前丢失空列表的类型信息。完成参数后仍检查未解的类型与 universe wildcard；局部类型参数和 universe 参数不互相替代。

每处理一个实参，返回类型约束会按剩余参数重新实例化。这样接收者类型提供新信息后，返回的 `List<Pair<Nat, Bool>>` 就能继续确定 `zip([])` 的空右侧元素类型。

表达式模式由 `SourceExpressionElaborator` 管理，调用约束与隐式证据插入由 `SourceCallElaborator` 处理；声明和依赖匹配与 `CheckedSourceFrontend` 对接。`CheckedDailyLiteralsTest` 覆盖自然数与整数、泛型结果约束、返回不同类型的 lambda，以及缺失或错误类型阻止执行。

[聚合字面量回归](../../src/frontend/src/test/kotlin/lymc/elab/AggregateLiteralElaborationTest.kt)检查元素排列、嵌套空列表及积字段的共同类型约束，并拒绝完全无类型信息或元素类型不兼容的字面量。

## 集合与接收者

列表字面量按元素类型构造源码 `List`。空列表从预期类型取得元素类型，缺少信息时要求标注。`Pair` 是现有 `Pair` 的源码别名，二元字面量与解构使用其 checked 构造器和投影。

解析器识别函数第一组中的首个形参 `this: T`，为声明添加扩展标记。`value.member(args)` 按接收者类型、作用域和可见性寻找扩展，把 `value` 作为第一个实参。普通调用 `member(value, args)` 也能选中该声明。两种写法共用实参推断与前提检查。索引 `value[i]` 使用相同机制调用 `get`，要求真实边界证书。

同一接收者、同样实参数量的重载也按实参类型筛选。定型先比较接收者和已写实参产生的普通适用性，再为普通排序相同的候选收集省略的 `context` 实参。查找使用实例化后的槽类型和调用点可见的实际绑定。一个槽先比词法层，再比精确匹配和已核验父视图。重载层级取各槽使用的最外侧层。该层级相同时，全部精确匹配优先。缺少候选与最高优先级的歧义分别处理，后者会阻止用默认重载掩盖问题。 [调用和上下文重载](../language-reference/07-expressions-statements.md#76-调用)

效果表达式读取普通扩展 `val` 时，先求值接收者一次。可变名义字段由堆请求读取，其余情况沿用纯表达式的记录字段、名义稳定字段和扩展属性选择顺序。选中的扩展属性使用同一个已求值接收者进入普通全函数调用。 [属性读取](../language-reference/05-declarations.md#51-类型与值)

每次重载试探保存自身的类型约束及候选实参。唯一选中后才提交调用目标和有序求值的实参。沿用该目标的普通应用与父视图转换，按声明顺序传递已经选中的上下文值，随后核验同一调用的 `#requires`。逻辑、纯函数和效果程序使用同一选择规则。已发布签名提供槽的参数位置，后续阶段直接消费选中的目标和实参。

多文件模块中，导入类型包括其构造器和实际成员。外部扩展另行导入。`import lib.Box.pick as choose` 允许 `box.choose()` 和 `choose(box)`，只引入 `Box` 上的重载。`CheckedReceiverCallsTest` 实际编译运行同参量的 Bool/Nat 重载，并拒绝未导入成员、原别名和私有索引器。 [导入扩展](../language-reference/04-source-files-packages.md#导入扩展)

列表、文本、可选值及结果的方法从各自定义和算法所在的包导入。数学运算、反射定理和循环规格由调用方从各自包显式导入。`CheckedDailyProgramsTest` 还使用用户自定义的 `Container.read` 检查接收者机制的通用性。

值位置的比较按可见的运算符声明计算 `Bool`。声明检查要求 `==` 和顺序比较具有[反射证明](../language-reference/13-formal-declarations.md#比较运算符的反射证明)。在命题位置，`==` 直接表示核心等式。顺序比较先选定布尔运算符，再将实际参数代入其公开的后件证明，从 `Iff<result == true, P>` 取出 `P`，无需展开导入的函数体。契约、局部 `check` 和不变式中的普通布尔条件转换为与 `true` 的核心等式。

布尔短路组合复用 `if` 的检查规则，右侧可使用左侧分支的证据。证明索引前提时，先尝试局部事实和自反，再按透明结果的头匹配一个可见定理，并从局部事实证明它的命题前提。该搜索不递归调用自身，所有类型、universe 参数和证明均须解出，最终由 kernel 复核证书。`CheckedDailyProgramsTest` 覆盖无预期类型的局部比较、文本和字符相等、泛型判定、空输入短路，以及分支外、索引更新后和列表更新后拒绝复用旧边界事实。

## 文本与显示

字符串和字符字面量使用 `lym.core` 的 `String` 和 `Char`。字符字面量用相应的 `UInt16` 字面量构造 `Char`。字符串的构造器视图为 `List<Char>`，原生运算和宿主文本输入共用紧凑的 UTF-16 序列。索引保留代理对和独立代理码元的精确顺序。

导入日常接口的程序使用数字、列表、字符和文本的可读显示。`CheckedCoreProgram` 先计算正规形并验证入口与结果的等式证书，再按已注册的实际源码类型解码显示。该适配负责显示与宿主编码，文本运算及其通用规律由 [checked 文本库](../stdlib/checked-text.md) 提供。未注册日常显示的归纳数据使用构造器形式。

积值显示为 `(first, second)`，列表与积中的文本加引号，正确配对的代理码元显示为原字符，单独代理码元保留转义。字符编码回归包含 26519、55357、65535 及源码编码上界 65536；每个入口的结果等式证书都在显示解码之前检查。
定宽整数和 `Float64` 的普通调用仍通过 checked 核心项传值。原生运算从字面量取出 JVM 基本类型载荷，直接计算并包装结果。资源验收测量完整运行。 [内核原生规则](../kernel-rule-spec.md#3-conversion-and-assignability)

## 日常 API 的运行回归

实例见 [安全索引](../../tests/fixtures/language/daily-safe-index.lym) 与 [完整程序](proved-programs.md)。

```lym
public fun main(): String
    #ensures { result == "a||b" }
= " a,,b ".trim().split(',').map { part -> part.trim() }.joinToString("|")
```

集合入口覆盖返回另一种元素类型的 map、filter / find / contains、any / all / count、sum / fold、截取与删除、zip、带索引视图、嵌套列表、Pair 和解构。高 universe 入口在 `List<Type 0>` 上复用 map、zip、withIndex，再返回可执行数据；类型本身仍不是可显示的运行载荷。`CheckedDailyProgramsTest` 逐项检查入口的 checked definition 证据和运行结果的等式证书，并拒绝错误切片证据及错误回调参数类型。

边界入口分别截取高代理码元、低代理码元和以低代理码元开头的后缀，回归直接比对 UTF-16 码元，确认切片不会替换或合并它们。普通调用的 `start > end` 与 `end > length` 都必须在真实 substring 前提上失败，测试同时检查失败义务和相应诊断。`Option.none` 的 `map` 和 `flatMap` 结果直接检查为空构造值。`getOrElse` 的回归分别检查返回值与回调次数。`Some` 和 `Ok` 跳过回调，`None` 和 `Err` 各调用一次，后者传入实际错误值。

直接边界入口还覆盖换行与单独代理码元的字符转文本、四种值相等的假分支、空文本与汉字及 emoji 的码元长度、两个空判断的真假分支、空切片、截取和删除的零值及长度端点、空模式和未命中查询、可选字符访问。集合入口覆盖空与非空查询、可选与缺省访问、未命中的 contains / any / count、空聚合、截取和删除边界、右侧为空的 zip、空索引视图，以及高 universe Pair 投影；自然数比较包含 `<=` / `>=` 的真、假和相等端点。每个入口都比对实际结果并复核求值等式证书。
