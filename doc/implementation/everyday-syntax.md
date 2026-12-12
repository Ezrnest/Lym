# 日常集合与遍历语法

Parser 将列表字面量、字符、二元积、索引和半开范围分别表示为 `ListLiteral`、`CharLiteral`、`PairLiteral`、`Index` 和 `Range`。每个节点保留用户表达式的完整 span，elaboration 可以据此定位索引、类型与边界义务。

```lym
val xs: List<Nat> = [3, 1, 2]
val ys = xs.map { x -> x + 1 }
val pair = ("Lym", ys[0])
val (name, value) = pair
for (x in xs) progress (_, i) {
    check { x == xs[i] }
}
```

上例说明语法形态，实际支持范围见 [语言范围](../language-reference/capabilities.md)。省略的 lambda 参数类型保留为 `TypeAst.Hole`，供预期函数类型约束求解。尾随 lambda 与显式实参共同组成普通调用，lambda 内可包含局部绑定和末尾结果表达式。

解析器从 `fun method<A>(this: List<A>, ...)` 的第一组首参识别接收者，保留 `this` 参数并添加 `EXTENSION` 标记。`FunDecl.extensionMemberName` 保存用户的成员名，内部 `name` 为 `List.method$overload<签名摘要>`。摘要由类型参数约束、接收者和实参类型以及 ghost/context 标记生成，忽略局部参数命名、返回类型和函数体。因此相同成员可以按参数数量或类型重载，单靠返回类型不能区分重载。 [调用和上下文重载](../language-reference/07-expressions-statements.md#76-调用)

`import lib.pick` 按名称选择整个函数重载集，`import lib.Box.pick as choose` 只带入接收者为 `Box` 的重载。别名同时适用于 `box.choose()` 和 `choose(box)`。包别名保持成员的末段拼写。名字解析器将点调用的可见候选的完整内部名字写入 `Expr.Field.extensionCandidates`。空集合表示当前模块没有可见扩展，`null` 留给没有模块作用域的独立定型。实际调用还须依据接收者、实参数量和类型选择唯一声明，不能绕过 public/internal/private 边界。

`for` 的 AST 保存元素模式、普通 `.traversal()` 调用、进度与证据绑定、不变式和循环体。接收者调用在外层作用域解析。元素模式在循环体绑定，进度在不变式和循环体绑定。自然完成的证明可以使用最终进度和完成证据。二元 `val` 解构先解析右侧表达式，再将绑定加入后续块的作用域，`_` 表示丢弃该项。

递归检查遍历所有新增表达式、循环源、不变式和循环体。新循环绑定及解构绑定遮蔽外层同名项时，原来关于结构下降的名字信息一并退出，避免把新值误当作已知更小的构造器字段。所有构造进入同一 checked 路径。

字符字面量接受一个 UTF-16 码元，包括 `\uXXXX` 和单独代理码元。空字符、多个码元、错误转义和未闭合引号均产生词法诊断；后缀为单引号的定理标识符继续作为一个标识符读取。`..<` 保持为一个符号，比较式的 `<` 不跨语句寻找后续 `>`。

定向验证入口包括 `LexerParserTest`、`EverydaySyntaxParserTest`、`EverydaySyntaxTraversalTest` 和 `SourceReceiverResolutionTest`。[声明语法测试](../../src/frontend/src/test/kotlin/lymc/elab/GenericDeclarationSyntaxTest.kt)覆盖泛型、接收者与类型别名。[扩展调用测试](../../src/toolchain/src/test/kotlin/lymc/cli/check/ExplicitReceiverTest.kt)核对普通调用与点调用选中的声明、具名实参、重载和跨库别名。遍历测试覆盖循环及解构的词法范围、嵌套表达式中的递归调用、循环不变式中的调用、遮蔽后的下降证据及错误前提的拒绝。
