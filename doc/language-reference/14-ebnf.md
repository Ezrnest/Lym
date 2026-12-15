# 14. 表层语法骨架

下列 EBNF 描述常用源码形式及子句顺序。双引号内是源码拼写，`|` 表示选择，`?`、`*`、`+` 分别表示可选、零次或多次、一次或多次。`Ident`、`Number`、`StringLiteral` 分别表示标识符、十进制整数记号和字符串字面量，见[词法约定](03-lexical-conventions.md)。

[文件与顶层声明](#文件与顶层声明) · [数据、类与接口](#数据类与接口) · [函数与规格](#函数与规格) · [类型与形参](#类型与形参) · [调用与证据](#调用与证据) · [语句与循环](#语句与循环) · [模式与分支](#模式与分支) · [证明块](#证明块)

`Type`、`Expression` 等只展开与当前规则相关的形式。各章规定类型、作用域、证明义务和允许的组合。能按语法解析的结构还须满足[当前工具链的检查限制](capabilities.md)。例如，规格列表可含多个子句，仍须排除重复声明与冲突的保证。

## 文件与顶层声明

```text
Program       ::= PackageDecl? ImportDecl* UniverseDecl* Declaration*
QualifiedName ::= Ident ("." Ident)*
PackageDecl   ::= "trusted"? "package" QualifiedName
ImportDecl    ::= "public"? "import" QualifiedName ("." "*")? ("as" Ident)?
UniverseDecl  ::= "universe" Ident ("," Ident)* ";"?
Declaration   ::= MutualGroup | MutualInductives | NativeBinding | QuotientPrimitive
                | CoercionAnnotation "public" ExtensionVal
                | FunAnnotation* Visibility? FunDecl
                | "public" "instance" "fun" Ident TypeParams? Params ":" Type FunctionSpec* FunctionBody
                | Visibility? (TypeAlias | TopVal | ClassDecl | InductiveDecl
                            | InterfaceDecl | ObjectDecl | ProofDecl | RuleGroup | AxiomDecl)
Visibility    ::= "public" | "internal" | "private"
TypeAlias     ::= "type" Ident TypeParams? Params? "=" Type ";"?
TopVal        ::= "val" Ident (":" Type)? Transparent? "=" Expression | ExtensionVal
ExtensionVal  ::= "val" Ident TypeParams? "(" Receiver ")" ":" Type Transparent? "=" Expression
ProofDecl     ::= "theorem" QualifiedName TypeParams? Params? ":" Expression ProofBody
RuleGroup     ::= "rulegroup" Ident "{" QualifiedName ("," QualifiedName)* ","? "}"
AxiomDecl     ::= "axiom" QualifiedName TypeParams? Params ":" Expression
NativeBinding ::= "native" Ident "for" QualifiedName "using" "jvm"
                  StringLiteral StringLiteral StringLiteral "assumes" Ident ";"?
```

顶层的 `public instance fun` 声明一个[实例构造函数](13-formal-declarations.md#实例构造函数)。它只有一个普通的 `context` 值形参，来源须为同包定义的公开记录。`instance` 在此位置作为修饰词，普通标识符仍可以使用这个名字。

类型别名可以单独或同时声明泛型参数和值参数，如 `type Endo<A> = A -> A`、`type At<A>(x: A) = Endo<A>`。顶层 `val` 只有在声明[扩展属性](05-declarations.md#扩展属性)时才可带泛型参数，且此时必须显式标注结果类型。

公理和原生绑定要求显式 `trusted package`。原生绑定的三个字符串依次指定 JAR 相对路径、小写 SHA-256 和 `Class#method` 入口。普通源码及证明引用参考函数。 [包与导入](04-source-files-packages.md#42-包与导入) · [原生绑定与目标公理集](../implementation/native-execution.md)

### 声明注解

```text
FunAnnotation ::= "@" "tactic" | DecisionAnnotation | "@" "intrinsic" "(" StringLiteral ")"
DecisionAnnotation ::= "@" "decisionFor" "(" QualifiedName ")"
QuotientPrimitive ::= "@" "primitive" "(" "\"quotient\"" ")"
                      Visibility? "type" Ident Params ":" Type
CoercionAnnotation ::= "@" "coercion" "(" CoercionRole ("," CoercionRole)* ")"
CoercionRole  ::= "type" | "call" | "value"
```

| 注解 | 适用位置与约束 |
| --- | --- |
| [`@tactic`](11-proof-language.md#115-自定义-tactic) | 无接收者、显式声明结果类型的顶层全函数。 |
| [`@decisionFor(P)`](10-contracts.md#命题判定) | 顶层全函数写命题的声明名，普通接口的[判定方法](13-formal-declarations.md#关系运算符与判定)写关系的成员名。 |
| [`@coercion`](16-elaboration.md#1621-隐式参数与受控转换) | 源类型定义模块的公开归纳记录字段或只读扩展属性。可列出多个角色。 |
| [`@intrinsic`](../implementation/native-execution.md#内置数组表示) | 工具链随附的 Prelude 中与受检参考定义对应的内置操作。 |
| [`@primitive("quotient")`](06-types-and-propositions.md#610-通用商类型) | 仅限 Prelude 的普通包。内核核验商类型族的签名，生成引入和消去规则。 |

## 数据、类与接口

```text
InductiveDecl ::= "inductive" "class" Ident TypeParams?
                  (InductiveFields (":" Type)? | (":" Type)? "{" InductiveCase* "}")
InductiveCase ::= Visibility? "case" Ident TypeParams? InductiveFields? ":" Type (";" | ",")?
MutualInductives ::= "mutual" "{" MutualFamily MutualFamily+ "}"
MutualFamily  ::= Visibility? "inductive" "class" Ident TypeParams? (":" Type)? "{" InductiveCase* "}" ";"?
InductiveFields ::= "(" InductiveField ("," InductiveField)* ","? ")"
InductiveField ::= CoercionAnnotation? Visibility? "ghost"? Ident ":" Type
ClassDecl     ::= "open"? "class" Ident TypeParams? "(" (ClassParameter ("," ClassParameter)* ","?)? ")"
                  (":" Type ("(" Arguments? ")")?)? ("{" (ClassMethod | ComputedProperty)* "}")?
ClassParameter ::= (Visibility? ("ghost"? "val" | "var"))? Ident ":" Type
ComputedProperty ::= Visibility? "val" Ident ":" Type "get" "(" ")" FunctionSpec* ("=" Expression | Block)
ClassMethod   ::= ("public" | "internal")? ("open" "override"? | "override")?
                  "fun" Ident TypeParams? Params+ (":" Type)? FunctionSpec* FunctionBody
InterfaceDecl ::= "interface" Ident InterfaceParams? "{" InterfaceMember+ "}"
                | "interface" Ident InterfaceParams? ":" Parents ("{" InterfaceMember* "}")?
                | "ref" "interface" Ident "{" InterfaceMember+ "}"
InterfaceParams ::= "<" InterfaceParam ("," InterfaceParam)* ">"
InterfaceParam  ::= "out"? TypeParam
Parents       ::= Type | NamedParent ("," NamedParent)*
NamedParent   ::= Type "as" Ident
MemberDecision ::= "@" "decisionFor" "(" Ident ")"
InterfaceMember ::= Visibility? ((OperatorSpec | MemberDecision)? "fun" Ident TypeParams? Params ":" Type
                    | ValueField | "theorem" Ident TypeParams? Params? ":" Expression ProofBody?
                    | ("instance" | OperatorSpec | MemberDecision)? "fun" Ident TypeParams? Params (":" Type)? FunctionSpec* FunctionBody
                    | "instance"? "val" Ident ":" Type "=" Expression)
ValueField    ::= "context"? "val" Ident ":" Type
ObjectDecl    ::= "object" Ident ":" Type "{" (Visibility? (FunDecl | ValueField "=" Expression | ProofDecl))* "}"
```

类名后的构造参数只有写出 `val` 或 `var` 才形成字段。冒号后带实参列表的是父类构造调用，只接受位置实参。普通接口有多个父记录时，每个父记录都须用 `as` 命名。引用协议不接受父记录、值字段、泛型方法或定理成员。 [类与父视图](09-state-heap-snapshots.md#普通类的父视图) · [接口与对象](13-formal-declarations.md#1382-formal-interface-与-formal-object)

## 函数与规格

```text
FunDecl       ::= ("ghost" | OperatorSpec)* "fun" Ident TypeParams?
                  (Params+ | ExtensionParams Params*) (":" Type)? FunctionSpec* FunctionBody
ExtensionParams ::= "(" Receiver ("," Param)* ")"
Receiver      ::= "this" ":" Type
FunctionBody  ::= "=" Expression | Block | ProofBody
MutualGroup   ::= "mutual" "{" (Visibility? FunDecl ";"?)+ "}"
OperatorSpec  ::= "operator" "(" BuiltinSymbol ("," Fixity)? ")"
                | "operator" "(" CustomSymbol "," Fixity "," Number ")"
BuiltinSymbol ::= StringLiteral
CustomSymbol  ::= StringLiteral
Fixity        ::= "prefix" | "postfix" | "infix" | "infixl" | "infixr"
FunctionSpec  ::= Guarantee | Contract | Decreases | WellFoundedDecreases | Transparent
Transparent   ::= "#" "transparent"
Guarantee     ::= "#" ("pure" | "terminating" | "total" | "nothrow" ProofBody?)
                | ThrowsClause | Footprint | NoEscape
NoEscape      ::= "#" "noescape" "(" Ident ")"
ThrowsClause  ::= "#" "throws" (Type | "{" Type ("," Type)* ","? "}")
Footprint     ::= "#" ("reads" | "modifies") ("*" | "{" (FootprintPlace ("," FootprintPlace)*)? "}")
FootprintPlace ::= (QualifiedName | QualifiedName TypeArgs? "(" QualifiedName ")") ("[" IndexBound ("..<" IndexBound)? "]")?
IndexBound    ::= Number | QualifiedName
Contract      ::= Requires | NamedContract ProofBody?
                | "#" "ensures" "throws"? "{" Expression "}" ProofBody?
NamedContract ::= "#" "satisfies" "(" Expression ")"
                | "#" QualifiedName UniverseArgs? TypeArgs? "(" CallArguments? ")"
Requires      ::= "#" "requires" ("static" Precondition | Precondition ("else" "throw" Expression)?)
Precondition  ::= "{" (Ident ":")? Expression "}"
Decreases     ::= "#" "decreases" "{" Expression "}"
WellFoundedDecreases ::= "#" "decreases" "(" Ident "," Expression "," Expression ")"
```

类的[只读计算属性](09-state-heap-snapshots.md#只读计算属性)在 `get()` 后写规格。取值器不接受写入权限。

顶层函数须有可检查的定义体，缺省返回类型为 `Unit`。`ghost` 函数修饰符用于顶层声明。`#transparent` 控制定义能否跨文件展开。 [编译期函数](18-erasure-semantics.md#ghost-fun) · [可见性与展开](04-source-files-packages.md#43-可见性) · [运算符优先级与结合性](07-expressions-statements.md#运算符优先级与结合性)

`BuiltinSymbol` 指拼写与元数匹配内置运算的字符串，例如二元幂 `"^"`。`CustomSymbol` 可使用[复合符号](03-lexical-conventions.md#复合符号)或[单词](03-lexical-conventions.md#单词运算符)。例如 `"**"`、`"⊗⊗"`、`"gcd"`。后缀只允许符号。中缀 `"@"` 在使用时须满足同行和空白要求。具体约束见[运算符声明](05-declarations.md#运算符声明)。

泛型参数写在函数名之后。扩展函数的接收者 `this: T` 只能位于第一组值参数的首位，不能带 `ghost` 或 `context`。类方法的接收者由类提供。 [泛型与接收者](05-declarations.md#泛型与接收者)

`#requires { P }` 声明一个条件，`#requires { h: P }` 还把证据命名为 `h`。两种写法都可在花括号前加 `static`。普通前提可在花括号后指定 `else throw`。[前提检查](10-contracts.md#101-requires)

每组值参数对应一次应用。返回类型和尾部契约写在最后一组之后。普通分组全函数在 `.lym` 中可同时声明 `#requires` 和 `#requires static`，在 `.lymx` 中只接受 `#requires static`。[分组程序函数](10-contracts.md#分组程序函数的契约)也可声明这两种前提。 [参数分组](05-declarations.md#参数分组) · [工具链限制](capabilities.md#函数状态与契约)

每个函数至多一条 `#decreases`。带关系的形式用于普通无抛出顶层函数的直接自调用。`mutual` 组内的函数须采用同一阶段并显式声明结果类型。承诺终止的组要求各成员都声明自然数度量。 [递归与终止](08-effects-purity-termination.md#81-结构递归) · [函数契约](10-contracts.md)

## 类型与形参

```text
Type          ::= QualifiedName | Sort | Application | FunctionType
                | CallableType | Equality | TypeLambda | "(" Type ")"
Application   ::= QualifiedName UniverseArgs? (TypeArgs | TypeArgs? "(" CallArguments? ")")
Sort          ::= "Prop" | "Type" Level? | "Sort" Level
Level         ::= LevelAtom ("+" "1")*
LevelAtom     ::= Number | Ident | "(" Level ")"
                | "max" "(" Level "," Level ")" | "imax" "(" Level "," Level ")"
FunctionType  ::= Type "->" Type | ArrowGroup "->" Type
ArrowGroup    ::= "(" CallableParam ("," CallableParam)* ")"
CallableType  ::= "fun" CallableGroup+ ":" Type CallableSpec*
CallableGroup ::= "(" (CallableParam ("," CallableParam)*)? ")"
CallableParam ::= "ghost"? (Ident ":")? Type
CallableSpec  ::= "#" ("pure" | "terminating" | "total" | "nothrow") | ThrowsClause | Footprint | NoEscape
                | Requires | NamedContract
                | "#" "ensures" "throws"? "{" Expression "}"
TypeParams    ::= "<" TypeParam ("," TypeParam)* ">"
TypeParam     ::= Ident (":" Type)?
Params        ::= "(" (Param ("," Param)*)? ")"
Param         ::= ("ghost" "context"? | "context" "ghost"?)? Ident ":" Type
```

泛型参数省略标注时默认为 `Type`，例如 `<A>` 等同于 `<A: Type>`。层级在文件开头声明。未解的类型或层级参数必须在提交声明前解决。

类型位置可以成组引入具名或匿名参数，命题表达式逐层引入单个参数。全函数类型的每组形参须非空。`(A, B) -> C` 与 `fun(A, B): C #total` 都要求一次传入两个实参。`A -> B -> C` 与 `fun(A)(B): C #total` 都要求分两次调用。 [全函数与参数分组](06-types-and-propositions.md#全函数与参数分组)

类型中的前缀、中缀和后缀运算与值、契约和证明中的运算共用[优先级与结合性](07-expressions-statements.md#运算符优先级与结合性)。例如 `!a == b` 始终解析为 `!(a == b)`。分组确定后，再按预期类型和操作数检查运算。

程序回调类型可省略异常声明，也可写 `#nothrow` 或 `#throws`。连续多组形参共用一个结果类型时，末尾的异常上界只约束最后一组。返回带规格的函数时，用括号界定各层的规格。以 `fun make(): (fun(): Nat #throws Missing) #nothrow` 为例，`#nothrow` 属于 `make`，`#throws Missing` 属于返回的函数。

可调用类型的语法包含 `#requires`、`#ensures` 和[自定义值契约](10-contracts.md#自定义值契约)，不包括证明块。检查器对 [`#total` 回调类型](10-contracts.md#全函数回调的静态前提与后件)接受静态前提和多条正常后件。程序回调类型可以声明[静态前提](10-contracts.md#程序回调的静态前提)和[可执行前提](10-contracts.md#程序回调的运行判定)、[正常后件](10-contracts.md#程序回调的正常后件)以及允许抛出时的[异常后件](10-contracts.md#程序回调的异常后件)。其他限制见[回调签名与异常上界](08-effects-purity-termination.md#回调签名与异常上界)。 [函数类型](06-types-and-propositions.md#64-函数类型) · [异常规则](08-effects-purity-termination.md#83-错误类型与调用)

## 调用与证据

表达式包括名字、字面量、列表、二元组、字段、下标、半开范围、运算、调用、lambda、块、条件、匹配、异常、`check` 和 `withContext` 等形式。运算分组见[表达式与语句](07-expressions-statements.md)。

```text
Call          ::= Callee CallSuffix+
CallSuffix    ::= "(" CallArguments? ")" Using? Gives?
                | ("(" Arguments? ")")? Lambda Using? Gives?
Callee        ::= Expression UniverseArgs? TypeArgs?
UniverseArgs  ::= "." "{" Level ("," Level)* "}"
TypeArgs      ::= "<" Type ("," Type)* ">"
Arguments     ::= Expression ("," Expression)*
CallArguments ::= Arguments ("," NamedArguments)? | NamedArguments
NamedArguments ::= ArgumentLabel "=" Expression ("," ArgumentLabel "=" Expression)*
ArgumentLabel ::= Ident | "super"
Lambda        ::= "{" (LambdaParams? | "(" LambdaParams? ")") "->" BlockContents "}"
LambdaParams  ::= LambdaParam ("," LambdaParam)*
LambdaParam   ::= "ghost"? Ident (":" Type)?
Using         ::= "using" "(" (Expression | NamedArguments) ")"
Gives         ::= "gives" "(" Ident (":" Expression)? ")"
Check         ::= "check" "{" Expression "}" ProofBody?
WithContext   ::= "withContext" "(" ContextEntry ("," ContextEntry)* ")" Block
ContextEntry  ::= (Ident "=")? Expression
                | ("instance" | "coercion" | "typeCoercion" | "functionCoercion") QualifiedName
```

显式实例化按层级、类型、值实参的顺序书写，例如 `f.{u}<A>(x)`。连续应用从左到右结合，`f(x)(y, z)` 的第二组作用于 `f(x)` 的返回值。位置实参在具名实参之前，每个标签至多出现一次。构造接口记录时可用 `super = base` 指定未命名的父记录。全用位置实参时，最后一个 lambda 可写在括号外。类型索引和命题中的值调用沿用这套实参语法。 [分组调用](07-expressions-statements.md#分组调用) · [上下文](13-formal-declarations.md#1383-withcontext-scope)

带前提或正常后置条件的分组程序函数只接受位置实参，`using` 只能跟在最后一组之后，暂不支持 `gives`。部分应用可在完整的一组后结束。作为回调传递或返回时，剩余各组须符合[目标回调类型](10-contracts.md#部分应用作为程序回调)。

`using` 提供前提证据，`gives` 命名正常返回后取得的证据。各子句至多出现一次，关键字须与前一部分的结束记号同一行。两者同时出现时，顺序为 `f(x) using (valid = h) gives (ok)`。无名写法 `using (h)` 要求恰有一条前提。 [前提](10-contracts.md#101-requires) · [后置条件](10-contracts.md#102-ensures)

## 语句与循环

```text
Block         ::= "{" BlockContents "}"
BlockContents ::= (Statement ";"?)* Expression?
Statement     ::= Val | Var | Assignment | Return | "break" | "continue"
                | LocalFun | "mutual" "{" (LocalFun ";"?)+ "}"
                | While | For | "ghost" Block | Expression
LocalFun      ::= "fun" Ident TypeParams? Params+ (":" Type)? FunctionSpec* ("=" Expression | Block)
Val           ::= "ghost"? "val" Ident (":" Type)? "=" Expression
                | "ghost"? "val" "(" Ident "," Ident ")" "=" Expression
                | "val" QualifiedName "(" (FieldPattern ("," FieldPattern)*)? ")" "=" Expression
Var           ::= "ghost"? "var" Ident (":" Type)? "=" Expression
Assignment    ::= (Ident | Field | Index) "=" Expression
Return        ::= "return" Expression?
While         ::= "while" "(" Expression ")" (LoopClause | Decreases)* LoopBody
For           ::= "for" "(" FieldPattern "in" Expression ")" Progress? Yield? Done? LoopClause* LoopBody
Progress      ::= "progress" "(" Binding "," Binding ")"
Yield         ::= "yield" "(" Binding "," Binding ")"
Done          ::= "done" "(" Binding ")"
Binding       ::= Ident | "_"
LoopClause    ::= Invariant | Exits
LoopBody      ::= Block | Statement
Invariant     ::= "#" "invariant" "{" Expression "}"
Exits         ::= "#" "exits" "{" Expression "}" ProofBody?
```

块末尾未加分号的表达式给出块的值。局部函数不写可见性修饰符。`check { P }` 是表达式，结果可用 `val h = check { P }` 绑定。作为独立语句时，它在当前路径上留下匿名事实。 [块表达式](07-expressions-statements.md#72-块表达式) · [局部函数](08-effects-purity-termination.md#85-普通计算与局部函数) · [局部证明](12-flow-proof-primitives.md#121-局部-check)

`for` 的三个可选子句按 `progress`、`yield`、`done` 的顺序写在循环规格之前。它们分别绑定交付数与当前位置、下一位置与本次交付的证据、自然耗尽的证据。`_` 省略对应绑定。`done` 的证据不能用于 `break` 出口。 [有限遍历](07-expressions-statements.md#79-有限-for-与解构)

两种循环都可声明多条 `#invariant` 和 `#exits`。只有 `while` 可声明一条自然数度量形式的 `#decreases`。`break` 和 `continue` 须位于循环内。 [循环义务](10-contracts.md#105-循环)

## 模式与分支

```text
If            ::= "if" "(" Expression ")" Expression ("else" Expression)?
ValueWhen     ::= "when" "(" Expression ")" WhenMotive? "{" (ValueBranch | CaseSeparator)* "}"
WhenMotive    ::= "motive" "(" Ident ("," Ident)* ")" "{" Type "}"
ValueBranch   ::= "case" Pattern ("|" Pattern)* ("if" Expression)? "=>" Expression
Pattern       ::= "_" | Constructor | Ident ":" ("_" | Constructor)
Constructor   ::= QualifiedName | ConstructorPattern
ConstructorPattern ::= QualifiedName "(" (FieldPattern ("," FieldPattern)*)? ")"
                     | "(" FieldPattern "," FieldPattern ")"
FieldPattern  ::= Binding | ConstructorPattern | Ident ":" ("_" | Constructor)
                | "true" | "false" | "unit"
CaseSeparator ::= "," | ";"
Throw         ::= "throw" Expression
Try           ::= "try" Block (Catch ("finally" Block)? | "finally" Block)
Catch         ::= "catch" "{" CaseSeparator* Handler (CaseSeparator* Handler)* CaseSeparator* "}"
Handler       ::= "case" (Pattern | Ident ":" NominalType) "=>" Expression
```

在 `case` 的最外层，裸名表示构造子。在构造子字段或 `for` 的元素模式中，普通裸名引入绑定，零参数构造子需要括号，例如 `List.nil()`。`true`、`false` 和 `unit` 仍表示相应构造子。 [嵌套模式](13-formal-declarations.md#1361-嵌套构造子模式)

值匹配的分支可列出备选模式并附加守卫。`catch` 和证明分支不接受这两种写法。异常处理器可用 `case e: E => ...` 绑定指定类型的异常。 [模式与覆盖](13-formal-declarations.md#1362-覆盖与分支次序) · [异常处理](07-expressions-statements.md#712-throw-与-trycatch)

## 证明块

```text
ProofBody     ::= "by" ProofBlock
ProofBlock    ::= "proof" ProofSteps
ProofSteps    ::= "{" (ProofStep | CaseSeparator)* "}"
ProofStep     ::= "@" ProofActionName "(" Arguments? ")" ProofSteps?
                | "@" "induct" "(" Expression ")" InductionCases
                | "when" "(" Expression ")" ProofCases
ProofActionName ::= QualifiedName UniverseArgs? TypeArgs?
ProofCases    ::= "{" (ProofCase | CaseSeparator)* "}"
InductionCases ::= "{" (InductionCase | CaseSeparator)* "}"
ProofCase     ::= "case" Pattern "=>" ProofBranchBody
InductionCase ::= "case" Pattern ("with" InductionHypothesis ("," InductionHypothesis)*)? "=>" ProofBranchBody
InductionHypothesis ::= Ident (":" Expression)?
ProofBranchBody ::= ProofStep | ProofSteps | ProofBlock
```

语法上只有自定义策略名可带显式层级和类型实参。实参的推断和使用见[自定义策略](11-proof-language.md#115-自定义-tactic)。内置动作的参数按动作解释，例如 `@intro` 可接收模式。`with` 在 `@induct` 的分支中引入归纳假设。 [证明动作](11-proof-language.md) · [归纳与分情况](11-proof-language.md#113-归纳与分情况)
