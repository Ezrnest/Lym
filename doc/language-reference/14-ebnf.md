# 14. 表层语法骨架

下列 EBNF 描述源码的语法结构。`RuleGroup` 目前仅可解析，其使用范围见[顶层声明](13-formal-declarations.md#132-顶层声明总览)。依赖类型、作用域、证明及契约的静态约束由各章规定。重复子句和相互冲突的保证按对应的契约规则检查。 [函数契约](10-contracts.md)

```text
Program       ::= PackageDecl? ImportDecl* UniverseDecl* Declaration*
PackageDecl   ::= "trusted"? "package" QualifiedName
ImportDecl    ::= "public"? "import" QualifiedName (".*")? ("as" Ident)?
UniverseDecl  ::= "universe" Ident ("," Ident)*
Declaration   ::= MutualGroup | MutualInductives | NativeBinding | "@" "tactic" Visibility? FunDecl
                | "@" "intrinsic" "(" StringLiteral ")" Visibility? FunDecl
                | QuotientPrimitive
                | CoercionAnnotation "public" ExtensionVal
                | Visibility? (TypeAlias | TopVal | FunDecl | ClassDecl | InductiveDecl
                            | InterfaceDecl | ObjectDecl | ProofDecl | RuleGroup | AxiomDecl)
MutualGroup   ::= "mutual" "{" (Visibility? FunDecl ";"?)+ "}"
MutualInductives ::= "mutual" "{" MutualFamily MutualFamily+ "}"
MutualFamily  ::= Visibility? "inductive" "class" Ident TypeParams? (":" Type)? "{" InductiveCase* "}" ";"?
Visibility    ::= "public" | "internal" | "private"
TypeAlias     ::= "type" Ident Params? "=" Type
QuotientPrimitive ::= "@" "primitive" "(" "\"quotient\"" ")"
                      Visibility? "type" Ident Params ":" Type
TopVal        ::= "val" Ident (":" Type)? "=" Expression | ExtensionVal
ExtensionVal  ::= "val" TypeParams? Receiver Ident ":" Type "=" Expression
CoercionAnnotation ::= "@" "coercion" "(" CoercionRole ("," CoercionRole)* ")"
CoercionRole  ::= "type" | "call" | "value"
InductiveDecl ::= "inductive" "class" Ident TypeParams?
                  (InductiveFields (":" Type)? | (":" Type)? "{" InductiveCase* "}")
InductiveCase ::= Visibility? "case" Ident TypeParams? InductiveFields? ":" Type (";" | ",")?
InductiveFields ::= "(" InductiveField ("," InductiveField)* ","? ")"
InductiveField ::= CoercionAnnotation? Visibility? "ghost"? Ident ":" Type
FunDecl       ::= ("ghost" | OperatorSpec)* "fun" TypeParams? Receiver? Ident Params (":" Type)?
                  (Guarantee | Contract | Decreases | WellFoundedDecreases)*
                  ("=" Expression | Block | ProofBody)
ClassDecl     ::= "open"? "class" Ident TypeParams? "(" (ClassParameter ("," ClassParameter)* ","?)? ")"
                  (":" Type ("(" CallArguments? ")")?)? ("{" ClassMethod* "}")?
ClassParameter ::= (Visibility? ("val" | "var"))? Ident ":" Type
ClassMethod   ::= Visibility? ("open" "override"? | "override")? FunDecl
InterfaceDecl ::= ("interface" Ident TypeParams? (":" Type)? | "ref" "interface" Ident)
                  "{" InterfaceMember* "}"
InterfaceMember ::= Visibility? ("fun" Ident TypeParams? Params ":" Type
                    | ContextField | "theorem" Ident TypeParams? Params ":" Expression)
ContextField  ::= "context" "val" Ident ":" Type
ObjectDecl    ::= "object" Ident ":" Type "{" (Visibility? (FunDecl | ContextField "=" Expression | ProofDecl))* "}"
WellFoundedDecreases ::= "#" "decreases" "(" Ident "," Expression "," Expression ")"
OperatorSpec  ::= "operator" "(" StringLiteral "," Fixity ("," Number)? ")"
Fixity        ::= "prefix" | "infix" | "infixl" | "infixr"
Guarantee     ::= "#" ("pure" | "terminating" | "total" | "nothrow" ProofBody?)
                | ThrowsClause | Footprint | NoEscape
NoEscape      ::= "#" "noescape" "(" Ident ")"
ThrowsClause  ::= "#" "throws" (Type | "{" Type ("," Type)* ","? "}")
Footprint     ::= "#" ("reads" | "modifies") ("*" | "{" (FootprintPlace ("," FootprintPlace)*)? "}")
FootprintPlace ::= QualifiedName ("[" IndexBound ("..<" IndexBound)? "]")?
IndexBound    ::= Number | QualifiedName
Receiver      ::= Type "."
Contract      ::= "#" "requires" "static"? ("(" Ident ":" Expression ")"
                    | ("(" Ident ")")? "{" Expression "}") ("else" "throw" Expression)?
                | "#" "ensures" "throws"? "{" Expression "}" ProofBody?
ProofDecl     ::= "theorem" QualifiedName TypeParams? Params
                  ":" Expression ProofBody
ProofBody     ::= "by" ProofBlock
RuleGroup     ::= "rulegroup" Ident "{" QualifiedName ("," QualifiedName)* ","? "}"
AxiomDecl     ::= "axiom" QualifiedName TypeParams? Params ":" Expression
NativeBinding ::= "native" Ident "for" QualifiedName "using" "jvm"
                  String String String "assumes" Ident ";"?
```

公理要求显式 `trusted package`。顶层函数须有可检查的定义体，缺省返回类型为 `Unit`。每个函数至多一条 `#decreases`。带度量的互递归组要求各成员都声明自然数度量。带关系的形式用于普通无抛出顶层函数的直接自调用。类、接口及对象的声明限制见相应章节。 [终止性](08-effects-purity-termination.md#81-结构递归) · [类与父视图](09-state-heap-snapshots.md) · [接口与对象](13-formal-declarations.md#1382-formal-interface-与-formal-object)

`ghost` 函数修饰符用于顶层声明。一个 `mutual` 组内的函数须采用同一阶段。 [编译期函数](18-erasure-semantics.md#ghost-fun)

`@tactic` 注解只用于顶层、无接收者的 `total` 函数，并要求显式结果类型。 [策略入口签名](11-proof-language.md#115-自定义-tactic)

`@intrinsic` 用于随工具链构建的 prelude，标明可执行同一 checked 参考定义的内置操作。 [内置数组表示](../implementation/native-execution.md#内置数组表示)

`@primitive("quotient")` 只用于工具链 prelude 的普通包。内核核验商类型族的签名并生成引入和消去规则。 [通用商类型](06-types-and-propositions.md#610-通用商类型)

`@coercion` 可标注源类型定义模块的公开归纳记录字段或只读扩展属性。作为顶层声明使用时，`val` 须带接收者。角色名只用于该注解，可以在一个注解中列出多个角色。 [受控转换](16-elaboration.md#1621-隐式参数与受控转换)

原生绑定在 `trusted package` 中声明。三个字符串依次指定 JAR 相对路径、小写 SHA-256 和 `Class#method` 入口。普通源码及证明引用参考函数。 [原生绑定与目标公理集](../implementation/native-execution.md)

```text
Type          ::= Name | Sort | Application | DependentPi | FunctionType
                | CallableType | Equality | TypeLambda
Sort          ::= "Prop" | "Type" Level? | "Sort" Level
Level         ::= LevelAtom ("+" "1")*
LevelAtom     ::= Number | Ident | "(" Level ")"
                | "max" "(" Level "," Level ")" | "imax" "(" Level "," Level ")"
DependentPi   ::= "(" Binder ("," Binder)* ")" "->" Type
Binder        ::= "ghost"? Ident ":" Type
FunctionType  ::= Type "->" Type
CallableType  ::= "fun" "(" (CallableParam ("," CallableParam)*)? ")" ":" Type CallableSpec*
CallableParam ::= "ghost"? (Ident ":")? Type
CallableSpec  ::= "#" ("pure" | "terminating" | "total" | "nothrow") | ThrowsClause | Footprint | NoEscape
                | "#" "ensures" "throws"? "{" Expression "}"
TypeParams    ::= "<" TypeParam ("," TypeParam)* ">"
TypeParam     ::= Ident (":" Type)?
Params        ::= "(" (Param ("," Param)*)? ")"
Param         ::= ("ghost" "context"? | "context" "ghost"?)? Ident ":" Type
```

分组的具名 binder 用于类型位置，命题表达式使用单 binder 逐层书写。返回带规格的函数时，用括号界定它自己的规格，例如 `fun make(): (fun(): Nat #nothrow) #total`。层级在文件 prolog 中声明。显式实例化使用 `f.{u}<A>(x)`。未解的类型或层级参数必须在提交声明前解决。

```text
Statement     ::= Val | Var | Assignment | Check | Return | "break" | "continue"
                | While | For | "ghost" Block | Expression
Val           ::= "ghost"? "val" Ident (":" Type)? "=" Expression
                | "ghost"? "val" "(" Ident "," Ident ")" "=" Expression
Var           ::= "ghost"? "var" Ident (":" Type)? "=" Expression
Assignment    ::= (Ident | Field | Index) "=" Expression
Check         ::= "check" "{" Expression "}" ProofBody?
Return        ::= "return" Expression?
While         ::= "while" "(" Expression ")" (LoopClause | Decreases)* LoopBody
For           ::= "for" "(" Pattern "in" Expression ")" LoopClause* LoopBody
LoopClause    ::= Invariant | Exits
LoopBody      ::= Block | Statement
Invariant     ::= "#" "invariant" "{" Expression "}"
Decreases     ::= "#" "decreases" "{" Expression "}"
Exits         ::= "#" "exits" "{" Expression "}" ProofBody?
Block         ::= "{" Statement* Expression? "}"
CallArguments ::= Expression ("," Expression)* ("," NamedArguments)? | NamedArguments
NamedArguments ::= Ident "=" Expression ("," Ident "=" Expression)*
Throw         ::= "throw" Expression
Try           ::= "try" Block (Catch ["finally" Block] | "finally" Block)
Catch         ::= "catch" "{" CaseSeparator* Handler (CaseSeparator* Handler)* CaseSeparator* "}"
WithContext   ::= "withContext" "(" ContextEntry ("," ContextEntry)* ")" Block
ContextEntry  ::= (Ident "=")? Expression
                | ("coercion" | "typeCoercion" | "functionCoercion") QualifiedName
Handler       ::= "case" Pattern "=>" Expression
CaseSeparator ::= "," | ";"
ValueWhen     ::= "when" "(" Expression ")" WhenMotive? "{" (ValueBranch | CaseSeparator)* "}"
WhenMotive   ::= "motive" "(" Ident ("," Ident)* ")" "{" Type "}"
ValueBranch   ::= "case" Pattern ("|" Pattern)* ("if" Expression)? "=>" Expression
ProofBlock    ::= "proof" ProofSteps
ProofSteps    ::= "{" (ProofStep | CaseSeparator)* "}"
ProofStep     ::= "@" ProofActionName "(" Arguments? ")" ProofSteps?
                | "@" "induct" "(" Expression ")" InductionCases
                | "when" "(" Expression ")" ProofCases
ProofActionName ::= QualifiedName (".{" Level ("," Level)* "}")? ("<" Type ("," Type)* ">")?
ProofCases    ::= "{" (ProofCase | CaseSeparator)* "}"
InductionCases ::= "{" (InductionCase | CaseSeparator)* "}"
ProofCase     ::= "case" Pattern "=>" ProofBranchBody
InductionCase ::= "case" Pattern ("with" InductionHypothesis ("," InductionHypothesis)*)? "=>" ProofBranchBody
InductionHypothesis ::= Ident (":" Expression)?
ProofBranchBody ::= ProofStep | ProofSteps | ProofBlock
```

表达式包括调用、接收者、字面量、列表、Pair、索引、半开范围、lambda、`if` / `when`、异常表达式、`withContext` 和块。普通调用的括号内可用 `label = expression` 传入具名实参，每个标签至多出现一次。位置实参位于具名实参之前。全用位置实参的调用可以把最后一个回调实参写在括号外。类型索引和命题中的值调用沿用这套实参语法。循环可声明多条 `#exits`，跳转须位于循环内。证明分支的 `with` 用于 `@induct` 的归纳假设，值分支的备选模式和守卫见[匹配规则](13-formal-declarations.md#1363-结构递归与边界)。回调类型可用 `fun(A): B #throws E` 声明业务错误。 [异常规则](08-effects-purity-termination.md) · [形式化声明](13-formal-declarations.md)
