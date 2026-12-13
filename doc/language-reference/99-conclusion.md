<a name="语言参考的使用"></a>

# 语法与关键词索引

[章节目录](README.md) · [全部词法关键字](03-lexical-conventions.md#34-结构关键字) · [语法骨架](14-ebnf.md) · [支持范围与限制](capabilities.md)

按源码中的拼写查找规则。同一个符号可因所在位置不同而有不同含义。

## 符号与类型

| 写法 | 查阅 |
| --- | --- |
| `_` | [类型实参占位](06-types-and-propositions.md#61-sort) · [忽略字段](13-formal-declarations.md#1361-嵌套构造子模式) · [兜底分支](13-formal-declarations.md#1362-覆盖与分支次序) |
| `.{u}`、`<A, n>` | [泛型参数](05-declarations.md#泛型与接收者) · [宇宙层级与实参](06-types-and-propositions.md#61-sort) · [类型索引的擦除](18-erasure-semantics.md#类型索引的默认擦除) |
| `->` | [函数类型与依赖函数](06-types-and-propositions.md#64-函数类型) · [蕴含和全称量词](06-types-and-propositions.md#67-逻辑连接词) · [匿名函数](07-expressions-statements.md#75-lambda) |
| `==`、`!=`、`!`、`∧`、`∨`、`↔` | [优先级与结合性](07-expressions-statements.md#运算符优先级与结合性) · [布尔比较](07-expressions-statements.md#日常比较与布尔值) · [命题等式](06-types-and-propositions.md#66-等式类型) |
| `[]`、`..<` | [字面量](07-expressions-statements.md#71-字面量) · [下标调用](07-expressions-statements.md#76-调用) · [数组读写区间](08-effects-purity-termination.md#88-数组的槽位模型) |
| `Prop`、`Type`、`Sort`、`universe` | [层级](06-types-and-propositions.md#61-sort) · [命题消去限制](15-lcc-core-calculus.md#157-prop-消去限制) |
| `Option`、`Result`、`Subtype` | [可选值与错误](06-types-and-propositions.md#63-可选值) · [携带证据的值](06-types-and-propositions.md#65-精化类型) |

## 声明与控制流

| 写法 | 查阅 |
| --- | --- |
| `package`、`import`、`as`、`public import` | [导入与重导出](04-source-files-packages.md#42-包与导入) · [可见性](04-source-files-packages.md#43-可见性) |
| `type Endo<A>`、`type At<A>(x: A)` | [类型与命题别名](05-declarations.md#51-类型与值) · [声明语法](14-ebnf.md#文件与顶层声明) |
| `val`、`var` | [顶层定义](05-declarations.md#51-类型与值) · [局部绑定](09-state-heap-snapshots.md#局部绑定与显式堆) · [解构](07-expressions-statements.md#局部解构) · [赋值](07-expressions-statements.md#77-赋值) |
| `fun`、`operator`、`mutual` | [函数声明](05-declarations.md#52-函数与契约) · [运算符声明](05-declarations.md#运算符声明) · [互递归](08-effects-purity-termination.md#互递归) |
| `fun f<A>`、`this: T` | [泛型与接收者](05-declarations.md#泛型与接收者) · [扩展属性](05-declarations.md#扩展属性) · [导入扩展](04-source-files-packages.md#导入扩展) · [调用](07-expressions-statements.md#76-调用) |
| `f(a)(b, c)` | [参数分组](05-declarations.md#参数分组) · [分组求值](07-expressions-statements.md#分组调用) · [回调类型](06-types-and-propositions.md#64-函数类型) |
| `class`、`inductive class`、`open`、`override` | [归纳数据](05-declarations.md#53-归纳数据) · [对象身份与字段](09-state-heap-snapshots.md#对象字段与引用) · [继承与方法选择](09-state-heap-snapshots.md#普通类的父视图) |
| `interface`、`object`、`ref interface` | [接口与实例](05-declarations.md#55-接口对象与-context) · [引用协议](09-state-heap-snapshots.md#引用协议与身份) |
| `context`、`withContext`、`@coercion` | [词法查找](13-formal-declarations.md#1381-context-参数) · [受控转换](16-elaboration.md#1621-隐式参数与受控转换) |
| `if`、`when`、`case`、`motive` | [条件](07-expressions-statements.md#73-if-表达式) · [模式匹配](07-expressions-statements.md#74-when-表达式) · [覆盖与次序](13-formal-declarations.md#1362-覆盖与分支次序) |
| `while`、`for`、`progress`、`yield`、`done` | [循环语法](14-ebnf.md#语句与循环) · [遍历绑定](07-expressions-statements.md#可选绑定与作用域) |
| `break`、`continue`、`return` | [循环内跳转](07-expressions-statements.md#710-循环局部跳转) · [从函数返回](07-expressions-statements.md#711-循环内的函数返回) |
| `throw`、`try`、`catch`、`finally` | [异常传播与处理](07-expressions-statements.md#712-throw-与-trycatch) · [异常出口](10-contracts.md#106-异常路径) |

## 规格与证明

| 写法 | 查阅 |
| --- | --- |
| `#pure`、`#terminating`、`#nothrow`、`#total`、`#throws` | [函数效果](08-effects-purity-termination.md#函数效果速查) · [错误类型与调用](08-effects-purity-termination.md#83-错误类型与调用) |
| `#transparent`、`ghost` | [跨文件展开](04-source-files-packages.md#43-可见性) · [编译期数据与函数](18-erasure-semantics.md#181-ghost-边界) |
| `#requires`、`#requires static`、`@decisionFor` | [前提检查](10-contracts.md#101-requires) · [命题判定](10-contracts.md#命题判定) |
| `#ensures`、`#ensures throws`、`result`、`error`、`old` | [正常出口与入口状态](10-contracts.md#102-ensures) · [异常出口](10-contracts.md#106-异常路径) |
| `#reads`、`#modifies`、`#noescape` | [对象字段范围](08-effects-purity-termination.md#87-对象字段的读写范围) · [非逃逸契约](08-effects-purity-termination.md#89-非逃逸契约) |
| `#invariant`、`#decreases`、`#exits` | [循环义务](10-contracts.md#105-循环) · [递归下降](08-effects-purity-termination.md#81-结构递归) |
| `using`、`gives`、`val h = check { P }` | [传入和取得证据](10-contracts.md#传入和取得证据) · [局部证明](12-flow-proof-primitives.md#121-局部-check) · [语法](14-ebnf.md#调用与证据) |
| `theorem`、`axiom`、`trusted` | [定理与公理](05-declarations.md#54-定理与公理) · [信任摘要](19-diagnostics-trust-build.md#192-trust-summary) |
| `by proof`、`@exact`、`@apply`、`@rewrite`、`@induct` | [目标与证据](11-proof-language.md#111-目标与局部事实) · [等式](11-proof-language.md#112-等式与计算) · [归纳](11-proof-language.md#113-归纳与分情况) |
| `@tactic`、`ProofPlan` | [自定义策略](11-proof-language.md#115-自定义-tactic) · [预算与诊断](11-proof-language.md#预算和诊断) |
