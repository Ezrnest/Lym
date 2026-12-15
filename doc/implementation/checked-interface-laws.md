# 接口、规律与词法上下文

普通接口编译为依赖记录。每项没有实现的方法、值或定理声明产生一个字段，字段类型可引用此前的字段。构造该记录时须按顺序提供实际方法和所需的证明。 [接口定型](../../src/frontend/src/main/kotlin/lymc/elab/InterfaceRecordElaboration.kt) · [源码规则](../language-reference/05-declarations.md)

## 方法与规律

方法字段采用普通全函数签名。证明字段的命题经内核检查，可引用同一记录提供的方法。对象构造核对每项实现的类型，以及证明项是否满足在这些实际方法上实例化后的命题。访问规律时从实际接收者投影其证据。 [带规律的遍历接口](../../prelude/lym/program/iteration/Iterable.lymx) · [字段访问](interface-accessors.md)

[派生成员](../../src/frontend/src/main/kotlin/lymc/frontend/DerivedInterfaceMembers.kt)在记录检查前从字段列表分离，以接口限定名进入普通定义或定理的检查流程。完整的接收者在定义内部提供词法上下文。方法和定理的显式调用会传入实际接收者，自动实例沿用同一项定义。[继承查找](../../src/frontend/src/main/kotlin/lymc/elab/RecordInheritance.kt)比较各路径到达的接收者。派生定理即使证明同一命题，也不能仅凭证明无关性合并不同来源。

运算符可标记方法投影或固定的派生方法。记录内部的后续规律直接引用先前绑定的方法。记录外部按操作数确定公开的候选，从词法上下文取得字典，调用投影或把字典作为派生方法的接收者。[加载发布物](../../src/toolchain/src/main/kotlin/lymc/toolchain/PublishedModuleScope.kt)时核对派生成员的声明者、形参数量与实际接收者类型，并检查运算符投影的参数及符号限制。

[判定方法查找](../../src/frontend/src/main/kotlin/lymc/elab/MemberDecisions.kt)先用关系名缩小候选范围，再检查应用实际字典和操作数后的判定项是否具有目标 `Decidable` 类型。执行时保留按源顺序取得的操作数。发布物装载时从受检类型重建关系、接收者及参数列表，拒绝更换关联或固定部分操作数。[关系回归](../../src/toolchain/src/test/kotlin/lymc/toolchain/RelationOperatorTest.kt)

## 方法签名与契约边界

接口方法签名不接受 `#requires`、`#ensures`、读写范围或特殊形参。调用方可用接口规律约束方法，普通函数及类方法的契约由其各自的声明规则处理。 [函数契约](../language-reference/10-contracts.md)

## 符号层级

接口的参数及字段可引用源码声明的宇宙参数。生成记录的 sort 取各字段所需层级的上界，至少为 `Type 0`。构造器、字段访问及方法规律在同一个实际层级实例上解释。 [核心演算](../language-reference/15-lcc-core-calculus.md)

## 接口组合

父记录、`val` 和 `context val` 复用依赖记录的字段和受检访问器。两种值字段的区别只影响声明处后续成员的词法候选，发布的投影与构造器共用同一规则。父记录依次占构造器开头的字段，单个未命名的直接父记录生成 `super` 投影。具名父记录生成 `as` 给出的角色投影。后序字段可以将此前的实际父记录或其投影作为类型实参。薄接口按普通记录发布构造器、投影及公开签名。 [普通接口源码规则](../language-reference/13-formal-declarations.md#继承成员与父记录)

[构造诊断](../../src/frontend/src/main/kotlin/lymc/elab/RecordFieldConflict.kt)仅在常规类型检查拒绝实参后运行。它沿原始构造器参数类型找出对早先字段的投影，再比较两份已实例化的记录，按声明顺序报告首个不匹配的可见字段。比较受归约额度限制。不可见的字段不用于细化消息。访问器与源字段的关联取自受检安装记录。

## 词法上下文

完整源码调用可显式提供全部 `context` 实参，或省略全部 `context` 实参。省略时，定型器按当前词法层及实际所需类型查找候选，在取得唯一结果后生成普通核心应用。`withContext` 引入候选，命名绑定还可在块内显式引用。 [参数解析](../../src/frontend/src/main/kotlin/lymc/elab/ContextArguments.kt)
