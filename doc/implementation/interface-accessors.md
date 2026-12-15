# 接口字段访问

普通接口的字段按声明顺序构成依赖记录。字段访问函数借助记录的消去器返回指定字段，并由内核检查。后续字段的类型可以依赖前序字段，此时访问函数的结果类型使用同一接收者的先前字段实例化。 [接口定型](../../src/frontend/src/main/kotlin/lymc/elab/InterfaceRecordElaboration.kt) · [生成的消去器](../language-reference/15-lcc-core-calculus.md#158-归纳类型)

继承成员仍使用其声明所在记录的访问函数。例如，给定 `m: Monoid<A>`，`m.op` 与 `m.super.op` 都先取得实际的 `Semigroup<A>`，再读取 `op`。省略父路径不会改变构造器参数或增加字段。 [继承成员与父记录](../language-reference/13-formal-declarations.md#继承成员与父记录)

成员语法 `ctx.member` 和相应的限定成员调用使用受检字段访问及普通应用。名称解析核对实际接收者、参数和可见性。方法调用及规律应用绑定同一记录，因而使用该记录提供的实现和证明。 [接口与规律](checked-interface-laws.md) · [声明规则](../language-reference/05-declarations.md)
