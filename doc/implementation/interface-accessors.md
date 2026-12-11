# 可运行的接口字段访问

本文记录 v0.42 的接口字段投影与回归。v0.1.0 的命令见[项目检查与编译](project-cli.md)。

对象作为接口参数传入后，字段调用仍使用普通 checked 定义。例如：

```lym
public interface Pick<A: Type> {
    public operator("+", infixl) fun plus(a: A, b: A): A
}
public object BoolPick: Pick<Bool> {
    public operator("+", infixl) fun plus(a: Bool, b: Bool): Bool = a
}
public fun project(ctx: Pick<Bool>): Bool = ctx.plus(true, false)
public fun main(): Bool = project(BoolPick)
```

`main` 返回 true。此前直接调用 `BoolPick.plus` 有透明函数体，但 `project` 使用的 record 投影没有函数体，归约会停在投影应用，无法显示运行结果。

## 定义与可信边界

source bridge 为当前支持的每个独立接口字段生成普通透明访问函数。它用现有 recursor 消去 record，返回对应构造器字段；字段不是由运行时根据名字提取。以单字段 `Pick` 为例，其含义是 `λ A self. Pick.rec A (λ _. A → A → A) (λ plus. plus) self`。实际项根据 checked recursor 的 universe 与参数元数据构造，并交给 `kernel.checkDeclaration` 检查。

字段语法、限定成员调用和 lexical context operator 都引用同一个访问函数；规格、证明及执行因此使用同一定义。只有普通方法或普通数据 context val 的接口同样生成访问函数，不要求存在额外 operator。对象的数据成员也有普通 checked 常量定义，接口内的数据字段定义为该访问函数作用于对象，因此选择导入后的 `Enabled.ready`、包别名后的 `boxes.Enabled.ready` 和接口接收者的 `ctx.ready` 保持一致。生成函数的内部名字不作为源码导出，源码查找仍按原成员名称检查可见性。原有 kernel opaque projection、record η 元数据和归约规则保持原样，source 访问函数使用独立的 core 名称。没有增加公理或跳过证书检查，也没有新增 evaluator 规则。

这项改动不宣称原 opaque projection 与新访问函数在任意中性项上定义相等；源码字段现在明确 elaboration 到 checked recursor 定义。保留 kernel 的 record η 元数据不意味着源码的 `Owner.mk(r.field, ...) == r` 仍能直接用 `refl`：本实现用 `when (r)` 对任意 `r` 生成 checked 重建等式，直接 `refl` 的版本作为拒绝回归。运行仍由 checked core 求值并验证结果等式证书，不是独立的擦除或编译后端。

## 示例与回归

`examples/fixtures/checked-interface-accessors.lym` 使用另一个泛型接口 `Dispatch<A>`，包含 operator、普通方法和数据 context val 三个独立字段。三个选择定理对任意类型、字段函数和输入证明选出的正是对应字段，另有任意接口值的重建定理；不把具体对象的计算结果当成通用正确性证明。各入口分别覆盖字段、限定名称、context operator、普通方法和数据字段。

```text
./gradlew run --args="check examples/fixtures/checked-interface-accessors.lym"
lymc examples/fixtures/checked-interface-accessors.lym --main main --jar example.jar
lym example.jar
./gradlew test --tests lymc.InterfaceAccessorExecutionTest --tests lymc.SourceModulesTest --tests lymc.SourceOperatorElaborationTest
```

专属测试还覆盖跨模块别名下的 `project(BoolPick)`、错误的一般字段选择结论，以及 private 成员在字段、限定名称和 context operator 三种路径中的拒绝。现有源码模块权限测试继续负责未导入、internal、生成成员与动态 proof 局部等边界。

## 当前限制

- 字段类型可以依赖接口类型参数及成员自己的函数参数；后续 [checked interface law](checked-interface-laws.md) 已接通 law 依赖先前方法/数据的 telescope，任意类型字段依赖尚未完整验收。不会为这种依赖关系添加公理或 cast。
- 接口记录的 sort 取实际字段 sort 的最大值，下限为普通 `Type`。记录和访问函数均支持[符号层级实例化](checked-interface-laws.md#符号层级)。
- 单继承添加一个 `.parent` 访问函数，读取子记录实际持有的父记录。父方法和 law 继续用该父记录的访问函数。
- 多父接口由共享字段重建各父记录。生成的透明访问函数随模块接口发布，调用方可以核对从不同路径取得的共同运算。 [共享父接口](../language-reference/13-formal-declarations.md#1385-共享父接口与实例推断)
- 当前 record 表示拒绝递归接口。若字段类型引用该接口本身，诊断定位到相应字段。生成的接口定义仍由普通归纳规则检查。
- [Checked interface law](checked-interface-laws.md) 使用依赖证明字段、checked 访问函数和对象证书检查。默认实现仍有待实现。
- 入口返回接口对象时，显示省略类型和证明字段。需要呈现含函数字段的接口对象时，可以通过接口调用得到并显示普通数据。

以上是源码编译器的实现与回归范围，不是 Kotlin kernel 实现的形式化验证。
