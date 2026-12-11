# 消去后的局部上下文

普通 recursor 分支必须保留局部上下文中的依赖，入口为 `EProofActions.buildMotivePlan` / `buildRecursorCase`。它不改变 kernel、certificate 检查、Prop 消去限制或任何逻辑公理，也不识别特定类型或定理名字。

## 依赖要求

直接用证明 `when` 消去带性质数据的值投影等式时，subject 的类型经过透明归约后成为裸值等式。性质证明 `hx/hy` 因依赖等式索引而被泛化进 motive；subject 的原始局部类型仍可能含有投影构造器及旧的 `hx/hy`。若移除被泛化绑定却保留失去依赖的 subject，就会产生不合法的分支上下文。

随后检查嵌套证明的局部上下文时，得到：

```text
root local same type argument argument argument contains unresolved symbol hx
```

这条拒绝说明证书入口仍在检查作用域。因此需要在生成分支上下文时保持依赖，不能通过忽略无法转换的局部类型或放宽证书检查来绕过。

## 通用处理

泛化按原 telescope 顺序处理，并传播依赖：后续绑定只要在原始类型中引用已泛化的绑定，就一并移入 motive。这样不直接含索引的 `item: B(hx)`、`payload: C(item)` 也保持正确顺序。

局部 subject 本身不额外变成 motive 参数。如果它的原始类型依赖将被移除的绑定，则把它标记为后续依赖传播的对象，并从分支的旧上下文清除。源层已有的 constructor refinement 保留对消去对象的引用。原始类型仍保持闭合的 subject 留在外部上下文中。

必须同时处理透明类型忽略 subject 的情形：即使 `F(same)` 可归约成固定的 Prop 或 Type，其原始语法仍引用 `same`。在清除 subject 后保留该原始绑定仍会留下悬空引用，因此也需要参与泛化。

表达式 subject 不是一个可直接删除的局部绑定。写 `when (f(argument))` 不会删除 `f` 或 `argument`；普通归纳和固定索引消去保持既有规则。固定索引消去遵守同一依赖证据要求。

源码还需要区分实际局部绑定与构造器别名。例如消去 `same: x == y` 后，源码的 `same` 表示该分支中的 `Eq.refl(at)`；不能让这个新项继续携带旧的 `x == y` 类型。bridge 只从当前实际 telescope 中读取变量类型，对非变量别名调用现有 kernel 推断实际项的类型。再次进入 exact continuation 时也采用相同规则，不因项未变化而恢复旧类型。

部分别名引用尚未重新引入的泛化字段。它们暂时保留表达式而不带可用类型，也不进入实际 telescope 或已知事实；这不会导致整个分支仅因存在待定别名而失败。普通和 pattern `@intro` 把 motive 参数到新符号的替换传播到别名，依赖齐全后才推断。提前使用仍会失败；推断失败也不会回退旧类型。实际 telescope 的内部绑定始终保留，防止源码名字的替换覆盖其原始类型依赖。这只调整 `BridgeEnv`，不改变 proof state 的 refinement 继承规则。
