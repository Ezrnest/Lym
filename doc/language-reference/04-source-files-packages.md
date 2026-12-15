# 4. 源文件、包与名字

## 4.1 单一源码

数学库、程序、规格和证明可以位于同一 `.lym` 文件。普通 `fun` 检查类型和已声明的契约，终止性按函数保证检查。

```lym
package demo

universe u

fun keep<A: Type u>(value: A): A = value
```

`universe` 位于导入之后、其他声明之前；名字只在本文件的层级表达式中可见。导入声明携带自己的层级参数，调用时重新实例化。

### 源码后缀

项目可以全用 `.lym`，也可以混用两种后缀。两者都能写数学定义、程序、规格和证明，共用词法与核心语义。**调用点所在的文件**决定是否允许在运行时检查普通前提。

| 检查项 | `.lym` | `.lymx` |
| --- | --- | --- |
| 普通 `fun` | 按声明分别检查纯性、终止性和异常保证 | 每个函数都按 `#total` 检查 |
| 普通 `#requires` | 在程序位置优先使用静态证据，满足条件时可执行已绑定的判定 | 每个调用点必须有静态证据 |
| `#requires static`、类型或证明中的调用 | 必须有静态证据 | 必须有静态证据 |
| 异常 | 可用 `throw`、`#throws`、`try/catch`。普通函数默认允许 `RuntimeException` 逸出 | 这些异常语法会报错。可用 `Result` 表示预期的失败 |
| 跨文件展开函数体 | 显式声明 `#transparent` | 同样需要 `#transparent` |

例如，在 `.lym` 中给函数加上 `#total`，函数仍可在内部捕获并处理异常。`.lymx` 调用该函数时，检查器使用它的公开保证，并要求调用方在编译时建立所有前提。 [函数效果](08-effects-purity-termination.md#函数效果速查) · [前提检查](10-contracts.md#前提何时检查) · [无异常保证](08-effects-purity-termination.md#84-无异常保证)

## 4.2 包与导入

单文件入口可以省略 `package`。使用 `--source-root` 时，每个源码文件必须声明包名，且包路径须与相对于所在源码根的目录一致。`lym.*` 保留给标准库。

```lym
import lym.collections.*
import lym.logic.Exists as HasWitness
public import lym.math.nat.*
```

可按包或声明名导入，也可用 `.*` 通配导入、用 `as` 指定别名或用 `public import` 公开重导出。全限定名不能绕过导入或权限要求。被导入的文件整体接受检查，未被使用的错误证明也会阻止入口运行。

`import readings.Reading.present` 将单个构造器作为 `present` 引入，添加 `as makeReading` 可换用别名。导入 `Reading` 或使用包通配导入时，通过类型限定名 `Reading.present` 构造值。若 `exports` 包公开重导出 `present`，调用方仍须逐项写 `import exports.present` 才能引入该重导出的短名。

### 导入自定义运算符

文件在解析表达式和类型之前收集可见的运算符声明。同包的 `internal` 和 `public` 声明可直接使用，`private` 声明只影响当前文件。跨包时，导入函数、接口或其运算符成员也会引入运算符的拼写、位置、结合方式和优先级。通配导入和公开重导出遵循相同的可见性规则。使用已发布库时无需提供库源码。

例如，若 `operations.Combine` 声明了 `operator("⋆⋆", infixr, 71) fun apply(x: A, y: A): A`，则 `import operations.Combine as Op` 保留符号 `⋆⋆`。给定 `context op: Op<A>`，`x ⋆⋆ y ⋆⋆ z` 表示 `op.apply(x, op.apply(y, z))`。

单词和后缀也保留原有拼写。例如，导入 LymStdlib 的 `lym.math.nat.gcd.natGcd` 并取别名 `common` 后，可以写 `common(48, 18)` 或 `48 gcd 18`。函数别名不会改写运算符。

同一拼写的前缀和后缀可以共存，前缀和中缀也可以共存。中缀和后缀都紧随一个已解析的操作数，不能共用同一拼写。同一拼写、同一位置的所有可见声明必须约定相同的结合方式和优先级。即使参数类型不同，或文件中没有用到该运算符，语法冲突也会报错。可按名选择导入来消除冲突。[导入、重导出和优先级变更测试](../../src/toolchain/src/test/kotlin/lymc/toolchain/ImportedOperatorTest.kt)

### 导入扩展

导入类型会带入它的成员。其他包中定义的扩展需要另行导入。假设 `lib` 为 `Box` 声明了公开扩展函数 `keep` 和扩展属性 `content`，以下各行分别说明一种导入方式。

| 导入 | 可用的名字 |
| --- | --- |
| `import lib.keep` | `keep` 的所有公开函数重载，包括不同接收者类型上的扩展 |
| `import lib.Box.keep` | 接收者为 `Box` 的重载，可写 `box.keep()` 或 `keep(box)` |
| `import lib.Box.keep as retain` | 用 `box.retain()` 或 `retain(box)` 调用，此项导入只引入别名 |
| `import lib.Box.content` | 用 `box.content` 读取属性，属性没有普通函数短名 |

包通配导入也会带入该包中可见的扩展。 [扩展函数](05-declarations.md#泛型与接收者) · [扩展属性](05-declarations.md#扩展属性)

## 4.3 可见性

| 可见性 | 范围 |
| --- | --- |
| `private` | 声明所在的源文件 |
| `internal` | 声明所属的包 |
| `public` | 可显式导入，也可由 `public import` 重导出 |

证明块、函数体和模式分支中的局部名字具有词法作用域。普通顶层声明默认 `internal`，`theorem` 默认 `public`。文件内的辅助定理可以写 `private theorem`。

文件私有声明按包名与文件名区分。同一个包从多个源码根接收同名文件时，对同名文件按规范化来源路径排序，从零分配序号。改变查找入口不会改变该次序，路径本身不进入私有声明身份。本地快照重放会重新核对这些身份。诊断保留来源路径，移动整个项目不改变私有声明在发布接口中的身份。

模块公开接口以受检源码签名和公开契约为准。公开签名、类型别名、契约和定理命题不得暴露较低可见性的名字。编译生成的工作体和登记参数随实现核验。函数实现和证明体可以使用文件内的私有定义。私有公理的使用仍计入[信任摘要](19-diagnostics-trust-build.md#192-trust-summary)。

### 跨文件展开

在定义所在的文件内可以展开函数体。另一个文件中的调用者可以使用函数类型、契约和公开定理，包括同包调用者。仅在签名写明 `#transparent` 时，调用者才能在证明或依赖类型转换中展开函数体。可展开函数须为纯、终止且不抛出异常的函数。`.lymx` 默认提供这三项保证，公开其定义体仍需显式写出 `#transparent`。

顶层 `val` 也可按此规则发布。普通值允许调用方按类型读取。需要在其他文件的证明中使用具体取值时，可声明 `public val unitFlag: Bool #transparent = true`。私有的数学辅助定义可以供公开等式展开，仍限于原文件按名字访问。

类型实参和定理陈述也可以用点号读取导入值的字段。例如 [`Natural.next(n)`](../../src/toolchain/src/test/kotlin/lymc/toolchain/TopLevelValueTest.kt) 直接调用从父接口继承的方法。首段若有局部绑定，按该绑定读取。否则优先查找完整的可见限定名，再尝试以较短的可见值名称为起点逐段读取字段。

```lym
public fun model(flag: Bool): Bool #total #transparent = !flag
public fun answer(flag: Bool): Bool #total
    #ensures { result == model(flag) }
= !flag
```

调用方可通过展开证明 `model(false) == true`，也可将 `answer(false)` 的实际返回值与公开保证结合。若希望调用方直接引用某个等式，也可以在定义文件中证明并导出定理。通过透明定义引用的辅助函数遵守各自的展开声明。透明性控制逻辑转换，普通调用照常执行已检查的实现。

## 4.4 源码根目录

```text
lymc examples/safe-indexing/demo/Main.lym --source-root examples/safe-indexing --jar example.jar
lym example.jar
```

源码检查与编译可显式指定一个或多个源码根。重名歧义、错误包路径、重叠根目录及指向根外的符号链接均为错误。宇宙层级绑定、源位置和 `trusted` 标记以各源文件为单位。

项目的本机模块缓存绑定源码内容、文件身份和实际依赖。完整加载与名称规则见 [源码模块](../implementation/source-modules.md)，缓存边界见 [本机模块工件](../implementation/module-artifacts.md)。

## 4.5 工具链模块

`module` 是由工具链配置的构建和发布单元，可以包含多个源码包。`package` 声明源文件所属的包，`import` 引入依赖声明。`internal` 的可见性限于声明所属的包。

同一模块内的包可以相互导入公开声明。工具链先确定每个文件的作用域，再按实际声明依赖推进核验。合法的递归声明组按各自的规则检查。跨模块依赖环和无法解析的公开重导出环会报错。Prelude 的发行清单使用同一个模块。 [构建与发布](../implementation/logical-bootstrap.md#会话内模块复用) · [模块设计](../implementation/module-artifacts.md)
