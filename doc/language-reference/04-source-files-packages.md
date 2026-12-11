# 4. 源文件、包与名字

## 4.1 单一源码

数学库、程序、规格和证明可以位于同一 `.lym` 文件。普通 `fun` 检查类型和已声明的契约，终止性按函数保证检查。

```lym
package demo

universe u

fun <A: Type u> keep(value: A): A = value
```

`universe` 位于 imports 后、声明前；名字只在本文件的层级表达式中可见。导入声明携带自己的层级参数，调用时重新实例化。

### 源码后缀

项目可以全用 `.lym`。数学定义、规格、证明与一般程序共用源码检查和核心语义。`.lymx` 适合集中组织全函数、规格和证明。

| 后缀 | 检查规则 |
| --- | --- |
| `.lym` | 调用契约可声明 `#pure`、`#terminating` 和 `#nothrow`。`#total` 同时提出三项检查义务。 |
| `.lymx` | 每个函数按 `total` 检查，可以直接写 `fun`。每个调用点须在编译时取得每条 `#requires` 的证据。可预期的失败用 `Result` 等普通值表示。 [前提检查](10-contracts.md#101-requires) |

`#pure`、`#terminating` 和 `#total` 写在签名之后。`pure`、`terminating` 和 `total` 可作普通标识符。`.lym` 中只写 `#pure` 仍允许异常逸出。显式 `#total` 或 `#nothrow` 可以通过检查函数内部的恢复路径来排除异常逸出。`.lymx` 中使用 `throw`、`#throws` 或 `try/catch` 会受到语法诊断；需要异常处理的包装可写在 `.lym` 中。

普通 `.lym` 入口可以执行直接自递归及对这类函数的直接调用。显式承诺 `#terminating` 或 `#total` 的定义须通过终止检查。普通函数默认允许 `RuntimeException` 逸出，签名可用 `#throws` 扩展错误上界，或用 `#nothrow` 声明无异常保证。 [执行范围](08-effects-purity-termination.md#85-当前边界) · [错误上界](08-effects-purity-termination.md#83-错误类型与调用)

## 4.2 包与导入

单文件入口可以省略 `package`。使用 `--source-root` 时，每个源码文件必须声明 package，且包路径须与相对于所在源码根的目录一致。`lym.*` 保留给标准库。

```lym
import lym.collections.*
import lym.logic.Exists as HasWitness
public import lym.math.nat.*
```

支持精确包、wildcard、选择声明、别名和公开重导出。全限定名不能绕过导入或权限要求。被导入的文件整体接受检查，未被使用的错误证明也会阻止入口运行。

`import readings.Reading.present` 将单个构造器作为 `present` 引入，添加 `as makeReading` 可换用别名。导入 `Reading` 或使用包通配导入时，通过类型限定名 `Reading.present` 构造值。若 `exports` 包公开重导出 `present`，调用方仍须逐项写 `import exports.present` 才能引入该重导出的短名。

## 4.3 可见性

| 可见性 | 范围 |
| --- | --- |
| `private` | 当前源文件 |
| `internal` | 当前 package |
| `public` | 可显式导入，也可由 public import 重导出 |

proof block、函数局部和模式分支中的名字具有词法作用域，不使用额外 local 修饰符。普通顶层声明默认 `internal`，`theorem` 默认 `public`。文件内的辅助定理可以写 `private theorem`。

模块公开接口以受检源码签名和公开契约为准。公开签名、类型别名、契约和定理命题不得暴露较低可见性的名字。编译生成的工作体和登记参数随实现核验。函数实现和证明体可以使用文件内的私有定义。private axiom 的使用仍进入整体 trust summary。

在定义所在的文件内可以展开函数体。另一个文件中的调用者可以使用函数类型、契约和公开定理，包括同包调用者。仅在签名写明 `#transparent` 时，调用者才能在证明或依赖类型转换中展开函数体。可展开函数须为纯、终止且不抛出异常的函数。`.lymx` 默认提供这三项保证，公开其定义体仍需显式写出 `#transparent`。

顶层 `val` 也可按此规则发布。普通值允许调用方按类型读取；需要在其他文件的证明中使用具体取值时，声明如 `public val unitFlag: Bool #transparent = true`。私有的数学辅助定义可以供公开等式展开，仍限于原文件按名字访问。

```lym
public fun model(flag: Bool): Bool #total #transparent = !flag
public fun answer(flag: Bool): Bool #total
    #ensures { result == model(flag) }
= !flag
```

调用方可通过展开证明 `model(false) == true`，也可将 `answer(false)` 的实际返回值与公开保证结合。若希望调用方直接引用某个等式，也可以在定义文件中证明并导出定理。通过透明定义引用的辅助函数遵守各自的展开声明。透明性控制逻辑转换，普通调用照常执行已检查的实现。

后续具名契约沿用包、导入别名、可见性与重导出规则，规格阶段与运行依赖由对应的契约构造器和调用接口检查。 [具名规格设计](../roadmap/unified-contract-system.md#具名规格)

## 4.4 源码根目录

```text
lymc examples/modules/verified-index/src/demo/Main.lym --source-root examples/modules/verified-index/src --jar example.jar
lym example.jar
```

多个源码根目录显式提供给 `check` / `run`。加载器不搜索相邻 worktree。重名歧义、错误包路径、重叠根目录及越界符号链接均报错。每个文件保留其 universe、位置和 trusted package 标记。

项目的本机模块缓存绑定源码内容、文件身份和实际依赖。完整加载与名称规则见 [源码模块](../implementation/source-modules.md)，缓存边界见 [本机模块工件](../implementation/module-artifacts.md)。

## 4.5 工具链模块

v0.1.0 的 `module` 是独立构建和发布的库单元，由工具链配置，可以包含多个源码 `package`。文件继续用 `package` 和 `import` 声明归属与引用。`internal` 仍在声明所属的包内可见。

同一模块内的包可以相互导入公开声明。工具链先确定每个文件的作用域，再按实际声明依赖推进核验。合法的递归声明组按各自的规则检查。跨模块依赖环和无法解析的公开重导出环会报错。Prelude 的发行清单使用同一个模块。 [构建与发布](../implementation/logical-bootstrap.md#会话内模块复用) · [模块设计](../implementation/module-artifacts.md)
