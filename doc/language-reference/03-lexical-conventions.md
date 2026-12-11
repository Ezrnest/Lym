# 3. 词法约定

## 3.1 源文件

`.lym` 源码可包含普通程序、规格、数学定义和证明，可选的 `.lymx` 使用相同的词法。语言名称写作 Lym，package 路径与代码块标记使用小写 `lym`。

## 3.2 标识符

普通标识符以 `_` 或基本多文种平面（BMP）的字母开头。后续可包含同类字符、BMP 十进制数字、撇号及 lexer 识别的上下标数字，例如 `step'`、`forall₂_comm`。关键字保留给对应语法。

标准库的类型名用 `UpperCamelCase`，如 `Nat`、`List`、`MutableArray`。普通函数、方法和字段用 `lowerCamelCase`，如 `getOrNone`、`startsWith`、`binaryExponent`。源码库常把构造子限定在类型名下，如 `Option.some` 和 `Option.none`。泛型参数常用 `T`、`A`、`Elem` 等名称。

定理可以采用 `lowerCamelCase`，如 `listGetOrNoneSomeIff`，也可以采用 Lean 风格的下划线及点号，如 `Nat.add_comm`。点号可按类型或理论分组，同一个定理使用一个公开名称。这些命名约定适用于库源码，标识符仍按上述词法规则识别。

类型层自然数和值级自然数共享语法，但处于不同 elaboration 上下文。

### 十进制整数 token

当前位置是 BMP 十进制数字时，lexer 读取最长的连续十进制数字序列，保留原始字符和半开源码区间。这里的起止偏移按 UTF-16 码元计数，行列从 1 开始。例如 `-００١٢3x9` 依次产生 `-`、`００١٢3` 与 `x9` 三个 token。值级整数接受前导零和混合 BMP 十进制数字，按各位十进制值解释为任意精度数。负号单独交给一元运算解析；`12x` 会切成数字和标识符，后续是否接受取决于语法位置。

补充平面的数字如 `𝟟` 在当前 lexer 中按两个代理码元处理。固定 universe 层级可使用任意 BMP 十进制数字，取值上限是 2147483646；后继 `+ 1` 的 `1` 必须使用该字面拼写。标准库的独立 ASCII 数字前缀函数有更窄的输入范围。 [ASCII 十进制前缀](../stdlib/checked-decimal-text.md#ascii-十进制前缀)

### Binary64 常量

十进制浮点常量使用 checked 构造函数，参数为符号、十进制整数系数和带符号指数。例如 `float64FromDecimal(false, 125, -2)` 表达 1.25，`float64FromDecimal(true, 0, 0)` 表达负零。源码没有小数点或科学计数法形式的浮点字面量。`Float64` 的舍入和范围错误由构造入口检查。 [数值转换](../stdlib/numbers.md#数值转换)

## 3.3 注释

块注释在遇到第一个 `*/` 时结束，不支持嵌套。

```lym
// 行注释

/*
   块注释
*/
```

## 3.4 结构关键字

常用语法包含：

```text
package import as public private internal trusted
fun operator val var ghost type inductive class case interface object
theorem axiom proof by
if else when in return while for break continue
throw try catch finally check
context withContext
Prop Type Sort universe
```

内置规格名在 `#` 后按所在位置识别。`#pure` 可用于函数与可调用类型，`#decreases` 用于函数签名与 `while`，`#exits` 用于 `while` 和 `for`。这些规格名在普通名字位置可作标识符。`#ensures throws` 中的 `throws` 标记异常出口。`rulegroup` 按上下文识别。 [循环与跳转](07-expressions-statements.md)

`#` 是内置规格前缀，也是保留符号。源码可在规格位置写 `#requires`、`#nothrow` 或 `#invariant`。字符串中的 `#` 保持为文本。 [现行语法](14-ebnf.md) · [目标语法](../roadmap/unified-contract-system.md#目标语法骨架)
