# 3. 词法约定

## 3.1 源文件

`.lym` 源码可包含普通程序、规格、数学定义和证明。可选的 `.lymx` 使用相同的词法，两者的检查要求见[源码后缀](04-source-files-packages.md#源码后缀)。语言名称写作 Lym，包路径与代码块标记使用小写 `lym`。

源码区间包含起点、不含终点。偏移和列按 UTF-16 码元计数，行列从 1 开始。换行符 LF 开始新行。空白和注释不产生记号，但部分语法要求两个记号位于同一行，例如[调用后的证据子句](14-ebnf.md#调用与证据)。

## 3.2 标识符

普通标识符以 `_` 或基本多文种平面（BMP）的字母开头。后续还可使用 BMP 十进制数字、撇号 `'`、下标 `₀` 至 `₉`、上标 `¹²³` 和 U+2070 至 U+2079 范围内的字符。例如，`step'`、`forall₂_comm` 各是一个标识符。按完整拼写区分[关键字](#34-结构关键字)，因此 `forall₂_comm` 不会拆出关键字 `forall`。

标准库的类型名用 `UpperCamelCase`，如 `Nat`、`List`、`MutableArray`。普通函数、方法和字段用 `lowerCamelCase`，如 `getOrNone`、`startsWith`、`binaryExponent`。源码库常把构造子限定在类型名下，如 `Option.some` 和 `Option.none`。泛型参数常用 `T`、`A`、`Elem` 等名称。

库中定理可用 `lowerCamelCase`，例如 `listGetOrNoneSomeIff`。定理也可采用含下划线的名称，并放在限定路径下，例如 `Nat.add_comm`。命名约定不改变标识符或限定名的词法。

## 3.3 注释

行注释从 `//` 延伸至换行符 LF 或文件末尾。块注释从 `/*` 开始，遇到第一个 `*/` 时结束，不支持嵌套。未闭合的块注释会报错。引号内的注释标记按文本处理。

```lym
// 行注释

/*
   块注释
*/
```

## 3.4 结构关键字

以下是词法分析器按大小写识别的全部关键字。具体语法仍受各章规则约束，例如受检类[不支持抽象方法](09-state-heap-snapshots.md#虚方法和绑定)。

```text
package import as public private protected internal trusted
fun mutual operator context withContext val var ghost type
class open abstract override inductive case object interface this super
theorem axiom law proof by with where forall exists result check
if else when in return while for break continue
is throw try catch finally
Prop Type Sort universe
Unit Nothing False Bool Int Nat unit true false
```

### 上下文中的标识符

下列词按普通标识符分词，在特定位置才有语法作用。例如，参数可以命名为 `decreases`，而 `#decreases { decreases }` 的第一个 `decreases` 引入下降量，第二个引用该参数。

| 位置 | 常用拼写 |
| --- | --- |
| [顶层声明](14-ebnf.md#文件与顶层声明) | `rulegroup`、`ref`、`native` |
| [计算属性](09-state-heap-snapshots.md#只读计算属性) | `get` |
| [运算符声明](05-declarations.md#运算符声明) | `prefix`、`postfix`、`infix`、`infixl`、`infixr` |
| [函数规格](14-ebnf.md#函数与规格) | `#pure`、`#transparent`、`#requires static`、`#ensures throws` |
| [调用之后](14-ebnf.md#调用与证据) | `using`、`gives` |
| [循环头](14-ebnf.md#语句与循环) | `progress`、`yield`、`done`、`#invariant`、`#decreases`、`#exits` |
| [值匹配的返回族](07-expressions-statements.md#显式返回族) | `motive` |

单行记录和类型别名之后可以直接开始 `mutual { ... }`、`rulegroup 名字 { ... }`、`ref interface` 或 `native 名字 for ...` 声明。仅出现上下文标识符时，仍可用它指代类型，例如 `type Label = Box<rulegroup>`。[相邻声明的解析测试](../../src/frontend/src/test/kotlin/lymc/frontend/EverydaySyntaxParserTest.kt)

`#` 是保留的规格前缀，不能声明为运算符。字符串中的 `#` 保持为文本。

### 复合符号

词法分析器先识别 `..<`，再识别 `==`、`!=`、`<=`、`>=`、`&&`、`||`、`->`、`=>`、`<-`、`|>` 和 `@@`。其中 `|>` 和 `@@` 须有可见的[运算符声明](05-declarations.md#运算符声明)才能使用。其他符号按 Unicode 码点读取。补充平面的一个符号占两个 UTF-16 码元。

自定义符号可以组合 ASCII 字符 `+ - * / % ! & | ^ ~ $` 和非 ASCII 的 Unicode 符号、其他标点、连接号（类别 `S*`、`Po`、`Pd`）。单独的 `|` 用于模式分支，拼写中不能包含 `//`、`/*` 或 `*/`。另可使用 `|>`、`@@` 和中缀 `@`。符号拼写不能混入标识符、引号、括号、空白或不可见的格式控制字符。

解析器在操作数之前匹配前缀，在操作数之后匹配中缀或后缀。每次选择该位置上最长的可见拼写。符号内部不能插入空白或注释，也不能拆开已识别的复合记号。若已声明中缀 `**`，则 `x**-y` 读作 `x ** (-y)`，`x * *y` 中的两个星号保持分开。

后缀符号须紧贴左边的操作数。声明后缀 `!` 后可以写 `n!`、`(n + 1)!`，空格、注释和换行都会阻断这种写法。`!flag` 仍以前缀否定开头，`x!=y` 中的 `!=` 是完整记号。`x²`、`Aᵀ`、`f'` 各是单个标识符。

中缀 `@` 要求左右紧邻空白，且前后记号与它在同一行，例如 `x @ y`。注解和证明动作仍写成 `@decisionFor(p)`、`@exact(h)` 等。[解析测试](../../src/frontend/src/test/kotlin/lymc/frontend/OperatorSyntaxTest.kt)

### 单词运算符

前缀和中缀还可使用一个完整的[普通标识符](#32-标识符)，例如 `sqrt`、`gcd`。关键字、`_`、`using` 和 `gives` 不可用作单词运算符。后缀只接受符号。

单词前缀与右边的首个记号须在同一行且有间隔。单词中缀还要求与左边的最后一个记号在同一行且有间隔。空格或不跨行的块注释都可以形成间隔。若相应声明可见，`sqrt x` 和 `48 gcd 18` 可以使用运算符语法，`sqrt(x)` 保留普通调用语法。[分组与调用](07-expressions-statements.md#运算符优先级与结合性)

## 3.5 字面量

宇宙层级与值级整数共享数字记号。值表达式中整数的类型由上下文和默认规则确定，见[字面量的类型](07-expressions-statements.md#71-字面量)。

### 十进制整数 token

从 BMP 十进制数字开始，词法分析器读取最长的连续十进制数字序列，保留原始字符和源码区间。例如 `-００١٢3x9` 依次产生 `-`、`００١٢3` 与 `x9` 三个记号。负号单独交给一元运算解析。值级整数接受前导零和混合 BMP 十进制数字，按各位十进制值解释为任意精度数。

值表达式和类型索引使用相同的整数读取规则。语言不限制 `Nat` 和 `Int` 字面量的十进制位数。若数值超出编译器宿主的任意精度整数表示容量，编译器在该记号处报告容量错误。指定定宽整数类型时还需检查相应类型的取值范围。例如 `9223372036854775808` 可以用作 `Int`，用作 `Int64` 时会报越界。实际处理能力也受可用内存和目标工件大小限制。 [JVM 整数常量](../implementation/native-execution.md#jvm-整数常量)

补充平面的数字（例如 `𝟟`）各自形成一个占两个 UTF-16 码元的符号记号，不能用作十进制整数。固定宇宙层级可使用任意 BMP 十进制数字，取值上限是 2147483646。后继 `+ 1` 的 `1` 必须使用该字面拼写。标准库的独立 ASCII 数字前缀函数有更窄的输入范围。 [ASCII 十进制前缀](../stdlib/checked-decimal-text.md#ascii-十进制前缀)

### Binary64 常量

十进制浮点常量使用受检构造函数，参数为符号、十进制整数系数和带符号指数。例如 `float64FromDecimal(false, 125, -2)` 表达 1.25，`float64FromDecimal(true, 0, 0)` 表达负零。源码没有小数点或科学计数法形式的浮点字面量。`Float64` 的舍入和范围错误由构造入口检查。 [数值转换](../stdlib/numbers.md#数值转换)

### 字符和字符串

单引号包围字符，双引号包围字符串。两者都支持以下转义。

| 写法 | 值 |
| --- | --- |
| `\n`、`\r`、`\t`、`\b`、`\f` | 换行、回车、制表、退格、换页 |
| `\'`、`\"`、`\\` | 单引号、双引号、反斜杠 |
| `\u` 后接四位十六进制数字 | 一个 UTF-16 码元，如 `\u6797` 表示 `林` |

转义后，字符字面量必须恰好含一个 UTF-16 码元。例如 `'林'` 与 `'\u6797'` 等价。补充平面的字符占两个码元，可写成字符串 `"𝟟"`，写成字符 `'𝟟'` 会报错。未知转义和缺少结束引号也会报错。
