# 数系

## 自然数

`Nat`、`Zero` 和 `Succ` 是通过普通归纳检查建立的基础数据。`plus`、`times`、`minus`、`natEqual` 和 `natLeBool` 在具体操作数上使用登记的运算规则，含变量时展开已检查的参考定义。注册绑定实际声明身份，顺序、整除、阶乘和质数的数学性质通过普通证明核验。 [内核规则](../kernel-rule-spec.md#3-conversion-and-assignability)

数字字面量在预期 `Nat` 的位置降低为非负的紧凑核心值，在预期 `Int` 或缺省整数位置使用带符号整数字面量。`Nat` 值与同值的 `Zero`、`Succ` 构造器项定义相等。需要分支时，消去器只观察当前一层，正数分支得到紧凑的前驱。项目运行的 `Nat` 实参和候选结果使用同一表示，显式认证由 kernel 检查最终等式。

泛型位置可以按具体数字要求 [`OfNat<A, n>`](../../prelude/lym/core/OfNat.lymx)。例如函数只用到 `0` 时，`context zero: OfNat<A, 0>` 就足够。解释由函数体定型时的[词法上下文](../language-reference/07-expressions-statements.md#71-字面量)决定，调用者传入的相应实例提供实际值。

`Nat` 的 `+`、`-`、`*`、`/`、`%` 从 `lym.math.nat` 导入，顺序比较从 `lym.math.nat.order` 导入，数值等号从 `lym.math.nat.compare` 导入。`Int` 的对应运算符从 `lym.math.int` 导入。`-` 的前缀形式适用于 `Int`，`Nat` 的二元减法截断到零。 [表达式规则](../language-reference/07-expressions-statements.md#日常比较与布尔值)

`lym.math.nat.division` 提供截断减法与正除数的 `natDivRem`。商余结果携带 `n = d*q + r` 及 `r < d` 的证明。源码定理连接余数为零与整除，并给出模同余的乘法相容性及规范余数唯一性。 商余（LymStdlib 的 `lym/math/nat/division/DivRem.lymx`） · 模同余（LymStdlib 的 `lym/math/nat/division/Modular.lymx`）

## 数学整数

`Int` 是任意精度整数。规范值使用带符号的 `BigInteger`。归纳消去需要观察符号时，`Int.NonNeg(n)` 表示非负值，`Int.NegSucc(n)` 表示 `-(n+1)`。两种观察分支都使用紧凑的 `Nat`。零具有唯一表示。

`lym.math.int` 提供 `natToInt`、`Int.toNatOrNone()` 和整数比较。`natToInt` 保留自然数的值。`value.toNatOrNone()` 返回 `Option<Nat>`，对非负值给出原幅值，对负值返回 `Option.none`。`intLess` 和 `intLessEqual` 在符号相同时比较对应的自然数，负数的幅值顺序相反。 [整数转换与比较](../../prelude/lym/math/int/Basic.lymx)

`intAdd`、`intSub`、`intNeg` 和 `intMul` 保留自然数差形式的源码规格与定理。具体值的计算使用紧凑表示，含变量的证明可展开参考定义。 [自然数差与加减](../../prelude/lym/math/int/Arithmetic.lymx) · [整数乘积](https://github.com/Ezrnest/LymStdlib/blob/main/stdlib/lym/math/int/product/Basic.lymx)

从 LymStdlib 的 `lym.text.operations` 导入 `String.parseInt` 后，可用 `text.parseInt()` 得到 `Result<Int, ParseError>`。接口接受 ASCII 十进制数字及可选的前导正负号。前导零与负零按整数值归一化。 [十进制解析与错误位置](checked-decimal-text.md)

动态宽度二进制表示（LymStdlib 的 `lym/math/int/binary/Basic.lymx`）将低位数和对应的 `SignedWord` 一起保存为 `BinaryInteger`。`binaryIntegerAdd` 和 `binaryIntegerSubtract` 接收相同低位数的两个 `SignedWord`，多保留一位来容纳结果。`binaryIntegerExtend` 按指定宽度保值扩展，`binaryIntegerNarrow` 返回窄值或溢出方向。宽度按位数计，表示和运算无需把数值展开为一元自然数。

[`Arithmetic.lymx`](https://github.com/Ezrnest/LymStdlib/blob/main/stdlib/lym/math/int/binary/spec/Arithmetic.lymx) 用 `binaryIntegerValue` 解释结果的数学整数值。`binaryIntegerAddExact` 和 `binaryIntegerSubtractExact` 分别证明结果等于两个操作数的 `wordInteger` 值经 `intAdd` 和 `intSub` 得到的值。`binaryIntegerAddCandidateExact` 将完整二进制结果的等式证书转换为候选值的加法等式。位宽转换（LymStdlib 的 `lym/math/int/binary/spec/conversion/Basic.lymx`）证明成功时值保持，缩窄失败时核验上溢或下溢。

内部认证检查的完整 `BinaryInteger` 结果包含符号、位和宽度。同宽 `SignedWord` 的比较使用 `wordLess`，[`wordLessExact`](https://github.com/Ezrnest/LymStdlib/blob/main/stdlib/lym/math/int/word/spec/comparison/Exact.lymx) 证明该判定等价于两数之差为负。

## 定宽算术的源码基础

`UInt16`、`Int32` 和 `Int64` 的回绕共享任意表示界上的范围、保值和余数定理。无符号上界为 `M` 时，余数模数为 `M + 1`。有符号代表元取自 `[-M-1, M]`，模数为 `2(M+1)`。LymStdlib 的 `lym.math.int.scalar` 提供一般同余定理，并实例化到三个类型的实际构造结果。 [参考定义与范围定理](../../prelude/lym/core/WordReference.lymx)

从 `lym.math.int` 导入的 `divRem(a, b)` 返回 `DivRem<Int>`。`a / b` 取商，`a % b` 取余数。三者使用同一非零除数前提。普通调用据该前提拒绝零除数并抛出 `ArithmeticException`，证明中需要静态证据。LymStdlib 的 `lym.math.int.division` 提供相关定理。`divRemDecomposition` 证明 `a = b*q + r`。`divRemRemainderNonnegative` 和 `divRemRemainderBound` 证明余数非负且严格小于 `intMagnitude(b)`。`divRemUnique` 核对满足这三条规格的商与余数分别等于 `divRem` 的结果。同时导入自然数和整数两个整包时，具名的 `divRem` 可用限定名或导入别名选择，运算符按操作数定型。 [整数商余入口](../../prelude/lym/math/int/EuclideanDivision.lym)

基础函数 `intDivRem` 将商和自然数余数组成 `Pair<Int, Nat>`。`intEuclideanResidue(value, predecessor)` 复用同一正除数计算，模数为 `Succ(predecessor)`。LymStdlib 的 `lym.math.int.residue.intResidueDivRem` 连接任意非零除数的商余与按其绝对值取模，定宽回绕的规格使用同一余数定义。 [基础商余实现](../../prelude/lym/math/int/Division.lymx)

定宽有符号除法通过 `intTruncatingDivRem` 计算精确商余，再将结果回绕到目标位宽。商的符号取决于两个输入的符号，非零余数保留被除数的符号，LymStdlib 的 `lym.math.int.division.intTruncatingDivRemSpec` 给出绝对值的分解和余数界。最小值除以负一按同宽回绕。 [向零除法](../../prelude/lym/math/int/TruncatingDivision.lymx)

[`SignedWord<lowWidth>`](https://github.com/Ezrnest/LymStdlib/blob/main/stdlib/lym/math/int/word/Basic.lymx) 以长度索引的低位向量和一个符号位表示补码。若低位的无符号值为 `U`，位宽为 `w = lowWidth + 1`，符号位是 `1` 时，该值解释为 `U − 2^(w−1)`，符号位是 `0` 时解释为 `U`。运行使用位和宽度索引，因而 64 位极值的表示不依赖展开 `2^63` 个 `Succ`。

加法与减法复用同一个从低位开始的进位过程。减法在读取右操作数时逐位取反，以真作为初始进位，并在两个符号列上也使用取反后的右符号。`wordFullAdder` 与 `wordFullSubtractor` 分别证明单个位的进位与借位算术等式。`wordAddCheckedSpec` 和 `wordSubCheckedSpec` 证明任意位宽上，直接计算低位并检查符号等价于先扩宽运算再缩窄。`wordNarrowSignExtend` 证明扩展再缩窄取得原值。缩窄失败时，数学库通过 `Result` 返回 `WordRangeFailure`，供规格区分上溢和下溢。

独立的数学解释包（LymStdlib 的 `lym/math/int/word/spec/Basic.lymx`）通过 `wordInteger` 将低位的无符号值与符号权重之差规范化为 `Int`。`wordIntegerBalance` 给出该差的自然数平衡等式，`wordIntegerSignExtend` 证明任意宽度上符号扩展保持整数值。`lym.math.int.word.spec.column` 的 `wordRippleCarryExact` 证明低位电路输出的无符号值（包含额外进位）等于左输入、按模式逐位取反的右输入与输入进位之和。`wordAddWithCarryExact` 对应加法的原样读取模式。这些定义供规格与证明使用。

`wordAddWideExact` 与 `wordSubWideExact`（LymStdlib 的 `lym/math/int/word/spec/addition/AWide.lymx`） 证明任意位宽的扩宽加减法在 `wordInteger` 下分别等于 `intAdd` 与 `intSub`。自然数差的规范化定理允许直接交换符号分量并计算，证明适用于有共同偏移的输入。`wordAddCheckedExact` 和 `wordSubCheckedExact` 将该规格应用到实际成功的定宽结果。 定宽加减规格（LymStdlib 的 `lym/math/int/word/spec/addition/Basic.lymx`）

任意多位的转换由 `wordExtendTo` 和 `wordNarrowTo` 提供。缩窄保留指定数量的低位，并检查略去的各位与原符号一致。`wordNarrowExactlyWhenExtended` 证明缩窄得到指定结果的充要条件是把该结果符号扩展后等于原值。`wordIntegerExtendTo` 和 `wordIntegerNarrowTo` 证明扩宽及成功缩窄保持数学整数值。转换和其数值规格分别按需导入。 [转换源码](https://github.com/Ezrnest/LymStdlib/blob/main/stdlib/lym/math/int/word/conversion/Basic.lymx) · 数值规格（LymStdlib 的 `lym/math/int/word/spec/conversion/Basic.lymx`）

缩窄到含 `width` 个低位和一个符号位的目标时，`wordIntegerNarrowInRange` 证明成功结果对应 `[-2^width, 2^width)`。`wordIntegerNarrowAbove` 证明上溢时原值大于等于 `2^width`，`wordIntegerNarrowBelow` 证明下溢时原值严格小于 `-2^width`。这些证明针对实际转换的 `Result`。 成功区间（LymStdlib 的 `lym/math/int/word/spec/conversion/Interval.lymx`） · 溢出方向（LymStdlib 的 `lym/math/int/word/spec/conversion/failure/Basic.lymx`）

[`lym.math.int.word.range`](https://github.com/Ezrnest/LymStdlib/blob/main/stdlib/lym/math/int/word/range/Checked.lymx) 的 `wordDecrementPositive` 和 `wordIncrementInRange` 通过 `#requires static` 要求调用者分别证明输入为正，或非负且小于最大值。两者利用范围定理证明减一或加一得到的 `Result` 必成功，再用 `resultSuccess` 提取同宽结果。

`lym.math.int.word.range.comparison` 中的 `wordLessZeroPositive` 证明 `wordLess(width, wordZero(width), value)` 与 `wordPositive(width, value)` 相等。[`wordDecrementAboveZero`](https://github.com/Ezrnest/LymStdlib/blob/main/stdlib/lym/math/int/word/range/comparison/Guarded.lymx) 用正数分支的比较证据满足 `wordDecrementPositive` 的前提。零和负数保持原值。

[`wordMulWide(width, left, right)`](https://github.com/Ezrnest/LymStdlib/blob/main/stdlib/lym/math/int/word/multiplication/Basic.lymx) 直接返回 `SignedWord<plus(width, Succ(width))>`。`width` 只计低位，加上符号位后，乘积的总位数是输入的两倍。`wordMulWideExact` 证明乘积按 `wordInteger` 解释等于两输入数学整数值的 `intMul` 结果。

底层的 [`wordProductCandidate`](https://github.com/Ezrnest/LymStdlib/blob/main/stdlib/lym/math/int/word/multiplication/algorithm/Basic.lymx) 返回 `Result`。任一操作数为零时直接返回双宽零。其余情况先去掉两边幅值的前导零，在位列表上用移位与加法计算乘积，保留全部进位，再补齐到双宽位向量并检查符号位容量。[`wordProductCandidateSame` 和 `wordProductCandidateExact`](https://github.com/Ezrnest/LymStdlib/blob/main/stdlib/lym/math/int/word/spec/multiplication/WordZeroMultiplication.lymx) 分别证明零值短路与通用位列表实现结果相同，以及候选结果必成功且数值精确。`wordMulWide` 据此用 `resultSuccess` 提取乘积。

`wordListMultiplyExact` 证明位列表的无符号值等于输入幅值的自然数乘积。`wordPadBitsExact` 证明当该值小于输出位权时，补位必成功且保持数值。`intMulDifferences` 给出整数乘法对自然数差表示的一致性。 位列表规格（LymStdlib 的 `lym/math/int/word/bits/spec/Basic.lymx`） · 补位规格（LymStdlib 的 `lym/math/int/word/bits/spec/Width.lymx`） · [整数乘积](https://github.com/Ezrnest/LymStdlib/blob/main/stdlib/lym/math/int/product/Basic.lymx)

`wordMulChecked(width, left, right)` 将双宽乘积缩窄到原位宽，返回 `Result<SignedWord<width>, WordRangeFailure>`。[`Bounds.lymx`](https://github.com/Ezrnest/LymStdlib/blob/main/stdlib/lym/math/int/word/multiplication/Bounds.lymx) 中的 `wordMulCheckedExact` 将双宽定理与成功缩窄保持整数值的定理组合，证明定宽乘法成功时返回精确乘积。

对实际返回的乘法错误，`wordMulCheckedAbove` 证明 `intMul` 的乘积大于等于 `2^width`，`wordMulCheckedBelow` 证明乘积严格小于 `-2^width`。[三位补码示例](https://github.com/Ezrnest/LymStdlib/blob/main/examples/math/src/examples/Words.lymx) 的范围为 `[-4, 3]`，`2 × 2` 上溢，`(-4) × 2` 下溢。

[`wordNarrowFitsExactlyInRange`](https://github.com/Ezrnest/LymStdlib/blob/main/stdlib/lym/math/int/word/spec/conversion/range/Basic.lymx) 和 `wordMulCheckedFitsExactlyInRange` 证明实际缩窄以及实际定宽乘法恰在相应数学整数落入目标区间时成功。调用方可用这些定理将数学范围证据转成对应 `Result` 的成功证据。

`wordAddCheckedFitsExactlyInRange` 和 `wordSubCheckedFitsExactlyInRange` 对实际加减法给出同样的充要条件。`wordAddCheckedErrorBound` 和 `wordSubCheckedErrorBound` 证明实际错误对应数学和或差的上下界，复用一位缩窄的错误方向证明。 加减法成功条件（LymStdlib 的 `lym/math/int/word/spec/addition/range/Basic.lymx`） · 加减法错误规格（LymStdlib 的 `lym/math/int/word/spec/addition/failure/Basic.lymx`）

## 核心定宽整数

`lym.core` 提供 `UInt16`、`Int32` 和 `Int64`。导入 `lym.core.*` 可用同宽加、减、乘、一元取负及数值比较。精确结果模 `2^位宽`，再按无符号或有符号补码解释。源码通过 `uint16ToNat`、`int32ToInt` 和 `int64ToInt` 取得数学值。`*Wraps` 定理连接实际运算与回绕公式，`*Exact` 定理在结果满足范围时给出精确值等式。 [无符号定义](../../prelude/lym/core/UInt16.lymx) · [有符号定义](../../prelude/lym/core/Int32.lymx)

`int32AddChecked`、`int64MultiplyChecked` 等显式接口返回范围内的精确计算结果，超出目标类型上下界时抛出原生 `ArithmeticException`。`UInt16` 的范围为 `0..65535`。扩宽保持数值。缩窄可选保留低位的 `narrowInt64Wrapping`，或可失败的 `narrowInt64Checked`。整数源码字面量按目标位宽检查。 [Java `Math.addExact`](https://docs.oracle.com/en/java/javase/25/docs/api/java.base/java/lang/Math.html#addExact(int,int)) · [定宽乘法示例](../../tests/fixtures/language/checked-fixed-multiplication.lym) · [受检恢复示例](../../tests/fixtures/language/checked-fixed-integers.lym) · [回绕转换](../../prelude/lym/core/WordConversions.lymx) · [抛出溢出的转换](../../prelude/lym/core/WordConversionsChecked.lym)

`uint16DivRem`、`int32DivRem`、`int64DivRem` 同时返回同宽商余，前提是除数非零。符号规则对齐 JVM，`-7` 除以 `3` 得到 `(-2, -1)`，有符号最小值除以负一得到最小值和零。 [Java 商余规则](https://docs.oracle.com/javase/specs/jls/se25/html/jls-15.html#jls-15.17.2)

## Binary64 值与比较

[`lym.core` 的 binary64 定义](../../prelude/lym/core/Float64.lymx) 用带范围证明的 `Nat` 保存 `Float64Bits`。接收无符号 64 位整数或符号、11 位偏置指数和 52 位小数字段。字段越界时返回 `Option.none`。原始位比较保留 NaN 的符号位和全部载荷。

`float64FromBits` 将所有 NaN 编码归一为同一个 `Float64` 值，`float64ToBits` 将其编码为 `0x7ff8000000000000`。其他编码原样往返，包含正负零、次正规值和无穷。`float64FiniteParts` 返回有限值的独立符号位、整数有效数和二进制指数，其幅值为有效数乘以对应的二的幂。带符号零的有效数为零。

导入 `lym.core.*` 后，`Float64` 的 `==` 用 `float64Equal` 判定核心等式 `Eq`，`!=` 取其否定。需要 IEEE 754 数值相等语义时，显式调用 `float64NumericEqual(a, b)`。

| 操作数 `a` 与 `b` | `a == b` | `float64NumericEqual(a, b)` | `float64Compare(a, b)` |
| --- | --- | --- | --- |
| 两者都是 `float64NaN` | `true` | `false` | `unordered` |
| 仅一个是 NaN | `false` | `false` | `unordered` |
| 正零 `float64Zero(false)` 与负零 `float64Zero(true)` | `false` | `true` | `equal` |

其余输入的两种相等判定一致。遇到 NaN 时，`float64Less` 和 `float64LessEqual` 也返回 `false`。 [JLS §4.2.3](https://docs.oracle.com/javase/specs/jls/se25/html/jls-4.html#jls-4.2.3) · [Java 25 的编码约定](https://docs.oracle.com/en/java/javase/25/docs/api/java.base/java/lang/Double.html#doubleToLongBits(double))

`float64EqualIff(a, b)` 证明 `float64Equal(a, b) == true` 与 `a == b` 等价。`float64DecidableEq(a, b)` 据此提供 `Decidable<a == b>`。数值相等本身不能用于等式改写，例如正负零的符号位不同。 [等式与改写](../language-reference/06-types-and-propositions.md#66-等式类型)

定宽数值的装箱和原生布局须保持各自的值、运算与比较规则。具体比较能否用于逻辑替换取决于声明的规律。 [逻辑等式和引用身份](../roadmap/value-reference-semantics.md#等式身份比较和哈希)

`float64Add` 和 `float64Subtract` 将两个有限值的有效数对齐到较小的二进制指数，先求精确整数和或差。`float64Multiply` 与 `float64Divide` 保留精确的整数乘积或有理商及相应的二进制指数。四种运算复用同一个参考舍入函数，按精确值选择输出指数，通过有界按位商余数执行一次最近偶数舍入。比较余数的两倍与除数决定舍入方向，正中时保留末位偶数。结果包含正常、次正规、带符号零或无穷，未定义的特殊值组合返回规范 NaN。导入这些定义即可用 `+`、`-`、`*` 和 `/`，求值按源码顺序逐步舍入。 [参考舍入](../../prelude/lym/core/Float64Rounding.lymx) · [JVMS §2.8](https://docs.oracle.com/javase/specs/jvms/se25/html/jvms-2.html#jvms-2.8)

具体 `Float64` 的四则运算、取负和 IEEE 数值比较由内核和执行器使用 JVM `double` 运算，浮点结果按规范编码返回。参考定义用于符号归约和证明。

### 数值转换

`float64FromNat` 和 `float64FromInt` 对任意精度输入执行一次最近偶数舍入。零转成正零，超出有限值舍入范围的输入转成对应符号的无穷。两种入口共用四则运算的有理数舍入。 [JLS §5.1.2](https://docs.oracle.com/javase/specs/jls/se25/html/jls-5.html#jls-5.1.2)

`float64TruncateToInt` 对有限值向零取整，并返回是否精确。它将正零和负零都转换成整数零，分别报告 NaN 与带符号无穷。`float64ToIntExact` 要求没有小数部分，遇到小数时返回含截断值的错误。`float64ToNatExact` 再拒绝负整数。目标为任意精度整数，有限结果可超过 64 位。数值转换共用 binary64 舍入与商余计算。 [转换源码](../../prelude/lym/core/Float64Conversions.lymx) [JLS §5.1.3](https://docs.oracle.com/javase/specs/jls/se25/html/jls-5.html#jls-5.1.3)

源码用 `float64FromDecimal(negative, coefficient, exponent)` 构造十进制常量。它直接舍入该符号下的精确值 `coefficient × 10^exponent`。系数范围为 `0 <= coefficient < 10^768`，超出范围返回 `coefficientTooWide`。指数为任意 `Int`。非零值舍入为无穷或零时分别返回带符号的 `overflow` 或 `underflow`。非零次正规数正常返回，零系数按所给符号生成零。举例来说，负的 0.00125 写作 `float64FromDecimal(true, 125, -5)`。 [字面量语法](../language-reference/03-lexical-conventions.md#binary64-常量) · [JLS §3.10.2](https://docs.oracle.com/javase/specs/jls/se25/html/jls-3.html#jls-3.10.2)
