# 已检查的十进制文本解析与显示

`lym.text.operations` 提供 `String.parseNat()` 和 `String.parseInt()`，分别返回 `Result<Nat, ParseError>` 和 `Result<Int, ParseError>`。`textParseNat` 是自然数解析的参考定义，`textToNatOrNone` 将它的结果转换为 `Option<Nat>`。数字分类和数值规格在 `lym.text.decimal.model` 中定义。

两种解析都要求至少一位 ASCII 十进制数字，允许前导零。整数解析还接受一个前导 `+` 或 `-`，并将负零归一化为零。空串和仅有符号的整数输入返回 `ParseError.empty`。`ParseError.invalidDigit(position, character)` 保存首个非法码元及其在原输入中的位置。`position: Nat` 从零开始按 UTF-16 码元计数，前导符号占一个位置。空白、下划线及非 ASCII 的数字均属于非法码元。

`DecimalDigit` 是十种数字的有限源码类型，`decimalDigitChar` 编码 ASCII 码元，`charDecimalDigit` 使用已证明的列表查找与字符相等判定。编码后的数字一定能读回，成功读取的码元一定等于该数字的编码，拒绝的码元与任意数字编码都不相等。

独立规格 `DecimalText<units, number>` 保存完整输入对应的非空数字序列及其位值。`textParseNatSound` 与 `textParseNatComplete` 分别证明解析成功符合该规格，以及符合规格的输入能解析成功。位值由从低位到高位的十进制展开定义，解析前对每个输入码元进行数字验证。

`DecimalDecodeFailure` 记录由有效数字组成的前缀、首个非法码元和准确位置。`NatParseFailure` 另包括空输入。错误的 soundness 与 completeness 定理同时检查失败条件和错误内容，覆盖整个输入。`textToNatOrNone` 通过同一个自然数解析器转换结果，成功值及失败分支有通用定理。

Lym 仓库中的十进制示例以 `ParseFailure` 表达失败，覆盖前导零、空输入、符号、非 ASCII 数字和代理码元的错误位置。 [十进制解析](../../tests/fixtures/language/packages/examples/dailyParseResults/daily-parse-results.lym)

## 可配置的十进制前缀

`lym.text.decimal.scanDecimalPrefixWith` 对给定的码元分类函数读取最长的连续数字前缀，返回有限类型 `DecimalDigit` 的非空序列和未消费的 UTF-16 余串。归纳关系 `DecimalPrefixScan` 记录接受的每个码元及其对应数字，并以输入结束或第一个不接受的码元为边界。通用定理证明扫描结果满足该关系，且满足关系的结果与真实扫描一致。`scanDecimalPrefixRestAtOffset` 另证明从输入跳过已读取的数字数目恰好得到余串，可用于检查宿主偏移的转换。数字序列保留前导零，可直接作为紧凑整数转换的输入。

## ASCII 十进制前缀

`lym.text.decimal.scanAsciiDecimalPrefix` 使用 `charDecimalDigit` 实例化同一份扫描实现，从 UTF-16 码元序列的开头读取连续 ASCII 数字。`Option.some` 保存至少一位数字和原余串。通用定理证明数字编码与余串连接后等于输入，余串为空或以非 ASCII 数字开头，并证明每个满足这些条件的非空前缀都能被扫描得到。`Option.none` 恰好表示空输入或首码元无 ASCII 数字编码。

`decimalTokenPrefixValue` 使用 `decimalValue` 解释位值。扫描只构造数字序列，不受字长限制。普通 `Nat` 的位值解释适合规格和小规模执行。该接口扫描库中的 ASCII 十进制文本。源码字面量遵循[十进制整数的词法规则](../language-reference/03-lexical-conventions.md#十进制整数-token)。

`scanAsciiDecimalPrefixLookahead` 证明余串在词法边界截到至多一个码元后，扫描仍返回同一数字序列和截短后的余串。源码调用者可用它证明截短扫描窗口时的结果关系。

## 十进制数字的二进制幅值

`lym.text.decimal.bits.decimalBits` 将高位在前的 `List<DecimalDigit>` 转换为低位在前的 `List<Bool>`。空序列表示零，输入可含前导零。按高位到低位累积十进制数值。每处理一位数字，就遍历当前二进制幅值一次，用 0 到 9 的进位完成乘十并加上该位。`decimalBitsValue` 对任意数字序列证明输出的二进制位值等于 `decimalValue` 给出的数值。其中 `Nat` 只用于规格和证明，取值的可执行定义用二进制列表表示幅值。

`lym.text.decimal.token.scanDecimalTokenBits` 将参数化的扫描器与二进制取值组合。成功时返回幅值、已消费的码元数和原余串，`scanDecimalTokenBitsSound` 将它们与同一个词法前缀关联起来。它也证明空结果只发生在没有非空数字前缀时。
