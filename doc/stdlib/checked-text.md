# 已检查文本模型

[`lym.core.String`](../../prelude/lym/core/String.lymx) 的公开字段 `units` 是 `List<Char>`。每个 [`Char`](../../prelude/lym/core/Char.lymx) 包装一个 `UInt16`，通过 `codeUnit` 暴露该整数。原生字符串紧凑保存同一 UTF-16 码元序列，涵盖 NUL、代理对和独立代理码元。字符和字符串字面量分别产生 `Char` 和 `String`。

`charCode` 投影码元的数学自然数值。[`CodeUnit.lymx`](../../prelude/lym/text/CodeUnit.lymx) 用 `UInt16` 的范围证据证明 `charCodeBound`，即 `natLe(Succ(charCode(value)), charCodeLimit)`。修改投影后，原范围证书会被拒绝。文本相等由泛型列表比较和码元比较的反射定理得到。拼接长度和切片重建直接使用泛型的列表定理。

`value.length`、下标和切片端点使用以码元为单位的 `Size`，`.indices` 返回对应的半开范围。`value[i]` 的前提是 `textInBounds(value, i.toNat)`，读取结果是 `Char`。`value.getOrNone(i)` 返回 `Option<Char>`，越界返回 `Option.none`。`value.substring(start, end)` 需要 `start.toNat ≤ end.toNat ≤ value.length.toNat` 的证据，`.take(count)` 和 `.drop(count)` 按输入长度截断。 [标准索引接口](conditionals-and-indexing.md#标准索引接口)

`value.isEmpty()` 对原生长度判零，紧凑字符串可以直接读取长度。`value.isNotEmpty()` 取同一结果的反值。LymStdlib 的 `lym.text.laws` 证明 `value.isEmpty() == true`、码元序列等于空 List 和 `textLength(value) == Zero` 三者等价，并给出非空判定的对应定理。

空白表来自 Unicode 15.1.0 的 `UnicodeData.txt`，SHA-256 为 `2fc713e6a31a87c4850a37fe2caffa4218180fadb5de86b43a143ddb4581fb86`。采用类别 Zs、Zl、Zp，加上 U+0009 至 U+000D 和 U+001C 至 U+001F，共 28 个 BMP 码元。完整码元表在 LymStdlib 的 `lym.text.whitespace`，判定计算使用同一个源码数据。来源为 [UnicodeData 15.1.0](https://www.unicode.org/Public/15.1.0/ucd/UnicodeData.txt)，分类规则参考 [Kotlin isWhitespace](https://kotlinlang.org/api/core/kotlin-stdlib/kotlin.text/is-whitespace.html)。

从 [`lym.text.whitespace`](https://github.com/Ezrnest/LymStdlib/blob/main/stdlib/lym/text/whitespace/Basic.lymx) 导入 `value.isWhitespace()`。该方法用 `charWhitespaceTable.contains(value, charEqual)` 查询这 28 个字符。`charIsWhitespaceIff` 通过 `listContainsTrueIff` 和 `charEqualIff` 证明 `value.isWhitespace() == true` 与 `listMember(charWhitespaceTable, value)` 等价。

基础文本运算从 Prelude 的 `lym.text` 导入。已登记的长度、拼接、相等、访问和截取可直接归约原生文本。序列归纳使用 `value.units` 提供的码元列表。半开切片可在代理对中间切开并保留所选码元。 [内核转换规则](../kernel-rule-spec.md#3-conversion-and-assignability)

## 查找、拆分与裁剪

从 LymStdlib 的 `lym.text.operations` 导入查找、拆分、重组和裁剪方法。[文本示例](https://github.com/Ezrnest/LymStdlib/blob/main/examples/math/src/examples/Text.lymx) 展示了这些方法的组合与证明。

[`CSearch.lymx`](https://github.com/Ezrnest/LymStdlib/blob/main/stdlib/lym/text/operations/CSearch.lymx) 中的 `startsWith`、`endsWith` 和 `contains` 按码元精确匹配。`value.indexOfOrNone(pattern)` 返回 `Option<Size>`，`textIndexOfOrNoneToNat` 将结果连接到自然数位置规格。命中位置不超过文本长度，能把输入分解为前缀、模式和后缀，且此前每个位置均不匹配。空模式从位置零命中。`Option.none` 等价于不存在任何匹配。前缀与后缀判定各自与对应的分解规格等价。

[`DSplit.lymx`](https://github.com/Ezrnest/LymStdlib/blob/main/stdlib/lym/text/operations/DSplit.lymx) 内部用 `TextParts` 保证至少有一段。`value.split(separator)` 返回 `List<String>`，保留首尾和连续分隔产生的空段。空输入得到一个空字符串组成的列表。`textJoinSplit` 对任意文本与分隔码元证明 `value.split(separator).joinToString(charToText(separator)) == value`。

[`ETrim.lymx`](https://github.com/Ezrnest/LymStdlib/blob/main/stdlib/lym/text/operations/ETrim.lymx) 对任意字符谓词证明 `value.trimWith(predicate)` 的非空结果首尾均不满足该谓词，重复裁剪结果不变。原输入可分解为被裁掉的前缀、输出内容和被裁掉的后缀，去掉的每个码元都满足谓词。`value.trim()` 使用固定的 Unicode 空白判定。

LymStdlib 的 `lym.text.laws` 还证明安全字符访问的实际内容，并从 `start <= end <= length` 推导切片长度恰为 `end - start`。原文等于取出的前缀、目标切片和后缀依序拼接。

## 分块校验

`lym.core.UInt8` 以带范围证据的无符号数表示原始字节。`lym.text.incremental` 的 `decodeUtf8Chunks` 按块处理这些字节，在块间保存尚未完成的字符和已处理的字节数。首字节和续字节按数值区间核验，超长编码、代理区编码和超出 Unicode 范围的编码会返回错误。返回的 `invalidUtf8Byte` 指向第一个非法字节，`incompleteUtf8` 指向未完整编码字符的起点。位置从零开始。 [RFC 3629 第 4 节](https://www.rfc-editor.org/rfc/rfc3629#section-4)

`decodeUtf8Partition` 证明任意分块与合并后的解码结果相等，等式包括错误及其位置。`validateUtf16Chunks` 接收已有的 `String` 块，保留合法的代理对并按零起点码元位置报告第一个未配对的代理码元。通用 `String` 仍能表示单独代理码元，是否校验由入口选择。 分块解码源码（LymStdlib 的 `lym/text/incremental/Decode.lymx`）
