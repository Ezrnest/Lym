# 已检查文本模型

[`lym.core.String`](../../prelude/lym/core/String.lymx) 的公开字段 `units` 是 `List<Char>`。每个 [`Char`](../../prelude/lym/core/Char.lymx) 包装一个 `UInt16`，通过 `codeUnit` 暴露该整数。原生字符串紧凑保存同一 UTF-16 码元序列，涵盖 NUL、代理对和独立代理码元。字符和字符串字面量分别产生 `Char` 和 `String`。

`charCode` 投影码元的数学自然数值。[`CodeUnit.lymx`](../../prelude/lym/text/CodeUnit.lymx) 用 `UInt16` 的范围证据证明 `charCodeBound`，即 `natLe(Succ(charCode(value)), charCodeLimit)`。修改投影后，原范围证书会被拒绝。文本相等由泛型列表比较和码元比较的反射定理得到。拼接长度和切片重建直接使用泛型的列表定理。

`value.length`、下标和切片端点使用以码元为单位的 `Size`，`.indices` 返回对应的半开范围。`value[i]` 的前提是 `textInBounds(value, i.toNat)`，读取结果是 `Char`。`value.getOrNone(i)` 返回 `Option<Char>`，越界返回 `Option.none`。`value.substring(start, end)` 需要 `start.toNat ≤ end.toNat ≤ value.length.toNat` 的证据，`.take(count)` 和 `.drop(count)` 按输入长度截断。 [标准索引接口](conditionals-and-indexing.md#标准索引接口)

`value.isEmpty()` 对原生长度判零，紧凑字符串可以直接读取长度。`value.isNotEmpty()` 取同一结果的反值。`Empty.lymx` 证明 `value.isEmpty() == true`、码元序列等于空 List 和 `textLength(value) == Zero` 三者等价，并给出非空判定的对应定理。回归同时检查结果证书和长字符串的判空分配量。 [判空定理](../../prelude/lym/text/Empty.lymx)

空白表来自 Unicode 15.1.0 的 `UnicodeData.txt`，SHA-256 为 `2fc713e6a31a87c4850a37fe2caffa4218180fadb5de86b43a143ddb4581fb86`。采用类别 Zs、Zl、Zp，加上 U+0009 至 U+000D 和 U+001C 至 U+001F，共 28 个 BMP 码元。完整码元表在 LymStdlib 的 `lym.text.whitespace`，判定计算使用同一个源码数据。来源为 [UnicodeData 15.1.0](https://www.unicode.org/Public/15.1.0/ucd/UnicodeData.txt)，分类规则参考 [Kotlin isWhitespace](https://kotlinlang.org/api/core/kotlin-stdlib/kotlin.text/is-whitespace.html)。

`charWhitespaceTable` 是这些精确 `Char` 常量构成的固定 List，按四个七项的源码块拼接，避免很深的源码表达式。`charWhitespaceMember` 用等式与析取定义成员关系，独立于布尔相等实现；`charIsWhitespaceIff` 证明布尔判定为真恰好等价于成员关系，`charIsWhitespaceSound` 与 `charIsWhitespaceComplete` 分别提供两个方向。底层 `charTableAnyEqualIff` 对任意字符表成立。回归逐项检查全部 28 个成员及相邻非成员，并替换固定表中的成员，确认原成员证书会被拒绝。

文本运算和证明从 `lym.text` 导入。已登记的长度、拼接、相等、访问和截取可直接归约原生文本。序列归纳使用 `value.units` 提供的码元列表。半开切片可在代理对中间切开并保留所选码元。 [内核转换规则](../kernel-rule-spec.md#3-conversion-and-assignability)

`CSearch.lymx` 给出按码元精确匹配的前缀、后缀、首个位置与包含查询。`.indexOfOrNone(pattern)` 返回 `Option<Size>`，`textIndexOfOrNoneToNat` 将结果连接到自然数位置规格。前缀判定与“输入可分解成前缀和后缀”的独立规格等价，查找返回的位置满足递归位置匹配关系。空模式从位置零命中。

`DSplit.lym` 使用有首段的 `TextParts` 表示拆分结果。单字符分隔保留首尾和连续分隔产生的空段，对任意文本与分隔码元证明 `textJoin(textSplit(value, separator), charToText(separator)) == value`。回归同时检查连续空段的具体结构，并把丢掉空段的实现改动送回通用证明验证。

`Slice.lym` 证明安全字符访问的实际内容，并从 `start <= end <= length` 推导切片长度恰为 `end - start`。`ETrim.lym` 对任意字符谓词证明裁剪结果首尾干净、重复裁剪结果不变，且原输入可分解为全为空白的前缀、输出内容与全为空白的后缀。默认 `textTrim` 将谓词实例化为固定 Unicode 空白判定。

切片内容还满足完整重建规律，原文等于取出的前缀、目标切片和后缀依序拼接。`CSearch.lym` 的独立位置规格要求命中前每个位置均不匹配；它与查询返回该位置等价，并证明返回索引不超过文本长度、对应位置具有精确的前后缀分解，以及返回 none 与不存在任何匹配等价。末尾匹配也与独立的后缀分解规格等价。

## 分块校验

`lym.core.UInt8` 以带范围证据的无符号数表示原始字节。`lym.text.incremental` 的 `decodeUtf8Chunks` 按块处理这些字节，在块间保存尚未完成的字符和已处理的字节数。首字节和续字节按数值区间核验，超长编码、代理区编码和超出 Unicode 范围的编码会返回错误。返回的 `invalidUtf8Byte` 指向第一个非法字节，`incompleteUtf8` 指向未完整编码字符的起点。位置从零开始。 [RFC 3629 第 4 节](https://www.rfc-editor.org/rfc/rfc3629#section-4)

`decodeUtf8Partition` 证明任意分块与合并后的解码结果相等，等式包括错误及其位置。`validateUtf16Chunks` 接收已有的 `String` 块，保留合法的代理对并按零起点码元位置报告第一个未配对的代理码元。通用 `String` 仍能表示单独代理码元，是否校验由入口选择。 分块解码源码（LymStdlib 的 `lym/text/incremental/Decode.lymx`）
