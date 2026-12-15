# IntelliJ IDEA 的 Lym 语法高亮

1. 在 IDEA 的 **Settings → Editor → TextMate Bundles** 中点 **+**，选择本目录 `tools/lym-textmate`。
2. 应用设置，分别打开 [verified-loop-countdown.lym](../../tests/fixtures/language/verified-loop-countdown.lym) 和 [Main.lymx](../../tests/fixtures/language/checked-tree-iteration/app/Main.lymx) 查看效果。更新后若编辑器仍显示旧高亮，在同一设置页移除并重新添加该目录。

如果设置里找不到 **TextMate Bundles**，到 **Settings → Plugins → Installed** 启用 IDEA 自带的 **TextMate Bundles**。如果 `*.lym` 或 `*.lymx` 已关联到其他文件类型，在 **Editor → File Types** 移除对应关联。

两个后缀共用 `source.lym`。高亮覆盖函数签名后的内置规格（如 `#total`）、具名前提 `#requires { h: P }`、调用证据 `f(x) using (p) gives (h)`、循环契约和函数效果。声明注解 `@decisionFor(P)`、`@intrinsic("…")`、`@tactic` 与证明动作 `@exact(given)`、`@closeWith(given)` 使用不同的 TextMate scope。

在 `operator("!", postfix, 90)` 中，`postfix` 与 `prefix`、`infixl` 等共用运算符位置的高亮。单词运算符的可见性由编译器确定，`48 gcd 18` 中的 `gcd` 按普通标识符显示。`val size: Size get()` 的取值器标记与声明写在同一行时，`get` 按修饰符显示。`fun get()` 和 `xs.get(i)` 仍按普通名字显示。可用 [ArrayList](../../examples/verified-collections/array-list/stdlib/lym/collections/arraylist/ArrayList.lym) 对照两种用法。

TextMate 根据词法和相邻标记着色，部分上下文关键字依赖同一行的相邻标记。IDEA 使用当前配色方案显示这些 scope。前提证据和 `.lymx` 的全函数约束由 Lym 编译器检查。 [Lym 词法规则](../../doc/language-reference/03-lexical-conventions.md) · [函数契约](../../doc/language-reference/10-contracts.md)
