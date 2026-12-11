# Fact 与条件成员关系

`Fact<P>` 显式携带命题证据。构造 Fact 需要实际证明，读取其中证据仍是普通归纳投影；不能通过实例登记或缺省查找凭空制造前提。

`lym.logic.membership` 用显式 `member: A -> B -> Prop` 表示元素与容器关系，两个载体保留独立层级，不绑定到 List。条件成员规律将 ite/dite 的决定证据与相应容器分支连接。

程序可以选择容器后证明具体成员与实际内容，但命题成员关系不自动给出可执行搜索。涉及判断时应提供显式 Decidable 或 Bool 反射证据，见 [判定程序](decidable-programs.md) 与 [条件索引](conditionals-and-indexing.md)。

定义、归纳载体和定理分别从当前源码取得真实 checked 产物，见 [现场证据](../implementation/stdlib-check.md)。
