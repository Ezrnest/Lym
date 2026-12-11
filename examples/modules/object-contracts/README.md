# 绑定虚方法的独立发布与执行

该目录保存绑定方法、异常身份和引用协议的组合规格。

`demo.main` 分配一个 `Child`，通过同一对象的 `Base` 视图保存 `base.put`。这个局部函数承诺终止，正常返回 `true`，只可写入原接收者的 `count`。子类在调用父实现前将实参加一。客户先用 4 正常调用，再用 7 和一个已有的异常对象调用。父实现在抛出前已写入 8。异常处理器检验捕获的是原异常、父类视图与接口视图指向同一对象，并分别读取 `count`、虚方法 `read()` 的结果和兄弟字段 `spare`。完整源码见[提供方](src/counter/Counter.lym)和[客户](src/demo/Main.lym)。

当前安装版用 `--case bound-slot --rejections` 检查带前件的父类虚槽、绑定方法及同型接收者的拒绝情形。此目录的引用协议异常场景保留原规格，适用范围见[当前语言能力](../../../doc/language-reference/capabilities.md)。[删源客户与运行命令](../hybrid-computation/README.md#v043-异常事务泛型容器与环形链表)
