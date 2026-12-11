# 标准库依赖的解析错误

已通过直接或传递导入到达的标准库源文件，解析失败时必须把错误报告给入口检查，并阻止 `checkedProgram` 与运行结果产生。入口是否使用坏文件中的声明，不影响这个要求。

最小场景为 `stdlib/lym/broken/Broken.lym`：

```lym
package lym.broken
public fun broken(): Bool =
```

入口没有引用其中任何名字：

```lym
package test.entry
import lym.broken.*
public fun main(): Bool = true
```

旧实现把解析失败的文件移出 parsed-program map；随后 import 遍历遇到缺少 parsed program 的文件直接返回，没有把它计入已到达依赖，错误也随之丢失。上述入口因此可能检查通过。现在遍历保留已到达文件，由编译器汇总它的解析错误；无法解析的文件不会提供声明或继续展开不可靠的 imports。

## 过滤与检查范围

编译器汇总已到达源码的解析诊断。工具链 prelude 在构建时检查，并随发行物恢复已检查的声明。

全库审计和声明查找可按路径枚举选定发行物。加载时沿用普通源码的根目录、符号链接和包名校验，由同一解析器识别 `package` 与 `trusted package`。依赖遍历只读取到达的包。全库证据由 [全库检查](stdlib-check.md) 单独验收。
