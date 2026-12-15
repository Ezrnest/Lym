# 声明和证明目标查询

`lymc lookup` 在一次源码检查、项目检查或选定的逻辑接口中查询声明。结果给出核心名称、类型、可用的源码来源和实际使用的公理。

~~~sh
lymc lookup app.proofs.parseComplete --project .
lymc lookup mapLookupInsertTarget src/app/Main.lym --source-root src
lymc lookup api.keep --library api.lymlib "$logicSha"
~~~

查询指定源码文件时使用该文件的实际作用域，包括导入别名和本文件的私有声明。项目查询读取其受检公开接口。只有工件时，可通过形式为 `--library FILE SHA256` 的参数选择接口并按完整名称查询。查询公开定理时可以读取它的类型和信任摘要。 [公开接口签发](logical-bootstrap.md#独立发布与无源码导入)

普通顶层函数的显示名称使用源码拼写，单独一行 `identity=` 给出完整的声明身份。若查询匹配多个重载，诊断会列出候选身份。可将其中一个完整身份用单引号括起后交给 `lymc lookup`，避免 shell 展开其中的 `$`。精确查询仍限于当前可见的声明。导入别名与重导出保留原声明身份。进程内调用方可以用 `CheckedCompilation.declarationName("api.keep")` 取得唯一导出的 `LName`。[查询实现](../../src/toolchain/src/main/kotlin/lymc/toolchain/CompilationSession.kt) · [工件迁移](module-artifacts.md#普通函数身份迁移)

## 私有声明的文件身份

同一包中的 `private` 声明按文件隔离。[命名规则](../../src/frontend/src/main/kotlin/lymc/elab/LogicSymbols.kt)使用逻辑包路径和完整文件名。只有多个源码根提供同一个包的同名文件时，才在这些文件之间按规范路径排序，加入从零开始的序号。每个文件的身份不依赖从哪个文件发起查询。改变重名文件集合或它们的相对排序可能改变私有名称。查询位置、诊断和本机增量缓存仍使用实际路径。

迁移整个源码目录并保持包布局时，可[对比重新签发的附件](../roadmap/v0.1.1/acceptance.md#跨目录重新签发)。旧库的逻辑接口、策略或实现身份中若包含先前的私有名字，用新工具链重建可能得到不同摘要。应一起重新发布受影响的库和附件，并按新回执固定依赖。旧名字不能绕过文件可见性。

## 查询证明目标

~~~sh
lymc goal 10 9 src/app/Main.lym --project .
~~~

`goal` 按从 1 开始的行列查询实际目标和带类型的局部绑定。同一个位置产生多个分支目标时会逐个报告。该位置已进入证明检查时，即使后续动作失败，也可看到已形成的证明状态。 [位置与项目范围](project-cli.md#查询当前位置的证明目标)

只需要检查和查询时，可安装轻量发行包 `lymc-checker`，使用相同的 `lymc` 命令。 [轻量检查器安装](logical-bootstrap.md#构建和使用)
