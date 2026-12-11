# 声明和证明目标查询

`lymc lookup` 在一次源码检查、项目检查或选定的逻辑接口中查询声明。结果给出核心名称、类型、可用的源码来源和实际使用的公理。

~~~sh
lymc lookup app.proofs.parseComplete --project .
lymc lookup mapLookupInsertTarget src/app/Main.lym --source-root src
lymc lookup api.keep --library api.lymlib "$logicSha"
~~~

查询指定源码文件时使用该文件的实际作用域，包括导入别名和本文件的私有声明。项目查询读取其受检公开接口。只有工件时，可通过形式为 `--library FILE SHA256` 的参数选择接口并按完整名称查询。查询公开定理时可以读取它的类型和信任摘要。 [公开接口签发](../roadmap/v043/interfaces.md#导入签发和原子性)

## 查询证明目标

~~~sh
lymc goal 10 9 src/app/Main.lym --project .
~~~

`goal` 按从 1 开始的行列查询实际目标和带类型的局部绑定。同一个位置产生多个分支目标时会逐个报告。该位置已进入证明检查时，即使后续动作失败，也可看到已形成的证明状态。 [位置与项目范围](project-cli.md#查询当前位置的证明目标)

只需要检查和查询时，可安装轻量发行包 `lymc-checker`，使用相同的 `lymc` 命令。 [轻量检查器安装](logical-bootstrap.md#构建和使用)
