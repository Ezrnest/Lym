# 当前验证工具

检索源码与文档优先用 `rg`，运行仓库的 Python 工具使用 `python`。

## 选择回归测试

层级、定义等价和 Prop 消去用 `./gradlew :kernel:test`，词法和语法用 `./gradlew :frontend:test`。分别在 `semantics`、`compiler` 和 `toolchain` 的 `test` 任务中验证安装事务、中端和检查器入口。`./gradlew :foundationTest` 直接读取生产源码，检查项目之间和项目内包之间的依赖方向。`src/reference` 留存参考执行和单次运行认证的源码及测试，当前 Gradle 构建和验收不装配这个项目。

根工程的 `:check` 运行依赖边界测试与七个子项目的测试。用 `./gradlew :模块:test --tests <类或方法>` 定向复验；JVM 跨模块源码回归属于 `:backend-jvm:integrationTest`。单独运行 JVM 集成测试时，直接使用 `:toolchain` 的类和源码资源。构建工具链 JAR 时，`:toolchain:compileBundledPrelude` 仍会生成随附的重放数据。运行器独立核对链接索引和归档内容，跨库用例分别发布提供方与调用方。共享源码和示例的选取规则见[测试资源清单](../tests/README.md#共享资源按测试任务选取)。

模块恢复和发布事务分成两个测试类，可用 `./gradlew :toolchain:test --tests '*ModuleReplayCache*'` 一起选择。只检查客户模块的用例可以共享已核验的构造性 Prelude。工作区引导、缓存首次发布、恢复和损坏检查使用各自独立的输入。两组都在单个用例内独立创建缓存目录和认证密钥。[缓存回归](../src/toolchain/src/test/kotlin/lymc/toolchain/ModuleReplayCacheTest.kt)

`:assemble` 在 `src/toolchain/build/distributions` 下生成检查器和 JVM 编译器的发行包，在 `src/runtime-jvm/build/distributions` 下生成独立运行器。三份发行物使用同一个版本清单。`:build` 同时执行装配和检查。`./gradlew buildPrelude` 通过已安装的逻辑检查器验证发行清单中的源码。[工具链版本](../lym-toolchain.properties) · [项目命令](../doc/implementation/project-cli.md)

发行候选运行 `timeout 900 ./gradlew releaseCheck --rerun-tasks --continue`，整轮墙钟上限为 15 分钟。安装版检查将检查器和 JVM 编译器随附的 Prelude 清单及源码与发行输入核对，再由内部维护入口关闭工件复用，重新检查实际随附的源码并核对 Core 证据与信任摘要。完整 Prelude 与单独发行的 LymStdlib 按发行方案验收。 [性能与资源验收](../doc/implementation/performance-validation.md)

`./gradlew checkInstalledToolchain` 核对安装库内容和实际入口，属于 `releaseCheck`。Gradle 先按[安装版清单](../tests/suites/installed.txt)准备共享源码，再将资源目录传给验收脚本。脚本核对发行 JAR 内的全部 Lym 源码与两份 Prelude 清单，拒绝误入发行包的测试源码。随后在临时目录重放泛型恒等函数的后件，发布库的薄接口与 JVM JAR，移走提供方源码，再按证明选定客户入口、编译并独立链接。独立运行器核对结果中的 `(7, false)` 和原样传入的字符串列表。

[集合库独立验收](../examples/verified-collections/README.md)使用安装版 `lymc` 和 `lym`。运行 `python3 tools/check_collections.py array-list` 或 `python3 tools/check_collections.py tree-map`，检查移除源码后的链接、私有实现替换、摘要错配、相同 JVM 签名下的契约变化和缓存失效。同时验证两项时运行 `python3 tools/check_collections.py array-list tree-map`。列表的完整客户在扩容限额证明中依赖容量查询，另用[单独的容量客户](../tests/installed-toolchain/collections/array-list/Capacity.lym)检查返回值后件。两个客户分别经历原接口、削弱接口和兼容接口的缓存检查。树的验收还会删除右子树的入栈计费，检查遍历证明失效。两项验收在隔离目录里各建一套示例扩展。每个集合的三份提供方并行发布，分别使用独立源码和缓存。脚本按[诊断清单](../tests/installed-toolchain/collections/Rejections.json)核对每个反例。完整发布、客户构建和整份客户检查遵守[完整输入的 180 秒预算](../doc/implementation/performance-validation.md)，脚本另报整组墙钟时间。安装版冒烟测试仍保留每条命令 30 秒的上限。脚本使用 JDK 28 的 `javac` 和 `java` 在发布物的临时副本上[核对运行成本](../examples/verified-collections/README.md#运行成本)，分别报告探针编译、字节码变换和执行时间。

扩展加载使用随测试创建的 `0.1.0-fixture`。验收核对版本选择、签发接口、独立客户和配套 JVM 实现，并检查错误版本、接口摘要、JVM 摘要及不匹配的 JVM 归档。LymStdlib 的实际算法和定理由库仓库验收。

`build/reports/installed-toolchain/evidence.json` 保存 Prelude 证据、扩展检查、实际工件摘要和阶段耗时。

其中 `publishedFoldProof` 和 `nestedTree` 分别从独立的客户源码目录检查 Fold 和 Tree，避免同包文件引入另一个项目的依赖。两项均记录提供方源码证明重放、移走提供方源码后的客户重放、客户的 `trustSummary`、选中的发布物与模块接口摘要，以及可用的内核规则。客户重放仍使用客户源码和完整库。`publishedFoldProof.jvm` 还记录从同一逻辑接口签发的两个实现库、独立链接输入和 `customer.foldChoices` 的运行结果。移走源码和接口后，缺乘法字典的版本须在链接时失败，完整版本须输出 `(5, 6)`。[运行记录](../doc/roadmap/v0.1.1/acceptance.md#泛型折叠的-jvm-入口)对照 [v0.1.1 安装版验收](../doc/roadmap/v0.1.1/acceptance.md#首个跨包用例) 查看各目标预期的外部定理。

## 文档和示例

在仓库内运行 `python tools/check_docs.py`，可检查 Markdown 中的本地链接、标题锚点和源码行号。链接到 `*Test.kt` 的行号时，以方法声明行为起点，并在 Markdown 链接标题中写入方法名，脚本会检查两者是否一致。逐字引用的 Lym 示例可在代码块的 `lym` 后标注 `source=相对路径`，命令会比对完整源文件中的对应行。 [快速上手](../doc/getting-started.md)

`./gradlew checkInstalledToolchain` 核对三份安装物的版本和许可证，并验证公开命令、独立库和启动行为。 [安装版验证脚本](check_installed_toolchain.py)

报告 `build/reports/installed-toolchain/evidence.json` 中的 `finiteSets` 记录[多重集与有限集](../doc/roadmap/v0.1.1/acceptance.md#多重集与有限集)两次发布的接口和 JVM 库摘要、客户信任汇总、链接输入摘要、各阶段耗时及实际运行结果。两种代表元顺序必须给出相同的成员与基数观察。将经典选择用于运行时判定的客户必须在调用处被拒绝。

## 维护入口

本地静态证明复验使用轻量发行包 `lymc-checker` 内的维护入口。先执行 `./gradlew :toolchain:installDist`，再指定需要复验的定理和本地源码。

```sh
src/toolchain/build/install/lymc-checker/libexec/lym-maintenance replay demo.same Same.lymx --dependencies
```

依赖报告沿目标证明列出本次核验的声明和仍缺证据的依赖。普通 `check` 汇总显式公理和传递信任依赖，按模块记录外部接口的发布身份。 [标准库证据](../doc/implementation/stdlib-check.md)

### 独立复核普通定理

`lym-maintenance export-proof` 从本地源码导出一条公开定理及其所需的同模块证明、私有计算定义和归纳声明组。旧格式的 `.lymproof` 需要重新导出并更新摘要。使用与签发接口相同的模块名、源文件和已固定的库。已有库的提供方用发布回执中的 `publication` 作为 `--publication SHA256` 的参数，要求导出匹配这次逻辑发布的证书。导入库时，`--library` 使用接口文件的 SHA-256。摘要不符时保留原输出文件。导出回执给出定理的规范全名和 `publication`，复核时使用该全名。命令打印的 `sha256` 覆盖整个附件，包含原发布身份、去除策略执行段的公开逻辑接口、所选证明和规则清单。接收方须从可信渠道取得目标名称和预期附件摘要。仅有原库摘要无法验证裁剪后的内容，摘要也不证明签发者身份。

以下示例从仓库根目录执行。生成阶段需要提供方源码与工具链。接收方只需要匹配的检查器和附件，可在独立目录运行最后两条命令。首次复核时，`opaque` 指出客户证明仍缺 `trees.mapSize` 的证据。第二次提供该证明，`--complete` 要求目标所需的定理和定义都有可核验的证据。

```sh
checker=src/toolchain/build/install/lymc-checker
maintenance="$checker/libexec/lym-maintenance"
fixtures=tests/fixtures/proofs/formalization
provider="$fixtures/provider/trees/Tree.lymx"
receipt=$("$checker/bin/lymc" publish --module trees --source-root "$fixtures/provider" --output Trees.lymlib "$provider")
library_sha=$(printf '%s\n' "$receipt" | sed -n 's/^sha256=//p')
publication=$(printf '%s\n' "$receipt" | sed -n 's/^publication=//p')
receipt=$("$maintenance" export-proof trees.mapSize --publication "$publication" --module trees --source-root "$fixtures/provider" --output tree.lymproof "$provider")
tree_sha=$(printf '%s\n' "$receipt" | sed -n 's/^sha256=//p')
receipt=$("$maintenance" export-proof customer.preservedSize --library Trees.lymlib "$library_sha" --output client.lymproof "$fixtures/client/customer/TreeProofs.lymx")
client_sha=$(printf '%s\n' "$receipt" | sed -n 's/^sha256=//p')
"$maintenance" verify-proof customer.preservedSize client.lymproof "$client_sha"
"$maintenance" verify-proof customer.preservedSize client.lymproof "$client_sha" --with-proof tree.lymproof "$tree_sha" --complete
```

给 `verify-proof` 加上 `--materials`，每行 `interface` 分别给出原逻辑发布身份、随附接口的 SHA-256 和字节数、模块及包名。接口按根目标所在模块的导入关系选取。补交定理可以只带其中一部分。对证据未到达本地计算入口和对象布局的目标模块，检查器还会[按声明选取](../doc/roadmap/v0.1.1/proof-audit.md#定义方的接口选择)。导入的提供方模块完整保留。接收方在已固定的环境中核验补证并逐字节比对所需接口。选取规则变化后，较大的旧补证需重新导出并更新摘要。指定 `--timings` 时，`proof-supplements` 单列读取、核验和比对补证的时间。

`verified` 仅列已核验的公开定理。私有引理和定义在独立作用域内检查，它们引用的公理仍会计入报告。`opaque` 仅列目标证明依赖且尚缺证据的外部定理，`opaqueDefinitions` 列出只取得类型的定义。`packageAxioms` 汇总包的信任依赖，`axioms` 记录已核验部分实际涉及的公理，`reportedAxioms` 单列来自签发声明的公理。`--complete` 仍允许显式公理，需另查公理清单。`kernelRules` 给出检查器的规则集。

公开方程有时依赖私有定理，例如 `card` 用到的长度不变性证明。若报告出现 `opaque NAME publication=SHA256`，且该定理只有接口签名、没有公开名字，提供方可按报告中的完整规范名导出补证。命令形如 `lym-maintenance export-proof "$name" --support --publication "$publication" --output support.lymproof --module "$module" --source-root "$root" "$source"`。沿用签发时的源码路径和导入参数。用 `--with-proof` 把附件加入原客户目标的复核。`--support` 不接受短名、公开定理或不在原发布接口中的私有引理。补证本身不能用作公开根目标。

`export-proof` 写出前先按[随附接口核验](../doc/roadmap/v0.1.1/proof-audit.md#导出前核对接口)。指定 `--timings` 时，`publication/proof-preflight` 单列这一步，工作体的对应阶段为 `publication/worker-preflight`。安装版先完整检查 Prelude，预检只复用本次已核验的这个模块。[阶段耗时](../doc/roadmap/v0.1.1/acceptance.md#签发和预检共用基础模块)中另列源文件检查和全进程耗时。若出现 `signature-only definitions`，请检查证明是否使用了只有提供方能展开的方程。失败时原附件不会被覆盖。

每行 `dependency` 给出目标到一个不透明前提或实际公理的引用路径。只核验客户时，路径止于签发定理。补入提供方证明后，路径沿已核对的引用继续延伸。仅由签发者申报的公理不会产生路径。

`verify-proof --declarations` 对每个随附模块列出安装的核心声明数 `retained` 和本次证明及工作体到达的声明 `reached`。可以与 `--materials` 同用。引用包含尚未提供证明的签名，核验结果仍看 `verified`、`opaque` 及工作体和公理报告。[逐层补证示例](../doc/roadmap/v0.1.1/acceptance.md#逐层补证的声明引用)

导出前请确认可以交付所选证明用到的私有定义体和文件信息。私有声明的[规范名](../src/frontend/src/main/kotlin/lymc/elab/LogicSymbols.kt)包含编码后的源文件名，同包有重名文件时另含次序，附件和依赖路径报告都会保留该名字。接收方按附件摘要固定这些内容。已发布的不透明签名不能由附件改写或展开。每份附件上限为 64 MiB。详见[独立证明复核](../doc/roadmap/v0.1.1/proof-audit.md)。

### 复核公开计算入口

[三方示例](../examples/program-contracts/README.md#第三方为已发布的工作体证明定理)中，`thirdparty.sameEntryAndGrowth` 依赖 `laws.sameReceiver` 和 `laws.issuedRowsSurviveUpdate`。即使补齐两条定理，`pendingWorker NAME publication=SHA256` 仍会列出实际的 `act.record`。实现提供方按原发布参数单独导出工作体，接收方将它与两条定理一起交给原根证明。下例的 `publication` 取自该行，四个附件摘要取自各自导出回执的 `sha256`。

```sh
provider=examples/program-contracts/user-proofs/provider
"$maintenance" export-worker act.record --publication "$publication" --module act \
  --source-root "$provider" --output record.lymworker "$provider/act/Meter.lym" "$provider/act/Entries.lymx"
"$maintenance" verify-proof thirdparty.sameEntryAndGrowth client.lymproof "$client_sha" \
  --with-proof first.lymproof "$first_sha" --with-proof second.lymproof "$second_sha" \
  --with-worker record.lymworker "$worker_sha" --complete
```

`verifiedWorker` 列出已重建并核对的计算入口，`--complete` 要求没有待核的实现。实现附件会披露所选工作体的代码、证据、所需归纳类型的完整声明、本地逻辑定义与证明、私有类构造声明和所用成员方法的所属类布局，以及运行时一同登记的整组递归成员。私有声明的规范名含编码后的源文件名和可能的重名次序，提供方须确认允许交付。普通接口只增记实现摘要。已有的公开计算入口需用新工具链重新发布，原有实现附件须重新导出。支持范围和局限见[工作体与公开证明附件](../doc/implementation/declaration-evidence.md#工作体与公开证明附件)。

### 单独验收安装版证明附件

通过 `--case edges` 复核[沿函数字段下降](../tests/fixtures/proofs/recursion/edges/Descend.lymx)的逻辑定义和它与库递归的一致性。通过 `--case recursion --case series` 分别检查[库递归的展开方程](../tests/fixtures/proofs/recursion/stride/Countdown.lymx)和[带依赖返回的关系递归](../tests/fixtures/proofs/recursion/step/Series.lymx)。客户独立核对结果，另需提供方补交被透明计算引用的私有下降证明。`--case trail` 对[按距离更新的游标](../tests/fixtures/proofs/recursion/route/Trail.lymx)验证全函数度量、一般展开方程、单步递归及具体结果，核对客户证明内含的同包定理。`--case blocks` 分别发布索引序列和[按两段长度之和递归的函数](../tests/fixtures/proofs/recursion/fill/Blocks.lymx)，移走提供方源码再核对两段的长度、次序和空段。

脚本在临时目录签发 Fold、Tree、多重集、[双规则包搜索、评分调度、预算重试](../tests/fixtures/proofs/heuristic)、[局部规则组与条件简化](../tests/fixtures/proofs/simplification)、[符号层级与声明身份](../tests/fixtures/proofs/levels)、[树高与行列索引归纳](../tests/fixtures/proofs/indexed)、[良基递归](../tests/fixtures/proofs/recursion)、[多项式正规化](../tests/fixtures/proofs/polynomial)、[有限集](../tests/fixtures/proofs/finite)、[第三方工作体](../examples/program-contracts/user-proofs)、[私有类、方法、递归组与归纳族](../tests/fixtures/proofs/worker-evidence)和[子群与函子范畴](../tests/fixtures/proofs/structures)等项目。项目及附件清单以本次报告为准。导出提供方证明时固定对应的发布摘要。核验前删除临时生成目录，包括双方源码、完整库和本次会话的缓存。每次核验运行独立进程。可加 `--jobs 2` 或 `--jobs 3` 并行检查。可重复使用 `--case` 选择项目。例如用 `--case subgroup --case category` 复查两组跨包结构。报告中的 `scope.cases` 给出本次选择，`complete` 只表示所选项目均已通过。

通过 `--case materials` 核对[按模块裁剪的证明材料](../doc/roadmap/v0.1.1/acceptance.md#按模块裁剪证明材料)。脚本比较客户、提供方和另一版提供方所需的逻辑接口，逐条补证，并检查相同的局部内容不能替代另一版发布的补证。

通过 `--case relocation` 在两个目录独立签发同一份逻辑接口、普通定理附件和工作体附件，逐项核对摘要，再用第二次的附件复核第一次的客户。[文件身份与迁移范围](../doc/implementation/declaration-lookup.md#私有声明的文件身份)

通过 `--case privateProofs` 核对使用[私有归纳类型](../tests/fixtures/proofs/private-proofs)的定理。提供方的记录、别名、递归函数和互归纳证明只在复核该定理时安装。两个客户目标先各自报告待补定理，再用同一份补证通过完整检查。

通过 `--case importedFamily` 核对[导入的归纳族](../tests/fixtures/proofs/proof-materials/laws/Ticket.lymx)。普通证明和工作体都只构造 `standard`，两者都须核对 `custom` 参数类型依赖的定理。未引用该族的同包证明作为对照。

通过 `--case changes` 固定[客户源码](../tests/fixtures/proofs/heuristic/client/Pick.lymx)，依次扩大规则组、增加未启用组、只改未调用的策略入口、改变私有选择顺序和改为拒绝候选。每组报告都含 `first`、`repeat` 和 `replaced`，并用另两个进程对照原缓存（`.restore`）与空缓存（`.clean`）。[结果与重检范围](../doc/roadmap/v0.1.1/acceptance.md#规则库和策略替换)

通过 `--case ringReads` 在[六条半环等式](../tests/fixtures/proofs/polynomial/client/Basic.lymx)和[手写证明](../tests/fixtures/proofs/polynomial/client/Checked.lymx)所在的同一模块中替换纯 Lym 策略包，连续检查未调用入口、较小深度、零深度和恢复原库。移走生成材料后，给平方展开式补齐三份证明。[回放范围与拒绝位置](../doc/roadmap/v0.1.1/acceptance.md#多项式策略的替换)

通过 `--case planReads` 在[局部证明](../tests/fixtures/proofs/library-changes/client/Local.lymx)中核对[策略参数和尾随证明块](../doc/roadmap/v0.1.1/acceptance.md#局部证据与策略配置)，分别复核两次发布所用的不同引理。

通过 `--case branchReads` 对[原始混合容器客户](../tests/fixtures/proofs/formalization/client/branching/Shapes.lymx)替换归纳库和策略库，分别核对四条定理和一个逻辑函数的[检查记录](../doc/roadmap/v0.1.1/acceptance.md#嵌套证明块的声明依赖)。

通过 `--case familyReads` 在[同一客户](../tests/fixtures/proofs/library-changes/client/Paths.lymx)上替换互归纳库，分别增加独立记录、修改另一族的构造器和撤销消去权限，核对[三条证明及失败位置](../doc/roadmap/v0.1.1/acceptance.md#互归纳声明的替换)。

通过 `--case solve` 固定[显式搜索客户](../tests/fixtures/proofs/heuristic/client/Solve.lymx)，只替换两个规则包之一。检查未启用组、失配候选签名、成员顺序、撤去和补回唯一匹配项对三条证明的影响。[搜索与重查](../doc/roadmap/v0.1.1/acceptance.md#显式搜索的候选依赖)

通过 `--case parents --case premises` 分别改动父角色、共享运算和自动取得的子群前提。逐个[客户](../tests/fixtures/proofs/library-changes/client)固定源码和其余依赖，先加入无关声明，再对照省略与显式传参。核对[哪些声明应回放](../doc/roadmap/v0.1.1/acceptance.md#字典查找的声明依赖)，并验证原发布的证明附件。[诊断与重检范围](../doc/roadmap/v0.1.1/acceptance.md#父角色和子群前提的替换)

通过 `--case rewrite` 对照[按组简化、正反改写和逻辑自反性](../tests/fixtures/proofs/library-changes/client/Keep.lymx)。改变规则顺序，以及重命名或撤掉逻辑辅助定理的重导出。[可见性与重查](../doc/roadmap/v0.1.1/acceptance.md#改写规则和隐式辅助定理)

通过 `--case equations` 区分[不涉及名字、仅用签名和实际展开方程](../tests/fixtures/proofs/library-changes/client/Image.lymx)的三条证明。替换提供方，比较两版间的重检次数、所选重载和错误位置，再用同一外部定理的两版证明分别补证。[检查结果](../doc/roadmap/v0.1.1/acceptance.md#透明方程和普通函数重载)

`contexts` 在[同一客户](../tests/fixtures/proofs/structures/client/Context.lymx)中改变可见的父角色和额外规则。报告的 `searches` 逐组保存 `contextTrace` 和合计工作量。`--profile` 对每种成功导入另用空缓存。最小导入用 `clientWork`、`session` 和 `restore`，其他范围以组名为前缀，例如 `twoRoles.clientWork`。[结果与计数](../doc/roadmap/v0.1.1/acceptance.md#导入范围与实例查找)

`subgroup` 依次发布环、子群与同态，核对错误群、缺少封闭性、候选冲突和三类转换的失败，再按客户的实际依赖逐层补证。`category` 分开核对两条结合律。`functorComplete` 的包公理包含 `funExt`，实际使用的公理为空。`transComplete` 的实际依赖通过 `client.transExt` 到达 `funExt`。[用例和检查](check_structure_proofs.py)

`worker` 用同一份客户证明检查两种补证顺序。先交两条作者定理时仍须补入 `act.record`，先交工作体时两条定理均待核。用 `--complete` 验收全部证据时，漏交 `record` 或额外交付同类型的 `clear` 都须失败。报告中的 `workers` 分别记录两份实现附件的发布身份、摘要与大小。

`layouts` 用 `nested.caller` 调用 `nested.leaf`，实际构造两个嵌套的私有对象。公开类 `Cell` 从固定的接口重建。客户不能显式导入私有类，将接收者改成未证明相等的对象也会失败。

`indexedMatch` 检查[带索引的消息](../tests/fixtures/proofs/worker-evidence/indexed-match)在工作体中的完整匹配。更改主体索引、写回另一个字段、删去仍可到达的分支或交换客户实参都会失败。

`indexCoverage` 核对[队列](../tests/fixtures/proofs/worker-evidence/indexed-coverage/nested/Queue.lym)省略的三个构造器。另有修改构造器结果索引、删除可达分支、改写字段和调换客户实参的反例。[独立复核与执行结果](../doc/roadmap/v0.1.1/acceptance.md#带索引队列的分支覆盖)

`mutualMatch` 检查[效果匹配](../tests/fixtures/proofs/worker-evidence/mutual-match)，独立核验跨族嵌套分支、读写范围和写回后件。漏掉构造器、改动写回值或客户调换两个条件都应失败。[安装版与执行结果](../doc/roadmap/v0.1.1/acceptance.md#有状态的互归纳匹配)

`relations` 检查[游标](../tests/fixtures/proofs/worker-evidence/relations/nested/Route.lym)的关系递归。客户证明只涉及准备步骤，另交实现后独立核验调用前提、下降、可达性、读写范围和退出后件。[安装版与执行结果](../doc/roadmap/v0.1.1/acceptance.md#有状态游标的关系递归)

`exceptions` 检查[递归的异常出口和处理器](../doc/roadmap/v0.1.1/acceptance.md#递归的异常出口和处理器)。客户直接使用已发布的计算入口。把计算入口的异常类型与公开契约混用、改变调用实参或写错任一出口的字段都必须失败。

`families` 检查写入 `Counter.stamp` 后返回 `Vec<n>` 的带度量程序。`Stamp` 的逻辑字段依赖一组互归纳类型。导出后移走源码、库和缓存，单独复核 `used.indexed` 与 `nested.caller`。篡改返回长度或客户准备参数必须失败。

`helpers` 的工作体与客户证明共同使用 `nested.removeZero`。分开核对仅客户、另交定理、只补实现、两类材料一起补四种情况。实现附件含这条公开定理及其所需的私有定义和引理，核验通过后可同时解决待补定理与计算入口。客户附加的同名副本仍须通过独立检查。

`externalWorker` 分别发布规则、工作体和客户证明，核对工作体依赖的外部定理。只交工作体时，`propExt` 仍由外部定理的签发方报告。再交 `laws.exchange` 后才能从实际证明追到 `propExt`。同型的 `laws.other` 无法代替原定理。

`linkedWorker` 的外层实现只在静态证据中引用另一份库的计算入口，可先复核外层，再补内层。`deployment` 将[三个模块一同发布](../doc/roadmap/v0.1.1/acceptance.md#同一发布内的跨模块调用)。运行时直接调用需要同一张代码表，每次 `export-worker` 只交付一个模块的选择。提交调用者时须同时给出被调模块的实现附件。缺失时，诊断列出被调声明、发布摘要和请求它的调用者。

`separateDeployment` 用[相同程序分三次发布](../doc/roadmap/v0.1.1/acceptance.md#分别发布的直接调用)。在源码中构造调用外部程序的计算入口时，给 `lymc check`、`lymc publish`、`lym-maintenance export-worker` 和 `lym-maintenance export-proof` 同时传入依赖库和它们实际用到的实现。每份附件用一次 `--with-worker FILE SHA256`。例如，已有 `origin.lymlib` 及其 `origin.advance` 实现时，下面的命令发布中间层。两个摘要取自相应文件的 `sha256` 回执。

```sh
src=tests/fixtures/proofs/worker-evidence/deployment
lymc publish --module middle --source-root "$src" --output middle.lymlib \
  --library origin.lymlib "$origin_sha" --with-worker advance.lymworker "$advance_sha" \
  "$src/middle/Repeat.lym"
```

导出中间层的实现时沿用以上选择，并用 `--publication` 指定中间层的发布摘要。外层源码需要同时选择底层和中间层的库与实现。只引用公开入口的客户证明照常选择库，不传实现。重复、无关或发布身份不符的实现会被拒绝。带实现的源码检查不复用或写出普通源码模块缓存。

`privateDeployment` 在三个独立发布中复核[使用私有记录、类型别名和递归类型的工作体](../tests/fixtures/proofs/worker-evidence/private-types/origin/Advance.lym)。底层声明随底层实现检查，中间层与客户都不能直接导入。复核还覆盖漏交中间实现、漏交底层实现和倒序提交。[检查记录](../doc/roadmap/v0.1.1/acceptance.md#跨发布调用中的私有归纳类型)

`specializedDeployment` 进一步要求外部实现能在两个层级实例化[同一个私有全函数](../tests/fixtures/proofs/worker-evidence/specialized/origin/Advance.lym)，并检查工作体的静态证据。先补齐实现时，仍须列出 `laws.exchange` 所属的发布。补入这条定理后，报告才沿私有引理列出实际使用的 `propExt`。详见[复核记录](../doc/roadmap/v0.1.1/acceptance.md#跨发布调用中的私有泛型函数和证明)。

`polynomial` 分别发布策略与代数库，检查十二次 `@ring` 调用及四个反例。`sharedParents`、`inheritedParent` 和 `roundTrip` 单独核对共享父路径、自动取得加法字典和从父结构重建原值的证明。抽象与自然数客户的平方展开式都只需补入 `algebra.agree`、`algebra.normalizedAdd`、`algebra.normalizedMul`。每次补入一份时核对剩余依赖和已复核引理，共享的插入排序引理在最终报告中只出现一次。

`nestedTree` 还分别发布多动机策略和两种索引的互归纳族。`byChildren` 直接从子树列表的归纳假设证明节点数不变，`fromLeft` 与 `fromRight` 分别从两个族开始归纳。另有四个固定索引的手写和生成目标。七份附件都须在无策略实现时独立完整复核。错误的伴随动机须指出对应的族。删除递归回主族时的索引等式、换成另一索引或漏写伴随分支都要失败。

`indexed` 对照显式消去器、手写归纳、生成计划、外层归纳中的调用和依赖参数泛化后的分支。五个目标都须只补入 `balanced.join`，固定高度为零的对照 `fixed` 单独通过。脚本还核对两次运行中实际进入的构造器及三处错误证明。

`shapes` 对[同一棵树中的多种字段](../tests/fixtures/proofs/formalization/provider/shapes/Tree.lymx)检查受检的嵌套遍历。验证两种列表形容器的动机和归约次序，核对每次改写的位置。手写归纳使用已发布定理，策略直接使用透明方程，独立复核分别检查其依赖。

`grid` 和 `frames` 分别检查行列、阶段与帧头。通过 `--case transfers` 复核[传输方向与帧头](../tests/fixtures/proofs/indexed/client/Transfer.lymx)共同确定的长度。逐项放开方向、帧头、阶段后，检查实际的归纳分支和独立证明依赖。`--case history` 检查[递归映射历史](../tests/fixtures/proofs/indexed/client/History.lymx)时三个索引一起改变，分别复核计数不变和实际载荷次序。

`simplification` 记录两组规则在客户中的实际顺序。禁用前提所需的组或更换局部假设时检查相应失败。`clientOnly`、`After_boxes.remove`、`withProvider` 分别核对补入零份、一份和两份证据时的待证定理和发布摘要。

Fold 除了折叠定理和计算例，还以 `dictionary` 记录在抽象字典上用 `@applyLaw` 得到的右单位律。`abstraction` 记录用 `@abstractLaw` 证明任意输入的右单位律。这两份证明移走策略实现后均须单独通过完整复核。`groupOnly` 和 `groupWithProvider` 记录显式规则组生成的证明在补入折叠定理前后的依赖。Tree 还尝试用错误的发布摘要覆盖已有附件，核对失败诊断和原文件摘要。

`heuristic` 分别发布策略、见证为 0 的规则包与见证为 1 的规则包。[搜索检查](check_tactic_traces.py)在两个独立进程中使用 `--tactic-trace`，对照实际查询的规则、回退前后的目标和三项消耗。报告中 `tacticTrace` 保留策略记录，`searchSeconds` 另列两次耗时。客户的 `client.reconsider` 只有后一种证据。`clientOnly` 应仅缺 `one.atOne`，`withProvider` 补入该证明后须完整通过。

`schedule` 对照[评分函数和调度策略](../tests/fixtures/proofs/heuristic/planner/Schedule.lymx)使用相同前提时的分支顺序。分别记录从根重放和共用前缀时的引入与查询次数。对照重放与保存分支的开销，用同一客户缓存分别检查默认预算和 100 个执行单位的预算。`client.replayFirst`、`client.savedFirst`、`client.longSaved` 访问两组后回到第一组，独立复核各自只需补充 `zero.atZero`。

`retry` 在[同一搜索](../tests/fixtures/proofs/heuristic/client/Budget.lymx)中轮流限制一项子额度，核对中断前已经发生分支切换，重试从原始目标开始，开销累计。另在外层执行额度恰好足够和差一个单位时检查，`parentFailure` 记录后者的耗尽位置和恢复的分支。`client.limitExecution` 的证书须在补入 `one.atOne` 后完整通过。

报告中的 `multiset` 使用同一次[多重集发布](../tests/fixtures/language/packages/fixture/quotient/Multiset.lymx)导出的 `cardOfList` 和 `swapAdjacent`。前者用商归约证明 `card(ofList(xs)) == length(xs)`，后者由[独立客户](../tests/fixtures/language/packages/fixture/quotient/client/Swap.lymx)引用。三次核验的 `packageAxioms` 均只含 `lym.quotient.quotSound`。脚本分别核对以下结果。

| 阶段 | 复核目标 | 缺少证明的依赖 `opaque` | `axioms` | `reportedAxioms` |
| --- | --- | --- | --- | --- |
| `computation` | 单独核验 `cardOfList` | 空 | 空 | 空 |
| `clientOnly` | 只核验客户的 `useSwap` | `fixture.quotient.swapAdjacent` | 空 | `lym.quotient.quotSound` |
| `withProvider` | 给同一客户证明补入 `swapAdjacent` 附件 | 空 | `lym.quotient.quotSound` | 空 |

`finiteSets` 先发布多重集，再使用它发布有限集。签发时从 `client.observed` 的待补清单取得私有定理的完整名字和所属发布摘要。移走生成目录后，[附件检查](proof_attachments.py)要求独立核验得到同一份清单。分别检查外延性、插入次序、具体观察、新旧元素的基数，移除 `sizeStable` 后要求完整复核只报这一处缺证。详见[分层补证记录](../doc/roadmap/v0.1.1/acceptance.md#有限集的独立复核)。

按仓库的构建环境安装检查器后，使用 JDK 28 运行验收脚本。每个阶段通过后更新报告，保留定理、发布物与附件摘要、字节数、补证前后的信任清单、计算对照和各阶段耗时。中途失败或超时时 `complete` 保持为 `false`。只有整组核对通过后才改为 `true`。

```sh
./gradlew :toolchain:installDist
python tools/check_proof_audit.py src/toolchain/build/install/lymc-checker/bin/lymc build/reports/installed-toolchain/proof-audit.json
```

`--case totalCalls` 要求第一项调用的返回值和后态分别满足下一次调用的终止条件和入口前提。移走[提供方源码](../tests/fixtures/proofs/total-calls/selectedhandler/Handler.lymx)后检查[组合证明](../tests/fixtures/proofs/total-calls/twice/Compose.lymx)，再独立复核两份证明。错误的机器、参数、前提、终止证据和异常后件都会被拒绝。

`--case contract` 检查[带前提的泛型入口](../tests/fixtures/proofs/worker-evidence/contract/nested/Choice.lym)和[客户证明](../tests/fixtures/proofs/worker-evidence/contract/used/Choice.lymx)。逐一提交客户证明、提供方定理和工作体，检查缺件报告、完整证据及错误前提、实际写入、分支和出口的拒绝结果。

`--case unitRules` 分别发布规则查询策略和范畴单位律。客户用同一组规则检查符号层级推断、重写、化简和前提选择。移走生成输入后逐份核对实际使用的定理，并拒绝同组无关附件。[验收记录](../doc/roadmap/v0.1.1/acceptance.md#规则应用与层级)

`--case images` 从[多个函数组成的条件](../tests/fixtures/proofs/heuristic/stages/Image.lymx)逐项确定函数和原始见证。检查选中的规则位置、剩余目标、未能匹配的相近项和实际证明依赖。[验收记录](../doc/roadmap/v0.1.1/acceptance.md#从复合条件逐层推断函数)

`--case repeated` 从两个位置重复使用的谓词取回一对依赖见证。核对[策略](../tests/fixtures/proofs/heuristic/decide/Single.lymx)只选中符合目标的第二条规则，随后只需一个证明前提。[验收记录](../doc/roadmap/v0.1.1/acceptance.md#从重复条件取回见证)

`--case witnesses` 独立发布选择两层存在见证的规则和[源码策略](../tests/fixtures/proofs/heuristic/decide/Pairs.lymx)，检查规则预览、实参依赖与错误见证回退。四条客户证明各自只需补入 `dependent.choose`。[验收记录](../doc/roadmap/v0.1.1/acceptance.md#依赖的两层见证)

### 复核阶段的资源与会话

在 macOS 或 Linux 上，给同一验收脚本添加 `--profile`。正常验收不启用阶段计时。先保留普通运行用于端到端比较，再用相同输入和并发设置记录各个阶段。下面的命令选择两个项目。

```sh
python tools/check_proof_audit.py src/toolchain/build/install/lymc-checker/bin/lymc \
  build/reports/installed-toolchain/profile.json --jobs 2 --profile --case category --case heuristic
```

[资源记录](proof_resources.py)在临时用户目录中运行 `lym-maintenance check-session --timings`，一次进程内对同一客户请求两次检查。随包的 Prelude 保持可用，客户缓存初始为空。随后在同一临时目录启动另一进程运行 `lymc check --timings --work --json`。脚本要求首次重建并发布客户，第二次复用，另一进程恢复。三次核对导出、规则、所用接口和信任汇总。发布和补证另用独立的用户目录。

更换依赖时，可在同一会话另列一套完整的库输入。以下示例中，首次和第二次使用第一份规则库，`replaced` 使用新库。每次回放的目标名、命题摘要和实际依赖见 `proofReplay`。`declarationWork` 逐条列出重新定型的尝试和成功回放，即使随后发生错误也能比对。[会话报告字段](../doc/implementation/compiler-sessions.md)

```sh
lym-maintenance check-session --timings --proof client.pick \
  --library first.lymlib "$FIRST_SHA256" --next-library second.lymlib "$SECOND_SHA256" \
  --source-root src src/client/Pick.lymx
```

- `scope.profile` 包含平台、Java 版本和按相对路径与文件内容计算的安装目录摘要。
- `clientWork` 保留客户源码总字节数、各文件摘要和三次完整的检查报告。用 `moduleChecks` 区分本次重建、复用和恢复的模块。
- `processes` 记录客户会话、跨进程恢复、发布、导出和独立复核各次执行的退出码、墙钟、用户及系统 CPU、峰值 RSS 字节数和分层计时。峰值按具体子进程读取。`session-first` 与 `session-repeat` 共用一个进程，只能报告两次合计的进程峰值。父阶段包含子阶段，不可相加。策略轨迹和源码拒绝例另用各自的计时。
