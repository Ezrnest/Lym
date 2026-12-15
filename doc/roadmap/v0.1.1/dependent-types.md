# v0.1.1 依赖类型与内核

本页区分内核对显式项的判定、前端从源码推断缺失信息的能力，以及客户可以依赖的计算方程。现行规则见[类型与命题](../../language-reference/06-types-and-propositions.md)、[归纳定义](../../language-reference/13-formal-declarations.md#135-归纳定义)和[内核规范](../../kernel-rule-spec.md)。

## 消去权限与严格正性

**已有实现。** 归纳族可以声明为 `Sort u`。同一块的公开消去器只有一套消去权限，须在每个合法层级代入下成立。检查器计算使族层级为零所需的变量。正整数和后继不可能为零，`max` 要求两侧为零，`imax` 只要求右侧为零。

- 结果保证为正的独立族可以向数据消去。例如 [Pair](../../../prelude/lym/core/Pair.lymx) 的结果层级至少为一。检查互归纳块时还要核对其余族的限制。
- 若可能落在 `Prop`，仅空族、满足等式搬运结构条件的族，以及符合单例条件的独立族可以保留大消去。单例的每个非参数字段须在族落在 `Prop` 的所有实例上都是证明。字段的层级上界检查仍单独执行。
- 公开记录投影需要大消去。匹配、嵌套消去、接口安装和重放均须遵守同一权限。更换实参或导入路径不能扩大权限。

[内核正反例](../../../src/kernel/src/test/kotlin/lymc/core/PropEliminationTest.kt)和[跨包回归](../../../src/toolchain/src/test/kotlin/lymc/cli/check/LogicCheckTest.kt)分别覆盖生成和消费。其中 `publishedPolymorphicInductivesKeepTheirEliminationPolicy` 发布两个双构造器族，移走提供方源码后检查以下差别。

| 族与实际层级 | 客户操作 | 预期 |
| --- | --- | --- |
| `Choice : Sort u`，`Choice.{0}` | 分情况证明 `True`，再重放证明 | 通过 |
| 同一族，分别取 `Choice.{0}`、`Choice.{1}` | 根据构造器返回两个不同的 `Bool` | 两次均拒绝。正层级实例也只拿到允许命题动机的签名 |
| `DataChoice : Sort max(1, u)`，取 `DataChoice.{0}` | 同样的布尔分支 | 通过 |

严格正性是生成消去器的前提。内核沿已检查容器的参数位置追踪传递依赖，拒绝函数域中的出现、双重负位置、未知类型函数和未证为正的参数位置。互相依赖的容器中有一处违规，不能因遍历顺序或先前的成功路径放行。保留正例和只替换深层字段为负位置的拒绝例。 [严格正性](../../../src/kernel/src/main/kotlin/lymc/core/CorePositivity.kt) · [回归](../../../src/kernel/src/test/kotlin/lymc/core/LymKernelRecursorTest.kt)

## 层级比较与源码推断

**已有实现。** [内核比较](../../../src/kernel/src/main/kotlin/lymc/core/CoreLevelComparison.kt)处理已定型的 `succ`、`max`、`imax`。只有界不足以决定比较时，才区分相关变量为零和为正的情形。`imax(u,v+1) = max(u,v+1)` 对所有赋值成立，`imax(u,v) = max(u,v)` 在 `u=1,v=0` 时不成立。有限赋值用于[交叉回归](../../../src/kernel/src/test/kotlin/lymc/core/CoreLevelComparisonTest.kt)，判定依据见[内核规范](../../kernel-rule-spec.md)。[前端推断](../../../src/frontend/src/main/kotlin/lymc/elab/TelescopeInference.kt)对刚性族实例保留等式，对允许累积的排序保留上下界，用户也可以显式传入层级。

**四层级跨包回归。** [FunctorUniverseInterfaceTest](../../../src/toolchain/src/test/kotlin/lymc/toolchain/FunctorUniverseInterfaceTest.kt) 发布[范畴、函子与自然变换](../../../tests/installed-toolchain/structures/category/Category.lymx)。移走提供方源码后，客户通过别名调用 `componentAt`，由变换的实际类型取得四个层级，用 `refl` 对照显式调用并重放。按 `(uC,vC,uD,vD)` 依次取 `(0,0,0,0)`、`(0,0,1,1)` 和 `(0,3,2,1)`。最后一组的函子位于 `Type 3`，固定两函子后的自然变换位于 `Type 1`。改小目标范畴的态射层级或压低返回类型的上界均应失败。

**最大值已知时的推断。** 同一归纳族的层级实参要求相等。`identityAt` 只给出 `max(?u,?v) = 2`，显式写 `.{1, 2}` 可以核验，省略时须拒绝猜测。`wideObjects` 用范畴的对象层级给出该等式、用态射层级给出 `?u = 1`，`wideArrows` 交换两个约束的位置。两种顺序都应推出 `?v = 2`。如果已知的 `?u` 本身为二，`?v` 仍不唯一。

**符号约束。** [前端求解](../../../src/frontend/src/main/kotlin/lymc/elab/UniverseConstraints.kt)区分同一归纳族的层级相等与允许累积的 `Sort` 上下界。调用方的层级始终是固定参数。若 `max(?u,?v) = w + 1` 且 `?u = w`，两种顺序都可推出 `?v = w + 1`。若第一项已经达到上界，不能任意指定另一项。`imax` 在右侧为零时只约束右侧，已知右侧为正时按最大值推断。对未决条件保留必要的界，避免把只在某个实例下成立的等式当作通用结论。

**分情况传播。** 对 `max(x,y) ≥ a`，当 `a = 0` 时 `y ≥ a` 自动成立。若内核判定 `imax(x + 1,a) ≤ a`，则在 `a > 0` 的每个实例上 `x < a`，可推出 `y ≥ a`。已知 `x` 的上界也能用于这一步。对 `imax(x,y) ≥ a`，还要检查 `a` 为正时右侧能否为正。若 `y ≤ w` 而 `a = max(w,z)`，取 `w = 0, z = 1` 就有矛盾。对 `imax(x,y) ≤ a`，可用两个操作数的下界拒绝矛盾，只有在右侧恒正时才直接给左侧添加上界。

**联合上界。** 若 `x ≤ w`，`y ≤ z`，且 `max(x,y) = max(w,z)`，把调用方的 `w` 置零，则 `x` 为零，`y` 必须达到 `z`。层级表达式对每个变量单调，因此 `y ≥ z` 对任意 `w` 成立。结合上界可得 `y = z`，对称得到 `x = w`。推断只消去能使某个上界为零的变量。比如 `x ≤ imax(w,z)` 时只需置零 `z`。`imax(x,y) = a` 还要求 `y` 与 `a` 的零点一致。若 `a` 可以为零，它要求为零的每个变量都是 `y` 的下界。这由层级表达式的结构得到，`max` 支配两侧，`imax` 总是支配右侧。见[两个范畴调用的复核](acceptance.md#联合层级约束)。

[范畴客户](../../../tests/installed-toolchain/structures/client/FunctorCategory.lymx)用不公开计算方程的 `guardedTarget` 核对显式与推断实参。令 `t = imax(w + 1,w)`，`imax(w,?v) = t` 唯一确定 `?v = t`。反过来 `imax(?v,w) = t` 既能取 `?v = t` 又能取 `?v = w + 1`。结果中的投影或可展开别名不能再按操作数的位置猜出后一个实例。[回调凭据](../../../prelude/lym/program/semantics/callable/ScopedClosure.lymx)中仅凭 `max(h,u)` 和 `u` 也不能还原 `h`，两个凭据定义的调用均显式传入 `.{h,u}`。

[单位律规则](../../../tests/installed-toolchain/structures/category/Units.lymx)把同样的约束放到证明中。`removeLeft` 的范畴要求 `max(u,v)` 和 `u`，`removeRight` 要求 `u` 和 `imax(v,u)`。[客户](../../../tests/installed-toolchain/structures/client/Units.lymx)从复合态射中推断这个范畴和端点。规则匹配在当前写法上约束所选的声明实例，展开后可另试。`max(w, max(w + 1, z))` 与 `max(w + 1, z)` 等价，可以在复合内部重写。`imax(v, w) = imax(w + 1, w)` 仍不足以选定 `v`。另见[规则应用与层级](acceptance.md#规则应用与层级)。

**后继层级。** 对 `?v + 1 = max(1, u + 1)`，[前端回归](../../../src/frontend/src/test/kotlin/lymc/elab/TelescopeInferenceTest.kt)从实际层级取得候选前驱 `u`，再核对加一后在所有赋值下都与原式相等。同一核对用于归纳族匹配、上下界传播和实参的最小层级推断。`max(1, u)` 虽然恒正，却不能直接取 `u` 为前驱。

[推断回归](../../../src/frontend/src/test/kotlin/lymc/elab/TelescopeInferenceTest.kt)覆盖不同约束之间的传播及候选失败后的回滚。[源码回归](../../../src/frontend/src/test/kotlin/lymc/elab/IndexedEliminationTest.kt)核对较宽的预期结果不会覆盖刚性族实例。遇到缺失层级时，[调用推断](../../../src/frontend/src/main/kotlin/lymc/elab/TelescopeInference.kt)可列出主约束和至多三条相关条件。实参按声明槽位编号，预期结果另列。普通调用附参数名和位置，[效果调用](../../../src/toolchain/src/test/kotlin/lymc/toolchain/IndexedEffectProgramTest.kt)核对调换具名实参后的槽位。试探失败后同步撤销候选绑定的来源。对复合操作数可以合并多个上界所需的置零条件，未穷举不同选择的所有组合。无法确定实参时要求显式层级。内核始终接收完整层级实参。

验收比较显式调用和可推断调用所得的核心实例。覆盖零层级、端点异层、参数次序变化、跨包别名、下行累积和超出族层级的字段。检查资源耗尽须单独诊断。

## 函子复合与函子范畴

[提供方](../../../tests/installed-toolchain/structures/category/Category.lymx)把左右单位律和结合律放在 `Category` 的证明字段中。`composeFunctor(G, F)` 依次用 `F` 和 `G` 各自的规律证明保持恒等与复合。自然变换的恒等分量取目标范畴的恒等态射。复合的自然性由 `pasteSquares` 沿公共边拼接两个交换方块得到。

[客户](../../../tests/installed-toolchain/structures/client/FunctorCategory.lymx)只导入发布接口，检查以下等式并重放证明。

| 目标 | 证明和显式公理依赖 |
| --- | --- |
| 函子复合、单位律和结合律 | 三个范畴的六个层级可以从函子推断。客户与显式调用对照，检查复合函子的保恒等、保复合字段。对函子按构造器消去后，两条单位律都由 `refl` 闭合。结合律可直接用 `refl`。均无公理依赖 |
| 自然变换的分量方程 | `identityComponent`、`compositeComponent` 通过公开方程归约，用 `refl` 核对恒等和逐分量复合。分量函数已相等时，`componentExt` 利用自然性证明的无关性得到变换相等。均无公理依赖 |
| 函子范畴的左右单位律和结合律 | 逐分量应用目标范畴的规律。`transExt` 显式使用 [`funExt`](../../stdlib/logic-axioms.md) 将逐点等式提升为分量函数等式。三条规律及构造出的 `functorCategory` 只依赖该公理 |

同层级的两个抽象范畴不一定相同。复合时换掉中间范畴、写错其中一个层级、使用首尾不接的自然变换或省略自然性证明，均须拒绝。两条结合律的[安装版复核记录](acceptance.md#范畴函子与自然变换)分别核对外部定理和实际公理。

## 互归纳与嵌套归纳

| 机制 | 生产入口已有的行为 | 下一步的判断依据 |
| --- | --- | --- |
| 互归纳 | 源码 `mutual` 中各族共享统一参数，各有索引。各自的 `rec` 共享动机和构造器分支。`when` 以及生成的 `cases` 只要求覆盖当前族。[有状态的匹配](acceptance.md#有状态的互归纳匹配)可逐层拆解分支字段，也可对[带索引的主体](acceptance.md#带索引消息的有状态匹配)做完整匹配，或按[索引前提](acceptance.md#带索引队列的分支覆盖)排除不可能的构造器。[跨包测试](../../../src/toolchain/src/test/kotlin/lymc/toolchain/MutualInductiveTest.kt)核对实际索引、可见性和重放 | [手写和生成归纳](acceptance.md#多动机归纳)均能限制主族的索引，回到主族时保留索引等式。[对话与消息](acceptance.md#对话与消息的互归纳)已检验三个相依索引、两族的递归方程和取出依赖字段。删除不可达分支必须有矛盾证据 |
| 嵌套递归字段 | 独立无索引族的字段形如 `C<I<P>>`，`P` 和层级原样传入。若 `C` 是单参数、无索引、可大消去的空与头尾两构造器容器，内核可额外生成 `I.nestedRec`。按实际形状检查，构造器次序可变。[容器规则](../../../src/kernel/src/main/kotlin/lymc/core/CoreNestedSpine.kt) | [混合容器](#混合容器的归纳假设)验证两种遍历和四种普通字段可在同一族中共存。增加遍历形状前需核对动机、归约和类型保持 |
| 源码归纳 | 手写 `@induct` 从目标取得主族动机，从归纳假设标注取得伴随动机。[树例](../../../tests/installed-toolchain/formalization/provider/trees/Tree.lymx)在节点取得整列假设，在非空列表分支分别取得孩子和尾部的假设 | [生成计划](acceptance.md#多动机归纳)已有单族 `ProofAction.induction` 和多动机 `ProofAction.inductionWith`，错误动机与误用外层树的假设被拒绝。后续检验复合索引和多层嵌套 |

[固定索引](../../implementation/dependent-constructor-indices.md)的单族实例已覆盖复合后继和紧凑自然数字面量。值匹配可以抽象索引的整个字段，手写和生成归纳都要求对省去的分支给出矛盾证据。重复字段不产生额外等式。[行列实例](acceptance.md#多索引与重复变量)还核对两维的前驱、一个自由维度与重复变量。生成等式要求两端在新上下文中同型。[后续参数](../../implementation/dependent-constructor-indices.md#后续参数)按依赖次序在分支内重新量化。[依赖索引](../../implementation/dependent-constructor-indices.md#后一索引依赖前一索引)可使用已引入的等式搬运后一索引，也可在新的参数上重新实例化显式构造器。[三层和四层依赖](../../implementation/dependent-constructor-indices.md#多层依赖)在逐项搬运无法成型时，先检查完整载体的等式。[分支中的编号](../../implementation/dependent-constructor-indices.md#分支中的编号)不同也能按构造器区分方向。若多个索引记录了同一长度，还要[核对每个位置](../../implementation/dependent-constructor-indices.md#多个位置共同确定的字段)在分支中给出的值。

### 混合容器的归纳假设

[树](../../../tests/installed-toolchain/formalization/provider/shapes/Tree.lymx)的 `join` 节点同时保存一个 `List<Tree<A>>` 和一个 `Chain<Tree<A>>`。给定树的命题 `P(t)`，两类容器分别需要 `Q(xs)` 和 `R(ys)`。节点分支取得 `Q(xs)`、`R(ys)`，空分支分别证明各自的空容器命题，头尾分支用 `P(head)` 和本容器的尾部假设证明整个容器的命题。`Chain` 在声明时把非空构造器放在前面，嵌套消去器仍约定每组先空后非空。实际归约调用 `Chain.rec` 时按它的声明次序传参。[客户证明](acceptance.md#同一棵树中的不同容器)同时检验这两种次序。

下列四种字段已经可以拆解。对它们做 `@induct` 时没有孩子假设。表中列出若扩充嵌套消去器必须另行论证的规则，`Q` 只指相应容器上的动机。

| 字段 | 若要取得内部假设，需建立的分支与归约 |
| --- | --- |
| `Option<Tree<A>>` | `none` 给 `Q(none)`，`some(x)` 用 `P(x)` 得 `Q(some(x))`。空分支不调用树的递归，非空分支只递归一次 |
| `Pair<Tree<A>, Tree<A>>` | 对 `Pair(x,y)` 同时以 `P(x)`、`P(y)` 得 `Q(Pair(x,y))`。两项来自实际两个字段，不能用一个字段的假设代替另一个 |
| `List<List<Tree<A>>>` | 内层列表用 `P` 和内层尾部假设，外层用整行假设和外层尾部假设。两套列表动机以不同的元素类型实例化，按实际内外层空与非空构造器分别归约 |
| `Row<Tree<A>, n>` | `Q(n,row)` 依赖长度和行。空行在零处，`more` 用 `P(x)` 和 `Q(k,tail)` 得 `Q(Succ(k),more(x,tail))`。整个节点取得与该字段的实际 `n` 相符的命题 |

**发布权限。** `Tree.nestedRec` 在归约时调用每个已选容器的普通消去器，因此公开它还要核对这些消去器均公开。`Box` 隐藏空构造器时，在有权使用该构造器的文件中仍可做嵌套归纳，客户保留普通 `Tree.rec`。重放快照和导入公开接口时分别核对。若只修改接口，保留 `Box` 的构造器、移除 `Box.rec` 却继续提供 `Tree.nestedRec`，也须拒绝。[可见性和换库实验](acceptance.md#嵌套消去器的公开权限)

新增嵌套形状时先在内核检查生成签名和每条归约前后的类型，再验证源码声明、导入、重新发布及重放。容器定义或消去权限变化后，重新检查依赖它的族。 [嵌套消去跨包测试](../../../src/toolchain/src/test/kotlin/lymc/toolchain/NestedEliminationInterfaceTest.kt) · [索引匹配](../../implementation/dependent-constructor-indices.md)

## 计算方程与终止性

[树的独立客户](../../../tests/installed-toolchain/formalization/client/customer/TreeProofs.lymx)区分三种证据。`treeMap` 和 `treeSize` 是透明的 `ghost fun`，下表检验逻辑计算。运行时可执行性还需独立的实现和运行记录。

| 客户目标 | 核验方式 |
| --- | --- |
| 映射叶节点只改变标签，叶节点大小为一 | `mapLeaf`、`sizeLeaf` 各用 `refl`，要求公开计算规则足以归约 |
| 任意孩子列表上的节点映射和大小 | `sizeMappedNode` 用公开的 `mapNode` 重写，再应用 `sizeNode`。两条方程在提供方均以 `refl` 建立 |
| `treeSize(treeMap(f,t)) = treeSize(t)` | 提供方对树和孩子列表共同归纳得到 `mapSize`。客户引用这条定理，单独记录对签发者的依赖 |

结构递归与自然数度量之外，可直接使用 [`wellFoundedRec`](../../../prelude/lym/logic/wellfounded/Accessibility.lymx) 对任意已给出可达性见证的关系递归。[关系形式的源码 `#decreases`](../../language-reference/08-effects-purity-termination.md#良基关系)已在全函数上接入同一消去器。[跨包序列](acceptance.md#自定义关系与直接递归)同时检查调用前提、两步下降和依赖返回。[两段序列](acceptance.md#多个形参上的度量)的自然数度量同时依赖两项，返回长度随之变化。[有状态游标](acceptance.md#有状态游标的关系递归)已能在指定的关系上同时核对实参、访问权限和出口。终止的有状态互递归组可选择自然数度量或[同一载体上的下降关系](acceptance.md#互递归中的游标接力)。

| 目标 | 需要的证据 |
| --- | --- |
| 展开构造器形状的可达性树 | `wellFoundedRecStep` 用计算规则。任意树的展开用 `wellFoundedRecUnfold`，递归调用取实际的 `accessibilityBelow` 子树 |
| 更换同一位置的可达性树 | `wellFoundedRecIndependent` 对第一棵树归纳，在每个子位置比较两棵树的结果。步骤函数须满足 `RespectsCalls`，即调用结果逐点相等时步骤结果相等 |
| 各递归调用都使用同一个见证生成器 | `wellFoundedRecEquation` 先沿真实子树展开，再用前一条定理比较它和生成器在子位置给出的树。[自然数强递归](../../../prelude/lym/math/nat/recursion/Basic.lymx)的 `natStrongRecUnfold` 取严格小于关系。[游标](acceptance.md#按距离递归的游标)在给定度量上使用 `measureRecUnfold`，新旧游标的其余字段可以不同 |

可达性树在 `Type` 中。以上结论不假设所有树相等，也不要求导入函数外延性。[函数字段](acceptance.md#沿函数字段取得子树)给出了在可达性树上直接做结构递归的写法，已能逐点比较它和通用消去器的结果。[倒数序列](acceptance.md#良基递归的展开方程)按每次下降二步生成带长度的链，客户证明每次只取一步的方程。对生成的链做结构递归时，[递归调用的显式索引](acceptance.md#递归调用的显式索引)和推断结果须与实际尾部相符。

扩展依赖递归时，逐条递归边核对实际实参、返回族的实例、调用前提和下降证据。正例在独立客户中使用公开展开定理。反例只改一条边的实参或下降关系，必须在该调用处失败。 [纯性与终止性](../../language-reference/08-effects-purity-termination.md)

其他组合验收见[多重集与有限集](acceptance.md#多重集与有限集)及[证明复核](proof-audit.md)。商的代表元归约、商等式公理和实际可执行的判定分别记录。
