# 独立发布的集合库与客户

[English](README.en.md) · [验证脚本](../../tools/check_collections.py)

在仓库根目录执行以下命令。验证脚本用临时目录发布示例库，核对接口及 JVM 工件摘要，移除提供方源码与构建缓存，再用独立的客户项目编译、链接和执行。最后将同一客户替换为越权访问和错误契约用例，逐一核对拒绝原因。脚本无需修改本机的标准库安装。

```sh
./gradlew :toolchain:installJvmDist :runtime-jvm:installDist
python3 tools/check_collections.py array-list
```

## ArrayList

[实现](array-list/stdlib/lym/collections/arraylist/ArrayList.lym) · [客户](array-list-client/src/app/Main.lym) · [逐组预期](../../tests/installed-toolchain/collections/array-list/Expected.json)

`empty<A>()` 和 `withCapacity<A>(n)` 创建列表。底层记录把容量和等长可变数组存放在一起。扩容先复制有效前缀，再一次替换记录。每个有效槽都保存 `some`，因此合法的 `none` 元素与空槽有别。删除和清空释放空闲槽的引用。自身追加只读入口时的前缀。

`snapshot()` 复制槽位，保留引用元素的身份。`view(xs,start,end)` 建立半开区间，每次使用都核对整个区间是否仍有效。扩容后视图读取当前数组，缩短可能使它失效，插入可能改变同一下标对应的元素。

`get`、`set`、`removeAt` 的入口前提要求 `i < length`，`insert` 允许 `i == length`。判定使用已求值的接收者和当前逻辑长度，先于方法体中的重入检查。客户用有预留空间的空类型列表、未占用槽位和别名缩短后的过期下标检验这些界限。

客户依次运行基础更新、四种原地转换、跨类型映射与折叠、筛选与短路、共享视图、引用元素、重入、长度组合和下标边界。转换失败时，处理器收到原异常，已提交的替换和回调写入保持可见。稳定插入排序按相邻逆序对交换，比较器抛错时不会留下半次交换。最坏比较与交换次数均为二次量级。

客户还通过公开逻辑属性 `length` 和 `limit` 验证正常出口。工厂创建长度为零、容量与指定值相等的列表。`add` 与 `insert` 各增长一项，`removeAt` 减少一项，`clear` 后长度为零，`addAll` 的长度等于双方入口长度之和。`grow` 通过别名连续更新，`twice` 证明自身追加使长度翻倍。`initialized` 用工厂和容量查询的保证证明初始容量。`reset` 证明清空后查询得到零。这些证明适用于任意满足签名的输入，不保证调用必然正常返回。

现场遍历用运行时标记禁止重入写操作，清理路径释放标记。当前实现尚未给出任意输入的内容与异常前缀证明，也未将别名冲突全部提前到静态检查。参见[验收目标](../../doc/roadmap/v0.1.2/array-list.md)。

两个容器的 `size()` 和列表的 `capacity()` 都承诺终止、无异常、不发布接收者、仅读取接收者且不写入。两个客户的 `count` 分别重用这些保证。列表客户还证明取大小前后容量相等，只需公开的只读保证，无需查看 `capacityOf` 如何解释存储。

## TreeMap

[实现](tree-map/stdlib/lym/collections/treemap/TreeMap.lym) · [客户](tree-map-client/src/app/Main.lym) · [逐组预期](../../tests/installed-toolchain/collections/tree-map/Expected.json) · [内部检查](../../tests/installed-toolchain/collections/tree-map/Audit.lym)

```sh
python3 tools/check_collections.py tree-map
```

`empty<K,V>(before)` 固定严格顺序比较函数。当两次反向比较都为假时，两个键代表同一绑定。覆盖保留首次插入的代表键并返回旧值。`snapshot()` 返回按顺序排列的不可变 `Entry<K,V>` 列表。现场遍历沿父边回溯，使用常数个游标。抛错时不再访问下一项，清理路径释放重入保护。

公开的 `length` 观察私有计数。工厂保证初值为零，`size()` 返回入口计数并保持它。正常返回时，`put` 和 `remove` 分别用 `sizeAfterPut` 和 `sizeAfterRemove` 描述旧值选项和新计数的关系。独立客户据此证明插入新键时加一，覆盖时不变，删除命中时减一，缺失时不变。这里证明的是计数与返回值的关系。计数和实际节点数的一致性另由下面的遍历检查。

左旋和右旋复用一次局部旋转。删除双子节点时选择中序后继，依据后继原位置的颜色修复黑高。空子树没有父指针，修复循环显式传递缺失位置的父节点与方向。修改链接后直到修复结束都不调用比较器。

脚本在临时模块中把内部检查与实现放在同一文件。检查程序交叉枚举五个键的全部插入和删除排列，共 14,400 组。它独立遍历每次操作后的树，核对根色、键界、父边、红节点、黑高、键值和节点数。还检查两侧全黑树删除、四组 63 键单调序列和一组混合序列。断开父边、把根改红、删除黑叶后漏修黑高都应被检测。独立客户另用未插入测试代码的发布工件运行。

这些是有限执行检查。比较器采用纯函数，使用者仍须保证其严格顺序规律。通用红黑树证明、带异常的比较器和重入的静态隔离仍待完成。参见[验收目标](../../doc/roadmap/v0.1.2/tree-map.md)。
