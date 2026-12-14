# 独立发布的集合库与客户

[English](README.en.md) · [验证脚本](../../tools/check_collections.py)

在仓库根目录执行以下命令。验证脚本用临时目录发布示例库，核对接口及 JVM 工件摘要，移除提供方源码与构建缓存，再用独立的客户项目编译、链接和执行。最后把同一客户替换为一段越权访问代码，核对拒绝原因。脚本无需修改本机的标准库安装。

```sh
./gradlew :toolchain:installJvmDist :runtime-jvm:installDist
python3 tools/check_collections.py array-list
```

## ArrayList

[实现](array-list/stdlib/lym/collections/arraylist/ArrayList.lym) · [客户](array-list-client/src/app/Main.lym) · [逐组预期](../../tests/installed-toolchain/collections/array-list/Expected.json)

`empty<A>()` 和 `withCapacity<A>(n)` 创建列表。底层记录把容量和等长可变数组存放在一起。扩容先复制有效前缀，再一次替换记录。每个有效槽都保存 `some`，因此合法的 `none` 元素与空槽有别。删除和清空释放空闲槽的引用。自身追加只读入口时的前缀。

`snapshot()` 复制槽位，保留引用元素的身份。`view(xs,start,end)` 建立半开区间，每次使用都核对整个区间是否仍有效。扩容后视图读取当前数组，缩短可能使它失效，插入可能改变同一下标对应的元素。

客户依次运行基础更新、四种原地转换、跨类型映射与折叠、筛选与短路、共享视图、引用元素及重入。转换失败时，处理器收到原异常，已提交的替换和回调写入保持可见。稳定插入排序按相邻逆序对交换，比较器抛错时不会留下半次交换。最坏比较与交换次数均为二次量级。

这里的验收核对具体执行。现场遍历用运行时标记禁止重入写操作，清理路径释放标记。当前实现尚未给出任意输入的内容与异常前缀证明，也未将别名冲突全部提前到静态检查。参见[验收目标](../../doc/roadmap/v0.1.2/array-list.md)。
