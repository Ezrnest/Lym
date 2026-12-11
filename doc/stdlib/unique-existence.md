# 唯一存在性与按键查询

唯一存在性同时给出一个满足谓词的见证，以及任意其他满足者与该见证相等。它不是仅有一个任意见证，也不自动提供可执行搜索。

显式 Subsingleton、量词交换和一般 Sort 见证规律保留原始参数和前提。数据查询通过实际可执行的决定器或 Bool 谓词进行；按键相等的证据必须关联实际输入元素。

空输入、没有命中、多个命中以及唯一命中需要不同结果或证明路径。错误内容、错误唯一性和伪造决定证据必须失败。当前接口与 checked 产物直接来自源码，见 [动态检查](../implementation/stdlib-check.md)。

相关接口见 [量词](quantifiers-and-search.md)、[判定](decidable-programs.md) 与 [函数关系](function-and-relation.md)。
