# 接口运算符与派生成员

## 结构与构造

接口承载运算签名、数据与必须提交的规律。带实现的成员只依赖完整接收者，沿用普通函数和定理的独立核验。下面的例子同时使用接口运算符、派生定理、方法和值。

```lym
universe u, v, w

public interface Add<A: Type u, B: Type v, out R: Type w> {
    operator("+") fun plus(left: A, right: B): R
}

public interface Sum<A: Type u>: Add<A, A, A> {
    val zero: A
    theorem addComm(a: A, b: A): a + b == b + a
    theorem zeroAdd(a: A): zero + a == a

    theorem addZero(a: A): a + zero == a by proof {
        @rewrite(addComm(a, zero))
        @exact(zeroAdd(a))
    }

    fun twice(x: A): A = x + x
    val doubledZero: A = twice(zero)
}
```

- 运算符附着在实际方法上。内置符号可由操作数个数选择已有语法。顶层运算符仍可独立声明。按同一套词法查找、可见性与输出参数规则取得方法接收者，显式调用仍可写 `s.plus(x, y)`。布尔比较保留反射证明要求，直接返回命题的顺序比较遵循[关系判定规则](relation-operators.md)。
- 无实现的成员和父角色进入记录。带实现的普通值、方法和定理在记录之外检查，不增加构造参数或运行时存储，不能由对象替换。接收者 `this` 在成员实现中提供词法上下文。局部名字遮蔽同名成员，继承沿可见父角色取得实际接收者。记录的原始签名不能依赖尚未构造的整个自身。
- 例如 `Ring` 可声明 `instance val subtraction: Sub<A, A, A> = Sub.mk({ x, y -> x + (-y) })`。显式读取 `r.subtraction` 与自动选择同一来源时得到相同的受检调用。普通派生方法不会自动登记。半环的加法与乘法幺半群保留显式选择。
- 自动构造函数的泛型可由已绑定来源加结果的非输出参数共同确定。求解不能利用期望输出选择实例。仅显式启用的自由规则仍从结果输入开始推断。沿用[现有数字字面量协议](literal-instances.md)，本轮不改数字解释或大数计算。

## 核验范围

检查直接调用、继承、多角色冲突、绑定遮蔽、错误证明、非法构造实参、跨库导入与重放。迁移独立标准库的算术接口、半环右单位律、环与域的派生能力，以实际客户核对发布后的证明及运行结果。

[关系运算符、自定义记号和幂](relation-operators.md)说明随后扩展的语法和判定规则。
