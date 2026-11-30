# Weil 特征标的均匀化元取值

### L10 AutChar.frobValue

令 $n$ 为秩、$q_w$ 为剩余域基数、$\varpi_w$ 为选定的均匀化元。以 Weil 分裂特征标 $\upsilon$ 和自守特征标 $a$ 构造 $\chi(x)=a(x/\bar x)\upsilon(x)^{-n}$。定义

$$
\operatorname{frobValue}(a,n,w)=\chi(\varpi_w)(\sqrt{q_w})^{n}.
$$

这里 $\varpi_w$ 经局部 idèle 嵌入求值，其他分量取 $1$。 [Lean 源码 · 在均匀化元上取值并乘剩余域因子](/?file=src%2FLib%2FWeil%2FUnramified%2FUniformiserScalar.lean&view=source&end=11#L8)
