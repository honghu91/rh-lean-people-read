# 数域类数的粗界

## 按小范数代表计数

### L10 classNumber_le

**命题。** 若 $F/\mathbb Q$ 为 $n$ 次数域、判别式为 $\Delta_F$，则 $h_F\le(2^n|\Delta_F|)^{n+1}$。

**证明。** 记 $B=2^n|\Delta_F|$。Minkowski 理想类界给出每个类的非零整理想代表 $I$，满足

$$
N(I)\le\frac{n!}{n^n}\left(\frac4\pi\right)^{r_2}\sqrt{|\Delta_F|}\le B.
$$

最后一步用 $n!\le n^n$、$r_2\le n$、$4/\pi\le2$，以及非零整数判别式的 $\sqrt{|\Delta_F|}\le|\Delta_F|$。 [Lean 源码 · 取理想类代表并放宽 Minkowski 界](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FClassNumberBound.lean&view=source&end=24#L17)

设 $m=N(I)$。因加法群 $\mathcal O_F/I$ 的阶为 $m$，它被 $m$ 湮灭，故 $m\in I$。用 Dedekind 环的两生成元引理，以已给的非零元素 $m$ 为第一生成元，写 $I=(m,a)$。第二生成元只需记录在 $\mathcal O_F/(m)$ 中的剩余类。于是所有理想类都由 $1\le m\le B$ 及一个模 $(m)$ 的剩余类表示。$\mathcal O_F$ 为秩 $n$ 的自由整数模，所以 $\mathcal O_F/(m)$ 有 $m^n$ 个元素。类数至多为 $\sum_{m=1}^B m^n\le B\cdot B^n=B^{n+1}$。 [Lean 源码 · 用两生成元表示并计数满射的定义域](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FClassNumberBound.lean&view=source&end=21#L10)

[Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FClassNumberBound.lean&view=source&end=24#L10)
