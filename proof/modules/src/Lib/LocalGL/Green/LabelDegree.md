# 按不可约因子归纳与 Green 字符的次数下界

### L18 IsLabel.induction_irreducible_mul

对标签多项式的次数作强归纳。零次首一多项式为 $1$。次数为正时，取首一不可约因子 $P$，写 $c=P c_0$。平方自由与常数项非零传给两个因子，商 $c_0$ 为首一且次数严格降低。由于系数扩域代数闭，可选择 $P$ 的根 $\xi$。先对 $c_0$ 用归纳假设，再用带根的不可约因子乘法步骤，得到 $c$ 的性质。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelDegree.lean&view=source&end=25#L17)

### L27 IsLabel.map

沿域扩张映射，首一性、次数和常数项非零均保持。因原域是有限域，平方自由多项式可分。可分性在任意扩域下仍成立，所以映射后的多项式仍平方自由，故为同次数的标签。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelDegree.lean&view=source&end=28#L27)

### L35 labelChar_degree_bounds

设 $q=|k|$、$r$ 为标签次数，写 $c=\prod_P P$，$d_P=\deg P$。先看一个不可约因子，令 $d=d_P$。在秩 $d$ 的单位阵上，因命名字符在 $1$ 处等于 $1$，Green 尖型函数值为 $-N'(1)$，其中 $N(X)=\prod_{j=0}^{d-1}(X-q^j)$。再乘定义中的 $(-1)^d$，得到 $\tau_P(1)=\prod_{j=1}^{d-1}(q^j-1)$。[尖型函数在标量上的公式](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalAtScalars.lean#l28-moebius_and_greencuspidal_lsmul)

对 Hall 乘积在单位阵取值，任意指定维数的子空间都稳定。秩 $n$ 中 $d$ 维子空间的个数为 $\prod_{j=1}^n(q^j-1)/(\prod_{j=1}^d(q^j-1)\prod_{j=1}^{n-d}(q^j-1))$，可通过先数 $d$ 个有序独立向量，再除以每个 $d$ 维子空间的有序基数目得到。配合上面一个因子的值，按 L18 依次加入因子，给出

$$
\Xi_c(1)
=\frac{\prod_{j=1}^r(q^j-1)}{B},
\qquad
B=\prod_P(q^{d_P}-1)\le q^r.
$$

Lean 通过对只支撑在单位阵的类函数取内积，同样逐次提出 $q^{d_P}-1$，再读回单位阵的字符值。上式说明字符次数为非负实数。[Lean 源码 · 因子归纳与单位阵的值](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelDegree.lean&view=source&end=55#L35)

用 $|\mathrm{GL}_r(k)|=q^{r(r-1)/2}\prod_{j=1}^r(q^j-1)$ 与 $B\le q^r$，得到

$$
\frac{|\Xi_c(1)|^2}{|\mathrm{GL}_r(k)|}
\ge q^{-r}\prod_{j=1}^r(1-q^{-j})
\ge q^{-r}(1-r/q).
$$

最后一步把每个因子下界取为 $1-1/q$，再用 Bernoulli 不等式。$r=0$ 时空乘积为 $1$，公式也成立。[Lean 源码 · 最终下界](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelDegree.lean&view=source&end=57#L53)

[Lean 源码](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelDegree.lean&view=source&end=57#L35)
