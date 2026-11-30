# Bessel 积分在左平移下的范数不变性

设 $W:G_1\to\mathbb C^I$ 为 Bessel 向量。其幺幂变换乘上单位复数，其紧酉子群变换由一个酉表示给出。以下把这两个变换合在一起，处理积分前任意固定的 Bessel 子群左平移。 [Bessel 向量的两个变换律](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean#l22-isbesselfunction "从这组定义或引理的第一条中文小节开始")

### L15 IsBesselFunction.enorm_integral_besselS_mul

取 $s\in\mathcal S$。Bessel 子群的分解给出 $s=u\iota(h)$，其中 $u\in\mathcal U$，$h\in U(\kappa)$。令 $\lambda=\exp(\sigma(u)-\overline{\sigma(u)})$，故 $|\lambda|=1$。若 $T_h$ 是酉表示在 $\mathbb C^I$ 上的作用，则两条变换律依次给出

$$
W(sgy)=\lambda T_hW(gy).
$$

对任意复权 $\beta(y)$，$\lambda T_h$ 与乘 $\beta(y)$ 交换。它与 $y$ 无关，是可逆的连续复线性等距映射，所以可移到向量积分外。两边的被积函数同时可积，因等距逆映射也连续。若不可积，Lean 中两个 Bochner 积分都取默认值零。可积时取范数得到

$$
\left\|\int\beta(y)W(sgy)\,d\mu(y)\right\|
=\left\|\lambda T_h\int\beta(y)W(gy)\,d\mu(y)\right\|
=\left\|\int\beta(y)W(gy)\,d\mu(y)\right\|.
$$

普通范数相等给出相应的扩展非负范数相等。 [引用引理 · Bessel 子群分解为幺幂元与嵌入的酉元](/proof/notes?file=src%2FLib%2FAdelic%2FPoincare%2FMiddleGroupEmbedding.lean#l32-exists_besselu_mul_tobesselh) · [Lean 源码 · 将固定的等距算子移出积分](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FBesselNormInvariance.lean&view=source&end=20#L15)

### L22 IsBesselFunction.enorm_besselS_mul

在积分范数公式中取 $\beta\equiv1$、$\mu=\delta_1$ 且 $g=y$。Dirac 积分把两个向量积分分别化为 $W(sy)$ 和 $W(y)$，所以 $\|W(sy)\|=\|W(y)\|$。 [Lean 源码 · 用单位元处的 Dirac 测度取出点值](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FBesselNormInvariance.lean&view=source&end=23#L22)
