# 紧酉群的总质量与右平移不变性

这里的测度由 Cayley 坐标的密度定义，归一化常数是各阶单位复球面的面积乘积。 [数学证明 · Cayley 密度与 Haar 测度](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean)

取出一行一列后，可以直接用 Schur 补算出每次积分产生的球面面积。 [数学证明 · 积掉一行一列的 Cayley 密度](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSphereFibreIntegral.lean#l13-lintegral_cayleydensity_skewcolumnequiv)

### L18 isProbabilityMeasure_haarU

写 $I_N$ 为 $J=I$ 时未归一化的 Cayley 密度积分，$V_N=\prod_{k=1}^N 2\pi^k/(k-1)!$。紧酉群上分母处处可逆，所以总质量是 $I_N/V_N$。$N=0$ 时矩阵空间只有一个点，$I_0=V_0=1$。 [Lean 源码 · 将总质量写成密度积分并处理零维](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarMass.lean&view=source&end=21#L14)

当 $N>0$，选一个行列指标，把实坐标拆为这一行一列的坐标 $\theta$ 与剩余方块 $\eta$。此坐标重排保测。对固定 $\eta$，先积掉 $\theta$，得到 $\frac{2\pi^N}{(N-1)!}$ 乘 $N-1$ 阶的 Cayley 密度。再对 $\eta$ 积分，得到

$$
I_N=\frac{2\pi^N}{(N-1)!}I_{N-1}=V_N .
$$

末步用归纳和 $V_N$ 的定义，因此 $\operatorname{vol}(U(N))=1$。 [引用引理 · 积掉一行一列的密度给出球面面积](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSphereFibreIntegral.lean#l13-lintegral_cayleydensity_skewcolumnequiv) · [Lean 源码 · 拆坐标再按矩阵阶归纳](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarMass.lean&view=source&end=24#L22)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarMass.lean&view=source&end=24#L18)

### L26 全正符号的酉群为概率空间

全正符号的对角矩阵就是单位矩阵。将形式识别为 $I$ 后，直接使用上一条的总质量一。 [Lean 源码 · 将全正符号矩阵化为单位阵](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarMass.lean&view=source&end=27#L26)

### L29 酉群测度右不变

对 $h\in U(J)$，右平移 $g\mapsto gh$ 是双射，且 $h^*Jh=J$。在 Cayley 测度的双边乘法不变定理中取左因子为单位元、右因子为 $h$，得到该右平移保测。 [数学证明 · 双边乘法形式的保测定理](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l173-measurepreserving_haaru) · [Lean 源码 · 将保测定理用于右平移](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarMass.lean&view=source&end=30#L29)
