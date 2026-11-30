# 平移使分歧列填充行空间

记 $\mathcal C$ 为列空间，$\mathcal R$ 为行空间，$\mathcal P$ 为 Poincaré 映射，$e_0$ 为行空间的幂等投影。记 $E_{\rm ram}$ 为全部层位点的分歧算子。其像即分歧列空间。 [Poincaré 映射](#l13-datapoincare) · [分歧算子及其像](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l197-dataramifyingop "从这组定义或引理的第一条中文小节开始")

Bessel 坐标数和形式度的尺度估计可由对称幂的维数与 Weyl 公式展开。 [数学证明 · 坐标数和形式度的推导](/proof/notes?file=src%2FNew%2FFilling%2FDegreeBounds.lean)

平移后的原像维数界来自 Poincaré 二阶矩。可以从抽象维数界追到固定向量条件下的能量，再追到单侧 Siegel 公式与阿代尔筛。 [数学证明 · 从二阶矩到原像维数](/proof/notes?file=src%2FNew%2FFilling%2FMoments.lean#l301-fillingfitsexists_translate_finrank_comap_le)

## 原像的维数界

### L13 Data.poincare

先用列坐标同构把 $\mathcal C$ 识别为有限 Bessel 坐标空间，再应用填充数据提供的 Poincaré 映射。所得 $\mathcal P$ 把一列送成 $Y_0$ 上固定无穷型和主层的形式。 [Lean 源码 · 列坐标与 Poincaré 映射的复合](/?file=src%2FNew%2FFilling%2FFillingTheorem.lean&view=source&end=14#L11)

### L22 Data.ramifiedColumns_fill_rows

**命题。** 对 $c\ne0$ 和任意子空间 $F\subseteq\mathcal R$，若 $\varphi=\dim F/\dim\mathcal R$，则有平移 $s$ 使

$$
\dim\bigl(|\mathcal G|e_0s\mathcal P\,cE_{\rm ram}\bigr)^{-1}(F)
\le\left(\frac{1+\varphi}{2}+b^{-2}\right)\dim\mathcal C.
$$

**验证抽象填充引理的前提。** 在列坐标中，Poincaré 映射是抽象引理的 $Q$。主表示是酉的，Petersson 配对给出 $Q$ 的矩阵系数为振幅和乘一个正的体积常数。$e_0$ 对应各选择位点中心幂等元的张量积。局部坏份额由 `bad_share_le` 控制在 $b^{-8}/2$ 内；行空间维数的质量界给出投影秩的前提。因此可应用抽象填充引理。 [Lean 源码 · 酉性、Petersson 配对与局部坏份额](/?file=src%2FNew%2FFilling%2FFillingTheorem.lean&view=source&end=31#L24) · [行维数的质量界证明](/proof/notes?file=src%2FNew%2FFilling%2FRowDimension.lean#l15-datafinrank_rows_le_mass) · [引用引理 · 抽象填充](/proof/notes?file=src%2FNew%2FFilling%2FMoments.lean#l301-fillingfitsexists_translate_finrank_comap_le)

**回到列坐标并加入分歧。** 将抽象引理的投影识别为 $e_0$，用列坐标同构把原像维数转回 $\mathcal C$。于是有一个 $s$ 使 $P_F=(|\mathcal G|e_0s\mathcal P)^{-1}(F)$ 的维数至多为

$$
\left(\frac{1+\varphi}{2}+\frac{19}{2b^4}\right)\dim\mathcal C .
$$

公共因子 $|\mathcal G|$ 和非零的 $c$ 不改变线性子空间的原像条件。加上 $E_{\rm ram}$ 后，所需原像为 $E_{\rm ram}^{-1}(P_F)$。分歧算子的原像维数引理将维数上界增加至多 $f\dim\mathcal C/(N-1)$。用层素数下界 $N-1\ge b^9$ 和数据尺度界，得到 $19/(2b^4)+f/(N-1)\le b^{-2}$，结论成立。 [Lean 源码 · 识别投影与坐标并加上分歧误差](/?file=src%2FNew%2FFilling%2FFillingTheorem.lean&view=source&end=40#L32) · [引用引理 · 分歧算子的原像维数](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l236-dataramifyingop_finrank_comap_and_short)

[Lean 源码](/?file=src%2FNew%2FFilling%2FFillingTheorem.lean&view=source&end=40#L22)

### L45 Data.finrank_rows_ne_zero

若 $\dim\mathcal R=0$，在上一条取 $F=\mathcal R$ 和 $c=1$。此时原像为整个 $\mathcal C$，而 $\dim F/\dim\mathcal R=0$ 按 Lean 的实数除法约定。因此会有

$$
\dim\mathcal C\le(\tfrac12+b^{-2})\dim\mathcal C .
$$

列坐标给出 $\dim\mathcal C>0$，数据尺度给出 $b^{-2}<\tfrac12$，矛盾。 [Lean 源码 · 对整个行空间应用填充定理](/?file=src%2FNew%2FFilling%2FFillingTheorem.lean&view=source&end=47#L42)
