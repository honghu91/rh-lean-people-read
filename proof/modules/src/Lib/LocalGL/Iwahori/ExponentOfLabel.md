# 有限剩余群的行列式型给出已排序的温和指数

### L20 exists_sorted_of_detChar

设 $\rho$ 为平滑酉表示，任意向量生成的循环空间的 pro-p Iwahori 固定部分有限维。设输入 $x$ 被整群约化的核固定。给互异的剩余域乘法特征 $\chi_a$ 及重数 $m_a$，满足 $\sum_a m_a=N$。假设由这些行列式型组成的有限群特征函数，其共轭加权和作用到 $x$ 非零。要在 $x$ 的循环空间内得到已按均匀化元模排序的指数特征向量，并计算单位部分的重数。

先选择单调分块函数 $b$，使第 $a$ 块恰有 $m_a$ 个坐标。提升剩余矩阵时，两个整提升的商落在约化核，因此它们在 $x$ 上作用相同，两个连续作用在 $x$ 上也对应于剩余群的乘积。行列式特征满足有限群特征的乘积诱导公式。于是全群加权和非零蕴涵，存在一个有限群平移，使对相应的块上三角群作带权平均所得 $y$ 非零。其每项都是某个整群平移的 $x$ 乘标量，故 $y$ 在原循环空间内。 [有限群中全群加权和与块上三角加权和的等价](/proof/notes?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean#l23-sum_evalgl_prod_eq_zero_iff) · [Lean 源码 · 构造分块和非零加权向量](/?file=src%2FLib%2FLocalGL%2FIwahori%2FExponentOfLabel.lean&view=source&end=35#L28)

对块上三角群的元素，将其左作用吸收到平均求和指标中。权重为各块 $\chi_a$ 作用于块行列式所得特征的共轭，换元后提取正向特征值，所以 $y$ 按 $\prod_a\chi_a(\det g_a)$ 作用。特别地，pro-p Iwahori 的各块行列式约化为 $1$，故其固定 $y$。在单位对角上，第 $i$ 坐标的单位特征是 $\chi_{b(i)}$ 经约化的拉回。保持这些单位特征的置换必保持每一块，因为单位约化满射且 $\chi_a$ 两两不同。因此这种置换也在 $y$ 上按标量作用。 [Lean 源码 · 通过换元得到块行列式特征](/?file=src%2FLib%2FLocalGL%2FIwahori%2FExponentOfLabel.lean&view=source&end=44#L36) · [Lean 源码 · 从单位特征的相等推出置换保持各块](/?file=src%2FLib%2FLocalGL%2FIwahori%2FExponentOfLabel.lean&view=source&end=53#L45)

对 $y$ 应用排序定理，得到其循环空间中非零共同特征向量，排序后的 $\theta_i$ 满足 $|\theta_i(\varpi)|$ 非增。该循环空间包含于 $x$ 的循环空间。排序只置换坐标的单位特征，所以对每个单位 $t$，各 $\theta_i(t)$ 的多重集仍由 $\chi_a(\bar t)$ 各重复 $m_a$ 次组成，其中 $\bar t$ 是剩余域约化。将这些多重集写成根因子的乘积，即

$$
\prod_i (X-\theta_i(t))
=\prod_a (X-\chi_a(\bar t))^{m_a}.
$$

[循环空间中的排序定理](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean#l108-exists_sorted_of_type) · [Lean 源码 · 先重编号，再按块汇总线性因子](/?file=src%2FLib%2FLocalGL%2FIwahori%2FExponentOfLabel.lean&view=source&end=56#L47)

[Lean 源码](/?file=src%2FLib%2FLocalGL%2FIwahori%2FExponentOfLabel.lean&view=source&end=56#L20)
