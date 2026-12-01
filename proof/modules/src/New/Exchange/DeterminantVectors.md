# 行列式 Fock 向量的锥积分原像

双曲平面下降给出一个锥积分。对行列式乘 Gaussian 的实向量，可以先在较高秩加上一个双曲块，再按一个共同的正标量归一化，从而给出这一积分的原像。[去平面如何使用这个原像](/proof/notes?file=src%2FNew%2FExchange%2FEqualRankValue.lean#l44-exists_stdexchange_removing_planes)

### L27 posCoordMatrix

把实向量 $u$ 投影到源和目标符号相同的坐标。将所得坐标还原成实阿代尔矩阵，再乘给定矩阵 $F$。逐无穷位读取，得到行列式多项式所用的方阵 $M_w$。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FDeterminantVectors.lean&view=source&end=28#L25)

### L32 detVectorFn

记 $\det_\pm M_w$ 为按目标正、负符号取出的主子式。给定复标量 $c$，向量在 $u$ 处的值为

$$
c\,\operatorname{vac}(u)\,
\overline{\prod_w(\det_+M_w)^{m_w}(\det_-M_w)^{m_w+2k}} .
$$

这里 $\operatorname{vac}$ 是 Gaussian 真空。负向主子式比正向主子式多 $2k$ 次幂。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FDeterminantVectors.lean&view=source&end=33#L30)

### L41 detVectors

该集合由快速衰减的 Fock 向量组成，并要求存在一个标量和一个阿代尔矩阵，使向量的逐点值具有 L32 的行列式形式。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FDeterminantVectors.lean&view=source&end=42#L39)

### L45 frameAt_real_unitary

对在单位处适配的分裂，实框架矩阵 $P$ 满足 $P^*P=I$。因为它方阵，亦有 $PP^*=I$。原 Hermitian 型在该框架的 Gram 矩阵为双曲块和余空间符号块的直和。将 $P^*J_sP$ 的等式左乘 $P$，得到 $J_sP=PJ_{\mathrm{split}}$。[Lean 源码 · 正交性及 Gram 等式](/?file=src%2FNew%2FExchange%2FDeterminantVectors.lean&view=source&end=50#L44)

### L53 posProj_eq

符号矩阵在正坐标取 $1$、负坐标取 $-1$，所以 $(I+J_s)/2$ 在正坐标取 $1$、负坐标取 $0$，正是正坐标投影。[Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FDeterminantVectors.lean&view=source&end=54#L52)

### L59 PositivePart.exists_slice_eq

写适配分裂的实坐标映射为 $J(a,u,b)=La+Iu+Kb$。用 L45 和 L53，正投影在双曲的两个坐标上取共同的中点，在余空间取其正投影。因此令 $U=J(-a,u,-a)$，其正坐标恰为

$$
-La+I\,u_+-Ka .
$$

实框架酉性又给

$$
\langle J(a,u,a),J(c,z,c)\rangle
=2\langle a,c\rangle+\langle u,z\rangle .
$$

对只含正坐标的多项式 Fock 向量，用混合模型的平移真空切片公式。前一个恒等式匹配多项式的坐标，后一个恒等式匹配内积和 Gaussian 因子。用真空平移检验这两个线性评价映射，再由张成性，得到在余空间的 $u$ 处评价切片等于在 $U$ 处评价原向量。[Lean 源码 · 正投影与坐标内积](/?file=src%2FNew%2FExchange%2FDeterminantVectors.lean&view=source&end=74#L56) · [Lean 源码 · 对平移真空检验评价映射](/?file=src%2FNew%2FExchange%2FDeterminantVectors.lean&view=source&end=83#L75)

[Lean 源码](/?file=src%2FNew%2FExchange%2FDeterminantVectors.lean&view=source&end=83#L59)

### L88 surjOn_cone_integral_detVectors

设 $W',V'$ 分别由 $W,V$ 增添一个双曲平面而得，分裂都适配，$z\ge1$，且 $\operatorname{rk}W'=2(k+\operatorname{negCount}(W'))$。给定较小空间中的行列式向量 $v$，取其参数 $c,F$。在较大空间构造矩阵 $G$。余空间部分为 $i_A F i_X^*$，新增双曲块由 $k_Ak_X^*+\ell_A\ell_X^*$ 给出，并在无穷位乘以负的尺度 idèle 之逆。以 $G$ 的两类主子式构成只用正坐标的多项式，取同样的幂次 $m_w,m_w+2k$，得到较大空间的 Fock 向量 $R(c)$。

对逐位点保持符号块的紧群作用，按行列式乘法，两个主子式各提出自己的行列式角色。代入秩关系，这些角色恰被 Weil 作用的权抵消。于是这个向量的表示式仍是 $G$ 对应的行列式乘 Gaussian，快速衰减由多项式 Fock 向量的加权范数界给出。[Lean 源码 · 构造 $G$ 与多项式并比较权](/?file=src%2FNew%2FExchange%2FDeterminantVectors.lean&view=source&end=112#L85)

将切片引理用于锥积分的实切片。设各无穷位 $w$ 的锥参数为 $a_w$。由适配酉框架，较大矩阵块对角化为新增双曲块 $a_wI_2$ 和 $v$ 对应的原矩阵。于是正、负主子式各多一个 $a_w$。Gaussian 多出 $\exp(-\sum_w|a_w|^2)$。主子式幂乘积的共轭相位与锥被积式的相位因子相消，留下 $\prod_w|a_w|^{2(k+m_w)}$，再乘参数的阿代尔模的 $z$ 次幂。于是对每个积分参数 $q$，被积向量是 $b(q)v$，其中 [正坐标的切片公式](/proof/notes?file=src%2FNew%2FExchange%2FDeterminantVectors.lean#l59-positivepartexists_slice_eq) · [锥被积式的相位](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean#l29-coneintegrand)

$$
b(q)=e^{-\sum_w|a_w|^2}|\iota_\infty(a)|_{\mathbb A}^{z}
\prod_w|a_w|^{2(k+m_w)}>0 .
$$

若 $v=0$，取零原像。否则，由锥被积式对快速衰减数据的可积性，且一个非零固定向量的实数量倍可积当且仅当标量可积，得到 $b$ 可积。它逐点为正，积分所用 Haar 测度非零，因而其积分严格为正。将 $R(c)$ 的系数 $c$ 除以这个积分，就得到较大空间的一个行列式向量，其锥积分为 $v$。 [快速衰减数据的锥被积式可积](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean#l37-integrable_coneintegrand) · [Lean 源码 · 锥被积项、主子式和归一化](/?file=src%2FNew%2FExchange%2FDeterminantVectors.lean&view=source&end=144#L113)

[Lean 源码](/?file=src%2FNew%2FExchange%2FDeterminantVectors.lean&view=source&end=144#L88)
