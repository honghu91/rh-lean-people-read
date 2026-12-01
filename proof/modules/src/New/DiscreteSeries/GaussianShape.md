# 离散级数系数在单位元附近的高斯形状

### L16 gapWeightedNormSq

对整数权向量 $w$ 和矩阵 $X$，定义 $\mathcal D_w(X)=\sum_{i,j}|w_i-w_j||X_{ij}|^2$。权相差越大的坐标对，其矩阵项在这项平方和中权重越大。 [Lean 源码 · 加权矩阵平方和](/?file=src%2FNew%2FDiscreteSeries%2FGaussianShape.lean&view=source&end=16#L15)

### L18 sum_norm_lie_coordProj_sq

令 $a=\sum_i|w_i|$，$P_t$ 为对 $w_i\ge t$ 的坐标投影。交换子 $[P_t,X]$ 的 $(i,j)$ 项是 $(\mathbf1_{w_i\ge t}-\mathbf1_{w_j\ge t})X_{ij}$。在整数 $-a<t\le a$ 中，两个指标不同的阈值正好有 $|w_i-w_j|$ 个。先按矩阵项再按阈值求和，得 $\sum_t\|[P_t,X]\|^2=\mathcal D_w(X)$。同样，$X_{ii}$ 在 $\operatorname{tr}(P_tX)$ 中恰出现 $w_i+a$ 次，得 $\sum_t\operatorname{tr}(P_tX)=\sum_i(w_i+a)X_{ii}$。 [Lean 源码 · 交换求和并数阈值](/?file=src%2FNew%2FDiscreteSeries%2FGaussianShape.lean&view=source&end=25#L18)

### L27 norm_weightMinors_sq_le_exp

对紧群元 $k$，权子式积 $m_w(k)$ 是阈值主子式 $\Delta_{P_t}(k)$ 的积乘行列式的幂。行列式范数为 $1$。固定一个投影 $P=P_t$，令 $B=(I-P)kP$。从 $k^*k=I$ 得

$$
|\Delta_P(k)|^2=\det(I-B^*B)\le \exp(-\operatorname{tr}(B^*B)).
$$

因为 $B^*B$ 的特征值在 $[0,1]$，对每项用 $1-\lambda\le e^{-\lambda}$ 即得此界。紧群酉条件使两个越过 $P$ 分块的矩阵块有相同 Frobenius 范数，故 $\operatorname{tr}(B^*B)=\|[P,k]\|^2/2$。对阈值相乘，再用上一条，得到 $|m_w(k)|^2\le\exp(-\mathcal D_w(k)/2)$。 [Lean 源码 · 压缩的行列式、特征值及交换子](/?file=src%2FNew%2FDiscreteSeries%2FGaussianShape.lean&view=source&end=41#L27)

### L48 dsCoeff_gaussian_shape

设秩 $n\ge1$。参数 $l$ 满足大间距条件，即半参数在异号坐标间的差的绝对值至少为 $500n^3+A$，并满足该条件中的单射性与奇偶性。设 $|l_i|\le L$，$X=g-I$ 的 Frobenius 范数满足 $\|X\|\le\delta$，且 $T\ge\max\{1,n^2,n^2\log(n+L+1)\}$、$\delta T\le10^{-12}$。以矩阵幂级数定义 $\log g$，记 $\mu=l/2+\rho$、$\Lambda=\mu-2\rho_c$，并设

$$
E=\operatorname{tr}(\operatorname{diag}(\Lambda)\log g),\quad
q=\mathcal D_{-\mu}(X)/4,\quad \kappa=e^{-q}.
$$

$q\ge0$，故 $\kappa\in[0,1]$。要估计 $\psi_l(g)e^{-E}-\kappa$。 [Lean 源码 · 参数选择及非负高斯因子](/?file=src%2FNew%2FDiscreteSeries%2FGaussianShape.lean&view=source&end=63#L43)

**合并各主子式的展开。** 用主子式展开引理把系数写成 $\mathrm{FJ}_l(I,y)$。分母是权 $-\mu$ 的子式积。对每个阈值使用主子式展开，通过阈值计数合并迹项与交换子平方和。行列式的幂抵消迹和中的共同偏移。于是分母等于 $\exp(q-E-r(k))$。其中比较 $\mu$ 和 $\Lambda$ 的迹项作为误差计入，因为 $|2\rho_c(i)|\le n$ 且 $\|\log g\|\le2\delta$。同一权差给 $\mathcal D_{-\mu}(k)\le\mathcal D_\Lambda(k)+2n^2$。将这些和各主子式的误差界相加，得到

$$
|r(k)|\le10^6\delta\bigl(q+D(k)+n^2\bigr),
\qquad D(k)=\mathcal D_\Lambda(k)/2.
$$

[Lean 源码 · 合并阈值并比较两组权](/?file=src%2FNew%2FDiscreteSeries%2FGaussianShape.lean&view=source&end=84#L64) · [主子式的完整展开](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FMinorExpansion.lean#l49-exists_principalminor_eq_exp)

**比较归一化后的积分。** 令 $c_\Lambda=\int_K|m_\Lambda(k)|^2\,dk$，Haar 质量为 $1$。Flensted–Jensen 公式给

$$
\psi_l(g)e^{-E}-\kappa
=c_\Lambda^{-1}\!\int_K |m_\Lambda(k)|^2 e^{-q}(e^{r(k)}-1)\,dk .
$$

在 $|r(k)|<1/20$ 的部分，$|e^{r(k)}-1|<1/10$，所以该部分贡献至多 $\kappa/10$。 [Lean 源码 · 写成归一化积分并估计小误差部分](/?file=src%2FNew%2FDiscreteSeries%2FGaussianShape.lean&view=source&end=95#L85) · [Flensted–Jensen 积分定义](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l106-hcparamflenstedjensen)

在剩余部分，误差界和 $10^6\delta T\le10^{-6}$ 给 $q+D(k)\ge49999T$，并给 $q+D(k)-|r(k)|\ge49998T$。权子式界使 $|m_\Lambda(k)|^2\le e^{-D(k)}$。又把球体测度下界用于质量为 $1$ 的紧群，得到 $1\le4(2000(n+L+1)^6)^{2n^2}c_\Lambda$，故 $c_\Lambda^{-1}\le e^{30T}$。这些界使归一化被积函数在剩余部分至多 $2e^{-(49998-30)T}\le e^{-100T}$。积分并合并两部分，即得 $|\psi_l(g)e^{-E}-\kappa|\le\kappa/10+e^{-100T}$。 [Lean 源码 · 大误差区域由权子式衰减控制](/?file=src%2FNew%2FDiscreteSeries%2FGaussianShape.lean&view=source&end=99#L94) · [从球体测度控制归一化常数](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FTailBounds.lean#l49-measure_ball_le_integral_dscoeff)

[Lean 源码](/?file=src%2FNew%2FDiscreteSeries%2FGaussianShape.lean&view=source&end=99#L48)
