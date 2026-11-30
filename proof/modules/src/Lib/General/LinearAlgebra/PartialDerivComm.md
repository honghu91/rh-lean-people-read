# 特征多项式、Hecke 算子与微分公式

### L23 exists_adjugate_of_charpoly_mem

由 lifts_iff_coeff_lifts，取 $Q\in B[X]$ 提升 $\rho(-w)$ 的特征多项式，记 $Q=XQ_1+F$，其中 $Q_1=Q.\mathrm{divX}$、$F=Q(0)$。常数项给出 $\operatorname{algebraMap}(F)=\det(0-\rho(-w))=\det(\rho w)$。取 $v=Q_1(-w)$，Cayley–Hamilton 在 $\rho(-w)$ 求值给出 $-\rho(v)\rho(w)+F\cdot1=0$，故 $\rho(vw)=\rho(F\cdot1)$。由于 $XQ_1=Q_1X$，求值后 $\rho(w)$ 与 $\rho(v)$ 交换，也得 $\rho(w)\rho(v)=F\cdot1$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=30#L23)

### L38 amitsur_charpoly_mem_of_span

令 $D$ 是 $\rho(w)$ 的特征多项式的自然次数，$e=\operatorname{revAt}(D,k)+1$。在 $S=A[t]/(t^e)$ 中工作，令 $R$ 为 $B[X]$ 在 $S$ 中的像，$f\colon R\otimes_B\Lambda\to M_n(S)$ 为 $\rho$ 的标量延拓。记 $D_t(\beta)=\det(1-t f(\beta))$。对任一符合系数条件的生成元 $s$ 和 $c\in R$，$\det(1-c f(1\otimes s))$ 是 $\rho(s)$ 的反转特征多项式在 $c$ 的值（reverse_charpoly）。先把特征多项式提升至 $B[X]$ 再反转，可见该行列式在 $R$ 中。由 baseChange_span，所有 $1\otimes s$ 张成 $R\otimes_B\Lambda$。

对 $j=e,e-1,\ldots,0$ 下降归纳，证明 $D_t(\beta)\in R$ 蕴含 $D_t(\beta+t^j\gamma)\in R$，对所有 $\beta,\gamma$ 成立。$j=e$ 时 $t^e=0$。若已知 $j+1$，对 $\gamma$ 用张成归纳。零项直接成立，和 $\gamma_1+\gamma_2$ 可先加入 $t^j\gamma_1$，再加入 $t^j\gamma_2$。对 $\gamma=c x$、$x=1\otimes s$，令 $\delta=\beta c x$ 与 $\beta'=\beta+t^j c x-t^{j+1}\delta$。乘开得到
$1-t f(\beta')=(1-t f(\beta))(1-t^{j+1}c f(x))$。
两因子的行列式在 $R$，由行列式乘法性，$D_t(\beta')\in R$。用 $j+1$ 的归纳假设补回 $t^{j+1}\delta$，即得所需结论。

在 $j=0$ 取 $\beta=0,\gamma=1\otimes w$，得到 $\rho(w)$ 的反转特征多项式在 $t$ 的值来自某个 $q\in B[X]$。因此在次数小于 $e$ 处，两多项式（$q$ 先逐系数映入 $A$）系数相同。取次数 $e-1=\operatorname{revAt}(D,k)$，由 coeff_reverse 和 revAt_invol，该处反转后的系数正是原第 $k$ 项，故由 $q$ 提升。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=56#L38)

### L60 charpoly_smul_coeff

记 $N=|n|$。若 $k>N$，两特征多项式的第 $k$ 项都为零。若 $k\le N$，由 charpoly_coeff_eq_sum_minors，第 $k$ 项是阶数 $N-k$ 的主子式带共同符号的和。每个主子式的 $N-k$ 行都被标量 $a$ 乘，故其行列式乘 $a^{N-k}$。从和中提出此共同因子即得公式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=66#L60)

### L71 herm_represents_one

由假设取 $v\in S$，使 $q=\bar v^{\mathsf T}\beta v$ 不满足 $q\le0$。Hermitian 性给出 $\operatorname{Im}q=0$，因而 $\operatorname{Re}q>0$。以实数 $(\sqrt{\operatorname{Re}q})^{-1}$ 乘 $v$，所得向量仍在 $S$，其型值为 $q/\operatorname{Re}q=1$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=75#L71)

### L78 HasLargeSplit

HasLargeSplit 要求存在 $k$ 个指数 $\alpha_b$，其和为 $D$，且 $\prod_b N(\alpha_b)$ 转为实数后至少为 $r$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=79#L78)

### L84 类型类实例 L84

表示视为函数时，在 $g\in G$ 的值就是其群作用同态 $\rho$ 在 $g$ 的值，是 $A$ 线性自同态。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source#L84)

### L87 rightRegular

令 $R_g(F)(x)=F(xg)$。逐点相加和数乘说明 $R_g$ 线性。$R_1$ 为恒等，且 $R_g(R_h(F))(x)=F((xg)h)=R_{gh}(F)(x)$，由此得到群表示。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=88#L87)

### L94 levelSpace

底集由所有满足 $\pi(k)v=\chi(k)v$（对每个 $k\in K$）的向量组成。零向量满足条件，线性性保证对和封闭，对 $a$ 倍数则用标量 $a$ 与 $\chi(k)$ 的作用交换，故组成子模。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=95#L94)

### L99 heckeFun

在每个陪集 $q=gK$ 中使用所选代表 $q.\mathrm{out}$，取相应的加权算子 $f(q.\mathrm{out})\pi(q.\mathrm{out})$ 的 finsum。当非零项有限时取其和，其余情形按 finsum 约定为零。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source#L99)

### L103 heckeCoset

在 heckeFun 中代入双陪集 $KgK$ 的指示函数。落在该双陪集中的所选陪集代表贡献 $\pi(h)$，其余项为零。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source#L103)

### L106 classAut

classAut 的底集为 $\Gamma$ 与 $K'$ 在共轭映射 $\gamma\mapsto g^{-1}\gamma g$ 下逆像的交，即 $\Gamma\cap gK'g^{-1}$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source#L106)

### L109 DoubleCosets

DoubleCosets 取由左乘 $\Gamma$ 和右乘 $K'$ 定义的双陪集商 $\Gamma\backslash G/K'$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source#L109)

### L113 mem_levelSpace

按 levelSpace 定义，向量属于该子模当且仅当对每个 $k\in K$ 都满足相应本征向量等式，故两端定义相同。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source#L113)

### L115 map_mem_levelSpace_of_commute

对每个 $k\in K$，由交换性和 $a$ 的线性性，
$\pi(k)(a v)=a(\pi(k)v)=a(\chi(k)v)=\chi(k)(a v)$。
以 mem_levelSpace 即得 $a v$ 在该空间中。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=116#L115)

### L118 mem_classAut

把 classAut 的交与共轭逆像逐一展开，得到 $\gamma\in H$ 且 $g^{-1}\gamma g\in K$，这就是两项成员条件。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=119#L118)

### L123 exists_eq_map_mul_rep_mul

令 $c$ 是 $g$ 的双陪集。由 $r$ 为截面，$g$ 与 $r(c)$ 在同一双陪集。展开 DoubleCoset.eq，得 $g=u r(c)k$，其中 $k\in K$、$u\in e(\Delta)$。写 $u=e(\gamma)$ 即得所求。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=124#L123)

### L128 eq_and_eq_one_of_doubleCoset_rep

设 $u=(r(c))^{-1}e(\gamma)r(d)\in K$，则 $r(c)=e(\gamma)r(d)u^{-1}$。两个代表位于同一双陪集，应用截面条件得到 $c=d$。原条件遂成为 $(r(d))^{-1}e(\gamma)r(d)\in K$，由 $h$ 得 $\gamma=1$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=131#L128)

### L135 classSum

classSum 对双陪集 $c$ 取代表 $g_c=c.\mathrm{out}$，用 $(|\Gamma\cap g_cKg_c^{-1}|:\mathbb Q)^{-1}$ 乘 $f(g_c)$ 后取 finsum。这里的基数按 Nat.card 计算。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=136#L135)

### L142 isLocallyConstant_of_eventually_mul

对每个 $x$，左乘 $x$ 将 $1$ 的邻域滤子映为 $x$ 的邻域滤子（map_mul_left_nhds_one）。假设在每个充分靠近 $1$ 的 $k$ 有 $f(xk)=f(x)$，因此在 $x$ 的邻域滤子上有 $f$ 最终恒等于 $f(x)$。由 iff_eventually_eq 即为局部常值。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=144#L142)

### L148 finite_quotient_image_of_isCompact

开子群 $H$ 的陪集商 $G/H$ 为离散空间（QuotientGroup.discreteTopology）。商映射连续，故把紧集 $C$ 送为紧集。在离散空间中紧子集有限。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=150#L148)

### L154 IsCompact.relIndex_ne_zero

$K$ 带子空间拓扑为紧群，$H$ 在 $K$ 内的逆像 $H\cap K$ 是开子群。由 Subgroup.quotient_finite_of_isOpen，陪集商有限，且含单位元的类，因而基数为正，即 $H.\mathrm{relIndex}(K)\ne0$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=156#L154)

### L162 relIndex_mul_measure_inf

Hausdorff 性使紧子群 $K$ 闭，从而可测，包含映射 $K\hookrightarrow G$ 为可测嵌入。把 $\mu$ 拉回 $K$ 得左平移不变测度。在 $K$ 内，$H$ 的逆像开因而可测，且由 IsCompact.relIndex_ne_zero 有有限非零指数。应用 Subgroup.index_mul_measure，再借可测嵌入将该子群与全群的测度分别写成 $\mu(H\cap K)$ 和 $\mu(K)$，即得公式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=165#L162)

### L167 measure_inter_eq_inv_relIndex

由 relIndex_mul_measure_inf 和 $\mu(K)=1$，有 $[K:H\cap K]\mu(H\cap K)=1$。在扩展非负实数中应用 ENNReal.eq_inv_of_mul_eq_one_left，得所求倒数。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=169#L167)

### L175 hasDerivAt_det

把行列式视为各行的连续多线性映射，并限制为实标量。ContinuousMultilinearMap.hasFDerivAt 给出其微分为逐行替换的和。和曲线 $\gamma$ 用链式法则复合，在 $\gamma(s)=1$ 时，每个求和矩阵只有第 $i$ 行从单位阵替换成 $Y$ 的第 $i$ 行。沿该行展开（cramer_transpose_apply），其行列式为 $Y_{ii}$。求和即 $\operatorname{tr}Y$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=178#L175)

### L180 pderiv_comm

逐项比较指数 $m$ 的系数。由 MvPolynomial.coeff_pderiv，先对 $b$ 再对 $a$ 的系数为 $[X^{m+\delta_a+\delta_b}]p$ 乘 $(m(a)+1)((m+\delta_a)(b)+1)$，这里 $\delta_a$ 在 $a$ 处为一，其余为零。若 $a=b$，两边形式相同。若 $a\ne b$，两边对应的因子是 $m(a)+1$ 和 $m(b)+1$，乘法交换，所以该系数相同。多项式外延性得结论。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean&view=source&end=181#L180)
