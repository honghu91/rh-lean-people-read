# Siegel 集、零项求和与 Hecke 最大值引理

设 $S$ 有 $p$ 个双曲平面，固定完整分解 $P=(l,k)$。写 $u(b)$ 为固定 $k$ 的幺幂元，$a_x=\operatorname{levi}(D_x,1)$，其中 $D_x=\operatorname{diag}(2_\infty^{x_i})$，$2_\infty$ 在有限位恒为 $1$。记 $m=\dim T$、$d$ 为无穷位数。 [数学证明 · 零项与归一化伸缩](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean#l118-normalisedtorus)

Siegel 集的构造使用阿代尔规约基与有限 Gram 数据，零项的总和再由 Hermitian 矩阵计数控制。 [数学证明 · 规约基的紧性](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean#l54-exists_iscompact_profilebases) · [数学证明 · 有限 Gram 数据](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean#l66-exists_finite_gram) · [数学证明 · Hermitian 矩阵的计数界](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean#l48-encard_hermitian_le)

### L19 eq_zero_of_le_tsum_zeroTerm

设 $p>0$、$m=2p+k_0$ 且 $k_0>0$。连续线性泛函 $\ell$ 在 $U(T)$ 下不变。假设零项逐个数据向量绝对可和，且对于每个 $f$，函数

$$
V_f(g)=|\ell(\omega(g,1)f)|
-\sum_L|\operatorname{ev}_L(\omega(g,1)v)|
$$

有上界，其中 $v$ 是真空。要证 $\ell=0$。 [Lean 源码 · 不变性、收敛与有界性假设](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=24#L16)

**选取 Hecke 算子。** 由积分向量的稠密性，只需在实部为多项式向量、有限部为真空的有限 Heisenberg 平移的生成向量上证明结论。对一个这样的 $f$，选分裂位 $w$，使有限平移在 $w,\bar w$ 都整。此处 $f$ 的投影等于 $f$，即保有局部真空。两个分裂字符在 $w$ 都不分歧。设 $q$ 是 $w$ 的剩余域大小。将 $f$ 送到函数 $g\mapsto\ell(\omega(g,1)f)$，这是右平移等变的，且 $U(T)$ 一侧的表示平凡。对它应用 Hecke 转移，参数取 $-1$。因为 $S$ 一侧的字符 $\upsilon_{U(1)}^p$ 作基变换得到 $\upsilon^{2p}$，相应的 $\chi_S$ 平凡。于是记

$$
\lambda=\frac{\prod_{j=0}^{m-1}(1+q^j)}
{\prod_{j=0}^{k_0-1}(1+q^{p+j})}.
$$

则 $\lambda\,\ell(\omega(g,1)f)$ 等于按剩余域子空间 $U\subseteq k_w^{2p}$ 的有限和 $\sum_U a_U\ell(\omega(g r_U,1)f)$。这里 $r_U$ 为源侧的逆陪集代表。若 $j=\dim U$，依转移的参数与 $q$ 二项式系数，$|a_U|=q^{(k_0/2)j+\binom j2}$，其相位为 $\upsilon(\varpi_w)^{mj}$。 [引用引理 · 积分向量的稠密性](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l182-spaceext_integrated) · [数学证明 · Hecke 转移公式](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean#l86-hecke_transfer_of_equivariant) · [Lean 源码 · 选择分裂位并计算算子恒等式](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=36#L25)

**真空零项的有限和没有相位抵消。** 对 $\operatorname{ev}_L$ 和真空也可应用同一恒等式，因为 $\operatorname{ev}_L$ 在 $U(T)$ 下不变。局部作用把 $w$ 的真空替换为经陪集代表拉回的整格指示函数，并乘一个行列式因子。该因子的相位与 $a_U$ 的相位相消。对这个局部函数取零项时，混合系数在参数零的局部切片是对非负指示函数积分，故为非负实数。其余地方的数据和全局常数对所有 $U$ 都相同。因此固定 $g,L$ 时，所有 $a_U\operatorname{ev}_L(\omega(g r_U,1)v)$ 都是同一个复数的非负实倍数，可以把有限和的模长移入求和。对 $\ell$ 用三角不等式，对真空零项用这个等式，再对 $L$ 绝对求和，得到

$$
\lambda V_f(g)\le\sum_U |a_U|\,V_f(g r_U).
$$

[引用引理 · 分裂位的局部 Weil 作用](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean#l89-pairweil_name_on) · [引用引理 · 适配坐标中的局部切片](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l504-spacesplittingisadaptedomega_name_of_ismixedlaw) · [Lean 源码 · 相位相消与非负积分](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=70#L57) · [Lean 源码 · 对两侧取模并相减](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=45#L37)

**核对严格不等式。** $q$ 二项式公式给出 $\sum_U|a_U|=\prod_{j=0}^{2p-1}(1+q^{j+k_0/2})$。在 $\lambda$ 的分子中消去中间 $k_0$ 个因子。按 $j=0,\ldots,p-1$ 将剩余因子配对，对应两个乘积中的一对之差为

$$
(1+q^j)(1+q^{j+p+k_0})
-(1+q^{j+k_0/2})(1+q^{j+p+k_0/2})
=q^j(q^{k_0/2}-1)(q^{p+k_0/2}-1)>0 .
$$

每对因子为正且至少有一对，所以 $\lambda>\sum_U|a_U|$。应用最大值引理，得 $V_f\le0$。对同一生成向量的任意复数倍，局部真空条件仍成立，因而可得同样的不等式。在 $g=1$ 处令倍数的模趋于无穷，右侧真空零项和固定而有限，故 $\ell(f)=0$。由稠密性及连续性得到 $\ell=0$。 [数学证明 · $q$ 二项式公式](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean#l38-q_binomial_submodule) · [数学证明 · 最大值引理](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean#l16-maximum_principle) · [Lean 源码 · 乘积因子配对并应用最大值引理](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=56#L37)

[Lean 源码](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=70#L19)

### L81 radicalElt_eq_conj_levi

Levi 元在 $k$ 标架上作用为 $a$，在对偶标架上作用为 $a^{-*}$。$u(b)$ 在 $l$ 到 $k$ 的块由 $b+b^*$ 决定。因此共轭将此块换成 $a(b+b^*)a^*$，即把幺幂参数换为 $a b a^*$。 [引用引理 · Levi 对幺幂坐标的共轭](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l227-spacesplittinglevi_conj_radicalelt) · [Lean 源码 · 取完备分解的幺幂参数](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=82#L81)

### L86 exists_compact_parabolic_normal_form

给定 $g\in U(S)(\mathbb A_E)$ 与有理等距变换 $\gamma$。对 $\gamma^{-1}g$ 作 Iwasawa 分解，写成 $u(z)\operatorname{levi}(a,1)\kappa_0^{-1}$，其中 $\kappa_0$ 属于标准紧群。阿代尔基的紧性引理给出有理基变换 $Y$ 和整数指数 $x$，使 $B=a^{-1}YD_x^{-1}$ 落在固定紧集。于是 $D_xY^{-1}a=B^{-1}$。先左乘有理 Levi 元 $\operatorname{levi}(Y^{-1},1)$，把 $z$ 共轭为 $Y^{-1}zY^{-*}$。再用阿代尔矩阵模有理矩阵的紧覆盖，选有理 $r$，使 $\nu=r+Y^{-1}zY^{-*}$ 落在固定紧集。令 $\delta^{-1}\gamma=u(r)\operatorname{levi}(Y^{-1},1)$，则它在 $k$ 上作用为有理矩阵 $Y^{-1}$，并且

$$
a_x u(\nu)^{-1}\delta^{-1}g
=\operatorname{levi}(B^{-1},1)\kappa_0^{-1}.
$$

右侧落在固定紧集，和 $\nu$ 合在一起即为所需的紧集。 [引用引理 · 一致紧的阿代尔基](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean#l54-exists_iscompact_profilebases) · [引用引理 · Iwasawa 分解](/proof/notes?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean#l65-spacesplittingiwasawa) · [Lean 源码 · 用有理 Levi 和有理幺幂元同时规约](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=97#L86)

### L102 exists_siegel_set

要证每个 $g$ 可写成 $\delta a_t\kappa'$，其中 $\delta$ 有理，$t_i\ge0$，$\kappa'$ 落在同一个紧集。先对移动后的阿代尔标架 $Xg$ 使用有限 Gram 引理，取有理基 $Y$ 和对角矩阵 $\Delta=\operatorname{diag}(d_i)$。令 $W=(Y^*J)^{-1}$，$Z=W\Delta$。当 $d_i,d_j\ne1$ 时，对应的 $Y$ 列互相正交。数据 $(\Delta,Z^*JZ)$ 只有有限个可能，而 $(Xg)^{-1}Z$ 落在固定紧集。 [引用引理 · 有限 Gram 数据](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean#l66-exists_finite_gram) · [Lean 源码 · 选取有限 Gram 数据及相关紧集](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=114#L104)

对每种出现的有限数据，选有理 $R$ 使 $\Delta R$ 有左逆且 $R^*(Z^*JZ)R=0$。这样的 $R$ 存在。对由 $d_i\ne1$ 选出的 $Y$ 列应用等距延拓引理，选 $\gamma$ 使 $\gamma k$ 与这些列正交。因 $W^{-1}=Y^*J$，故 $W^{-1}\gamma k$ 在相应行上为零，左乘 $\Delta$ 不改变它。取 $R_0=W^{-1}\gamma k$，便有 $ZR_0=\gamma k$，从而满足上述两个条件。对预先选定的 $R$，$ZR$ 是独立的全各向同性标架，由 Witt 延拓写成 $\eta k$。 [数学证明 · 使给定标架与标准标架正交的等距变换](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean#l92-exists_isometry_orthogonal) · [Lean 源码 · 构造有限数据的见证并延拓标架](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=123#L114)

对 $(g,\eta)$ 应用上一条，写 $\delta^{-1}g=u(\nu)a_{-x}\kappa$，且 $\delta^{-1}\eta$ 在 $k$ 上作用为可逆有理矩阵 $y$。将 $\kappa (Xg)^{-1}ZR$ 投影到 $k$ 坐标，得到 $D_x y$。左侧落在固定紧矩阵集，因为所用 $R$ 只有有限种且 $(Xg)^{-1}Z,\kappa$ 都在紧集内。由有理元素的离散性，对每行存在统一阈值 $c_i$：若 $-x_i<c_i$，则该行的有理元素在乘 $2_\infty^{x_i}$ 后落入给定紧集，只能全为零。这会使 $y$ 不可逆。因此 $t_i=-x_i-c_i\ge0$。用共轭公式将 $a_t$ 提到左边，

$$
g=\delta a_t\left[u(D_t^{-1}\nu D_t^{-*})a_c\kappa\right].
$$

$D_t^{-1}$ 始终落在一个紧盒中，故中括号内的所有元素都落在固定紧集。 [数学证明 · 紧的抛物标准形](#l86-exists_compact_parabolic_normal_form) · [引用引理 · 对有理元素的统一离散性阈值](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean#l16-exists_eq_zero_of_zpow_mul_mem) · [Lean 源码 · 用 $y$ 可逆限制伸缩指数](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=130#L124)

[Lean 源码](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=130#L102)

### L135 exists_summable_zeroTerm_bound

设 $m>2p$。对每个拉格朗日子空间 $L$，选有理 $\gamma$ 将标准子空间 $L_0$ 送到 $L$。对 $(1,\gamma)$ 应用紧的抛物标准形，得 $\delta$、$x$、$\nu$ 与 $\kappa$，满足 $\kappa=a_x u(-\nu)\delta^{-1}$，且 $\delta^{-1}\gamma$ 保持 $L_0$。所以 $\delta L_0=L$。在有理坐标中，$\delta k=X\kappa^{-1}k_{\mathbb A}D_x$。因 $\kappa$ 在紧集中，$\delta k$ 的第 $j$ 列除以 $2_\infty^{x_j}$ 后落在固定紧集内。若 $x_j$ 低于某一统一阈值 $b_j$，有理离散性使整列为零，与 $\delta k$ 的列独立矛盾。因此 $t_j=x_j-b_j\ge0$。 [Lean 源码 · 为每个 $L$ 选取有理标准形和非负高度](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=148#L137) · [Lean 源码 · 验证 $\delta L_0=L$](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=167#L165)

用模有理矩阵的紧覆盖选有理 $r$，使 $r+D_t\nu D_t^*$ 落在固定紧集。由共轭公式，

$$
q_L=u(r)a_t\delta^{-1}
=u(r+D_t\nu D_t^*)a_{-b}\kappa
$$

落在同一紧集 $K$。把沿 $L$ 的零项变为沿 $L_0$ 取 $\omega(\delta^{-1},1)$ 后的零项。对 $q_L$ 用紧集上的零项上界，再去掉 $u(r)a_t$ 的缩放因子。幺幂元在 $k$ 上为恒等，$a_t$ 的尺度为 $2^{dm\sum_j t_j}$。于是对任意 $x$，

$$
\|\operatorname{ev}_L\circ A_x\|
\le R\,2^{-dm\sum_j t_j}.
$$

[数学证明 · 紧集上的零项估计](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean#l174-exists_zeroterm_normalisedtorus_le) · [Lean 源码 · 通过有理幺幂平移得到统一紧集](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=164#L149) · [Lean 源码 · 去掉抛物变换的缩放因子](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=184#L182)

还要控制给定 $t$ 的 $L$ 的个数。由于 $u(r)$ 只依赖有理 Hermitian 矩阵 $s=r+r^*$，固定 $t,s$ 时，可从所有使 $u(r)a_t\delta^{-1}\in K$ 的有理 $\delta$ 中取同一个代表 $\delta_0$。其他 $\delta$ 由 $\delta_0\delta^{-1}$ 确定，该比值是落在 $K^{-1}K$ 的有理元，只有有限种。又因为 $r+D_t\nu D_t^*$ 在固定紧集、$D_t^{-1}$ 在紧盒内，$D_t^{-1}sD_t^{-*}$ 在固定紧集。Hermitian 矩阵格点估计给出 $s$ 的个数至多常数乘 $2^{d\sum_{ij}(t_i+t_j)}=2^{2dp\sum_i t_i}$。故同一 $t$ 的 $L$ 的个数也有此界。将它与每项的衰减相乘，再按 $t\in\mathbb N^p$ 求和，得到

$$
\sum_L R\,2^{-dm\sum_i t_i}
\le C\sum_{t\in\mathbb N^p}2^{-d(m-2p)\sum_i t_i}<\infty.
$$

末尾是有限个几何级数的乘积。这给出了与 $x$ 无关的可和上界。 [引用引理 · Hermitian 矩阵的格点计数](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean#l48-encard_hermitian_le) · [Lean 源码 · 用 Hermitian 参数与有限有理差元计数](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=173#L168) · [Lean 源码 · 按高度求几何级数](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=181#L174)

[Lean 源码](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean&view=source&end=184#L135)
