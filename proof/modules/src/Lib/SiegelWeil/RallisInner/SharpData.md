# Rallis 倍增法、陪集积分与有限位点截断

设 $S,T$ 为 CM 域 $E$ 上的 Hermitian 空间，秩分别为 $n,m$。写 $G_S=U(S)(\mathbb A)$，$\Gamma_S=U(S)(E)$，$[G_S]=\Gamma_S\backslash G_S$。用 $\omega_{a,b}$ 记由两个特征标 $a,b$ 指定的 Weil 表示。倍增空间为 $S\oplus S^{-}$，其中 $S^{-}$ 的形式是 $S$ 的形式的负号。倍增 datum 由 $f$ 与 $f'$ 在负空间中的共轭做外积，并带有将共轭 theta 泛函归一化的标量。 [倍增 datum 及其归一化](#l56-doubledatum) · [负空间上的 theta 泛函](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean#l219-exists_theta_negsource)

有限 Fourier 换向用到的 adelic 核恒等式，来自伴随矩阵对两个酉群作用的交换。 [数学证明 · 交换对偶群的 theta 恒等式](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean#l68-exists_pairtheta_flip)

## 倍增式中保留的拉格朗日项

### L47 vacuumCoeff

给定有限群元 $g$、特征标 $b$ 和指数 $M$，定义 $\rho(g)=[b(\det g)\Delta_f(g)^M]^{-1}$，其中 $\Delta_f$ 为有限 Weil 模数。后面取 $M=\operatorname{rank}T$ 时，它是该表示的有限真空系数。 [Lean 源码 · 真空系数的两个因子](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=47#L45)

### L56 doubleDatum

给定源数据 $f',f$，先将 $f'$ 用负源空间的共轭线性映射转为 $S^{-}$ 上的数据，再用使负源 theta 泛函匹配的比例因子归一化。把 $f$ 与所得数据作外积，得到 $(S\oplus S^{-})\to T$ 上的数据。这个运算对 $f'$ 共轭线性，对 $f$ 线性。 [负源 theta 泛函的比例](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean#l219-exists_theta_negsource) · [Lean 源码 · 外积与归一化的复合](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=58#L54)

### L77 weilMatrixCoeff

以 $1,b$ 为对偶群的两个特征标，对第一个群的 $g$ 作用在 $f$ 上，再与 $f'$ 取数据内积，得到 $\langle f',\omega_{1,b}(g,1)f\rangle$。缺省时取 $f'=f$。 [Lean 源码 · Weil 表示的矩阵系数](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=77#L75)

### L81 IsClean

数据满足 clean 条件有两种途径。第一种是 $S$ 的无穷位对角形式的各个坐标符号相同，即 $S$ 定号。第二种是数据可由某个有限 Schwartz–Bruhat 函数 $\Psi$ 和补侧数据命名，位点集 $A$ 与其共轭不交，且 $\Psi$ 的支撑矩阵在同一个位点 $w$ 都有左逆。后一条件使支撑矩阵在 $w$ 处的列线性无关。 [Lean 源码 · 定号条件或支撑上的左逆条件](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=82#L79)

### L86 IsSharp

设 $F$ 为有限数据，$\langle F,F\rangle\ne0$。要求任意无穷端向量与 $F$ 合成后，数据在 $S_0$ 外保持真空且满足 clean 条件。对 $S_0$ 外整的 $g$，矩阵系数在 $J\cap K_f$ 上等于 $\langle F,F\rangle$，其余处为零。最后用标准整子群中 $J\cap K_f$ 的指数归一化自内积，要求所得为指定常数 $c$。 [Lean 源码 · 非零、真空、矩阵系数支撑和质量](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=93#L84)

### L65 graphSplitting

令 $J=J_S$，$J_D=\operatorname{diag}(J,-J)$，并取列标架

$$
k=\binom{\delta}{-I},\qquad \ell=\binom{\delta}{I}\,\frac{J^{-1}}{2}.
$$

由 $\delta^*J\delta=J$，得到 $k^*J_Dk=\ell^*J_D\ell=0$，而 $\ell^*J_Dk=\tfrac12 J^{-1}(J+J)=I$。因而两组标架互为对偶，且合起来给出满秩的完全分裂。$k$ 的像是 $L_\delta=\{(\delta u,-u):u\in S\}$。 [Lean 源码 · 构造并验证完全分裂的等式](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=67#L63)

### L95 zeroTerm_graphSplitting

对 $\delta\in U(S)(E)$，记 $L_\delta=\{(\delta u,-u):u\in S\}$。它是拉格朗日子空间，因为 $\delta$ 保持 Hermitian 形式，两块的自配对相消，且它有倍增空间的一半维数。沿 $L_\delta$ 的零项是倍增 datum 在该图方向上的归一化商平均。另一方面，$\langle f',\omega_{1,b}(\delta^{-1},1)f\rangle$ 是两函数乘积的归一化商平均。对后者，用 $x_{\operatorname{Hom}(S,T)}^{-1}(J_T^{-1}\otimes J_S^{\mathsf t})$ 拉回积分变量，其中 $x_{\operatorname{Hom}(S,T)}$ 是该空间的坐标框架。它将对角有理格同构到该内积所用的有理格，因而保持两边的归一化商平均。 [图的完全分裂](#l65-graphsplitting) · [Lean 源码 · 零项与内积改写为商平均](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=103#L95)

在零项一侧，$\operatorname{Hom}$ 的分裂由图标架的配对矩阵 $k^*J_D=(\delta^*J_S,J_S)$ 给出。由于 $\delta^*J_S=J_S\delta^{-1}$，第一块在共同矩阵变量右边多乘一个 $\delta^{-1}$。按有理点的 Weil 作用公式，这正是 $\omega_{1,b}(\delta^{-1},1)f$ 的取值。第二块用负空间共轭公式，外积中的归一化标量把相应取值还原成 $\overline{f'}$。坐标中用于改变符号的单位在有限部分的范数为 $-1$，它与其逆相消。于是所得被积函数与前一商平均相同，故

$$
\operatorname{ev}_{L_\delta}(\operatorname{double}(f',f))
=\langle f',\omega_{1,b}(\delta^{-1},1)f\rangle.
$$

[引用引理 · Hom 空间的分裂](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l210-spacesplittinghomsource) · [Lean 源码 · 外积、共轭和有理点作用的逐项代入](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=109#L104)

[Lean 源码](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=109#L95)

### L115 exists_graph_eq_of_zeroTerm_ne_zero

设 $f$ 是 clean datum，即 $S$ 定号，或者 $f$ 来自一个有限 Schwartz–Bruhat 函数 $\Psi$，其支集矩阵在某处 $w$ 有左逆，且位点集合 $A$ 与其共轭不交。设 $\operatorname{ev}_L(\operatorname{double}(f',\omega_{a,b}(g,1)f))\ne0$。给 $L$ 取完全分裂，写其基矩阵为 $\binom{K}{K'}$。因为 $L$ 是半维全各向同性子空间，$K,K'$ 都是 $n\times n$ 矩阵，且 $K^*J_SK=(K')^*J_SK'$。为证 $K'$ 可逆，取满足 $K'C=0$ 的列矩阵 $C$。 [clean 条件与分裂的两块](#l81-isclean) · [Lean 源码 · 约化到证明第二块的核为零](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=124#L113)

若 $S$ 定号，则 $(KC)^*J_S(KC)=0$ 使 $KC$ 的每一列都为零。否则，假设 $KC\ne0$。由 Weil 作用、倍增和零项复合所得的关于 $f$ 的连续线性泛函，对该拉格朗日方向中由 $(KC,0)$ 的列给出的 Heisenberg 平移不变。把平移经表示的协变性带回输入侧，源侧的坐标矩阵为 $g^{-1}x_S^{-1}KC$。其在 $w$ 处非零，因为 $KC$ 有理且非零，两个坐标变换在那里可逆。当 $\Psi(y)\ne0$ 时，左乘 $y$ 后仍非零，因为 $y$ 在该处有左逆。加上目标侧对偶标架的可逆性，这验证了「平移不变性迫使支集项为零」引理的非零条件。因此原零项为零，矛盾。两种情形都得到 $KC=0$，而 $\binom{K}{K'}$ 是基矩阵，故 $C=0$。 [引用引理 · 沿各向同性方向平移保持零项](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l563-spacesplittingzeroterm_rho_kadelic) · [引用引理 · 用支集与平移不变性消去零项](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean#l60-name_eq_zero_of_invariant) · [Lean 源码 · 定号及 Schwartz–Bruhat 两种情形](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=136#L121)

令 $B=(K')^{-1}$。由两块的 Gram 等式，$U_0=-KB$ 满足 $U_0^*J_SU_0=J_S$，所以是有理等距变换。写 $v=-K'u$，有 $(Ku,K'u)=(U_0v,-v)$。故 $L=L_{U_0}$，取 $\delta=U_0^{-1}$ 即得源码的表述。 [Lean 源码 · 用第二块的逆将 $L$ 写成有理等距变换的图](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=139#L137)

[Lean 源码](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=139#L115)

### L141 graphSplitting_lagrangian_injective

如果 $L_{\delta^{-1}}=L_{\eta^{-1}}$，比较图中第二坐标等于 $-u$ 的向量。这一坐标唯一确定参数 $u$，所以第一坐标给出 $\delta^{-1}u=\eta^{-1}u$。对所有 $u$ 成立，故 $\delta=\eta$。 [Lean 源码 · 用图的第二个分块确定参数](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=143#L141)

## Rallis 内积公式的展开

### L150 inner_product_formula

设 $m>2n$，源函数 $y,y'$ 快速衰减，$f$ 是 clean datum。记

$$
C(h)=\langle f',\omega_{1,b}(h,1)f\rangle,\qquad
\Phi(x,h)=C(h)\overline{y'(x)}y(xh).
$$

目标是证明 $\Phi$ 在 $[G_S]\times G_S$ 上绝对可积，并给出提升的 Petersson 内积

$$
\langle\theta_{f'}y',\theta_fy\rangle_{\rm Pet}
=\operatorname{vol}[G_T]\int_{G_S} C(h)\langle y',R(h)y\rangle_{\rm Pet}\,dh .
$$

**将 theta 乘积写成一个倍增 theta。** 对每个 $g\in G_S$，选有理平移 $\eta(g)\in\Gamma_S$，使 $\omega_{1,b}(\eta(g)g,1)$ 的算子范数被固定高度幂控制。记 $u(g)=y(g)\omega_{1,b}(\eta(g)g,1)f$，对 $y',f'$ 同样定义 $u'(x)$，取 $D(x,g)=\operatorname{double}(u'(x),u(g))$。用 Weil 表示作用于外积的公式及负空间共轭公式，倍增 theta 在目标点 $t$ 的值是

$$
\theta\bigl(\omega_{\rm split}(1,t)D(x,g)\bigr)
=\overline{y'(x)\theta(\omega_{a,b}(x,t)f')}\,
  y(g)\theta(\omega_{a,b}(g,t)f).
$$

这里有理平移在 theta 泛函中消失，且两块的分裂特征标合成倍增表示的特征标。 [引用引理 · 有理平移后的高度界](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean#l61-thetakernelexists_rat_norm_le_height) · [Lean 源码 · 倍增与两核乘积的恒等式](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=165#L150)

**识别图项与展开变量。** 将图零项公式用于 $D(x,g)$。用 Weil 作用对内积的相容性，把第一因子上的 $\omega_{1,b}(\eta(x)x,1)$ 转到第二因子上，得到

$$
\operatorname{ev}_{L_{\delta^{-1}}}(D(x,g))
=\Phi\bigl(x,x^{-1}(\gamma g)\bigr),\qquad
\gamma=\eta(x)^{-1}\operatorname{ratEmbed}(\delta)\eta(g).
$$

在这一步用到 $y(\gamma g)=y(g)$。对固定 $x,g$，$\delta\mapsto\gamma$ 是有理群的双射。clean 条件与图的单射性说明，全部非零拉格朗日项恰可用这组图求和。 [Lean 源码 · 图项、内积换位和有理点双射](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=174#L168) · [Lean 源码 · 删除图之外的各项](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=195#L192)

**验证绝对可积性。** 快速衰减抵消有理平移后的算子高度幂，所以 $\|u(g)\|$ 与 $\|u'(x)\|$ 在对应商上有可积的上界。倍增是有界的双变量映射，因此 $\|D(x,g)\|$ 也有可积的上界，取两个上界的乘积再乘一个常数即可。收敛范围的 Siegel–Weil 定理给出 $\sum_L\|\operatorname{ev}_L\|<\infty$。于是

$$
\sum_{\gamma\in\Gamma_S}\bigl|\Phi(x,x^{-1}\gamma g)\bigr|
\le \|D(x,g)\|\sum_L\|\operatorname{ev}_L\|.
$$

用商积分展开将 $\sum_\gamma$ 与 $[G_S]$ 上的 $g$ 积分合为 $G_S$ 上的积分，再作保持 Haar 测度的左平移 $h=x^{-1}\gamma g$。对绝对值应用这两步，就证明 $\Phi$ 绝对可积。另一方面，目标 theta 有 $N(t)\|D(x,g)\|$ 的支配，其中 $N$ 在 $[G_T]$ 上可积，因此对两个源变量与目标变量交换积分也合法。 [引用引理 · 商积分展开](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l75-measurepreserving_orbitmeasure) · [引用引理 · 拉格朗日零项的可求和范数](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelWeilFormula.lean#l20-siegel_weil) · [引用引理 · 目标 theta 的可积支配](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean#l126-theta_normalisedtorus_le) · [Lean 源码 · 两个支配界与绝对可积性](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=191#L175)

**完成换序。** 展开提升的定义，先对目标变量积倍增 theta。Siegel–Weil 把它变成 $\operatorname{vol}[G_T]$ 乘拉格朗日零项的和。用已经识别的图项及同一商积分换元，把结果改写为 $\operatorname{vol}[G_T]\int_{G_S}\int_{[G_S]}\Phi(x,h)\,dx\,dh$。对固定 $h$，内积分为 $C(h)\langle y',R(h)y\rangle_{\rm Pet}$。Fubini 同时给出这个函数在 $G_S$ 上的可积性。 [Lean 源码 · 换序、Siegel–Weil 公式与展开](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=195#L187)

[Lean 源码](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=195#L150)

## 有限位点的陪集积分

### L51 cosetRep

对模 $K_A$ 的陪集，先取任一代表。只保留其在 $A\cup\bar A$ 上的分量，把其余分量换成单位元。所得元素支集在 $A\cup\bar A$ 上，并且与原代表在 $A$ 处相同，故仍属于同一陪集。 [Lean 源码 · 取代表并限制分量](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=52#L49)

### L72 cosetTerm

对陪集 $\gamma$ 取上面的有限代表 $g$。在自守形式空间中做右平移 $R(g)y$，与 $y'$ 取内积，并乘真空系数 $\rho(g)$。因此该项为 $\rho(g)\langle y',R(g)y\rangle$。 [Lean 源码 · 右平移的配对乘真空系数](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=73#L69)

### L198 isOpen_localLevel

给定有限位点的集合 $A$，令 $K_A$ 表示在 $A$ 处取值于局部整一般线性群的有限部分子群。$K_A$ 包含所有位点都整的标准开子群，包含开子群的子群是它的开陪集之并，所以是开集。沿连续的有限部分投影取逆像，得到 $G_S$ 中相应的开集。 [Lean 源码 · 开子群的包含与连续逆像](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=199#L197)

### L203 partialIntegral

对群函数 $\Phi$，定义 $\int_{g_f\in K_A}\Phi(g)\,dg$，只限制有限部分在 $A$ 处整，无穷部分仍在整个群上积分。 [Lean 源码 · 限制群积分的有限部分](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=203#L201)

### L208 hasSum_partialIntegral_coset

设 $f$ 被 $A$ 处的真空投影 $P_A$ 固定。记 $C(g)=\langle f,\omega_{1,b}(g,1)f\rangle$，假设 $Cc$ 绝对可积。选取陪集代表 $t_\gamma$，其支集限于 $A\cup\bar A$ 且 $t_\gamma\in K_B$。若 $K_D=K_A\cap K_B$，将每个 $g\in K_B$ 唯一写成 $t_\gamma u$，其中 $u\in K_A$。因 $g,t_\gamma\in K_B$，也有 $u\in K_B$，故 $u\in K_D$。所以 $K_B$ 是两两不交的开陪集 $t_\gamma K_D$ 之并。实部分保持原样。各陪集非空，且底空间第二可数，故这些开集至多可数。由绝对可积性，可以将该积分写成各陪集的积分之和。 [Lean 源码 · 开陪集分解与可积函数的逐陪集求和](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=218#L205) · [Lean 源码 · 陪集唯一性与覆盖](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=223#L222)

用左平移保持 Haar 测度把第 $\gamma$ 个积分拉回 $K_D$。对 $u$ 的有限部分在 $K_D$ 时，$\omega_{1,b}(u,1)f$ 也被 $P_A$ 固定。在 $C(t_\gamma u)$ 中把 $P_A$ 从第一个因子移到第二个，再用「支集在 $A\cup\bar A$ 上的 Weil 作用经真空投影成为标量」引理。代表 $t_\gamma$ 带来的标量正是 $\rho(t_\gamma)=(b(\det t_\gamma)\Delta_f(t_\gamma)^m)^{-1}$。于是

$$
\int_{g_f\in K_B} C(g)c(g)\,dg
=\sum_\gamma \rho(t_\gamma)
 \int_{u_f\in K_D} C(u)c(t_\gamma u)\,du .
$$

[引用引理 · 真空投影提取有限标量](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l194-spaceprojon_%CF%89) · [Lean 源码 · Weil 矩阵系数的标量及左平移](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=221#L217)

[Lean 源码](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=223#L208)

### L229 tendsto_partialIntegral

对有限位点集 $R$，令 $X_R$ 为有限部分在 $R\setminus B$ 整的点集。它是开集，且随 $R$ 的包含关系递减。交 $\bigcap_R X_R$ 恰由在 $B$ 的补集处都整的点组成，一个位点的条件已可用单点集 $R$ 测试。因为 $\Phi$ 可积，反单调可测集合的积分收敛定理给出 $\int_{X_R}\Phi\longrightarrow\int_{\cap_R X_R}\Phi$，即所求部分积分的极限。 [Lean 源码 · 递减积分与单点集测试](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=232#L225)

### L236 exists_integral_isotropic_frame

若 $2n\le m$，在目标的 $m$ 个行指标中取两个不交的 $n$ 元组。取有限整单位 $\nu$，使 $\bar\nu\nu=-1$。构造 $m\times n$ 矩阵 $X$，在第一个元组放 $I_n$，在第二个元组放 $\nu I_n$，其余行为零。于是各项都整，且

$$
X^*X=I_n+(\bar\nu\nu)I_n=0.
$$

第一个元组给出源码要求的单位子矩阵。 [Lean 源码 · 用两块单位矩阵构造各向同性标架](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=240#L234)

### L245 exists_dual_datum

设 $m>2n$，$A$ 有限且 $P_Af=f$。目标是构造 $f'$，使 $\langle f',\omega_{1,b}(g,1)f\rangle$ 在 $g_f\in K_A$ 时等于 $\langle f,\omega_{1,b}(g,1)f\rangle$，在其他点为零。取上一条的各向同性标架 $X$，用 $u(k)$ 记它的单位子矩阵的第 $k$ 行所在位置，写 $\widetilde A=A\cup\bar A$。

**构造测试 datum。** 令 $z=\mathbf1_{\widetilde A}\,j/N$，其中 $\bar j=-j$，正整数 $N$ 取成使每个 $w\in\widetilde A$ 都有 $|z_w|_w>1$。这可由清除有限多个 $j^{-1}\varpi_w^{-1}$ 的分母实现。设 $U=I_m+zXX^*$。因 $X^*X=0$，有 $(XX^*)^2=0$，又 $\bar z=-z$，所以 $U^*U=I_m$。记 $\kappa$ 为 $U$ 在目标一侧诱导到 $\operatorname{Hom}(S,T)$ 上的作用。取 $\xi=\mathbf1_{\widetilde A}\sum_k E_{u(k),k}$，令 $f'$ 为先作用 $\omega(\kappa)$、再作 Heisenberg 平移 $H_\xi$ 所得的向量，带有归一化标量 $\Delta_f(\kappa_f^{-1})$。 [引用引理 · 清除有限多个 adèle 的分母](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l99-exists_forall_mul_mem_%C3%B4) · [Lean 源码 · 选择 $z$、酉变换及平移向量](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=256#L245)

**整点处的系数。** 若 $g_f\in K_A$，则 $\omega_{1,b}(g,1)f$ 被 $P_A$ 固定。因为 $\xi$ 整且支集在 $\widetilde A$，它的 Heisenberg 平移固定该向量。将 $H_\xi$ 从内积的第一因子移走，再将 $P_A$ 移到第一因子，归一化后的 $P_A\omega(\kappa)f$ 恰是 $f$。所以矩阵系数与原 datum 的自配对相同。 [Lean 源码 · 整点处移去平移并用真空投影消去标量](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=260#L256)

**非整点处的消失。** 依照源码对 $g$ 取逆来证明。假设 $g^{-1}$ 处的测试系数非零。给定 $w\in\widetilde A$，在 $g_f$ 的第 $i$ 行选绝对值最大的条目 $g_{il,w}$。若其绝对值大于 $1$，取该处的 $\mu$ 使 $|\mu|_w=\max(|z_w|_w,|g_{il,w}|_w)$，并令 $\sigma$ 为仅在 $w$ 处等于 $\mu^{-1}$ 的有限 adèle。对任意整 adèle $d$，令 $B=E_{u(l),i}d\sigma$。矩阵 $B$、$B g_f$、$zB$ 都整，故 $UB$ 整。令 $p=U B g_f$。它既是整矩阵 $B g_f$ 经目标变换 $U$ 的像，也是整矩阵 $UB$ 经源作用 $Y\mapsto Yg_f$ 的像，并且支集落在 $\widetilde A$。由真空性质及 Heisenberg 协变性，$H_p$ 固定平移 $H_\xi$ 之前的第一个向量，也固定内积的第二个向量。 [Lean 源码 · 选择一行最大条目并检验两种整性](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=269#L261) · [引用引理 · 整位移固定真空投影的像](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l122-spacefinheisop_projon)

同时对两个内积因子施加 $H_p$，交换它与 $H_\xi$ 的次序，非零内积迫使交换标量为 $1$。因为 $X$ 在行集 $u(k)$ 上是单位矩阵，配对 $\bar\xi\cdot p$ 只取出 $(1+z)d\sigma g_{il}$。其不含 $z$ 的部分整，对加性特征没有贡献。于是 $\psi_0(d\sigma z g_{il})=1$ 对所有整 $d$ 成立，自对偶性给出 $\sigma z g_{il}\in\widehat{\mathcal O}_E$。这与

$$
|(\sigma z g_{il})_w|_w
=\frac{|z_w|_w\,|g_{il,w}|_w}{\max(|z_w|_w,|g_{il,w}|_w)}>1
$$

矛盾。所以 $g_f$ 在 $\widetilde A$ 上的条目全整。其逆由共轭转置给出，在 $A$ 上也整。于是 $g_f^{-1}\in K_A$，证明了只有整点处的系数可以非零。 [引用引理 · Heisenberg 交换关系](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l111-spacefinheisop_comm) · [引用引理 · 整 adèle 的自对偶性](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l43-forall_psi%E2%82%80_mul_eq_one_iff) · [Lean 源码 · 由非零系数推出整性](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=278#L270)

[Lean 源码](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=278#L245)

## 交换对偶群与有限 Fourier 变换

### L288 Modulus.flipScalar

设 $u$ 是 $\alpha$ 与模 $\mathfrak m$ 所选生成 idèle 的乘积。$\bar u/u$ 的范数为 $1$，用它乘单位矩阵得到有限部分的标量酉元。交换对偶群的核公式会用这个元平移有限变量。 [Lean 源码 · 对共轭 idèle 取与原 idèle 的比](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=288#L286)

### L296 Modulus.exists_modKernel_flip

令 $R=\mathcal O_E/\mathfrak m$、$Q=|R|$。设 $V$ 的符号与 $T$ 相反，框架由 $T$ 的框架乘 $(1,c)$ 得到，其中 $c$ 为有限整单位且 $\bar c c=-1$。记 $\Theta^{V,S}_{a,b}(D,P)$ 为以有限函数 $D$ 和无穷端多项式 $P$ 指定的 theta 核。要证交换两群后，有限函数变为

$$
\widehat D(\rho)=\sum_v D(v)\psi_{\mathfrak m}
\bigl(-\bar c\,\operatorname{tr}(\rho v)\bigr),
$$

无穷端变为带符号转置的 $P^{\mathrm{flip}}$，并有同一个常数 $C$ 满足

$$
\Theta^{V,S}_{a,b}(D,P)(-g,h)
= C\,\Theta^{S,T}_{b^{-1}\upsilon^n,a^{-1}\upsilon^m}
   (\widehat D,P^{\mathrm{flip}})(h,g u_{\mathfrak m}),\qquad
|C|^2 Q^{mn}=1 .
$$

这里 $-g$ 是将 $g$ 送入相反符号的空间，$\upsilon$ 表示分裂特征标在一维酉群上的限制。$u_{\mathfrak m}$ 是比例为 $\overline{\mathfrak m_f\alpha}/(\mathfrak m_f\alpha)$ 的有限标量酉矩阵，$\mathfrak m_f$ 为源码选定的生成 idèle。Fourier 相位中的 $-\bar c$ 先在 adèle 上共轭，再在剩余环中取像。 [Lean 源码 · 标量与换向公式](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=300#L286)

对有限函数按 $D=\sum_v D(v)\mathbf1_v$ 分解，只须验证单点指标。将 $v$ 提升为整有限矩阵。模 $\mathfrak m$ 的单点指标提升为相应陪集的指标，可由标准格指标作比例变换和 Heisenberg 位移获得。比例变换中的理想生成元比值，结合交换两群的 adelic theta 恒等式中的 $\bar\alpha/\alpha$，合成右平移 $u_{\mathfrak m}$。该 adelic 恒等式的额外常数模为 $1$，并给出上面两个新特征标。 [引用引理 · 化有限指标为格陪集](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean#l121-modulusliftfn_single) · [引用引理 · 交换两群的 adelic theta 公式](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean#l68-exists_pairtheta_flip) · [Lean 源码 · 选标量右平移并约化到单点指标](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=315#L301)

交换坐标将有限位移变为转置后的对偶位移。用真空投影的加性特征公式读回有限函数，在 $\rho$ 上得到 $\psi_{\mathfrak m}(-\bar c\sum_{ij}\rho_{ji}v_{ij})$，即 $\widehat{\mathbf1_v}(\rho)$。同时 Fock 坐标的交换将 $P$ 变为 $P^{\mathrm{flip}}$。最后以 $v=0$ 比较有限向量的自内积。归一化剩余类测度下，零类指标的平方范数是 $Q^{-mn}$，它的 Fourier 变换为常值 $1$，平方范数为 $1$。坐标变换和表示作用保持内积，故匹配两者的标量平方模为 $Q^{-mn}$。各单点共用此标量，求和即得一般情形。 [引用引理 · 真空的对偶位移给出剩余环加性特征](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean#l182-modulusname_char_eq_translate_projon) · [引用引理 · Fock 多项式的带符号转置](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean#l83-flippoly "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 识别 Fourier 相位并比较零类指标的平方范数](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=324#L313)

[Lean 源码](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=324#L296)

### L330 exists_conj_modKernel_eq_swap

先用负号空间的共轭公式。它把 $\overline{\Theta^{S,T}_{a,b}}$ 化为模为 $1$ 的常数乘相反符号下的核，将 $P$ 变为 $\bar P$，将 $D(v)$ 变为 $\overline{D(\eta^{-1}v)}$，其中 $\eta$ 是范数 $-1$ 的整单位在 $R$ 中的像。再对新核施加上一条。两次特征标变换抵消相应的 $\upsilon$ 幂，交换后留下 $b,a$。在第二次的 Fourier 和中令 $v=\eta v'$。设 $\eta'$ 是上述单位的共轭在 $R$ 中的像，则 $-\eta'\eta=1$，故有限函数变为 $\mathcal F_{\psi_{\mathfrak m}}(\bar D)$。无穷端为 $\bar P$ 的带符号转置，两个常数相乘后平方模仍是 $Q^{-mn}$。 [引用引理 · 负号空间的核共轭](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l105-exists_modkernel_neg_left) · [Lean 源码 · 复合两式，并在 Fourier 和中乘单位换元](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=337#L326)

### L342 exists_modKernel_flip_line

把换向公式用于一维的定号空间。对符号 $u=\pm1$，用相应的范数 $-1$ 单位幂，将符号 $u$ 和 $-u$ 的标准框架配齐。换向后有限 Fourier 的相位是一个固定剩余环加性特征，平方模归一化为 $Q^{-n}$，因为另一方的秩为 $n$。若把换向后的第一个特征标换成指定的 $a'$，核扭转公式给出的补偿因子只依赖于固定的一维有限点 $k$ 的行列式。它的模为 $1$，故吸收入同一个非零常数而保持其平方模。 [引用引理 · 核对两个特征标的扭转](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l62-modkernel_twist) · [Lean 源码 · 两种一维符号与标量归一化](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=350#L339)

## 提升、下降和实卷积

### L357 kernelPair

给定无穷位参数族 $l$ 与符号 $s$。用 $d\in\{\mathrm{false},\mathrm{true}\}$ 选择类型核，$d=\mathrm{false}$ 用 $l$，$d=\mathrm{true}$ 用 $-l$。 [Lean 源码 · 布尔变量选择相反参数](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=357#L355)

### L364 modLift

对空间 $S,T$ 取配对 theta 核，两个群上的特征标分别为 $a(n),a(n')$。数据的有限部分由模 $\mathfrak m$ 的函数 $\Psi$ 给出，无穷部分由多项式 $P$ 给出。用这些数据作 theta 提升，输入为 $S$ 上类型 $e$ 的形式，输出为 $T$ 上类型 $e'$ 的形式。 [Lean 源码 · 核和数据确定提升](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=365#L362)

### L369 modDescent

保持同一组核和数据，交换两个群变量后作提升。于是输入为 $T$ 上类型 $e'$ 的形式，输出为 $S$ 上类型 $e$ 的形式。 [Lean 源码 · 交换核的两个变量](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=370#L367)

### L377 pairWeil_modDatum_single

对两个整有限群元素 $k,k'$，表示作用将模 $\mathfrak m$ 的函数 $\Psi(Y)$ 拉回为 $\Psi(k'^{-1}Yk)$，并乘对应行列式的特征标因子。若 $x=k'^{-1}yk$，因两边的矩阵都可逆，$k'^{-1}Yk=x$ 等价于 $Y=y$。所以当 $\Psi=\mathbf1_x$ 时，拉回正是 $\mathbf1_y$，无穷端向量保持原样。 [引用引理 · 整有限群作用于模 $\mathfrak m$ 的 datum](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l67-pairweil_moddatum_kf) · [Lean 源码 · 利用左右矩阵可逆确定单点支集](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=381#L375)

### L385 IsConjKernelPair

一对核 $k(d)$ 必须分别为零阶 cusp 核，并满足 $k(\neg d)=\overline{k(d)}$，即另一参数选择给出逐点复共轭。 [Lean 源码 · cusp 条件和逐点共轭](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=385#L383)

### L389 IsEdgeFamily

要求源核和目标核都构成共轭的 cusp 核对。整族的源特征标共享一个无穷权 $\gamma$，目标特征标共享另一个 $\gamma'$，对每个成员两侧有同一 tame 部分。最后，以给定多项式向量和参数 $d$ 的两个核满足实 Weil 表示的边条件。 [Lean 源码 · 共同权、共同 tame 部分与实边条件](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=391#L387)

### L394 isConjKernelPair_kernelPair

若在每个无穷位参数 $(-1)^d l$ 满足所需的间隙条件，则相反参数也满足，因为取负保留相应间隙。类型核由各无穷位的离散系列核的乘积组成，两组参数分别给出阶为 $0$ 的 cusp 核。局部离散系列核在参数取负时变为复共轭，逐位相乘即得两组类型核互为共轭。 [引用引理 · 取负参数后的离散系列核](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean#l21-conj_dskernel_neg) · [Lean 源码 · 两种参数符号下的 cusp 核条件](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=398#L393)

### L400 isEdgeFamily_of_paramsCorrespond

给定对应的源、目标参数，匹配条件分别推出目标参数的间隙，以及交换匹配并取负后源参数的间隙。上一条于是给出两组互为共轭的 cusp 核。族内所有源特征标有同一源权，所有目标特征标有同一目标权，且同一族成员的两个特征标共享 tame 部分，这是已给的权假设。再用对应参数的联合调和多项式满足实 Weil 箭头条件的定理，便验证了族的全部字段。 [引用引理 · 对应参数的联合调和箭头](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FEdge.lean#l129-paramscorrespondisedge_jointharmonic) · [Lean 源码 · 从匹配提取间隙、权和联合调和箭头](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=405#L400)

### L410 IsConjKernelPair.form_mem_rapidFunctions

在指定符号 $d$ 下，对应的核具有阶为 $0$ 的 cusp 条件。把 cusp 型自守形式的快速衰减定理用于此核，得到给定形式属于快速衰减函数空间。 [引用引理 · cusp 型自守形式的快速衰减](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FReproducingKernel.lean#l48-spaceisformmem_rapidfunctions) · [Lean 源码 · 对共轭族的指定成员应用快衰减](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=411#L409)

### L418 IsEdgeFamily.isArrow_modDatum

对于族成员 $i$，有限剩余环函数经提升后与有限真空组成有限部分中的 datum。用族中的两个权和实 Weil 箭头条件，得到它与 $P$ 的 Fock 向量组成的全 datum 可以沿原来的核提升。实箭头还有交换两群的共轭方向，应用同一个有限 datum 得到从共轭目标类型到共轭源类型的下降。 [引用引理 · 实箭头和有限 datum 组成全局箭头](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FArrow.lean#l41-isedgeisarrow) · [Lean 源码 · 将全局箭头用于模 $\mathfrak m$ 的 datum](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=421#L415)

### L423 IsEdgeFamily.exists_lift_eq_realConv

设 $P$ 是实箭头的基础多项式。该箭头的实卷积性质对任一多项式向量 $v_Q$ 给出一个紧支撑连续核 $\alpha$。各族成员的实作用都分解成相同权的实 Weil 表示，实箭头的公式对任意有限 datum 统一成立，所以可对每个成员使用同一 $\alpha$。它把 $Q$ 的原始提升写成以 $\alpha$ 对 $P$ 提升作右卷积。用上一条识别 $P$ 的原始提升与有规定目标类型的 modLift，得到所述公式。 [引用引理 · 箭头定义中的统一实卷积性质](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FEdge.lean#l29-ishalfedge) · [Lean 源码 · Weil 张量分解与 $Q$ 的实卷积表示](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=428#L423)

### L433 IsEdgeFamily.petersson_descent_eq

令 $L_P$ 是 $P$ 的提升，$D_P$ 是共轭类型的下降。上一步给出 $L_Q\bar y=R(\alpha)L_P\bar y$，所以 $\overline{L_Q\bar y}=R(\bar\alpha)\overline{L_P\bar y}$。$z$ 和 $\overline{L_P\bar y}$ 都属于同一共轭目标类型 $e=k'(!d)$。Petersson 内积的实平移公式于是给出

$$
\bigl\langle z,\overline{L_Q\bar y}\bigr\rangle_T
=\kappa\,\bigl\langle z,\overline{L_P\bar y}\bigr\rangle_T,\qquad
\kappa=\int\overline{\alpha(x)}\,\frac{\overline{e(x)}}{e(1)}\,dx .
$$

紧支撑保证这里的积分收敛，且常数只用实端的 $\alpha,e$。对 $P$，提升与下降在双线性积分下互为转置。将 $\int_{[G_T]}z\,L_P\bar y=\int_{[G_S]}\bar y\,D_Pz$ 取共轭，即得 $\langle z,\overline{L_P\bar y}\rangle_T=\langle D_Pz,y\rangle_S$。代入即是所求。 [引用引理 · Petersson 实平移及卷积](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean#l176-spaceisformpetersson_real_translate "从这组定义或引理的第一条中文小节开始") · [引用引理 · 提升与下降互为转置](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FArrow.lean#l80-isarrowintegral_mul_formlift_swap "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 取共轭类型并合并两个公式](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=439#L430)

## sharp datum 的支集与秩一局部级数

### L451 isSharp_modDatum

令 $R=\mathcal O_E/\mathfrak m$，$A$ 为模的位点，$S_0=A\cup\bar A$。假设 $S$ 定号或 $A$ 非空。设 $F$ 是 $m\times n$ 剩余环矩阵上的函数，$\sum_Y |F(Y)|^2\ne0$，并存在固定的 $L$ 使 $F(Y)\ne0$ 时 $LY=I_n$。设 $b$ 的 tame 部分在 $A$ 之外平凡。记 $f$ 为将 $F$ 提升后与有限真空组成的 datum，$J$ 为模 $\mathfrak m$ 的主同余子群。

**范数、质量与 clean 条件。** 有限内积把每个剩余类赋予质量 $|R|^{-mn}$，因此 $\langle f,f\rangle=|R|^{-mn}\sum_Y|F(Y)|^2\ne0$。$f$ 属于有限部分，且在 $S_0$ 外保持真空。$J$ 在标准整子群中的指数是 $|\mathrm{GL}_n(R)|$，故 sharp 质量为

$$
c=\frac{\sum_Y |F(Y)|^2}{|R|^{mn}|\mathrm{GL}_n(R)|}.
$$

若 $S$ 定号，clean 条件自动成立。另一种情形，至少有一个 $w\in A$。支集上 $LY=I_n$，因此提升后的矩阵在模 $w$ 有左逆，进而在局部整数环有左逆，可用该处建立 clean 条件。 [引用引理 · 提升的支集矩阵在局部有左逆](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FModularDataDecay.lean#l39-isprimitivematrix_of_liftfn_ne_zero) · [Lean 源码 · 有限范数、指数、真空与 clean 字段](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=460#L448)

**有限 Weil 矩阵系数的支集。** 对整有限点 $g$，令 $k$ 为其模 $\mathfrak m$ 的矩阵。若 $k=I_n$，则 $F$ 保持不变，且特征标在该行列式上为 $1$，所以系数为 $\langle f,f\rangle$。若 $k\ne I_n$，一旦 $F(Y)$ 与 $F(Yk)$ 同时非零，就有 $I_n=L(Yk)=(LY)k=k$，矛盾。所以内积和中的每一项都为零。 [Lean 源码 · 整矩阵作用及支集不相交](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=464#L461)

若 $g$ 在 $S_0$ 外整，且有限函数的两个支集有共同点，则对每个 $w\in A$，相应的局部矩阵 $Y$ 与 $Yg_w$ 均为有左逆的整矩阵。其整左逆 $B,C$ 满足 $B Y=I$、$C Y g_w=I$，于是 $g_w=B(Yg_w)$ 及 $g_w^{-1}=CY$ 都整。酉关系把整性传给共轭位点，再结合 $S_0$ 外的已知整性，推出 $g$ 处处整。因此若 $g$ 并非整点，则两个支集没有重叠，系数为零。两种情形合在一起，系数等于 $\mathbf1_{J\cap K_f}(g)\langle f,f\rangle$，恰是 sharp 的剩余条件。 [引用引理 · 原始矩阵乘积与整可逆性](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean#l47-isprimitivematrixmul_iff "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 由支集重叠推出处处整](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=470#L465)

[Lean 源码](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=470#L451)

### L474 realZetaCoeff

在选定的有限位点良序上，若 $w$ 严格排在其共轭 $\bar w$ 之前，取 $\varepsilon_w=-1$，其余情形取 $1$。因而共轭固定点给 $1$，两个不同的共轭位点各取一个符号。 [Lean 源码 · 用良序比较取符号](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=474#L472)

### L477 realZetaCoeff_factor_mul

在固定良序中，若 $w\ne\bar w$，两者恰有一个排在另一个之前，所以两处的 $\varepsilon_u$ 分别为 $1$、$-1$。于是 $(1-\varepsilon_{\bar w}x)(1-\varepsilon_w x)=(1-x)(1+x)=1-x^2$。 [Lean 源码 · 良序比较和两种符号](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=479#L472)

### L485 exists_hasSum_vacuumCoeff_at_place

设 $k>1$，$\nu$ 在 $w,\bar w$ 两处的 tame 特征标都平凡。写 $q=q_w$、$a_w=\nu^{\rm BC}(\varpi_w)$、$b=\nu\upsilon_{U(1)}^k$，其中 $\nu^{\rm BC}(x)=\nu(x/\bar x)$。所求是按代表 $t_\gamma$ 求和 $\rho(t_\gamma)=(b(t_\gamma)\Delta_f(t_\gamma)^{2k})^{-1}$。

**非分裂情形。** 若 $w=\bar w$，秩一酉条件 $g\bar g=1$ 使 $\operatorname{ord}_w(g)=-\operatorname{ord}_w(g)$，所以所有点都在 $w$ 处整。陪集只需单位元，系数为 $1$。$\varpi_w/\bar\varpi_w$ 是局部单位，由 tame 特征标平凡得 $a_w=1$。此处 $\varepsilon_w=1$，所以所声称的单个 Euler 因子也为 $1$。 [引用引理 · 非分裂位点的基变换取值](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean#l21-autcharhasweightexists_basechange_finpart_locidele) · [Lean 源码 · 非分裂位点的单位代表及常数](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=494#L481)

**分裂情形。** 若 $w\ne\bar w$，模 $K_{\{w\}}$ 的陪集由在 $w$ 的赋值唯一确定。给定 $z\in\mathbb Z$，取代表 $t_z$ 的 $w$ 分量为 $\varpi_w^z$，共轭处分量为其共轭逆，其他位点为 $1$。它正是将集中在 $w$ 的 idèle 除以其共轭得到的酉元素。设 $\upsilon_w=\upsilon(\varpi_w)$，则

$$
b(t_z)=a_w^z\upsilon_w^{2kz}.
$$

这是由于 $\upsilon_{U(1)}$ 的基变换为 $\upsilon^2$，而 $b$ 在该处的基变换不分歧。 [引用引理 · 放置于一对分裂位点的群元素](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l152-atsplit "从这组定义或引理的第一条中文小节开始") · [引用引理 · 分裂特征标限制的基变换](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean#l62-weildatabasechange_upsilonu1) · [Lean 源码 · 选整数代表并计算特征标](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=505#L494)

有限乘子对不交位点的分量相乘。对只在 $w$ 有 $\varpi_w^z$ 的一维矩阵，清除分母的最小指数为 $\max(-z,0)$，故乘子是 $(\upsilon_w\sqrt q)^{\max(-z,0)}$。共轭逆分量的乘子是 $\overline{(\upsilon_w\sqrt q)^{\max(z,0)}}$。两者相乘，再取 $2k$ 次幂，恰消去 $b(t_z)$ 中的 $\upsilon_w$ 幂，给出

$$
\rho(t_z)=a_w^{-z}q^{-k|z|}.
$$

因此正指数部分的公比为 $A_w=a_w^{-1}q^{-k}$，负指数部分的公比为 $A_{\bar w}=a_{\bar w}^{-1}q^{-k}$，因为 $a_{\bar w}=a_w^{-1}$。两个公比的绝对值都为 $q^{-k}<1$。 [引用引理 · 局部乘子的幂](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean#l146-glmultiplier_eq_pow_of_local) · [引用引理 · 共轭位点的值互逆](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean#l78-autcharhasweightatunif_star) · [Lean 源码 · 拼接两处乘子并验算公比](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=511#L496)

两个几何级数各自包含 $z=0$ 的常数项，合并时减去一个 $1$。于是绝对收敛的和是

$$
\frac1{1-A_w}+\frac1{1-A_{\bar w}}-1
=\frac{1-q^{-2k}}{(1-A_w)(1-A_{\bar w})}
=\prod_{u\in\{w,\bar w\}}
 \frac{1-\varepsilon_u q^{-k}}{1-\nu^{\rm BC}(\varpi_u)^{-1}q^{-k}} .
$$

最后一步用分裂一对的两个符号相反，以及 $q_w=q_{\bar w}$。 [Lean 源码 · 两个几何级数与 Euler 因子](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=511#L500)

[Lean 源码](/?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean&view=source&end=511#L485)
