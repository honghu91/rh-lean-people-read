# 模层 theta 核与两条各向同性直线

把模层 theta 核写作 $\theta^{S,T}_{a,b}[\Psi,P](g,h)$。其中 $\Psi$ 是剩余环上矩阵的函数，$P$ 是无穷位 Fock 模型中的多项式。下半部分令 $A$ 与 $X$ 分别为源和目标的各向同性直线分裂，比较取两次零项得到的两组系数。 [定义 · 模层数据与核](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean#l66-moddatum) · [数学证明 · 双线模型的 Poisson 公式](#l194-tsum_lineterm)

### L24 Modulus.reductionK₀

有限整酉群 $K_f$ 的矩阵及其逆都在 $\widehat{\mathcal O}_E$ 上。逐系数约化模 $\mathfrak m$ 保持矩阵乘法和逆，因此得到群同态 $\bar k_{\mathfrak m}\in\operatorname{GL}_n(\mathcal O_E/\mathfrak m)$。 [Lean 源码 · 整酉群约化到剩余环](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=25#L22)

### L28 Modulus.factor_reductionK₀

若模之间有自然商映射 $R_{\mathfrak n}\to R_{\mathfrak m}$，整阿代尔经模 $\mathfrak n$ 约化再取该商，与直接模 $\mathfrak m$ 约化相同。逐矩阵系数应用这一约化关系即可。 [Lean 源码 · 验证约化矩阵逐项相等](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=29#L27)

### L40 modKernelI

把目标空间固定为秩 $n'$ 的标准正定空间 $I_{n'}$，并在目标群取无穷分量为恒等、有限分量为 $h$ 的群元。如此读取一般的模层核，得到 $\theta^{S,I_{n'}}_{a,b}[\Psi,P](g,(1,h))$。 [Lean 源码 · 正定目标与有限群参数](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=40#L38)

### L44 vacuumDatum

先把 $\Psi$ 读成剩余向量函数并提升到模支撑上的有限阿代尔，在真空的这些有限位附加该函数。由有限位命名保持在有限部分的引理，所得向量属于 $\mathcal W_f$，可以作为带有限层的真空。 [Lean 源码 · 构造有限部分中的模层真空数据](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=45#L42)

### L49 renameRowsCols

给定行映射 $e$ 和列映射 $f$，以 $X_{i,e(r),f(c)}$ 代换变量 $X_{i,r,c}$，保持无穷位索引 $i$。多项式环的泛性质将此替换扩张成复代数同态。 [Lean 源码 · 定义行列变量代换](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=50#L47)

### L54 modKernelBilin

固定 $(g,h)$。提升 $\Psi$、给有限位命名、把 $P$ 变成 Fock 向量的操作分别线性。无穷积分作用对 Fock 向量和有限数据双线性，最后的 Weil 算子和 theta 泛函线性。因此核的取值是 $(\Psi,P)$ 的复双线性映射。 [Lean 源码 · 检查两个变量的加法及标量乘法](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=55#L52)

### L57 modKernelBilin_apply

双线性映射的底层函数就是原核在固定 $(g,h)$ 处的取值，因此代入 $\Psi,P$ 直接恢复该值。 [Lean 源码 · 展开双线性映射的取值](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=58#L57)

### L62 modKernel_twist

换用 $(a\mu,b\mu')$ 时，Hom 的矩阵作用与数据保持原样。配对角色多出 $\mu(\det h)/\mu'(\det g)$，线性的 theta 泛函把这个因子提到核值外。 [Lean 源码 · 在配对作用中分离额外角色](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=63#L60)

### L67 pairWeil_modDatum_Kf

设 $k,k'$ 是源和目标的有限整酉元。有限作用与无穷位积分交换，故只需处理在真空上附加的有限函数。有限作用将函数拉回为 $X\mapsto \widetilde\Psi(k'^{-1}Xk)$；真空在原有限 Weil 作用下保持，配对作用则乘 $a(\det k')/b(\det k)$。因为 $k,k'^{-1}$ 及其逆都整，$k'^{-1}Xk$ 在模支撑上整当且仅当 $X$ 在那里整。在整域上，约化保持矩阵乘法和逆，故拉回后的提升来自

$$
X\longmapsto \Psi(\bar k'_{\mathfrak m}{}^{-1}X\bar k_{\mathfrak m}).
$$

积分仍用原无穷位向量 $v$，这给出完整的模层数据变换式。 [数学证明 · 整有限位的函数拉回](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean#l101-pairweil_name_of_mem) · [矩阵乘积与提升函数交换](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean#l176-liftintegralfn_mul) · [Lean 源码 · 将有限作用移入模层数据](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=72#L65)

### L74 modKernel_mul_Kf_left

在源群变元右乘 $(1,k)$，相当于先对数据施以 $(k,1)$ 的配对作用。上一式取 $k'=1$，所以只需用 $\Psi(X\bar k_{\mathfrak m})/b(\det k)$ 取代原 $\Psi$。核的线性将角色吸收到有限函数中。 [数学证明 · 有限整群作用于模层数据](#l67-pairweil_moddatum_kf) · [Lean 源码 · 源群右平移的核公式](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=76#L74)

### L78 modKernel_mul_Kf_right

在目标有限分量右乘 $k$，由表示的乘法性，先对数据施以 $(1,k)$。取源整群元为 $1$，得有限函数变为 $a(\det k)\Psi(\bar k_{\mathfrak m}^{-1}X)$，其余核参数保持原值。 [数学证明 · 有限整群作用于模层数据](#l67-pairweil_moddatum_kf) · [Lean 源码 · 目标群右平移的核公式](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=80#L78)

### L85 modKernel_sum_right

设目标为 $T\oplus V$，目标群元为 $h\oplus h'$。在 Hom 按行分块，有限函数为 $\Psi(X_1)\Psi'(X_2)$，多项式由两个行块变量代换后的 $P,P'$ 相乘。有限命名、Fock 多项式向量和积分作用都与盒积相容，所以完整数据为分块数据的盒积。在盒积上，配对 Weil 作用分成 $(a,b)$ 和 $(a,b')$ 的两层作用。theta 泛函也分成两项之积，故所得核为 $\theta^{S,T}_{a,b}[\Psi,P](g,h)\,\theta^{S,V}_{a,b'}[\Psi',P'](g,h')$。 [数学证明 · 目标分块的 theta 泛函](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean#l226-theta_boxprod_target) · [Lean 源码 · 用盒积拆分整个核](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=89#L82)

### L94 modKernel_sum_left

设源为 $S\oplus V$，源群元为 $g\oplus g'$。此时 Hom 按列分块，$\Psi,\Psi'$ 和 $P,P'$ 也在对应列块上相乘。数据组成盒积。配对 Weil 作用把角色 $(aa',b)$ 分到 $(a,b)$ 和 $(a',b)$ 两块，源侧的 theta 盒积公式于是给出 $\theta^{S,T}_{a,b}[\Psi,P](g,h)\,\theta^{V,T}_{a',b}[\Psi',P'](g',h)$。 [数学证明 · 源分块的 theta 泛函](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean#l232-theta_boxprod_source) · [Lean 源码 · 用两组列拆分核](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=97#L91)

### L100 Modulus.normNegOne

记 $\eta$ 为有限整数阿代尔中选定的范数为 $-1$ 的单位。将它沿 $\operatorname{red}_{\mathfrak m}$ 约化，得到剩余环的单位 $\bar\eta$，其逆就是 $\eta^{-1}$ 的约化。 [Lean 源码 · 约化选定的有限单位](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=100#L99)

### L105 exists_modKernel_neg_left

令 $S^-$ 为将源空间的型变号后的空间。变号的共轭半线性变换把数据的无穷位多项式换成系数共轭的 $\bar P$，把有限函数换成 $X\mapsto\overline{\Psi(\bar\eta^{-1}X)}$。有限单位 $\eta^{-1}$ 保持整格，所以这一函数的提升与变换后的有限数据相等。半线性变换将 Weil 作用的角色换为 $a^{-1}\upsilon_{U(1)}^{\dim S}$ 与 $b^{-1}\upsilon_{U(1)}^{\dim T}$。再用 theta 泛函的变号恒等式得

$$
\overline{\theta^{S,T}_{a,b}[\Psi,P](g,h)}
=c\,\theta^{S^-,T}_{a^{-1}\upsilon_{U(1)}^{\dim S},\ b^{-1}\upsilon_{U(1)}^{\dim T}}
  [\overline{\Psi(\bar\eta^{-1}\,\cdot\,)},\bar P](g^-,h).
$$

$|c|=1$，且常数由两个空间的 theta 泛函变换确定，适用于所有角色、模、数据和群元。 [数学证明 · 变号与共轭 theta 泛函](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean#l219-exists_theta_negsource) · [Lean 源码 · 验证有限函数和无穷位多项式的变换](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=115#L102)

### L121 modDatum_factor

设 $\mathfrak m'\subseteq\mathfrak m$，把 $\Psi$ 沿剩余环商映射拉回模 $\mathfrak m'$。在原有位集上，模 $\mathfrak m'$ 的约化再取商等于模 $\mathfrak m$ 的约化。新增位上，拉回函数只检验整性，所以贡献该位的整格指标。把两组不交的位分开命名，新增位的指标作用是真空保持的投影。于是有限数据相同，无穷积分向量 $v$ 也相同。 [不交位集的乘积数据](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean#l164-spacename_union) · [Lean 源码 · 将模层细化拆成商映射和整格投影](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=127#L119)

### L131 modKernel_reindex

设 $e,e'$ 是源列和目标行的符号相容双射。在新坐标中，把矩阵经 $(e',e)$ 拉回给 $\Psi$，同时按同一映射代换 $P$ 的变量。两个群元的矩阵和标架也按这些双射重排，故其行列式角色不变。Lean 把重排看成沿坐标双射与零维空间作盒积，使用盒积的 Weil、积分、命名和 theta 公式。零维因子的多项式与剩余函数都是 $1$，真空 theta 值为空乘积 $1$。因此重排后核值等于原核值。 [Lean 源码 · 用零维盒积实现匹配符号的重排](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=141#L129)

### L146 modKernelI_block

设 $\epsilon:n_1\sqcup n_2\simeq n$，用它把标准正定目标的行分成两组。目标为有限块对角元，数据在两组行上分别为 $(\Psi,P)$ 与 $(\Psi',P')$。两块目标标架均为相应的标准标架，满足目标侧盒积公式。因此把行变量沿 $\epsilon$ 的两个嵌入代换并相乘后，整体核等于两个正定目标核的积。 [数学证明 · 目标直和的乘积公式](#l85-modkernel_sum_right) · [Lean 源码 · 沿给定双射读取两组标准正定行](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=150#L143)

### L165 lineTerm

设 $A:W'\leadsto W$、$X:V'\leadsto V$ 是各向同性直线分裂，$k,l$ 是一对对偶直线，$\iota$ 是余空间的嵌入。记 $Z_A,Z_X$ 为相应 Hom 分裂的零项，具体 Hom 空间由作用次序决定。对参数 $\xi\in\mathbb A_E$，定义两种取系数的方法。

- $\beta=\mathrm{true}$ 时，先按源分裂取参数为 $\xi k_X$ 的混合系数，再对目标取零项。这里源混合系数先作矩阵 $\xi k_X k_A^\flat$ 的 Heisenberg 平移，$k_A^\flat$ 取源向量的 $k_A$ 坐标，再取源零项。
- $\beta=\mathrm{false}$ 时，先作矩阵 $\xi l_X l_A^\flat$ 的 Heisenberg 平移，再先后取目标和源的零项。$l_A^\flat$ 取源向量的 $l_A$ 坐标。

两种方法都从 $\operatorname{Hom}(W',V')$ 的数据得到 $\operatorname{Hom}(W,V)$ 的数据。 [定义 · 源混合系数](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l266-spacesplittingsourceterm) · [Lean 源码 · 两种平移及两次零项的顺序](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=167#L162)

### L174 lineTerm_pairWeil_levi

令 $m=\dim W$、$r=\dim V$，源 Levi 在 $k_A$ 上作用为 $u$，目标 Levi 在 $k_X$ 上作用为 $c^{-1}$。令 $x=cu$，$\chi_{a,j}(d)=a(d/\bar d)\upsilon(d)^{-j}$。当 $\beta=\mathrm{true}$，把 Heisenberg 平移移到 Weil 作用右边，矩阵由目标逆作用左乘、源作用右乘，因此参数成为 $\xi cu=\xi x$。当 $\beta=\mathrm{false}$，两个对偶直线上的作用分别给出 $\bar c^{-1}$ 和 $\bar u^{-1}$，参数成为 $\xi\bar x^{-1}$。

对两次零项分别用源侧、目标侧抛物公式。令 $\delta=0$ 对应 $\beta=\mathrm{true}$，$\delta=2$ 对应 $\beta=\mathrm{false}$。若先取源零项，目标当时的秩为 $r+2$，先取目标零项时则为 $r$。目标零项同理按当时的源秩给出 $m$ 或 $m+2$。又有 $\chi_{a\upsilon_{U(1)},j+2}=\chi_{a,j}$，所以两个零项因子的乘积为

$$
\frac{|u|_{\mathbb A}^{(r+2-\delta)/2}}
{\chi_{a,r}(u)\chi_{a,m}(c)|c|_{\mathbb A}^{(m+\delta)/2}}.
$$

若 $u=1$ 或 $r=m$，可把 $\chi_{a,r}(u)$ 换成 $\chi_{a,m}(u)$，并将范数因子整理为

$$
\frac{|u|_{\mathbb A}^{r+1}}{\chi_{a,m}(x)|x|_{\mathbb A}^{(m+\delta)/2}} .
$$

这个标量乘在余空间的 $\omega_{a,a}(g,h)$ 作用所得数据前，数据取变换后的参数。 [数学证明 · 源侧零项](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l304-spacesplittinghomsource_zeroterm_pairweil) · [数学证明 · 目标侧零项](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l314-spacesplittinghomtarget_zeroterm_pairweil) · [Lean 源码 · 比较两个取系数顺序的 Levi 作用](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=184#L171)

### L194 tsum_lineTerm

假设 $A$ 与 $X$ 的阿代尔分裂标架在无穷位列正交归一、在有限位整。记 $H'=\operatorname{Hom}(W',V')$、$H=\operatorname{Hom}(W,V)$。要证明对所有 $f$，在 $\xi\in E$ 上求和时，两种 $\operatorname{lineTerm}$ 的 theta 值总和相同，并找出实现两种取系数的适配标架。

**先取共同零项。** 在有理坐标记

$$
k=k_A^*J_{W'},\qquad l=l_A^*J_{W'},\qquad m=J_W^{-1}\iota_A^*J_{W'}.
$$

它们分别取源的 $l_A,k_A,W$ 分量。使用 $A$、$X$ 的 Gram 关系，构造 $H'$ 到一双曲平面与 $H$ 的直和的分裂 $D$。其各向同性两块与余空间嵌入为

$$
\begin{aligned}
K_D &= \bigl[k_X\otimes [J_W m;k]^{\mathsf T},\ 
             (\iota_X J_V^{-1})\otimes k^{\mathsf T}\bigr],\\
L_D &= \bigl[l_X\otimes [m;l]^{\mathsf T},\ 
              \iota_X\otimes l^{\mathsf T}\bigr],\\
I_D &= \bigl[k_X\otimes l^{\mathsf T},\ 
              l_X\otimes k^{\mathsf T},\ 
              \iota_X\otimes m^{\mathsf T}\bigr].
\end{aligned}
$$

$[B;C]$ 表示纵向拼接。验证时 Kronecker 乘积把 Hom 的 Gram 配对拆成目标配对与源逆型配对。由 $k_A^*J_{W'}k_A=l_A^*J_{W'}l_A=0$ 及两者与 $\iota_A$ 正交，各自同侧、相互异块的配对为零。交叉的配对由 $l_A^*J_{W'}k_A=1$ 和 $\iota_A^*J_{W'}\iota_A=J_W$ 给出恒等块。$I_D$ 的前两个分量形成一双曲平面，最后一块的型是 $J_V\otimes(J_W^{-1})^{\mathsf T}$。 [Lean 源码 · 构造共同分裂并指定它的三个有理块](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=208#L202)

**在剩下的双曲平面上换极化。** 记 $S$ 为从双曲平面与 $H$ 的直和中分离该平面的标准分裂。取 $T_\beta=S$ 或交换 $S$ 的两条直线的分裂。把参数的平移移过 $Z_D$，再用零项可逐层取以及有相同余空间嵌入、各向同性标架彼此正交时的零项判等引理，得到

$$
\operatorname{lineTerm}_\beta(\xi)f
=\operatorname{mixedTerm}_{T_\beta}(\operatorname{vec}(\xi I_1))(Z_D f).
$$

两种 $T_\beta$ 都满足混合项的 theta 求和公式。用 $E\simeq E^{\mathrm{Unit}\times\mathrm{Unit}}$ 识别索引后，每一族的和都等于中间空间的 $\Theta(Z_D f)$。这就证明两种求和相等。 [数学证明 · 混合项的 theta 求和](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l604-spacesplittinghassum_theta_mixedterm) · [逐层取零项与标架判等](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdaptedSplitting.lean#l44-spacesplittingzeroterm_comp "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 从两个极化分别重建同一个 theta 值](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=211#L207)

**合成适配标架。** 取合成分裂 $D_\beta=D\circ T_\beta$。调整其各向同性参数的基，取块对角基变换

$$
u=\operatorname{diag}\!\left(
 I\otimes\operatorname{diag}(\bar x_W,1)^{\mathsf T},
 B_{\mathrm{Hom}},1
\right),\qquad B_{\mathrm{Hom}}=\overline{x_V^{-1}}\otimes I.
$$

它把合成分裂的参数写为 $u^{-*}(0\oplus\operatorname{vec}(\xi I_1))$。按 $g=1$ 的 $\operatorname{frameAt}$ 公式代入 $u$，大块为源、目标阿代尔标架的 Kronecker 列，余空间列为 $\iota_X\otimes(\iota_A^\flat)^{\mathsf T}$。最后一对双曲列在 $\beta$ 变动时交换，来自 $k_X\otimes(k_A^\flat)^{\mathsf T}$ 与 $l_X\otimes(l_A^\flat)^{\mathsf T}$。完整列次序见 Lean 的标架等式。适配性由两个已适配标架的 Kronecker 积保持，再按给出的单射选列并乘标准型的符号矩阵。无穷位保持列正交归一，有限位保持整性。 [Hom 的基调整](/proof/notes?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean#l159-adaptedhombasis) · [Lean 源码 · 合成标架的完整表达式](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=201#L194) · [Lean 源码 · 标架的适配性与零项公式的核对](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=227#L212)

[Lean 源码](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean&view=source&end=227#L194)
