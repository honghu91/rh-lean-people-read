# 拉格朗日子空间的零项与伸缩估计

theta 的可积上界来自阿代尔格点积分，零项的局部上界则用到行列式控制下的紧性。 [数学证明 · 格点数的商积分](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean#l73-spacelintegral_encard_ne_top) · [数学证明 · 行列式下界给出紧性](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean#l28-iscompact_setof_le_ideleabs_det)

### L19 CompleteSplitting

设 $S$ 是 Hermitian 空间。完整分解把 $S$ 写成两个对偶全各向同性标架的直和 $lE^p\oplus kE^p$。普通分解还允许有正交余空间，完整分解要求该余空间为零。 [Lean 源码 · 完整分解的定义](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=19#L17)

### L23 splitWeil

在 $\operatorname{Hom}(S,T)$ 的 Weil 数据上，取双对偶群 $U(S)\times U(T)$ 的作用，分裂字符取 $\upsilon^{\lfloor\dim(S)/2\rfloor}$ 与平凡字符。若 $S$ 有 $p$ 个双曲平面，第一个指数就是 $p$。 [Lean 源码 · 所用双对偶作用和分裂字符](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=23#L21)

### L27 Lagrangian

称 $L\subseteq S$ 为拉格朗日子空间，若 $L=L^\perp$，正交补按 Hermitian 型 $x^*J_Sy$ 计算。 [Lean 源码 · 用逐向量正交条件定义 $L=L^\perp$](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=27#L25)

### L29 sourceTerm_zero

混合模型在参数 $x$ 的系数由先按 $x$ 做 Heisenberg 平移、再取零项得到。$x=0$ 时平移算子是恒等，故系数就是 $\operatorname{Hom}(D_1,T)$ 的零项。 [Lean 源码 · 在混合系数定义中令参数为零](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source#L29)

### L42 forall_colSpan_dot_eq_zero_iff

若 $y$ 与 $A$ 的列空间中的每个向量正交，依次取各列，所得等式就是 $A^*y=0$。反之，对列向量的线性组合 $Au$，有 $(Au)^*y=u^*(A^*y)=0$。 [Lean 源码 · 从任意列组合归约到单列](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=43#L41)

### L45 exists_decomp_of_orth

写分解 $D_1$ 的标架为 $(l,k,\iota)$，其中 $\iota$ 嵌入余空间。组合标架的 Gram 矩阵可逆，且总列数为 $\dim S$，所以组合标架给出坐标分解。若 $k^*J_S y=0$，则 $y$ 的 $l$ 坐标为零，因为 $k$ 与 $l$ 的配对为单位矩阵，且 $k$ 与 $k,\iota$ 正交。于是 $y=ka+\iota w$。 [Lean 源码 · 由可逆 Gram 和标架的正交关系分解向量](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=48#L45)

### L52 mixedValue

在完整分解 $P$ 的混合模型中，$f[x]$ 是取 $\operatorname{Hom}(S,T)$ 沿 $P$ 的混合系数后，再应用零秩空间的 theta 泛函所得的复数。两步都是连续线性操作。 [Lean 源码 · 取系数后应用 theta](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=52#L50)

### L55 CompleteSplitting.lagrangian

完整分解 $P$ 的 $k$ 列空间等于自己的正交补。各列两两正交给出一个包含。反向用分解引理，将正交向量写成 $ka+\iota w$，再用完整分解的余空间为零，得 $y=ka$。 [Lean 源码 · 用正交补的坐标表述构造 拉格朗日子空间](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=56#L54)

### L59 Lagrangian.eq_of_le

若 $L\subseteq L'$ 且二者都是 拉格朗日子空间，取正交补翻转包含关系，得 $L'=L'^\perp\subseteq L^\perp=L$。所以二者相等。 [Lean 源码 · 双向包含](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=60#L58)

### L64 Lagrangian.completeSplitting

从 $L$ 取一组基作 $k$ 标架。$L\subseteq L^\perp$ 使其 Gram 矩阵为零，故可应用双曲平面分裂引理，构造对偶标架和正交余空间。余空间中的任意向量与 $k$ 正交，因 $L^\perp=L$ 而属于 $L$。它又与对偶标架正交，所以它在 $k$ 中的坐标为零。余空间因此为零，所得完整分解的 $k$ 列空间就是 $L$。 [Lean 源码 · 从 $L$ 的一组基出发并消去余空间](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=71#L62)

### L75 Lagrangian.zeroTerm

选 $k$ 列空间为 $L$ 的完整分解，在该分解的混合模型中取 $f[0]$。这是零项 $\operatorname{ev}_L(f)$，以下等式说明换用同一 $L$ 的另一个分解得到同一个泛函。 [Lean 源码 · 零项的定义](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=75#L73)

### L80 zeroTerm_lagrangian_eq_theta

要比较定义中选定的完整分解和任意给定的 $P$，注意两组 $k$ 标架有相同的列空间。该空间全各向同性，故两组标架互相正交，且两分解的余空间嵌入都为零。零项的换标架公式给出相同的零项算子。对其取 theta，便得到 $\operatorname{ev}_{P.\mathrm{lagrangian}}(f)=\theta((P.\mathrm{homSource}(T)).\mathrm{zeroTerm}(f))$。 [引用引理 · 同一零项的换标架公式](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l233-spacesplittingzeroterm_homsource_congr) · [Lean 源码 · 比较两组生成同一空间的标架](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=82#L77)

### L86 isometrySplitting

对有理等距变换 $\gamma$，取双曲指标为空的分解。整个 $S$ 作为余空间，嵌入取 $\gamma$。它保型，因而满足分解的 Gram 恒等式。 [Lean 源码 · 用等距变换作为余空间嵌入](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=86#L84)

### L88 zeroTerm_isometrySplitting

沿空标架取零项时，加法商只有一个点，因而只需将剩余坐标按 $\gamma$ 嵌回。对 $\operatorname{Hom}(S,T)$，这一坐标替换在 Weil 作用中由 $(\gamma^{-1},1)$ 给出。有理等距变换的作用公式没有额外字符因子，所以取零项等于施加该作用。 [Lean 源码 · 展开商平均并使用有理 Weil 作用公式](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=90#L88)

### L92 exists_isometry_orthogonal

设 $A$ 有左逆且 $A^*J_S A=0$。把 $A$ 的列空间分出为双曲标架，得到它的维数至多 $p=\tfrac12\dim S$。从完整分解的 $k$ 标架中选出同样多的列。两组列均独立、Gram 矩阵同为零，Witt 延拓给出把所选列送到 $A$ 的等距变换 $\gamma$。因此 $A$ 包含在 $\gamma k$ 的列空间内，该列空间全各向同性，故 $A^*J_S\gamma k=0$。 [Lean 源码 · 比较维数后调用 Witt 延拓](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=96#L92)

### L98 exists_lagrangian_equiv_containing

固定分解 $D_1=(l,k,\iota)$，余空间记为 $S_1$。设 $K$ 是 $k$ 的列空间。将 $S_1$ 的 拉格朗日子空间 $L_1$ 送到 $K+\iota L_1$，这正是先取 $D_1$、再取 $L_1$ 所给完整分解的 $k$ 列空间。反过来，若 $L=L^\perp$ 且 $K\subseteq L$，则 $L\subset K^\perp=K\oplus\iota S_1$。从 $L$ 中的向量减去其 $K$ 分量，得 $L=K+\iota(\iota^{-1}L)$。在 $S_1$ 内取正交补时，$L=L^\perp$ 说明 $\iota^{-1}L$ 也等于自身正交补。两个操作互逆。

沿复合分解取零项，可以先沿 $K$ 取零项，再沿 $L_1$ 取余下的零项。最后两边应用同一 theta 泛函，因此 $\operatorname{ev}_{K+\iota L_1}(f)=\operatorname{ev}_{L_1}(\rho_{D_1}f)$。 [引用引理 · 复合分解的零项](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l237-spacesplittingzeroterm_homsource_comp) · [Lean 源码 · 验证双射和零项相容性](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=110#L98)

### L112 mixedValue_splitWeil

混合坐标的 Levi 公式里，令 $S$ 一侧的 Levi 元为单位元，只保留 $T$ 一侧的 $h$。行列式因子为 $1$，零维余空间上的作用平凡，参数 $x$ 变成 $h^{-1}x$。故 $(\omega(1,h)f)[x]=f[h^{-1}x]$。 [引用引理 · 混合坐标的 Levi 公式](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l325-spacesplittingsourceterm_levi) · [Lean 源码 · 代入左侧单位元](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=114#L112)

### L118 normalisedTorus

记 $d$ 为无穷位数，$m=\dim T$。对非负整数指数记 $D_x=\operatorname{diag}(2_\infty^{x_i})$。归一化算子定义为 $A_x=2^{-dm\sum_i x_i}\omega(\operatorname{levi}(D_x,1),1)$。前面的因子是 Levi 行列式尺度的倒数。 [Lean 源码 · 归一化伸缩作用](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=119#L116)

### L121 normalisedTorus_zero

$x=0$ 时各幂都为 $1$，故 $D_x=1$、Levi 元为单位元、归一化因子也为 $1$。因此 $A_0=1$。 [Lean 源码 · 化简零指数](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=122#L121)

### L126 theta_normalisedTorus_le

设 $m>2p$。混合模型的求和界给出紧集 $B$ 及常数 $M$，使沿任意加法映射对混合系数求模长之和时，可用映入 $B$ 的点数乘 $M\|f\|$ 控制。应用 theta 展开以及混合系数的 Levi 公式，$\theta(\omega(1,h)A_x f)$ 化为对有理矩阵 $\xi$ 的系数求和。归一化因子消去行列式尺度，余下的单位模因子在取模后消失。所用坐标为 $h^{-1}\xi D_x$，其中 $h^{-1}$ 在有理标架下表示。若 $h^{-1}\xi D_x\in B$，则 $h^{-1}\xi\in B D_x^{-1}$。所有 $D_x^{-1}$ 都在固定的紧矩阵盒内，故 $B D_x^{-1}$ 一并包含在某个紧集 $B'$ 内。

取 $N(h)$ 为满足 $h^{-1}\xi\in B'$ 的有理矩阵个数乘 $M$ 和余空间 theta 的范数。这个点数是可数个可测闭集指示函数之和。阿代尔格点计数积分引理在 $2p<m$ 下保证它的商积分有限。这样就得到 $|\theta(\omega(1,h)A_x f)|\le N(h)\|f\|$，且 $N$ 与 $x,f$ 无关。 [引用引理 · 混合系数的求和界](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l583-spacesplittingexists_tsum_mixedterm_le) · [引用引理 · 格点数的商积分](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean#l73-spacelintegral_encard_ne_top) · [Lean 源码 · 用逆伸缩的紧性取得统一上界](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=142#L124)

### L150 norm_zeroTerm_parabolic_mul

设 $g$ 在 $P$ 的 $k$ 标架上按矩阵 $a$ 作用。完全分裂时余空间为零，取零项的抛物等变公式只留下行列式字符和 $|\det a|_{\mathbb A}^{m/2}$。前者模长为 $1$。对 $\omega(g',1)f$ 应用这个公式，有

$$
|\operatorname{ev}_{P.\mathrm{lagrangian}}(\omega(gg',1)f)|
=|\det a|_{\mathbb A}^{m/2}
|\operatorname{ev}_{P.\mathrm{lagrangian}}(\omega(g',1)f)|.
$$

[Lean 源码 · 用零项等变性得到行列式模长](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=156#L150)

### L158 norm_zeroTerm_vacElem_pos

在 $\operatorname{Hom}(S,T)$ 的完整分解中，先取一个适配标架 $g_0$。适配标架公式给出其真空向量在坐标零处的值，为非零常数乘 $\lvert e(0)\rvert^2$ 和零空间真空，其中 $e(0)=1$。对所给 $g$ 和 $g_0$ 各取 Iwasawa 分解，令其紧群因子为 $\kappa_g,\kappa_0$，使 $g\kappa_g$ 保持标准标架。$g_0\kappa_0\kappa_g^{-1}$ 仍适配，因为有限处后乘的因子在标准紧群内。因此 $g\kappa_g$ 的抛物作用把一个适配真空零项乘以非零行列式因子。该值非零，取模便严格为正。 [引用引理 · Iwasawa 分解](/proof/notes?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean#l65-spacesplittingiwasawa) · [引用引理 · 适配真空的混合系数](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l615-spacesplittingisadaptedmixedterm_omega_vacelem) · [Lean 源码 · 移到适配标架并应用抛物零项公式](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=169#L158)

### L174 exists_zeroTerm_normalisedTorus_le

记 $D_x=\operatorname{diag}(2_\infty^{x_i})$，$P'$ 的标架为 $k'$。指数取非负整数。设 $Zk'=1$，$g$ 在紧集 $K$ 内，并且 $ZgkD_x=ZgkD_u$。对 $g\operatorname{levi}(D_x,1)$ 作 $P'$ 的 Iwasawa 分解。取 $\kappa$ 在标准紧群中，使右乘 $\kappa$ 后在 $k'$ 上按 $a$ 作用。左乘 $Z$，再用 Levi 元在 $l,k$ 上分别按 $D_x^{-*},D_x$ 作用，得到

$$
a=Zg lD_x^{-*}l^{\flat}\kappa k'
+ Zgk D_u k^{\flat}\kappa k',
$$

其中 $l^\flat,k^\flat$ 是 $P$ 的两个坐标投影。考虑分块矩阵

$$
B=\begin{pmatrix}
Zg lD_x^{-*}l^{\flat}\kappa k' & Zgk\\
-k^{\flat}\kappa k' & D_u^{-1}
\end{pmatrix}.
$$

右下块可逆，其 Schur 补正是 $a$，故 $\det B=\det a/\det D_u$。所有 $D_x^{-1},D_u^{-1}$ 都在固定紧盒内，并且 $g,\kappa$ 落在紧集内，故这些 $B$ 位于一个紧集。紧集上的可逆行列式的阿代尔绝对值有上界，可由各处坐标界与有限处除有限多个位置外的整性推出。因此 $|\det a|_{\mathbb A}\le C|\det D_u|_{\mathbb A}$。

标准紧群上的 Weil 作用范数有统一上界。用上一条抛物缩放公式，再乘上 $A_x$ 的归一化因子，得到所需界

$$
|\operatorname{ev}_{P'.\mathrm{lagrangian}}(\omega(g,1)A_x f)|
\le R\|f\|\,2^{dm(\sum_i u_i-\sum_i x_i)} .
$$

[引用引理 · 紧矩阵族的行列式控制](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean#l28-iscompact_setof_le_ideleabs_det "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · Iwasawa 分解后用分块行列式消去大伸缩](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean&view=source&end=194#L171)
