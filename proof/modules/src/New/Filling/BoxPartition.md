# 链接格、相容字符与框架盒的计数

记 $o=\varrho$、$n=o+1$、$k=|\kappa|$，$X=\langle e_0,\ldots,e_{o-1}\rangle$，$M=X_0\oplus Ez$。用 $J$ 表示大空间中的标准 Gram 矩阵，用 $T=\operatorname{diag}(I_k,-N)$ 表示 $M$ 的 Gram 矩阵。记 $F$ 为列向量构成的框架 $(e_0,\ldots,e_{o-1},z)$，$\widehat{\mathcal O}$ 为整有限阿代尔。若 $a$ 是有限伊代尔，记 $[a]$ 为其广义指数。 [框架、类层与截断的定义](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean)

框架计数中会用到有限位同余给出的代数整性，以及同一框架强制同一右类的结论。 [框架配对的代数整性](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l315-fillingisintegral_frameproducts) · [类判别](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l309-fillingtermsovereq_and_mem_classunip₀)

## 链接空间上的格与判别式

### L45 Filling.liouville_gram

设 $Q$ 在每个无穷位为正定 Hermitian 矩阵，$A,B$ 列数相同，且 $\det(A^*QB)\ne0$。在无穷位 $w$，将 $Q$ 限制到并列矩阵 $(A,B)$ 所给的向量上。所得分块 Gram 矩阵为半正定，所以交叉块的行列式满足

$$
|\det(A_w^*Q_wB_w)|^2
\le \det(A_w^*Q_wA_w)\det(B_w^*Q_wB_w).
$$

对所有无穷位使用此式，按 CM 域范数公式相乘，得到交叉 Gram 行列式绝对域范数的平方上界。 [引用引理 · 半正定分块矩阵的行列式不等式](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean#l78-norm_det_sq_le_of_possemidef) · [Lean 源码 · 在各无穷位应用 Gram 不等式](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=55#L50)

给定两个有限阿代尔可逆矩阵 $v,v'$，其修正后的交叉行列式 $\delta=\det(v^*(A^*QB)_fv')$ 为伊代尔。广义指数可乘，且在共轭下不变。$E$ 中元素的对角嵌入的广义指数等于其绝对域范数，故

$$
[\delta]^2=[\det v]^2\,|\mathrm N_{E/\mathbb Q}\det(A^*QB)|^2\,[\det v']^2 .
$$

由 $0\le x\le[\delta]$ 和第一步的上界即得结论。 [Lean 源码 · 广义指数分解及平方后的上界](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=52#L45)

[Lean 源码](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=55#L45)

### L59 Filling.linkMetric

令 $L$ 把 $M\oplus M$ 中的两分量分别与 $z$ 配对。定义正定度量用的矩阵

$$
Q_1=\tfrac12\operatorname{diag}(T,T)+N^{-1}L^*L .
$$

第二项只作用在两个 $z$ 坐标。 [Lean 源码 · 正定度量的两部分](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=60#L57)

### L64 Filling.linkDiscSq

给定有理列矩阵 $v$ 与有限阿代尔换基矩阵 $e$，链接格 $ve$ 所用的判别式平方为

$$
|\mathrm N_{E/\mathbb Q}\det(v^*Q_1v)|\,[\det e]^2.
$$

前一项来自有理 Gram 行列式，后一项来自有限位换基及其共轭转置。 [Lean 源码 · 链接格的判别式平方](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=65#L62)

### L72 Filling.framePair_last_eq_zFormPair_mul

对 $x$ 作用时，左边的两行分别取 $h(z,x)$ 与 $h(kz,x)$。第二个配对等于 $h(z,k^{-1}x)$。两个配对都只依赖相关向量的 $M$ 坐标，故可先取 $x,k^{-1}x$ 的中间坐标作为 $\mathrm{linkMatrix}(k)x$，再施加 $L$。 [Lean 源码 · 用酉性将第二个配对中的 $k$ 移到另一边](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=74#L72)

### L76 Filling.classCoord_eq_fromBlocks

类格的换基在两组双曲坐标上都是恒等。中间坐标中，$X_0$ 的列是 $\mathrm{classCoordX}_0(c)$，$z$ 的列仍是标准单位列。把这些列并列便得到 $\mathrm{classCoord}(c)$ 的分块矩阵。 [Lean 源码 · 展开类格换基](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=78#L76)

### L86 Filling.HasIntegralLifts

有限阿代尔列矩阵 $m$ 有整提升，指存在有理列矩阵 $t$ 与有限阿代尔系数矩阵 $w$，使 $t$ 的每列正交于 $X+\gamma X$，$tw$ 的每列在类格 $h_c\Lambda_0$ 中，且 $\mathrm{linkMatrix}(\gamma)tw=m$。 [Lean 源码 · 正交性、类格整性及指定像](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=88#L84)

### L90 Filling.finrank_link

设链接子空间 $W=\mathrm{link}(\gamma)$ 的一组基写成列矩阵 $V$，$\dim W=d$。令 $J_{\mathrm{link}}=\operatorname{diag}(T,-T)$。映射 $p\mapsto V^*J_{\mathrm{link}}p$ 满射到 $E^d$，因为 $J_{\mathrm{link}}$ 可逆且 $V$ 的列独立，故 $V^*$ 满行秩。自正交性 $W^\perp=W$ 说明此映射的核正是 $W$。秩零度公式给出 $2(k+1)=d+d$，故 $d=k+1$。 [数学证明 · 链接子空间等于自身的正交补](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l71-mem_link_iff_orthogonal) · [Lean 源码 · 用满射的核计算维数](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=96#L90)

### L98 Filling.gram_classCoordX₀

完整的类格换基 $C_c$ 满足 $C_c^*J_{\mathrm{lat}}C_c=J$。取等式中对应 $X_0$ 的行和列。由分块结构，左边化为 $\mathrm{classCoordX}_0(c)^*T_{\mathrm{lat}}\,\mathrm{classCoordX}_0(c)$，右边是 $I_k$。 [Lean 源码 · 从完整 Gram 等式取中间正定子块](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=100#L98)

### L102 Filling.classCoord_gram

对有理列矩阵 $t,t'$，有限阿代尔换基后的 Gram 配对为 $(C_ct_f)^*J_{\mathrm{lat}}C_ct'_f=t_f^*Jt'_f$。有理 Gram 矩阵逐项嵌入有限阿代尔即是右边，因为嵌入保持矩阵乘积与共轭。 [Lean 源码 · 将换基因子并成标准 Gram 矩阵](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=104#L102)

### L106 Filling.linkMetric_posDef

在 $X_0$ 的两个副本上，$Q_1$ 的对角项均为 $1/2$。在两个 $z$ 方向上，$L$ 的对应项为 $-N$，所以对角项为 $-N/2+N^{-1}N^2=N/2$。其余项为零。因为 $N>0$，在每个无穷位这些对角项都严格为正。 [Lean 源码 · 比较度量矩阵的对角项](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=108#L106)

### L110 Filling.gram_linkForm_eq_zero_of_le_link

若 $v,u$ 的列空间都包含在 $\mathrm{link}(\gamma)$，则任取 $v$、$u$ 各一列，由链接子空间自正交，这两列关于 $J_{\mathrm{link}}$ 的配对为零。逐项得到 $v^*J_{\mathrm{link}}u=0$。 [引用引理 · 链接自正交](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l71-mem_link_iff_orthogonal) · [Lean 源码 · 取配对矩阵的各项](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=113#L110)

### L115 Filling.det_gram_linkMetric_ne_zero

$v$ 有左逆，因此逐项嵌入任一无穷位后仍单射。把正定矩阵 $Q_1$ 拉回沿 $v$ 的映射，所得 Gram 矩阵仍正定，行列式严格为正。所以原来的有理行列式非零。 [Lean 源码 · 映射左逆并用正定性](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=118#L115)

### L121 Filling.card_eq_finrank_colSpan

$v$ 有左逆，故由其列定义的线性映射单射。其像正是列空间，维数等于定义域的维数，也就是列数。 [Lean 源码 · 用单射线性映射的像计算维数](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=123#L121)

### L125 Filling.gram_linkMatrix_mul

设 $t,t'$ 的列分别正交于 $X+\gamma X$、$X+\gamma'X$。那么 $t,\gamma^{-1}t,t',\gamma'^{-1}t'$ 的 $e_a^*$ 坐标都是零。任取两列，它们的 $J$ 配对只取决于中间坐标。故对链接矩阵的两中间分量取 $\operatorname{diag}(aT,-cT)$ 配对，得到

$$
a\,t^*Jt'-c\,(\gamma^{-1}t)^*J(\gamma'^{-1}t')
=a\,t^*Jt'-c\,t^*J\gamma\gamma'^{-1}t'.
$$

最后一步使用 $\gamma$ 的酉性。 [Lean 源码 · 去掉双曲配对并把 $\gamma^{-1}$ 移至右边](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=134#L125)

### L136 Filling.classCoord_mul_framePair

记 $C_c=\mathrm{classCoord}(c)$。$C_c$ 及 $C_{c'}^{-1}$ 都固定框架列 $F$，而有限位相对位置是 $C_c\gamma_f C_{c'}^{-1}$。把 $C_c$ 乘到 $(F,\gamma_f F)$ 上即得 $(F,C_c\gamma_f C_{c'}^{-1}F)$，即相对位置的框架对。 [Lean 源码 · 相对位置的框架列](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=138#L136)

### L142 Filling.classCoord_mul_isotropicFramePair

在上一条的两组框架列中，各只保留 $o$ 个各向同性基向量列。挑选列与左乘换基矩阵相容，得到各向同性框架对的对应等式。 [Lean 源码 · 将框架对限制到各向同性列](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=143#L142)

### L145 Filling.isIntMatrix_framePair

框架对矩阵的第一组列是标准单位列，第二组列取自 $k$。若 $k$ 的各项属于子环 $\mathcal O$，这两组列的各项都在 $\mathcal O$ 中。 [Lean 源码 · 单位列和原矩阵列的整性](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=146#L145)

## 相容字符给出的有限位行列式因子

### L158 Filling.le_genIndex_det_of_fixesNormAtLeast

设 $k\in K$ 的剩余矩阵满足 $\mathrm{Agrees}$。设两条整线性形式 $\ell_1,\ell_2$ 都消灭 $X$ 与 $kX$，记 $\delta$ 为它们在 $z,kz$ 上的两行两列配对行列式，按源码中共轭转置的次序取值。假设 $\delta$ 是伊代尔。若一组选定位点或其共轭组成的位点集 $A$ 的范数乘积至少为 $x$，且在每个 $p\in A$ 剩余矩阵固定 $F$ 的跨度内一个非零向量，证明 $x\le[\delta]$。可用两形式作为行的配对矩阵计算，行列式共轭不改变广义指数。 [Lean 源码 · 整配对矩阵和所选位点](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=170#L158)

固定 $p\in A$，以 $K_p$ 表示 $k$ 在该处的约化。假定最后两列的配对行列式在该处非零。任意共有向量 $F\xi=K_pF\eta$ 与两形式配对时，只有 $z,K_pz$ 的系数留下。可逆的两行两列矩阵迫使 $\xi_o=\eta_o=0$。将证明按框架指标从大到小归纳，目标是每个共有向量的 $\xi_a$ 都为零。 [Lean 源码 · 归纳起点及末坐标消去](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=183#L174)

对 $a<o$，令 $D$ 为系数向量向后移一格的线性映射，$(D\xi)_0=0$，$(D\xi)_{b+1}=\xi_b$。取任一剩余域线性形式 $m$，使其消灭 $F$ 的前 $a+1$ 列及 $K_pF$ 的前 $o$ 列。选择整阿代尔提升使剩余域的输入只在位点 $p$ 有值，并在共轭选择处取零。以 $\xi,m$ 与 $\eta,mK_p$ 分别构造 Eichler 幺幂元 $u,u'$，两边都乘任意整标量 $r$。第一边的向量只在指标 $<a+1$ 有系数，来自归纳假设。第二边只在指标 $<o$ 有系数，来自 $\eta_o=0$。因此两边都满足 Eichler 构造对向量和形式的旗条件。 [Lean 源码 · 选剩余域提升并构造两个 Eichler 元](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=206#L184) · [数学证明 · Eichler 元的简单根和](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l165-exists_mem_besselu_eq_eichlermap)

在选定的共轭方向下，两元只在 $p$ 的约化可能偏离恒等。那里它们分别是秩一修正 $I+\bar r F\xi m$ 和 $I+\bar r F\eta mK_p$，因为提升的共轭项在这些位点约化为零。由 $F\xi=K_pF\eta$，它们满足 $\bar u\,\bar k=\bar k\,\bar u'$。若 $p$ 是共轭方向，使用取逆转置并经 Gram 矩阵共轭的群自同构把此式还原到选定位点的坐标。 [Lean 源码 · 逐位点的约化连接关系](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=212#L197) · [两个共轭方向间的转换](/proof/notes?file=src%2FNew%2FFilling%2FLevelBridge.lean#l130-intgl_map_reduceaboveg)

字符相容对每个 $r$ 给出 $\psi_f(-rA/(g\varpi))=1$，其中 $A$ 是两个提升后的简单根和之差，去掉了共同因子 $r$。整环的自对偶性给出 $A/g\in\widehat{\mathcal O}$，于是 $A$ 在 $p$ 约化为零。简单根和公式在 $p$ 就给出 $mF D\xi=mK_pF D\eta$。因这对上述所有消灭相应前列的 $m$ 成立，线性代数的消去引理给出一组共有向量系数 $(\xi',\eta')$，其中 $\xi'$ 在指标 $\ge a+1$ 与 $D\xi$ 一致，$\eta'$ 在指标 $\ge o$ 与 $D\eta$ 一致。归纳假设用于 $\xi'$，得 $\xi_a=\xi'_{a+1}=0$。 [Lean 源码 · 自对偶条件给出剩余域中的线性等式](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=192#L186) · [引用引理 · 从消灭对应列的形式恢复共有向量](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean#l37-exists_mulvec_eq_of_annihilator)

归纳表明共有向量只能为零，与 $p\in A$ 给出的非零固定向量矛盾。因此行列式在 $A$ 的每个位点都约化为零。约化 $\widehat{\mathcal O}\to\prod_{p\in A}\kappa(p)$ 满射，且因行列式在每处都消失，它经过模这个行列式的商。该商的基数是广义指数，所以 $[\delta]\ge\prod_{p\in A}|\kappa(p)|\ge x$。 [Lean 源码 · 约化商的基数和指数单调性](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=178#L164)

[Lean 源码](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=212#L158)

## 类层中的整 Eichler 变换

### L227 Filling.exists_mem_classUnip

令 $X_p$ 的列是 $e_{p(b)}$，$U$ 的列在类格 $h_c\Lambda_0$ 中，且 $U$ 在 $e_a^*$ 坐标上对所有 $a\le\max_b p(b)$ 为零。令 $s$ 为整反 Hermitian 矩阵。由旗条件，$X_p^*JX_p=X_p^*JU=0$，而 $X_p$ 自身也在类格中。选整元 $\tau_0$ 满足 $\tau_0+\bar\tau_0=1$，置

$$
D=g\tau_0\,U^*JU-s,\qquad A=X_pU^*J-(U+X_pD)X_p^*J,\qquad M=I+gA .
$$

[Lean 源码 · 整列与迹一元](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=238#L227)

有 $D+D^*=gU^*JU$。展开 $M^*JM$ 时，一次项给出 $-gJX_p(D+D^*)X_p^*J$，二次项给出 $g^2JX_p(U^*JU)X_p^*J$，恰好相消，故 $M$ 酉。对第一项 $X_pU^*J$，第 $b$ 个外积的行在旗层 $p(b)$，非零列只可能在严格更高的层，因为 $U$ 的 $e_a^*$ 分量在 $a\le p(b)$ 时为零。对第二项，$X_p^*J$ 只取 $e_{p(b)}^*$ 列，而 $U+X_pD$ 的非零行全在对应的旗层以下。故 $M$ 属于 $\mathcal U(E)$。 [Lean 源码 · 展开酉等式并检查幺幂矩阵项](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=245#L237)

在类格坐标下，$X_p,U$ 都整，Gram 矩阵整且幺模，$D$ 的各项也整。因此 $M-I$ 在该坐标下被 $g$ 整除，$M$ 落在主层，得到 $M\in\mathcal U_c(g)$。若 $U^*J$ 还消灭整个框架，则 $A$ 的两项都消灭框架，因为 $X_p^*J$ 已经消灭框架，故 $M\in\mathcal U_c^0(g)$。源码结论中的 $\tau$ 取 $g\tau_0$。 [Lean 源码 · 换到类格坐标检验主同余条件](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=250#L242)

[Lean 源码](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=250#L227)

### L252 Filling.exists_eichler_classUnip

固定行 $a$，给定一条只在自由列有值的形式 $\ell$，使它在类格上取整值。$J$ 可逆，故可写成 $\ell=U^*J$。类格的 Gram 矩阵整且逆也整，因而整形式对应整格中的 $U$。自由列条件给出上一条所需的旗条件。取 $X_p=e_a$，将整反自伴量 $s$ 写成单项矩阵后应用多列 Eichler 构造。 [Lean 源码 · 以幺模 Gram 矩阵把整形式改写成整向量](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=262#L252)

对列 $j\ne e_a^*$，修正项中带配对 $h(e_a,\cdot)$ 的那项为零，因此双曲上半部只在行 $a$ 增加 $g\ell_j$。若 $\ell=0$，则 $U=0$，该构造仅在 $(e_a,e_a^*)$ 项增加 $gs$。这给出源码中的两种逐项公式。 [Lean 源码 · 检查指定行的精确矩阵项](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=263#L253)

[Lean 源码](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=263#L252)

## 分组计数与整向量的打包界

### L270 Filling.tsum_le_of_encard_range_le

以 $\phi:A\to B$ 分组，设其像的基数至多 $N$，且同组任两项满足关系 $R$。每个非空纤维的总权至多 $x$。将非负级数按纤维求和，得到至多 $N$ 个不超过 $x$ 的组权，故总权至多 $Nx$。 [Lean 源码 · 级数按纤维重新求和](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=274#L267)

### L276 Filling.tsum_le_of_colouring

对每个 $a\in A$，将其 $|\iota|$ 个 $K'$ 中的分量分别模 $K\cap K'$ 记录。相对指数非零意味着该商群有限，因此至多有 $[K':K\cap K']^{|\iota|}$ 种记录。两项的记录相同恰好意味着各分量差在 $K$ 中。用上一条分组求和即得结论。 [Lean 源码 · 用商群直积作为分组目标](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=282#L276)

### L287 Filling.encard_integral_le

将 $f(a)$ 的每个分量送入各无穷位，在 $\mathbb C^{|\iota||\Sigma_\infty|}$ 中使用分量最大范数。每个点的范数至多 $r$。若两点距离小于一，则每个差分量都是所有无穷位绝对值小于一的代数整数，因其绝对域范数若非零必是正整数，故每个差分量为零。$f$ 在 $A$ 上单射，所以不同点的距离至少一。实维数为 $2|\iota||\Sigma_\infty|$，打包界给出基数至多 $(1+2r)^{2|\iota||\Sigma_\infty|}$。 [引用引理 · 按分离距离估计球内点数](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l118-encard_le_of_separated) · [Lean 源码 · 用代数整数范数得到分离性](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=292#L284)

### L296 Filling.submoduleIndex_smul_intVectors

对整有限伊代尔 $a$，缩放后的格 $a\widehat{\mathcal O}^{\iota}$ 是矩阵 $aI$ 的列格。矩阵行列式的指数公式给出

$$
[\widehat{\mathcal O}^\iota:a\widehat{\mathcal O}^\iota]
=[\det(aI)]=[a]^{|\iota|}.
$$

[Lean 源码 · 将缩放格写成标量矩阵的列格](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=298#L296)

### L300 Filling.submoduleIndex_smul_ne_zero

伊代尔的广义指数严格为正，其 $|\iota|$ 次幂仍为正。由上一条，缩放格的指数非零。 [Lean 源码 · 标量指数严格为正](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=302#L300)

## 计数使用的指数及权重

以下的格相对指数写成 $[B:B\cap A]$，当相对指数无限时沿用源码的零值约定。 [列格与相对指数](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FGeneralisedIndex.lean#l33-submoduleindex_collattice_div)

### L305 Filling.IndexBelow

$\mathrm{IndexBelow}(j)$ 是满足 $0\le a<o$ 且 $a<j$ 的指标集，共有 $\min(j,o)$ 项。 [Lean 源码 · 截取双曲框架的指标](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=305#L305)

### L313 Filling.xRows

$xRows(Z)$ 保留 $Z$ 的前 $o$ 行和全部列。对有理框架的内积矩阵，这些行给出 $\gamma F$ 和 $X$ 的标准基向量的配对。 [Lean 源码 · 取框架矩阵的第一组行](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=314#L311)

### L318 Filling.paddedLeading

将 $Z$ 在指标 $a<j$ 的行保留，其余行改成单位矩阵的对应行，所得方阵记为 $P_j(Z)$。 [Lean 源码 · 用单位行补齐前导块](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=318#L316)

### L320 Filling.det_paddedLeading

按前 $j$ 个指标与剩余指标分块，$P_j(Z)$ 的下左块为零，下右块为单位阵。沿单位行展开行列式，只留下前 $j$ 阶主子式，因此 $\det P_j(Z)=D_j(Z)$，包括 $j=0$ 或 $j=n$ 的情形。 [Lean 源码 · 单位行补齐保持该前导子式](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=323#L320)

### L327 Filling.frameMiddle

先取 $\gamma$ 在框架列指标上的各列，再投影到 $M$ 的行。该矩阵由 $\gamma f_a$ 的中间部分组成。 [Lean 源码 · 框架像的中间坐标](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=327#L325)

### L331 Filling.latticeDisc

对 $V\subseteq X_0$，取类格在 $X_0$ 中的部分 $L_c$，再取子格 $L_c\cap V$ 的判别式。所用的度量来自 $\mathrm{classCoordX}_0(c)$ 的 Gram 等式。 [Lean 源码 · 将子格判别式用于指定类格](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=331#L329)

### L335 Filling.frameValueIndex

令 $B$ 为 $L_c\cap V$ 的有限阿代尔整列所给出的值格，映射取这些列与相对位置矩阵 $k$ 的框架 $kF$ 的配对。令 $A$ 为 $xRows(Z(k))^*$ 的整列格乘以伊代尔 $a$。取 $[B:B\cap A]$，得到框架值的相对指数。 [Lean 源码 · 两个配对值格及相对指数](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=337#L333)

### L341 Filling.xRowsIndex

以 $B$ 为 $Z(k)$ 前 $o$ 行取共轭转置后的整列格，以 $A$ 为其中前 $\min(j,o)$ 行对应的整列格。指数为 $[B:A]$，仍用同一相对指数约定。 [Lean 源码 · 前导行生成的子格指数](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=342#L339)

### L348 Filling.saturationIndex

取 $F$ 与 $kF$ 中各向同性的列。$A$ 为这些列的整跨度，$B$ 为其有限阿代尔线性跨度中所有整向量的子格。二者的相对指数给出饱和指数。 [Lean 源码 · 用整向量交线性跨度得到饱和格](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=349#L347)

### L353 Filling.pairInvariant

取链接相交且两端末坐标为零的部分，将它投影到第一份 $X_0$，记为 $V$。这两个链接分别对应 $\gamma,\gamma'$。置 $k=h_c^{-1}\gamma_fh_{c'}$，将 $L_c\cap V$ 的判别式、取 $a=1$ 的框架值指数和 $k$ 的饱和指数相乘。 [Lean 源码 · 三个因子的乘积](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=354#L351)

### L357 Filling.termElem

固定左类 $c$，将配对 $p=(c',\gamma)$ 映到其有限位相对位置 $h_c^{-1}\gamma_fh_{c'}$。 [Lean 源码 · 取配对的相对位置](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=357#L356)

### L361 Filling.minorNorm

取 $Z(\gamma)$ 前 $j$ 阶主子式绝对域范数，除以 $N^{2f(j-o)_+}$。因此只有在 $j=o+1$ 时需要除以 $N^{2f}$。 [Lean 源码 · 满框架子式的归一化](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=362#L359)

### L366 Filling.classGauge

分子取全局判别量的无穷位绝对值乘积和 $N^f\mathrm{minorNorm}(j,\gamma)$ 的较大值。分母为相对位置 $k$ 与 $k^{-1}$ 的两个 $\mathrm{xRowsIndex}$ 的乘积。 [Lean 源码 · 类项的大小量](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=367#L364)

### L371 Filling.IsNearRep

要求 $\gamma$ 是近项，并且等于其双陪集 $\mathcal U_c^0(g)\gamma\mathcal U_{c'}^0(g)$ 的所选代表。近项要求存在一个无穷位群元素 $y$，使 $y$ 与 $\gamma_\infty^{-1}y$ 在每处都位于框架盒和截断区内。 [近项定义](/proof/notes?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean#l106-fillingboxedpoints "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 双陪集代表条件](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=371#L369)

### L375 Filling.invPowWeight

给定自然数值函数 $m$，项 $p$ 的权为 $m(\mathrm{termElem}(p))^k$ 的实数倒数，再转入扩展非负实数。实数倒数在零处取零。 [Lean 源码 · 取相对位置上指标函数的负幂](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=375#L373)

### L380 Filling.termWeight

给定层 $j$、余维指标 $i$、项 $p,p'$ 及子空间 $V$，令 $O$ 为 $p$ 的框架值指数、$D$ 为 $p'$ 的饱和指数。权重为

$$
M_i^{-1}\operatorname{disc}(L_c\cap V)^{-k-1}
\bigl([\widehat{\mathcal O}:g\widehat{\mathcal O}]^{\min(j,o)}O\bigr)^{-k}D^{-k},
$$

其中 $M_i=\mathrm{countWeight}(i)$，倒数按上一条的约定解释。 [Lean 源码 · 由四个倒幂因子构成的权重](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=383#L377)

### L387 Filling.pairWeight

若 $\gamma,\gamma'$ 在同一对类与剩余矩阵之上，均为近项代表且都有层 $j$，则取上一条权重，其中 $V$ 为两项的共同链接投影，$i=k-\dim_E V$。其余配对权重为零。 [Lean 源码 · 权重的适用条件](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=389#L385)

### L393 Filling.IsLabelledTerm

项 $(c',\gamma)$ 须是层 $j$ 的近项代表。还须存在它所在的剩余矩阵 $s$，使在用所选陪集代表将 $G_q$ 写成 $G_q/\overline{\mathcal S}$ 与 $\overline{\mathcal S}$ 的集合直积时，$s$ 的后一个坐标是指定的 $t$。 [Lean 源码 · 近项、层和 Bessel 约化坐标](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=395#L391)

### L401 Filling.HasLevel.minorNorm_pos

有层 $j$ 的条件之一是前 $j$ 阶主子式非零。非零元素的域范数非零，取绝对值后严格为正，而除数 $N^{2f(j-o)_+}$ 也为正。 [Lean 源码 · 层的非零条件保证归一化子式为正](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=402#L401)

### L404 Filling.HasLevel.inv

由正常形的求逆引理，$\gamma^{-1}$ 仍满足同一层的正常形条件。由酉性，$Z(\gamma^{-1})=Z(\gamma)^*$，故每个前导子式在求逆后变为其共轭。非零性与两个子式范数所给出的判别量都保持，因而逆元也有层 $j$。 [正常形在求逆下保持](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l34-isnormalforminv) · [Lean 源码 · 子式与判别量的求逆检查](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=405#L404)

### L407 Filling.HasLevel.paddedLeading_mul_inv

用补齐矩阵的行列式公式，$\det P_j(Z(\gamma))=D_j(Z(\gamma))\ne0$。矩阵因此可逆，与其逆的乘积为单位矩阵。 [Lean 源码 · 用层的非零条件得到逆](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=408#L407)

### L413 Filling.HasLevel.exists_shared_frame_vector

设 $b\ge j$。正常形的共有向量引理允许指定右边系数在指标 $\ge j$ 的值。指定为单位列 $\mathbf e_b$ 的尾部，得到 $Fx=\gamma Fy$。逐个与框架中前 $j$ 个 $e_a$ 配对，左边为零，故 $Z(\gamma)y$ 的前 $j$ 项为零。补齐矩阵的其余行读取 $y$ 的尾部，因此 $P_j(Z(\gamma))y=\mathbf e_b$。可逆性给出 $y=P_j(Z(\gamma))^{-1}\mathbf e_b$，从而所求列组合正是共有向量。 [引用引理 · 正常形可指定共有向量的高位坐标](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l38-fillingexists_frameimage_eq_of_isnormalform) · [Lean 源码 · 识别为补齐矩阵逆的第 $b$ 列](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=418#L410)

### L425 Filling.xRows_conjTranspose_mul_eq

设列矩阵 $B$ 满足两项正交条件。第一项保证 $B$ 的 $e_a^*$ 行为零，且 $B$ 正交于 $ke_a$。第二项使用两条 $z$ 配对的公式，给出 $B$ 也正交于 $kz$。在 $h(k f_b,B)$ 中只剩 $B$ 的上半双曲坐标和中间坐标的两项。将上半项移到另一边，得到

$$
xRows(Z(k))^*(-B_{\mathrm{top}})
=(kF)_{\mathrm{mid}}^*T B_{\mathrm{mid}}.
$$

[Lean 源码 · 由正交条件拆开上半及中间坐标](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=429#L422)

## 盒分割与框架分离

### L443 Filling.frameVector_sub_eq_sum

若 $\gamma F,\gamma'F$ 除了上半双曲行外均相同，第 $b$ 列之差仅为 $e_a$ 的线性组合。把有理矩阵嵌入 $v$ 并换基，系数变为 $\Phi_v((\gamma-\gamma')_{e_a,f_b})s_{v,b}/s_{v,a}$。再左乘 $y^{-1}$，把 $e_a$ 换成 $\mathrm{frameVector}(y,a)$，于是得到所述框架差的展开。 [数学证明 · 无穷位矩阵项的缩放](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l323-fillingrattoinf_apply) · [Lean 源码 · 将差写成上半框架列的线性组合](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=447#L442)

### L453 Filling.isBoxPartition_epsilon

固定类 $c$。先证明对任意无穷位幺幂元组 $t=(t_v)_v$，存在一个有理 $u\in\mathcal U_c(g)$，使所有 $t_vu_{\infty,v}$ 的框架矩阵项绝对值至多 $b^{60o+91}$。按行指标从大到小处理这些矩阵项。对角线及以下已满足界。要调第 $(a,j)$ 项且 $a<j$，选用上一节的单行 Eichler 变换，其形式只在 $f_j$ 取值 $-Nx$，其中 $x\in E$ 待选。若 $x$ 整，这个形式在类格上整。对 $f_j=z$ 的情形，格基中有 $z$ 坐标 $1/N$ 的向量，因子 $N$ 使它的取值仍整。 [Lean 源码 · 按行处理矩阵项和检查单行形式的整性](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=467#L454)

在第 $v$ 处，右乘该 Eichler 元把 $(a,j)$ 项减去 $r_v\Phi_v(x)$，其中 $r_v=gN s_{v,j}/s_{v,a}\ne0$。其他列不动，第 $j$ 列在行 $>a$ 的项也不动，因为此前的框架矩阵是上三角幺幂矩阵。在归纳中已处理的项位于这些保持不变的位置。把希望消去的项除以 $r_v$，得到各无穷位的目标。阿代尔逼近引理取一个共同的整 $x$，各处误差至多 $(2f)^2|\Phi_v(\varpi)|$。用 $|s_{v,j}/s_{v,a}|\le1$、$g\le b^{22}$、$N\le b^{60n}$、$|\Phi_v(\varpi)|\le b$ 和 $2f\le b$，修正后的项绝对值至多 $b^{60o+91}$。 [数学证明 · 带整性约束的阿代尔逼近](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l116-exists_rat_near_of_mem_differentideal) · [Lean 源码 · 换基后是一个单项列运算](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=479#L468)

令 $\theta$ 取 $\mathcal U_c(g)$ 元素在各无穷位的框架矩阵。由于幺幂元保持框架跨度，$\theta$ 是群同态，其核为逐个固定框架向量的 $\mathcal U_c^0(g)$。记商群元素为 $q$，用 $u$ 表示它的代表。对给定 $y$，令 $I_y(q)$ 指示条件

$$
\|y_v^{-1}u_{\infty,v}f_j\|\le b^{60o+92}\,\mathrm{besselSize}(y_v)
\qquad\text{对所有 }v,j .
$$

该条件只依赖 $q$。对固定 $q$，由于范数与 Bessel 大小是连续的，$I_y(q)$ 可测。 [Lean 源码 · 商群上的指示函数及其可测性](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=491#L480)

对每个 $y_v$ 可取 $t_v\in\mathcal U$ 使 $\|t_v y_v\|\le\mathrm{besselSize}(y_v)$。应用前面的修正，取共同 $u$，将 $(t_vu_{\infty,v})f_j$ 写成有 $n$ 个系数的框架向量，所有系数都在 $b^{60o+91}$ 的界内。左乘 $(t_v y_v)^{-1}$，并用 $n\le b$ 和酉群中逆矩阵的算子范数等于正向范数，得到 $I_y(q)=1$ 的一个 $q$。另一方面，若 $I_y(q)=1$，左乘 $y_v$ 即界住了 $\theta(q)$ 的每一项。所有这些矩阵落在一个紧集内，按类幺幂群的紧集交有限引理，满足条件的 $q$ 只有有限多个。 [引用引理 · 选择实现 Bessel 大小上界的幺幂元](/proof/notes?file=src%2FNew%2FRealPlace%2FFrameNorm.lean#l38-exists_norm_le_of_besselsize_le) · [数学证明 · 框架子矩阵在紧集内只有有限种](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l332-fillingfinite_classunip_inter_compact) · [Lean 源码 · 证明指示和严格为正且有限](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=504#L496)

取 $\omega(y)=I_y(1)/\sum_q I_y(q)$。分母有限且至少为一，故 $\omega$ 可测且 $0\le\omega\le1$。只要 $\omega(y)\ne0$，就有 $I_y(1)=1$。若 $y_v$ 还满足截断，$\mathrm{besselSize}(y_v)\le b^{6n+2}$，所以该处每个框架向量的范数至多 $b^{60o+92+6n+2}\le b^{2n^2}$，最后一步用 $o\ge10^5$。在实幺幂框架固定子群及 $\mathcal H$ 的左乘下，Bessel 大小不变，且 $u_{\infty,v}f_j$ 在框架跨度中，故指示函数也不变。 [Lean 源码 · 非零支撑落在框架盒内及左不变性](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=505#L486)

对 $u_0\in\mathcal U_c(g)$，有 $I_{(u_0)_\infty y}(q)=I_y(u_0^{-1}q)$，所以分母在左移下不变。由此 $\omega((u_0)_\infty y)$ 取分子 $I_y(u_0^{-1})$。给定任何在每个 $\mathcal U_c^0(g)$ 陪集上和为一的非负权，把全群求和按商群分组，得到 $\sum_q I_y(q^{-1})/\sum_q I_y(q)=1$。至此 $\omega$ 满足盒分割的所有条件，因此选择算子选出的函数也满足这些条件。 [Lean 源码 · 按核陪集重编求和](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=495#L486)

[Lean 源码](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=505#L453)

### L507 Filling.tsum_classCutoff_eq_one

类截断是盒分割乘以 $\mathcal U_c^0(g)$ 的计数截断。对固定 $y$，令 $a(u)$ 为计数截断在 $u_\infty y$ 处的值。沿每个陪集 $\mathcal U_c^0(g)u$ 求和，计数截断的定义给出和为一。将此 $a$ 代入盒分割的加权条件，便得到整个 $\mathcal U_c(g)$ 上的类截断和为一。 [Lean 源码 · 以计数截断作为陪集权重](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=508#L507)

### L513 Filling.tsum_classCutoff_box_le

设权重支撑上的每个 $p$ 都有右类 $k_p$，共有左类 $c$ 和剩余矩阵 $s$，且 $\delta_p^{-1}\gamma_p\in\mathcal U_{k_p}(g)$。令 $F_p$ 为各无穷位上的框架 $y_v^{-1}(\gamma_p)_{\infty,v}F$，$R=b^{2n^2}$。前提保证每个分量的范数至多 $R$，所有 $F_p-F_q$ 在给定实子空间 $V$，且 $w_p\le x\beta_{k_p}((\delta_p)_\infty^{-1}y')$。 [Lean 源码 · 权重、框架和子空间的假设](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=518#L510)

先证若 $\|F_p-F_q\|<1/(NR)$，则 $F_p=F_q$。记 $\eta=\gamma_p^{-1}\gamma_q$，它落在 $(k_p,1,k_q)$ 的项集。对每个框架配对，$Z(\eta)_{ab}-Z(1)_{ab}$ 是代数整数。到无穷位并规范化后，它乘以 $s_{v,a}s_{v,b}$，成为 $F_p$ 的第 $a$ 列与 $F_q-F_p$ 的第 $b$ 列的 Hermitian 配对。$J_1$ 的算子范数为一，且 $|s_{v,a}s_{v,b}|\ge1/N$，所以各无穷位原配对的绝对值均小于 $NR/(NR)=1$。代数整数范数给出 $Z(\eta)=Z(1)$。 [引用引理 · 所有嵌入都小于一的代数整数为零](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l18-eq_zero_of_norm_%CF%86) · [Lean 源码 · 配对差的严格小于一估计](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=556#L535)

由这些配对等式，$\eta F-F$ 的 $e_a^*$ 行和 $z$ 行为零。对每个列，酉性保持其自身的 Hermitian 范数。既然 $e_a^*$ 与 $z$ 坐标已知，剩下 $X_0$ 分量的正定范数必须为零。于是框架差只可能在 $e_a$ 行。该处的有理差项是代数整数，因为相对位置的矩阵整，左右的类换基在所取行及框架列上不改变这些项。 [Lean 源码 · 用 Gram 等式与正定中间空间消去其余行](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=556#L540)

对剩下的 $e_a$ 行从大到小归纳。置 $z_v=(\gamma_p)_{\infty,v}^{-1}y_v$，由截断条件可取 $t_v\in\mathcal U$ 使 $\|t_vz_v\|\le b^{6n+2}$。将 $t_vz_v$ 施于 $F_q-F_p$。因 $t_v$ 在框架上是上三角幺幂矩阵，已消去的较大行不会贡献到第 $a$ 行，而对角项为一。由无穷位换基公式，除掉行列尺度后的原差项绝对值至多

$$
b^{6n+2}\,b^{23o}\,\|F_q-F_p\|\le R\,\|F_q-F_p\|<1 .
$$

其中逆尺度比至多 $b^{23o}$，而 $6n+2+23o\le2n^2$。再次用代数整数范数使该行差项为零。归纳完成，得到框架相同。 [Lean 源码 · 用上三角性逐行消去小差项](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=549#L540)

用 $F_p$ 分组。同一框架的两项由层上类判别引理给出 $k_p=k_q$ 及 $\gamma_p^{-1}\gamma_q\in\mathcal U_{k_p}^0(g)$。固定组代表 $p$，则 $u_q=\delta_q^{-1}\gamma_p\in\mathcal U_{k_p}(g)$，且 $q\mapsto u_q$ 单射，因为 $(k_q,\delta_q)$ 在指标集上单射。组中各项的权由 $x\beta_{k_p}((u_q)_\infty(\gamma_p)_\infty^{-1}y')$ 控制，而在整个幺幂群上这种截断的和为一。故每组权至多 $x$。 [引用引理 · 同一框架强制同类且差在框架固定子群](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l309-fillingtermsovereq_and_mem_classunip%E2%82%80) · [Lean 源码 · 单射到幺幂群并用截断归一化](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=532#L521)

若支撑非空，减去一个固定框架后，所有不同框架都在 $V$ 的半径 $2R$ 球内，且距离至少 $1/(NR)$。打包界使其数目至多 $(1+4NR^2)^{\dim_\mathbb R V}$。由 $N\le b^{60n}$、$R=b^{2n^2}$、$b\ge1000$ 和 $n\ge10^5+1$，有 $1+4NR^2\le b^{6n^2}$。将组数与每组权相乘即得总权界，空支撑时总权为零。 [Lean 源码 · 打包常数与最终幂次上界](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=534#L520)

[Lean 源码](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=556#L513)

### L558 Filling.exists_classUnip_mul_mem_boxedPoints

若每处都在截断区，类截断和等于一，故有某个 $u\in\mathcal U_c(g)$ 使 $\beta_c(u_\infty y)\ne0$。此时盒分割因子非零。Bessel 大小在实幺幂作用下不变，故 $u_\infty y$ 仍在截断区，盒分割的支撑条件又使它在每一处的框架盒内。 [Lean 源码 · 从和为一选出非零项](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=561#L558)

### L563 Filling.measurable_classCutoff

类截断的两个因子分别是可测的计数截断与可测的盒分割函数，因此乘积可测。 [Lean 源码 · 乘积的可测性](/?file=src%2FNew%2FFilling%2FBoxPartition.lean&view=source&end=564#L563)
