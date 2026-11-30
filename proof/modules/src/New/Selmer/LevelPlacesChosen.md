# Galois 表示所用的选定位点与一维角色

### L17 CM 域的固定嵌入

数据域 $E$ 已构造为指定导子的圆分域的子域。把该嵌入与圆分域到代数闭包 $\Omega$ 的包含复合，固定一个 $E\hookrightarrow\Omega$，并据此给出所需的代数结构。[Lean 源码 · 实例](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source&end=18#L16)

### L20 Data.algebraMap_mem_cycloField

L17 的映射因子经过导子为 $\mathrm{cycloConductor}$ 的圆分子域，所以任意 $x\in E$ 的像都在该子域内。[Lean 源码 · 证明](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source&end=21#L20)

### L25 AbsGal

绝对 Galois 群取 $\Omega$ 上固定 $E$ 的域自同构群，使用 L17 选定的嵌入。[Lean 源码 · 定义](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source&end=25#L23)

### L28 placesAboveG

取满足底下的素理想包含 $g_0$ 或 $g_1$ 的全部有限位。这正是位于两颗所选有理素数之上的位点集。[Lean 源码 · 定义](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source&end=28#L27)

### L32 badPlaces

定义坏位点为包含非零整数 $\ell g_0g_1N$ 的有限位。一个非零主理想仅有有限多素理想因子，所以这一族可作为有限集使用。[Lean 源码 · 定义](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source&end=32#L30)

### L34 placesDividing_union_subset_badPlaces

若某位点除 $\ell$，相应素理想包含 $\ell$，故也包含 $\ell g_0g_1N$。若位点位于 $g_0$ 或 $g_1$ 之上，使用相应因子作同一推导。因此两类位点的并包含在 L32 中。[Lean 源码 · 证明](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source&end=36#L34)

### L40 star_mem_placesAboveG

复共轭固定有理整数 $g_0,g_1$。共轭素理想包含其中一个整数当且仅当原素理想也包含，得到位点条件的不变性。[Lean 源码 · 证明](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source&end=41#L40)

### L44 norm_natCast_le_norm_sub_of_pow_eq_one

若 $x^N=y^N=1$ 且 $x\ne y$，要证 $\|N\|_\ell\le\|x-y\|_\ell$。当 $N=0$，左侧为零。设 $N>0$，两根都是单位，再令 $u=x/y$，则 $\|x-y\|_\ell=\|u-1\|_\ell$。反设 $\|u-1\|_\ell<\|N\|_\ell$。在

$$
\frac{u^N-1}{u-1}
=N+\sum_{i=2}^N\binom Ni (u-1)^{i-1}
$$

中，每个高次项的范数严格小于 $\|N\|_\ell$，因为二项式系数整且 $\|N\|_\ell\le1$。由超度量性，此和不能为零，但 $u^N=1$ 且 $u\ne1$ 使左侧为零，矛盾。[Lean 源码 · 局部赋值引理](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source&end=46#L43)

### L48 continuous_cycInv

圆分特征标连续且取值于单位群。单位群上取逆和忘掉单位结构的底层映射均连续，故逆圆分特征标连续。[Lean 源码 · 证明](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source#L48)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source&end=49#L48)

### L51 cycInv_eq_of_isFrob

在剩余特征与 $\ell$ 不同的位点，按源码的 Frobenius 约定，圆分特征标在该 Frobenius 上取剩余域阶的倒数。将 Frobenius 的圆分公式沿本地嵌入映到系数域后取逆，便得到 $\mathrm{cycInv}(\operatorname{Frob}_w)=q_w$。[Lean 源码 · 证明](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source&end=53#L51)

### L59 Data.TameChar.invAvatar

取驯字符 $\vartheta$ 的逆，它仍为权零字符。以两个参数都为零构造其代数 Hecke 角色，再取 $\ell$ 进化身，将单位群系数视为 $p$ 进系数域中的元素。[Lean 源码 · 定义](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source&end=60#L57)

### L64 avatar_conjGal_mul

假设 $a$ 带有给定权和驯分量，令 $\mu$ 为 $\mathrm{bc}(a)\upsilon^{-k}|\cdot|^{j-k/2}$ 的 $\ell$ 进化身。先在去掉 $\ell$、驯支撑及其共轭后的 Frobenius 元上验证。共轭 Galois 元对应共轭位点。将两个 Frobenius 化身值写成代数 Hecke 角色在各自均匀化元上的值，基础角色 $a$ 的两项用其共轭关系合并。再代入 $\upsilon$ 在共轭均匀化元上的乘积和绝对值扭转，得到 $\mu(g^c)\mu(g)=\mathrm{cyc}(g)^{2j-k}$。这里把剩余域阶与圆分值互换时用 L51。等式两边连续且 Frobenius 检验集稠密，故等式对全部 Galois 元成立。[Lean 源码 · Frobenius 计算与稠密延拓](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source&end=73#L62)

### L78 isLabelledAt_avatar

设 $w$ 分裂，并且 $a$ 的驯分量在共轭位点平凡。对带驯指数 $a_0$ 的惯性元素 $s$，以局部单位 $u$ 表示其 Artin 像。一维角色的局部相容性将化身在 $s$ 上的作用写成底域驯字符的值 $\psi_w(\bar u)$，共轭位点及非分歧因子在单位上没有贡献。由驯指数与字符命名的关系，该值等于 $T(x_{\psi_w})^{a_0}$。因此标签 $X-x_{\psi_w}$ 所给的一维多项式零化相应惯性作用，得到 $\mathrm{IsLabelledAt}$。[驯指数的命名公式](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTameExponent.lean#l36-istameexponentpow_apply_charname) · [Lean 源码 · 局部相容性](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source&end=84#L75)

### L86 isChosen_chosenPlace

若 $L$ 是该数据与 $\vartheta$ 的联合位点族，其 chosen 分量按定义来自数据选择的位点。因此它位于 $g_0,g_1$ 之一的上方。驯支撑 $Q$ 与这些位点不交，故 $\vartheta$ 在该位点的驯分量等于 $1$。[Lean 源码 · 证明](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source&end=89#L86)
