# 系数环、模长与稳定格

### L22 card_eq_pow_length

设 $R$ 为 $\ell$ 进整数环，$X$ 为有限长 $R$ 模，$k_R$ 为剩余域。由 `length_ne_top_iff` 对有限模长的归纳描述进行归纳。零模有一个元素且模长为零。归纳步取 $N\subset X$，其中 $X/N$ 简单，$N$ 已满足公式。由 `isSimpleModule_iff_quot_maximal`，$X/N$ 同构于 $R/\mathfrak m$，其中 $\mathfrak m$ 是 $R$ 的唯一极大理想。短正合列给 $\operatorname{length}_R X=\operatorname{length}_R N+1$，而 `Submodule.card_eq_card_quotient_mul_card` 给 $|X|=|k_R|\,|N|$。代入归纳假设即得。 [这里所用的局部整数环条件](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean#l32-padicintegerring) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source&end=28#L22)

### L30 length_le_of_card_dvd_or_le

剩余域 $k_R$ 有限，因为其极大理想非零而 $R$ 的非零理想商有限，且 $q=|k_R|>1$。若 $Y$ 无限，则 $\operatorname{length}_R Y=\infty$，否则由有限模长和 `card_eq_pow_length` 会得到正的自然数基数，和无限类型的 `Nat.card` 为零矛盾。故只需考虑有限 $Y$，此时 $|Y|>0$。整除分支中 $|X|\mid |Y|$ 迫使 $|X|>0$，故 $X$ 有限，且 $|X|\le |Y|$。另一分支已给出 $X$ 有限和此不等式。两有限模均有有限模长，把此不等式写成 $q^{\operatorname{length}_R X}\le q^{\operatorname{length}_R Y}$，再由 $q>1$ 比较指数。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source&end=35#L30)

### L38 CoeffRing

对有限 Galois 中间域 $\mathbb Q_\ell\subset K\subset\overline{\mathbb Q}_\ell$，取 $\overline{\mathbb Q}_\ell$ 的赋值整数环与 $K$ 的交，得到 $K$ 中范数至多 $1$ 的元素。赋值整数环含 $\mathbb Z_\ell$，因为 $\mathbb Q_\ell$ 到 $\overline{\mathbb Q}_\ell$ 的嵌入由 `norm_algebraMap'` 保范数。因此可在 $\mathbb Z_\ell$ 子代数中取交。让 $K$ 遍历这些中间域，所得的值域就是系数环的集合。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source&end=40#L38)

### L44 类型类实例 L44

$\mathbb Z_\ell$ 在 $\mathbb Q_\ell$ 上的标量作用是忠实的，$\mathbb Q_\ell$ 在 $\overline{\mathbb Q}_\ell$ 上的标量作用亦忠实。由 `FaithfulSMul.trans`，兼容的复合标量作用仍忠实。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source#L44)

### L46 CoeffRing.norm_le_one

按 `CoeffRing` 的定义，$x$ 的底层元素属于赋值整数环，该条件即 $\|x\|\le1$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source#L46)

### L48 类型类实例 L48

取定义 $O$ 的有限 Galois 中间域 $K$。由 `IsIntegralClosure.finite`，$\mathbb Z_\ell$ 在 $K$ 中的整闭包 $C$ 是有限 $\mathbb Z_\ell$ 模，其在 $\overline{\mathbb Q}_\ell$ 中的线性像有限生成。若 $x\in O$，则 $x\in K$，且 $\|x\|\le1$。它在 $\mathbb Q_\ell$ 上的最小多项式首一，`spectralValue_le_one_iff` 给出所有系数的范数至多 $1$，故系数都来自 $\mathbb Z_\ell$。把系数提升到 $\mathbb Z_\ell$ 后，首一性保留，且 `Polynomial.int_eval₂_eq` 给出该多项式仍在 $x$ 处为零。因此 $x$ 整于 $\mathbb Z_\ell$，属于 $C$ 的像。$\mathbb Z_\ell$ 是 Noether 环，故其中的子模 $O$ 也有限生成。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source&end=52#L48)

### L54 CoeffRing.dvd_iff_norm_le

若 $y=xc$ 且 $c\in O$，则 $\|y\|=\|x\|\|c\|\le\|x\|$。反过来，假设 $\|y\|\le\|x\|$。若 $x=0$，则 $y=0$，整除成立。若 $x\ne0$，则商 $c=y/x$ 属于定义 $O$ 的域 $K$，且 $\|c\|\le1$，所以 $c\in O$ 且 $y=xc$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source&end=56#L54)

### L58 类型类实例 L58

由 `Module.Finite`，$O$ 是 Noether 环。`CoeffRing.dvd_iff_norm_le` 与范数的全序给出任意两元素的整除可比性，故 $O$ 为赋值环。其极大理想躺在 $\mathbb Z_\ell$ 的非零极大理想之上，故由 `Ideal.ne_bot_of_liesOver_of_ne_bot` 也是非零的。于是 $O$ 是离散赋值环。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source&end=60#L58)

### L62 CoeffRing.exists_mem_of_mem_adjoin

对有限集 $s\subset\overline{\mathbb Q}_\ell$，取 $\mathbb Q_\ell(s)$ 的有限 Galois 正规闭包 $K$，并令 $O$ 为对应的系数环。由 `le_normalClosure`，$\mathbb Q_\ell(s)\subseteq K$，故其中所有范数至多 $1$ 的元素都属于 $O$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source&end=63#L62)

### L65 类型类实例 L65

把 $\mathbb Z_\ell$ 识别为 $\mathbb Q_\ell$ 的闭单位球子环 `PadicInt.subring`。$\mathbb Q_\ell$ 对 $\overline{\mathbb Q}_\ell$ 的连续标量作用限制到该子环，便给出所需连续作用。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source#L65)

### L67 类型类实例 L67

$O$ 是 $\mathbb Z_\ell$ 上的有限模，且 $\mathbb Z_\ell$ 紧致。用有限生成元从有限次幂 $\mathbb Z_\ell^m$ 连续满射到 $O$，由紧致性的连续像性质得结论，Lean 直接使用 `Module.Finite.compactSpace`。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source#L67)

### L69 类型类实例 L69

有限 Galois 中间域按包含关系有向，两域的合成域是共同上界。把 $K$ 映到 $K\cap\{x:\|x\|\le1\}$ 是单调的，故该映射的值域，即所有系数环，按包含关系有向。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source&end=70#L69)

### L72 CoeffRing.eventually_mem

用 `CoeffRing.exists_mem_of_mem_adjoin` 处理单点集 $\{x\}$。由于 $x\in\mathbb Q_\ell(x)$ 且 $\|x\|\le1$，得到某个 $O_0$ 使 $x\in O_0$。对所有 $O\supseteq O_0$ 仍有 $x\in O$，所以该条件在 `atTop` 滤子中最终成立。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source&end=73#L72)

### L80 IsLatticeIn

对 $r:G\to\mathrm{GL}_n(\overline{\mathbb Q}_\ell)$ 与 $u:G\to\operatorname{Mat}_n(O)$，用一个可逆矩阵 $P$ 及一组逐元素等式定义 `IsLatticeIn`。对每个 $g\in G$，$P^{-1}r(g)P$ 的底层矩阵等于 $u(g)$ 沿 $O\hookrightarrow\overline{\mathbb Q}_\ell$ 逐项嵌入所得的矩阵。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source#L80)

### L82 IsLatticeIn.charpoly_eq_map

从 `IsLatticeIn` 取同一共轭矩阵 $P$。共轭保持特征多项式，所以 $r(g)$ 与逐项嵌入的 $u(g)$ 有相同的特征多项式。由 `Matrix.charpoly_map`，后一多项式正是 $u(g)$ 的特征多项式沿 $O\hookrightarrow\overline{\mathbb Q}_\ell$ 映系数所得。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source&end=84#L82)

### L88 eventually_exists_isLatticeIn

设 $G$ 为紧拓扑群，$r$ 为连续表示。写 $K=\overline{\mathbb Q}_\ell$，取线性泛函的紧参数族 $f_{i,g}(v)=(r(g)v)_i$，其中 $i$ 取有限个行指标，$g\in G$。对每个 $v$，泛函值随参数连续。取 $g=1$ 就得到全部标准坐标，故它们分离向量。由 Auerbach 引理，取基 $z_j$，使其坐标泛函为族中的 $f_{i_k,g_k}$，且所有 $|f_{i,g}(z_j)|\le1$。令 $P$ 的行为这些坐标泛函，逆矩阵的列为 $z_j$。于是共轭表示 $s(g)=Pr(g)P^{-1}$ 的第 $(k,j)$ 项为 $f_{i_k,g_kg}(z_j)$，范数至多 $1$，且随 $g$ 连续。 [从紧泛函族选取 Auerbach 基](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean#l19-exists_auerbach)

对每个矩阵位置 $p$，从该项的紧值域取一可数稠密子集 $D_p$。固定 $\mathbb Q_\ell(D_p)$ 的 Galois 自同构连续，故也固定 $D_p$ 的闭包。应用 `fixedField_fixingSubgroup`，每个 $s(g)_p$ 属于 $\mathbb Q_\ell(D_p)$，再由 `exists_finset_of_mem_adjoin` 属于某个 $\mathbb Q_\ell(S_p)$，其中 $S_p\subseteq D_p$ 有限。由 `CoeffRing.exists_mem_of_mem_adjoin`，每一有限 $S$ 有一个共同容纳 $\mathbb Q_\ell(S)$ 中范数至多 $1$ 元素的系数环 $O_S$。对选择 $m=(S_p)_p$ 令
$$
Z_m=\{g\in G:\ \forall p,\ s(g)_p\in O_{S_p}\}.
$$
这些集合闭，因为各 $O_{S_p}$ 紧致且环境域 Hausdorff。选择 $m$ 只有可数多个，且相应 $Z_m$ 覆盖 $G$。紧群上的 Baire 定理 `nonempty_interior_of_iUnion_of_closed` 给出一个有非空内部的 $Z_m$。再由紧性与 `compact_covered_by_mul_left_translates`，有有限集 $T\subseteq G$，使每个 $x\in G$ 都有某个 $g\in T$ 满足 $gx\in Z_m$。

当 $O'$ 足够大时，它包含上述有限个 $O_{S_p}$，并由 `CoeffRing.eventually_mem` 同时包含所有 $g\in T$ 的 $s(g^{-1})$ 的矩阵项。对任意 $x$ 取上面的 $g$，恒等式 $s(x)=s(g^{-1})s(gx)$ 表明 $s(x)$ 的所有项均在 $O'$。把这些项读作 $O'$ 中的元素定义 $u(x)$，矩阵嵌入的单射性传递 $s$ 的单位元与乘法等式，故 $u$ 是幺半群同态。取 `IsLatticeIn` 的见证为 $P^{-1}$，即完成对所有充分大 $O'$ 的证明。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source&end=110#L88)
