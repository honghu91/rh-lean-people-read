# 用迹构造 Levi 共轭不变的平均泛函

### L23 ClassMean.conjSubst

对 $a\in\mathrm{GL}_k(W)$，把一般矩阵变量 $X$ 替换为 $\iota(a^{-1})X\iota(a)$。逐矩阵元这是线性代入，系数来自左、右矩阵元的乘积，因此可以用两矩阵的 Kronecker 形式编码。 [Lean 源码 · 共轭的多项式代入](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=24#L21)

### L26 ClassMean.map_C_mul_mul_C

令 $\lambda$ 是多项式上的线性泛函，$A,B$ 为常数矩阵。展开 $(A X B)_{ij}$ 为 $\sum_{h,l}A_{ih}X_{hl}B_{lj}$，逐项使用 $\lambda$ 的 $O$ 线性性，将两个常数提出。所得矩阵是 $A\,\lambda(X)\,B$。 [Lean 源码 · 逐矩阵元提出常数系数](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=28#L26)

### L36 ClassMean.eq_top_of_eval_monomial

设 $d$ 是 $W$ 上的 $e$ 次齐次多项式，某个取值为单位，并且 $n+e$ 不超过剩余域的基数。将待证子模沿 $\iota$ 拉回到 $W$ 上。这个拉回子模包含所有 $d(b)$ 为单位的 $n$ 次单项式求值向量。约化到剩余域后，设一个线性泛函在这些向量上为零。它对应一个 $n$ 次齐次多项式 $F$，而 $F\bar d$ 在整个剩余域的坐标空间上都为零：$\bar d$ 非零的点由假设得到 $F=0$，其余点乘积本身为零。 [Lean 源码 · 拉回子模并在剩余域取对偶](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=49#L33)

齐次多项式 $F\bar d$ 的次数为 $n+e$，满足有限域齐次零函数判据的界，故它是零多项式。因为 $\bar d$ 在某个点非零，剩余域上的多项式整环性质给出 $F=0$。因此拉回子模在剩余域上张满。对有限生成的商模应用 Nakayama 引理，得到拉回子模已经张满 $W$ 的坐标空间。特别地其标准基经 $\iota$ 后都在原子模内，所以原子模也张满。 [Lean 源码 · 齐次零函数判据及从剩余域提升张成性](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=50#L39)

[Lean 源码](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=50#L36)

### L57 ClassMean.exists_invariant_diagonal_form

设 $O$ 为特征零赋值整环，素数 $p$ 在其中不是单位。若 $|\gamma|<p^f$，把多项式系数 $\binom{|\gamma|}{\gamma}$ 逐变量分解为至多 $|\sigma|$ 个二项式系数的乘积。在每个因子中，$p$ 的指数至多为顶参数的以 $p$ 为底的整数对数，因此至多为 $f$。各因子的素于 $p$ 部分在 $O$ 内为单位。所以多项式系数作为 $O$ 的元素整除 $p^{|\sigma|f}$。定义 $q_\gamma=p^{|\sigma|f}/\binom{|\gamma|}{\gamma}$，其余次数取零。 [Lean 源码 · 分解多项式系数并估计整除](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=66#L54)

在固定次数 $d$ 上，$q_\gamma$ 与 $\prod_j\gamma_j!$ 成同一比例，因为乘上 $d!$ 即得共同系数 $p^{|\sigma|f}$ 乘 $\prod_j\gamma_j!$。对角项 $\prod_j\gamma_j!$ 是单项式的 Fock 配对，矩阵代入 $A$ 关于该配对的伴随为 $A^{\mathsf T}$。将伴随等式乘共同系数、再消去非零 $d!$，得到

$$
[X^\alpha](A\cdot X^\beta)\,q_\alpha
=q_\beta[X^\beta](A^{\mathsf T}\cdot X^\alpha).
$$

异次时两边相应的系数均为零。 [引用引理 · Fock 配对中的转置代入](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean#l209-fockpairing_linsubst) · [Lean 源码 · 清分母并使用齐次性](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=71#L67)

[Lean 源码](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=71#L57)

### L80 ClassMean.exists_mean

给定次数截断 $D$、坐标权函数 $x$ 和允许的权条件 $P$。要构造线性泛函 $\kappa$，在 Levi 共轭下不变，消去行列权不等的单项式。对允许的行权，它应在次数不超过 $D$ 时等于 $p^{k^2 f}$ 倍的单位矩阵取值，在其余次数为零。还需将它写成只取允许行权的泛函的 Levi 共轭的线性组合。 [Lean 源码 · 平均泛函的四条性质](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=85#L73)

**张量表示中的整子模。** 分次数 $d\le D$ 构造。把一般块对角矩阵 $Y$ 的每个块记为 $Y_{ij}=X_{ji}$，跨块置零。将 $Y^{\otimes d}$ 的各系数逐项作用泛函，得到从 $d$ 次多项式的对偶到张量空间矩阵的线性映射 $S$。对 $a\in\mathcal L$ 的求值泛函，$S$ 给出 $a^{\otimes d}$。由于 $\det Y$ 的次数为 $k$，在单位矩阵取值为单位，且 $d+k$ 小于剩余域大小，求值张成引理说明 $S$ 的像由这些 Levi 矩阵张成。令 $U$ 由 $S$ 的像作用在允许权的张量基向量上生成。$U$ 对所有这些矩阵稳定，因为 Levi 矩阵的乘积仍来自 Levi。它是有限自由张量模的有限生成无挠子模，故在赋值整环上为自由模。 [Lean 源码 · 由求值张成矩阵像并构造稳定子模](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=121#L88)

**取迹。** 用上一条的 $q_\alpha$ 把单项式 $X^\alpha$ 换成 $q_\alpha$ 倍的系数泛函，再取对应矩阵在 $U$ 上的迹。权对角形的伴随等式说明，对输入多项式作 Levi 共轭等价于对该张量矩阵作共轭，因此迹不变。若行权与列权不同，该矩阵只在一种权的源基向量上非零，并把它们送到另一种权，故平方为零，迹为零。若行权允许，矩阵从整个张量空间取值于 $U$。由迹的循环性，在 $U$ 上的迹等于整个张量空间中的迹。后者是 $q_\alpha$ 乘 $(\operatorname{tr}Y)^d$ 的 $X^\alpha$ 系数。只含对角变量时该系数为多项式系数，其余时为零。因此迹正好是 $p^{k^2 f}$ 倍的单位矩阵求值。 [Lean 源码 · 共轭相容、平方为零及允许权时计算迹](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=130#L109)

**写成允许权泛函的组合。** 用 $U$ 的基与对偶基展开迹。每个基向量又是 Levi 矩阵作用在允许权张量基向量上的线性组合。把这些 Levi 矩阵移到多项式一侧，产生 Levi 共轭。留下的泛函只读取相应允许权的列，因而消去不允许行权的单项式。这样得到所要求的线性组合。最后在 $0\le d\le D$ 上相加，利用代入与共轭保持次数，便得到全多项式环上的泛函。 [Lean 源码 · 按基展开迹并移出 Levi 共轭](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=136#L131) · [Lean 源码 · 对次数截断归纳](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=87#L86)

[Lean 源码](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=136#L80)
