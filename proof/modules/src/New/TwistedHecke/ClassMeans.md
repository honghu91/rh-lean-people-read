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

设 $O$ 是特征零的赋值整环，素数 $p$ 在其中不是单位。若 $|\gamma|<p^f$，将多项式系数 $\binom{|\gamma|}{\gamma}$ 逐变量写成至多 $|\sigma|$ 个二项式系数的乘积。每个因子中 $p$ 的指数至多为顶参数的以 $p$ 为底的整数对数，因此至多为 $f$。因子的素于 $p$ 部分在 $O$ 中是单位，故多项式系数在 $O$ 中整除 $p^{|\sigma|f}$。取 $q_\gamma=p^{|\sigma|f}/\binom{|\gamma|}{\gamma}$，在界外的次数取零。 [Lean 源码 · 分解多项式系数并估计整除](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=66#L54)

在满足截断的固定次数 $d$ 上，有 $d!q_\gamma=p^{|\sigma|f}\prod_j\gamma_j!$。对角项 $\prod_j\gamma_j!$ 给单项式的 Fock 配对，线性代入 $A$ 关于此配对的伴随是 $A^{\mathsf T}$。将伴随式乘 $p^{|\sigma|f}$，再消去非零 $d!$，得到

$$
[X^\alpha](A\cdot X^\beta)\,q_\alpha
=q_\beta[X^\beta](A^{\mathsf T}\cdot X^\alpha).
$$

次数不合时两边相应系数都为零。若次数相同但越过截断，则两个对角权都为零，等式也成立。 [引用引理 · Fock 配对中的转置代入](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean#l209-fockpairing_linsubst) · [Lean 源码 · 清分母并使用齐次性](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=71#L67)

[Lean 源码](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=71#L57)

### L80 ClassMean.exists_mean

设 $O$ 为特征零的赋值整环，素数 $p$ 在其中不是单位，$W$ 是局部环。给定截断 $D<p^f$，且 $D+k<|\kappa_W|$，这里 $\kappa_W$ 是剩余域。给定坐标权 $x$ 及允许权条件 $P$，要构造线性泛函 $\kappa$。它在 Levi 共轭下不变，消去行列权不等的单项式。对允许行权的单项式，次数不超过 $D$ 时给 $p^{k^2 f}$ 倍的单位矩阵求值，更高次数给零。它还须属于只保留允许行权的泛函的 Levi 共轭所张成的子模。 [Lean 源码 · 平均泛函的四条性质](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=85#L73)

**张量表示中的整子模。** 逐个次数 $d\le D$ 构造。令 $Y$ 是分块一般矩阵，块内 $Y_{ij}=X_{ji}$，跨块为零。将 $d$ 次多项式上的泛函逐项作用于 $Y^{\otimes d}$，得线性映射 $S$，对 Levi 元 $a\in\mathcal L$ 的求值泛函输出 $a^{\otimes d}$。对行列式多项式应用求值张成引理，因为 $\det Y$ 次数为 $k$，在单位矩阵取单位值，而 $d+k$ 小于剩余域基数。任一行列式取单位值的块矩阵都属于 Levi，故 $S$ 的像由这些张量矩阵张成。设 $U$ 由 $S$ 的像作用在允许权的张量基向量上生成。Levi 矩阵乘积仍在 Levi，故 $U$ 稳定。它是有限自由张量模的有限生成无挠子模，故在赋值整环上自由。 [在行列式为单位的点上求值张成](/proof/notes?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean#l36-classmeaneq_top_of_eval_monomial) · [Lean 源码 · 由求值张成矩阵像并构造稳定子模](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=121#L88)

**取迹。** 将 $X^\alpha$ 送到 $q_\alpha$ 倍的系数泛函，再经 $S$ 得张量算子，取在 $U$ 上的迹。对角形的伴随公式把多项式的 Levi 共轭送为张量算子的共轭，故迹不变。若行列权不同，算子只在某一种权的源基向量上有值，且将它们送到另一种权，故平方为零，迹为零。若行权允许，张量算子在允许权之外的源基向量上为零，其余源基向量的像按定义落在 $U$。迹的循环性将其在 $U$ 上的迹等同于整个张量空间中的迹。后者是 $q_\alpha$ 乘 $(\operatorname{tr}Y)^d$ 的 $X^\alpha$ 系数。该系数对纯对角单项式是多项式系数，否则为零，故迹等于 $p^{k^2 f}$ 倍的单位矩阵求值。 [对角形的伴随公式](/proof/notes?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean#l57-classmeanexists_invariant_diagonal_form) · [Lean 源码 · 共轭相容、平方为零及允许权时计算迹](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=130#L109)

**写成允许权泛函的组合。** 用 $U$ 的基与对偶基展开迹。每个基向量又是 Levi 矩阵作用在允许权张量基向量上的线性组合。把这些 Levi 矩阵移到多项式一侧，产生 Levi 共轭。留下的泛函只读取相应允许权的列，因而消去不允许行权的单项式。这样得到所要求的线性组合。最后在 $0\le d\le D$ 上相加，利用代入与共轭保持次数，便得到全多项式环上的泛函。 [Lean 源码 · 按基展开迹并移出 Levi 共轭](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=136#L131) · [Lean 源码 · 对次数截断归纳](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=87#L86)

[Lean 源码](/?file=src%2FNew%2FTwistedHecke%2FClassMeans.lean&view=source&end=136#L80)
