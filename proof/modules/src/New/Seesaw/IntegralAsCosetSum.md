# Bessel 周期的有限陪集和与分母

在有限阿代尔群中，$S$ 是作用在陪集空间上的子群，$A$ 是用于截断的紧开层，$J$ 是被积函数的层。对有限集合 $T\subset G_f/J$，覆盖重数 $\nu(t)$ 计数使 $r^{-1}t\in T$ 的 $r\in S$ 在 $S/(S\cap A)$ 中的陪集。取 $T$ 在 $S\cap A$ 下稳定，便可用倒数权重 $1/\nu(t)$ 归一化重叠次数。 [覆盖重数的定义](#l17-covermultiplicity)

## 紧截断与覆盖重数

### L17 coverMultiplicity

对陪集点 $t$，取满足 $r^{-1}t\in T$ 的所有 $r\in S$，然后取它们在 $S/(S\cap A)$ 中的像并计数。如此同一个像陪集只算一次。自然数基数在该像为无限时取零。 [Lean 源码 · 对满足条件的群元素先取像再计数](/?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean&view=source&end=17#L15)

### L19 coverMultiplicity_smul

对 $p\in S$，$r^{-1}(pt)\in T$ 等价于 $(p^{-1}r)^{-1}t\in T$。左乘 $p^{-1}$ 诱导 $S/(S\cap A)$ 上的双射，所以两边所数的集合具有相同基数，即 $\nu(pt)=\nu(t)$。 [Lean 源码 · 以 $p^{-1}$ 重排覆盖陪集](/?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean&view=source&end=21#L19)

### L26 exists_cut_coverMultiplicity_dvd

设 $J\le A\le B$，其中 $J,A$ 是紧开层。给定紧集 $D_0\subset B$，假设每个相关点 $x$ 的 $S$ 轨道都遇到 $D_0$。从 $D_0$ 在 $G_f/J$ 中的像选出一个集合 $C$，在每个相交的 $S$ 轨道上只取一个代表。令 $T=(S\cap A)C$。它在 $S\cap A$ 下稳定，代表都在 $B$ 中。它也包含于紧集 $A D_0$ 在离散空间 $G_f/J$ 的像中，因此有限。 [Lean 源码 · 选取每个轨道的代表并由紧性得到有限截断](/?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean&view=source&end=37#L23)

对 $t\in T$ 或相关点的像，由重数在 $S$ 轨道上不变，可在代表 $t_0=xJ\in C$ 处计算，其中 $x\in D_0$。写 $U=\operatorname{Stab}_S(t_0)=S\cap xJx^{-1}$ 和 $L=S\cap A$。在这个轨道上，$T$ 恰为 $Lt_0$。所以 $r^{-1}t_0\in T$ 当且仅当 $r\in UL$，其在 $S/L$ 中的像有 $[U:U\cap L]$ 个元素。此指数有限，因为 $U\subseteq xAx^{-1}$，而紧群 $xAx^{-1}$ 与开子群 $A$ 的交在其中具有有限指数。 [Lean 源码 · 将覆盖重数识别为稳定子中的相对指数](/?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean&view=source&end=47#L38)

对 $x\in D_0$，假设存在 $n$，使所有 $u\in J$ 都有 $(x u x^{-1})^{q^n}\in A$。于是每个 $z\in U$ 和它在 $U$ 内的所有共轭的 $q^n$ 次幂都在 $U\cap L$ 中。故 $z^{q^n}$ 落在 $U\cap L$ 在 $U$ 中的正规核 $H$，也就是它的所有 $U$ 共轭子群的交。$H$ 有限指数，因为它是 $U$ 在有限陪集集 $U/(U\cap L)$ 上的作用核。如果 $q\ne0$，有限群 $U/H$ 的每个元素的阶都整除 $q^n$。由 Cauchy 定理，其群阶的每个素因子都整除 $q$，所以 $\lvert U/H\rvert$ 整除某个 $q$ 的幂。又 $[U:U\cap L]\mid\lvert U/H\rvert$，得到 $\nu(t)\mid q^j$。当 $q=0$ 时，有限覆盖重数总整除 $q^1=0$。 [Lean 源码 · 通过正规核量化共轭幂条件并得到整除界](/?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean&view=source&end=51#L44)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean&view=source&end=51#L26)

### L55 measure_union_cosets

设 $J$ 可测，$\mu$ 是左不变测度，且 $T$ 是有限非空的陪集集合。陪集 $tJ$ 两两不交，且每一个的测度都等于 $\mu(J)$。有限可加性给出

$$
\mu\!\left(\bigcup_{tJ\in T}tJ\right)=|T|\mu(J).
$$

[Lean 源码 · 对各陪集分别求测度再求和](/?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean&view=source&end=59#L53)

## 用截断替换 Bessel 积分

### L67 Grading.exists_integral_eq_sum_over_cut

设 $Y$ 是带分级的酉空间，$\mathcal B$ 是其 Bessel 群，$S=\mathcal B_f$。将 $S$ 上的 Haar 测度归一，使 $L=S\cap A$ 的测度为 $1$。在 $G_f/J$ 上置 $\psi(t)=\mathbf 1_T(t)/\nu(t)$，超出 $T$ 取零。对 $\nu(t)>0$ 的 $t$，使 $r^{-1}t\in T$ 的 $r$ 构成恰好 $\nu(t)$ 个 $L$ 的左陪集。由 $T$ 在 $L$ 下的稳定性，整条陪集一起出现。由重数在 $S$ 轨道上的不变性，这些陪集上的被积值都为 $1/\nu(t)$。所以

$$
\int_S\psi(r^{-1}t)\,dr=1.
$$

在 $\nu(t)=0$ 处，题设要求原被积函数为零。 [Lean 源码 · 用覆盖重数和陪集测度验证有限截断权的积分](/?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean&view=source&end=107#L97)

为整个 Bessel 群的作用选截断函数 $\beta$。沿 $S$ 积分得到无穷权 $\alpha$，只依赖 $A$ 和 $Y$。原被积函数 $F$ 的支撑上有限权的轨道积分为一，因此 $\alpha(g_\infty)\psi(g_f)$ 给出可按阶段积分的截断权。先沿 Bessel 轨道积分，再对其余无穷参数和有限陪集积分。假设在 $t_f\in T$ 时，内层 Bessel 积分是

$$
[\mathrm K_f:J]\,a(t_\infty)b(t_f).
$$

归一化的有限 Haar 测度给每个 $J$ 陪集的质量是 $[\mathrm K_f:J]^{-1}$，所以这两个因子抵消。于是外层分成无穷积分 $\kappa=\int a\,\alpha$ 与有限和，

$$
\int F=\kappa\sum_{t\in T}\frac{b(t)}{\nu(t)} .
$$

因此 $\kappa$ 与 $J,T,b$ 无关。 [适当作用的截断函数](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l43-hascutoff_of_proper) · [商空间积分按阶段分解](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean#l41-integral_quotmeasure_stages) · [Lean 源码 · 选择无穷权并按商空间分阶段积分](/?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean&view=source&end=96#L61) · [Lean 源码 · 用归一化及覆盖恒等式完成乘积分解](/?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean&view=source&end=107#L94)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean&view=source&end=107#L67)
