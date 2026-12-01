# Hall 伴随、Möbius 函数与 Green 尖型性

Hall 乘法对稳定子空间与相应商空间求和。块平均固定两个对角块，再对上三角的另一块取平均。块平均与 Hall 乘法的相容性，可以把尖型性转化成类函数的乘法和内积公式。

### L19 Hall.rankInner_mul_eq_rankInner_skew

把秩 $d+n$ 的 Hall 乘积与 $F$ 取内积，按稳定子空间及商的维数拆分。因为 $f$ 只支撑在秩 $d$，只保留它所对应的秩为 $d$、$H$ 所对应的秩为 $n$ 的项。该项对秩 $d$ 的块取伴随 $\operatorname{skew}_d(f,F)$，故内积是 $\langle H,\operatorname{skew}_d(f,F)\rangle_n$。 [按块秩拆分 Hall 内积](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FInductionMean.lean#l31-hallrankinner_mul_eq_sum_skew) · [Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source&end=22#L19)

### L25 Hall.simClassOf_eq_of_dim_zero

零维向量空间与标准零维空间唯一同构，且只有一个线性自映射。这一同构把任一零维代表送到标准零映射，故共轭相似类相同。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source&end=26#L24)

### L28 Hall.mul_apply_of_dim_zero

零维算子的稳定子空间的选择只有零空间。其限制与商都是同一零维相似类，故 $(F*H)(o)=F(o)H(o)$。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source&end=29#L28)

### L33 Hall.rankInner_mul_of_isCuspidal

设 $c$ 尖型并取秩 $d>0$。对 $\langle c,F*H\rangle_d$ 按两个块的维数分组。若两维均正，来自 $c$ 的块平均为零。只有 $(d,0)$ 和 $(0,d)$ 两种分组保留。零维群平均只是函数在唯一零维类上的值，于是得到

$$
\langle c,F*H\rangle_d
=\langle c,F\rangle_d\langle 1,H\rangle_0+
\langle 1,F\rangle_0\langle c,H\rangle_d.
$$

[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source&end=37#L33)

### L39 Hall.skew_of_isCuspidal

在一个剩余秩为正的类上，用秩 $d>0$ 的 $f$ 取伴随时，要计算 $c$ 在两个正维块上的平均，由尖型性为零。在剩余秩为零时，块平均退化为原 $c$ 的值，故得到 $\langle f,c\rangle_d$。所以结果是此数乘只支撑在零维的 Hall 单位元。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source#L39)

### L41 Hall.skew_mul

设 $c$ 尖型，且 $d>0$。对 $F*H$ 展开块平均。由块平均的乘法公式，每个对角块分别出现对稳定子空间和商的乘积求和。在取秩 $d$ 内积的块上，L33 只保留由 $F$ 或 $H$ 占据全秩的两类项。第一类相加为 $\operatorname{skew}_d(c,F)*H$，第二类为 $F*\operatorname{skew}_d(c,H)$，所以得到 Leibniz 公式。 [块平均的乘法公式](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean#l260-hallblockaverage_mul) · [Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source&end=43#L41)

### L53 Hall.crapo_complementation

设 $L$ 为有限模格，函数 $\mu$ 满足每个非零下区间中的和为零，且 $\mu(\top)\ne0$。固定 $W$，在与 $W$ 交为零的元素中选极大元 $C$，令 $D=W\vee C$。若 $D\ne\top$，将证明每个 $U\nleq D$ 均有 $\mu(U)=0$。

这样的 $U$ 必有 $U\wedge D\ne0$。否则由模律，$(U\vee C)\wedge D=C\vee(U\wedge D)=C$，因而 $(U\vee C)\wedge W=C\wedge W=0$。$C$ 的极大性强迫 $U\vee C=C$，与 $U\nleq D$ 矛盾。

对 $U\nleq D$ 作下行区间的良基归纳。在 $\sum_{A\le U}\mu(A)=0$ 中，同时满足 $A\le D$ 的项正好在 $U\wedge D$ 以下，和为零。其余所有真小于 $U$ 的项由归纳为零，因此 $\mu(U)=0$。取 $U=\top$ 矛盾，所以 $D=\top$。这与 $W\wedge C=0$ 一起给出 $W$ 的补元。[Lean 源码 · 模格证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source&end=58#L53)

### L63 Hall.mu_mul_constOne

常数函数 $\mathbf1$ 在 Hall 代数中可逆，定义 $\mu$ 为其乘法逆。所以 $\mu*\mathbf1$ 是 Hall 单位元，仅在零维有支撑。 [常数函数在 Hall 代数中可逆](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean#l196-hallisunit_constone) · [Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source#L63)

### L65 Hall.sum_inverse_constOne

展开 L63 在 $g$ 的相似类上的乘积。常数函数在每个商上的值均为 $1$，所以左侧等于对所有稳定子空间上的 $\mu$ 值求和。右侧只在零维取 $1$。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source&end=66#L65)

### L71 Hall.isSemisimple_of_mu_ne_zero

在 $g$ 的稳定子空间模格上，将 $\mu(W)$ 取为 $g|_W$ 的 Möbius 函数值。对任一非零稳定子空间 $X$，L65 应用于 $g|_X$ 给出 $\sum_{W\le X}\mu(W)=0$。若 $\mu(g)\ne0$，L53 便给出每个稳定子空间在同一模格中的补元。补元也由 $g$ 保持，因而 $g$ 半单。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source&end=75#L71)

### L77 Hall.mu_apply_of_dim_zero

将 L63 评价于零维类。由 L28，左侧等于 $\mu(o)\cdot1$，右侧为 $1$，故 $\mu(o)=1$。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source&end=78#L77)

### L80 Hall.blockAverage_mulMu

在两个块上分别作 Hall 乘积求和，得到二变量的 Hall 乘法。块平均与此乘法相容，而 $\mathbf1$ 的块平均是 $\mathbf1\otimes\mathbf1$，其双因子乘法逆为 $\mu\otimes\mu$。对 L63 作块平均，再用乘法逆唯一，得到 $\operatorname{blockAverage}(\mu)(a,b)=\mu(a)\mu(b)$。

对角块为 $a,b$ 的任何上三角矩阵，若其 $\mu$ 值非零，由 L71 半单。此时稳定的一个块有稳定补空间，故该矩阵共轭于两个对角块的直和。在平均点乘 $B\mu$ 时，全部非零项里的 $B$ 值因而相同，可提出为 $B(b\oplus a)$。余下的 $\mu$ 平均就是 $\mu(a)\mu(b)$。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source&end=93#L80)

### L95 Hall.conj_mu

Hall 乘积由实数的有限计数系数组成，所以逐项共轭保持乘法。共轭 L63，且 $\mathbf1$ 和 Hall 单位元均为实值，可知 $\bar\mu$ 也是 $\mathbf1$ 的逆。逆元唯一，故 $\bar\mu=\mu$。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source&end=96#L95)

### L98 Hall.greenCuspidal_mul_constOne

记 $B_\eta$ 为对特征根求和得到的 Brauer 类函数，$C_\eta=(B_\eta\mu)*\mathbf1$，其中 $B_\eta\mu$ 为逐点乘积。对稳定子空间，特征多项式分成限制与商的乘积，所以 $B_\eta(g)$ 分成两个根和的和。将这一等式乘 $\mu$ 并对稳定子空间求和，得到

$$
B_\eta\cdot(\mu*\mathbf1)=C_\eta+\mu*B_\eta.
$$

左侧由于 L63 只可能在零维有值，而零维的根和是零，故左侧恒为零。于是 $C_\eta=-\mu*B_\eta$。再乘 $\mathbf1$ 并用 L63，得到 $C_\eta*\mathbf1=-B_\eta$。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source&end=102#L98)

### L104 Hall.greenCuspidal_eq_zero_of_dim_lt_one

维数小于 $1$ 时为零。零维特征多项式没有根，Brauer 根和为零。Hall 乘积在零维逐点相乘，故 $C_\eta$ 在该相似类上的值为零。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source&end=105#L104)

### L107 Hall.isCuspidal_greenCuspidal

由 L80 及 Brauer 根和在直和上相加，$B_\eta\mu$ 的块平均为

$$
(B_\eta\mu)(a)\mu(b)+\mu(a)(B_\eta\mu)(b).
$$

将 $C_\eta=(B_\eta\mu)*\mathbf1$ 作块平均，再用块平均与乘法相容，得到 $C_\eta(a)(\mu*\mathbf1)(b)+(\mu*\mathbf1)(a)C_\eta(b)$。若两个块维数均正，L63 使两项都为零，所以 $C_\eta$ 尖型。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean&view=source&end=109#L107)
