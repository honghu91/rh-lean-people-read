# 阿代尔加法强逼近与矩阵逼近

### L12 有限位构成无限集

每个有理素数都有至少一个延伸到数域的有限位，收缩从数域有限位满射到有理素数对应的有限位。有理素数无限，所以数域的有限位也无限。 [Lean 源码 · 沿有限位的满射传递无限性](/?file=src%2FLib%2FAdelic%2FAdeles%2FMatrixApprox.lean&view=source&end=13#L12)

### L17 idemAdele

给定由有限位组成的任意集合 $S$，取在 $S$ 的分量为 $1$、其余有限分量及无穷分量为 $0$ 的阿代尔。它是幂等元 $e_S$，乘它即投影到支撑在 $S$ 上的有限部分。 [Lean 源码 · 用有限位的幂等元组成全阿代尔](/?file=src%2FLib%2FAdelic%2FAdeles%2FMatrixApprox.lean&view=source&end=17#L15)

### L23 strong_approximation

设 $E$ 为全虚数域，$S$ 为非空的有限位集合。记 $H$ 为对角嵌入的 $E$ 与 $e_S\mathbb A_E$ 之和的闭包。若某个 $x$ 在 $H$ 外，Hausdorff 群商 $\mathbb A_E/H$ 上有连续复函数将 $x+H$ 与零点区分。拉回该函数到 $\mathbb A_E/E$，再减去其 Haar 平均，记所得为 $F$。它是以 $E$ 为周期的连续函数，其零频系数为零，且在 $e_S\mathbb A_E$ 的平移下不变。

取频率 $a\in E$ 且 $a\ne0$，设其 Fourier 系数非零。沿任意 $u\in e_S\mathbb A_E$ 作商平移，系数保持不变，同时乘上 $\psi(au)$ 或其逆，因此 $\psi(au)=1$ 对所有这类 $u$ 成立。写 $u=e_S b$，让 $b$ 遍历全阿代尔。标准加性特征的非退化性给出 $e_S a=0$。在 $S$ 中任选一位读值，数域到该局部域的嵌入单射，故 $a=0$，矛盾。所有 Fourier 系数均为零，由紧商上的 Fourier 唯一性，$F$ 恒为零。于是原拉回函数恒定，与所选分离函数矛盾，故 $H=\mathbb A_E$。 [阿代尔商上的对偶特征族和 Fourier 唯一性](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean#l30-isdualfamily_ratadeles) · [标准阿代尔加性特征的非退化性](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean#l79-eq_zero_of_forall_stdaddchar_eq_one) · [Lean 源码 · 用支撑平移消去非零频率并推出稠密性](/?file=src%2FLib%2FAdelic%2FAdeles%2FMatrixApprox.lean&view=source&end=33#L19)

### L35 denseRange_Φ

在 L23 让 $S$ 包含全部有限位。将逼近式投影到无穷部分时，$e_S$ 支撑的修正项全为零。投影连续且满射，所以数域元素在所有无穷位的对角像稠密。 [数学证明 · 加法强逼近](#l23-strong_approximation) · [Lean 源码 · 投影到无穷分量](/?file=src%2FLib%2FAdelic%2FAdeles%2FMatrixApprox.lean&view=source&end=36#L35)

### L41 denseRange_rat_matrix_add

设 $S$ 非空。先逐矩阵项应用 L23，得到 $A+e_S B$ 的矩阵族稠密，其中 $A$ 的条目属于数域 $E$，$B$ 为阿代尔矩阵。再左乘固定可逆标架的逆 $x^{-1}$。这是矩阵空间的连续线性同胚，并与标量 $e_S$ 交换。因此得到 $x^{-1}A+e_S(x^{-1}B)$ 的稠密族。$x^{-1}B$ 仍可遍历任意阿代尔矩阵，故正是所求的逼近形式。 [Lean 源码 · 将标量逼近逐项提升后乘标架逆](/?file=src%2FLib%2FAdelic%2FAdeles%2FMatrixApprox.lean&view=source&end=45#L38)
