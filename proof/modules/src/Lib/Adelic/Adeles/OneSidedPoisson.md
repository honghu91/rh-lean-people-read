# 阿代尔上的单侧 Poisson 不等式

证明在有理点的紧商上取经连续权函数平均的周期函数，再用绝对可和的 Fourier 系数恢复其点值。 [数学证明 · 紧商上的逐点 Fourier 反演](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l66-isdualfamilyfourier_inversion)

阿代尔商上使用的特征由有理点提供，其分离性来自有理点的湮灭判据。 [数学证明 · 由标量和矩阵配对得到对偶特征族](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean)

### L16 IsDualFamily.sum_le_of_fourier

设 $E$ 为全复数域。令 $G=\mathbb A_E$，有理点 $\Gamma=E$ 按对角线嵌入。取 $G$ 的体积归一化，使 $\Gamma$ 的共体积为一。商 $X=G/\Gamma$ 带概率 Haar 测度。标准的阿代尔自对偶性将 $X$ 的特征标以 $E$ 编号。设 $F\ge0$ 可积，在有限个有理点 $T$ 下半连续，且任意有限集上的 $|\widehat F(\xi)|$ 之和不超过 $S$。要证明 $\sum_{t\in T}F(t)\le S$。 [有理点的对偶特征族](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean#l30-isdualfamily_ratadeles) · [Lean 源码 · 不等式的前提和结论](/?file=src%2FLib%2FAdelic%2FAdeles%2FOneSidedPoisson.lean&view=source&end=19#L13)

取 $m<\sum_{t\in T}F(t)$。下半连续性和有限性给出零邻域 $U$，使所有 $z\in U$ 都有 $\sum_{t\in T}F(t+z)>m$。在 $X$ 上选连续函数 $0\le a\le1$，其支撑包含于 $U$ 的像且 $a(0)=1$。于是 $\int_X a>0$。定义

$$
H(x)=\int_G a(\overline{x+y})F(y)\,dy.
$$

$H$ 周期且连续，连续性由 $F$ 支配得到。 [Lean 源码 · 选择商空间上的非负截断并构造卷积](/?file=src%2FLib%2FAdelic%2FAdeles%2FOneSidedPoisson.lean&view=source&end=30#L19)

先按商空间积分计算 $H$ 的 Fourier 系数。交换积分并平移商变量后，若 Fourier 系数按逆特征标定义，则得到 $\widehat H(\xi)=\widehat a(\xi)\widehat F(-\xi)$。因为 $|\widehat a(\xi)|\le\int_X a$，任意有限个系数绝对值之和至多 $S\int_X a$。所以系数绝对可和，Fourier 反演给出 $H(0)\le S\int_X a$。 [Lean 源码 · 分解系数并用绝对可和性反演](/?file=src%2FLib%2FAdelic%2FAdeles%2FOneSidedPoisson.lean&view=source&end=40#L27)

另一方面，把 $H(0)$ 沿有理格展开，

$$
H(0)=\int_X a(\bar y)\sum_{\gamma\in\Gamma}F(y+\gamma)\,d\bar y .
$$

在 $a$ 的非零支撑上可取代表 $y\in U$。总和由非负项组成，至少是其中的平移有限和 $\sum_{t\in T}F(y+t)>m$。所以 $H(0)\ge m\int_X a$。比较两个界并消去正的 $\int_X a$，得 $m\le S$。让 $m$ 上升到所需的有限和，得到结论。 [Lean 源码 · 用商空间展开比较有限求和](/?file=src%2FLib%2FAdelic%2FAdeles%2FOneSidedPoisson.lean&view=source&end=47#L41)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FOneSidedPoisson.lean&view=source&end=47#L16)
