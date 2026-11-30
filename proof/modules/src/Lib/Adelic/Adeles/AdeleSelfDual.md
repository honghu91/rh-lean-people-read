# 阿代尔有理点与有理矩阵的对偶特征

标准加性特征在数域对角点上取一。它在有理标量和矩阵上产生紧商空间的对偶特征族，可用来在商上作 Fourier 展开。 [数学证明 · 标准加性特征的非退化性和有理点的湮灭性质](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean)

### L17 ψf_half

在 CM 域中，$\psi_f(\bar x)=\psi_f(x)$。因此

$$
\psi_f((x+\bar x)/2)=\psi_f(x/2)\psi_f(\overline{x/2})
=\psi_f(x/2)^2=\psi_f(x).
$$

这允许在有限部分用自伴平均替代原元素。 [Lean 源码 · 将加性特征展开并用共轭不变性](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean&view=source&end=18#L17)

### L20 stdAddChar_half

在无穷位，对 $x_v$ 取 $(x_v+\bar x_v)/2$ 保持实部，所以无穷特征不变。有限部分由 L17 保持，故全阿代尔特征也保持。 [Lean 源码 · 分别对无穷位实部与有限特征取平均](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean&view=source&end=22#L20)

### L30 isDualFamily_ratAdeles

对 $a\in E$ 令 $\chi_a(x)=\psi(ax)$。特征连续、取单位模，且在 $x$ 与 $a$ 的加法中分别乘法相容。因为 $\psi$ 在数域对角线上平凡，$x$ 平移一个有理点不会改变 $\chi_a(x)$，所以它在 $\mathbb A_E/E$ 上定义连续特征。若 $\chi_a$ 对全部 $x$ 都为一，标准特征的非退化性迫使 $a=0$。若某个 $x$ 使全部 $\chi_a(x)=1$，则有理点的湮灭判据给出 $x\in E$。因此该族在商上分离点，并满足对偶族的条件。 [数学说明 · 紧商的对偶族条件](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l19-isdualfamily) · [Lean 源码 · 将标量湮灭性质装入对偶族](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean&view=source&end=33#L26)

### L35 isDualFamily_ratMatrices

对 $X\in M_{m,n}(\mathbb A_E)$ 和 $A\in M_{n,m}(E)$，令 $\chi_A(X)=\psi(\operatorname{tr}(AX))$。迹配对双线性，所以得到连续单位模特征。当 $X$ 被一个有理矩阵平移时，迹的变化属于 $E$，故特征在矩阵商上定义。

迹展开为 $\sum_{i,j}A_{ij}X_{ji}$。若某个 $X$ 被所有有理 $A$ 湮灭，取只有 $A_{ij}=b\in E$ 的测试矩阵，得到 $\psi(bX_{ji})=1$ 对每个 $b$ 成立。标量湮灭判据表明每个 $X_{ji}$ 都是对角有理点。反向若某个 $A$ 使 $\chi_A$ 处处为一，取只有 $X_{ji}=u$ 的测试矩阵并让 $u$ 遍历全阿代尔，标量非退化性给出 $A_{ij}=0$。逐项成立即得 $A=0$，所以矩阵也构成同样的对偶族。 [Lean 源码 · 用单项测试矩阵将湮灭和非退化都约化到标量](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean&view=source&end=40#L35)
