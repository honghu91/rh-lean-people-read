# 对角数域与矩阵点的阿代尔对偶性

标准加性特征在数域的对角像上取一。以下对偶性结论取 $E$ 为全虚数域，并为每个无穷位选定一个复嵌入。数域元素与数域矩阵分别给出相应紧商的对偶特征族。 [标准阿代尔加性特征的性质](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean)

### L17 ψf_half

在 CM 域中，$\psi_f(\bar x)=\psi_f(x)$。因此

$$
\psi_f((x+\bar x)/2)=\psi_f(x/2)\psi_f(\overline{x/2})
=\psi_f(x/2)^2=\psi_f(x).
$$

这允许在有限部分用自伴平均替代原元素。 [Lean 源码 · 将加性特征展开并用共轭不变性](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean&view=source&end=18#L17)

### L20 stdAddChar_half

在具有选定复嵌入的 CM 域上，无穷位每个分量取 $(x_v+\bar x_v)/2$ 保持实部，所以无穷特征不变。有限部分由 L17 保持，故全阿代尔特征也保持。 [Lean 源码 · 分别对无穷位实部与有限特征取平均](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean&view=source&end=22#L20)

### L30 isDualFamily_ratAdeles

对 $a\in E$ 令 $\chi_a(x)=\psi(ax)$。特征连续、取单位模，且对 $x$ 与 $a$ 的加法分别乘法相容。因为 $\psi$ 在数域对角像上平凡，$x$ 加一个对角点不会改变 $\chi_a(x)$，所以它在 $\mathbb A_E/E$ 上定义连续特征。若 $\chi_a$ 对全部 $x$ 都为一，标准特征的非退化性和对角嵌入的单射性迫使 $a=0$。若某个 $x$ 对每个 $a$ 满足 $\chi_a(x)=1$，则对角像的湮灭判据给出 $x\in E$。因此该族在商上分离点，并满足对偶族的条件。 [标准加性特征的非退化性](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean#l79-eq_zero_of_forall_stdaddchar_eq_one) · [数域对角像的湮灭判据](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean#l74-mem_ratadeles_of_psi) · [紧商的对偶特征族条件](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l19-isdualfamily) · [Lean 源码 · 将标量湮灭性质装入对偶族](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean&view=source&end=33#L26)

### L35 isDualFamily_ratMatrices

对 $X\in M_{m,n}(\mathbb A_E)$ 和 $A\in M_{n,m}(E)$，令 $\chi_A(X)=\psi(\operatorname{tr}(AX))$。迹配对双线性，故特征在两变量的加法下分别乘法相容。标准特征连续且取单位模。当 $X$ 加上一个来自数域的矩阵时，迹的变化属于 $E$，故特征在矩阵商上定义。

迹展开为 $\sum_{i,j}A_{ij}X_{ji}$。若某个 $X$ 被所有来自数域的 $A$ 湮灭，取只有 $A_{ij}=b\in E$ 的测试矩阵，得到 $\psi(bX_{ji})=1$ 对每个 $b$ 成立。标量湮灭判据表明每个 $X_{ji}$ 都属于数域的对角像。若某个 $A$ 使 $\chi_A$ 处处为一，取只有 $X_{ji}=u$ 的测试矩阵并让 $u$ 遍历全阿代尔，标量非退化性给出 $A_{ij}=0$。逐项应用得 $A=0$，所以矩阵情形也满足对偶族条件。 [标量情形的对偶性](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean#l30-isdualfamily_ratadeles) · [Lean 源码 · 用单项测试矩阵将湮灭和非退化都约化到标量](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean&view=source&end=40#L35)
