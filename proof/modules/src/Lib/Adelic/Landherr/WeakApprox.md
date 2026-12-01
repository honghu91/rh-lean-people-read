# 酉群的 Cayley 变换与弱逼近

设 $E$ 为带 CM 型的数域，$V$ 为 Hermitian 矩阵 $J$ 和阿代尔标架 $X$ 给出的酉空间。用 $A^*$ 表示共轭转置，$A_{\mathbb A}$ 表示有理矩阵的阿代尔像。酉群元素 $g$ 在标架内写成矩阵 $g_0$，在 $J$ 的原坐标中写成 $Xg_0X^{-1}$。 [标架的换坐标映射](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l278-spacetoratcoords)

### L14 Space.类型类实例 L14

选 $z\in E$ 使 $z\ne\bar z$。对每个自然数 $n$，数 $n+z$ 非零，且 $c_n=(n+\bar z)/(n+z)$ 满足 $\bar c_nc_n=1$。若 $c_n=c_m$，交叉相乘得 $(n-m)(z-\bar z)=0$，所以 $n=m$。因此范数为 $1$ 的点组成无限群。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FLandherr%2FWeakApprox.lean&view=source&end=15#L14)

### L19 Space.cayleyMap

取 $c\in E$ 满足 $c\bar c=1$，以及任意有理矩阵 $A$。令

$$
N=(c1-A^*)J,\qquad Q=N+\frac c2(A^*JA-J),
\qquad B=c^{-1}1-A.
$$

设 $D=Q^{-1}$，采用 $Q$ 奇异时 $D=0$ 的约定。Cayley 公式所得矩阵是 $M=A+B(1-DN)=c^{-1}1-BDN$。为核对它保持 $J$，注意 $B^*J=N$ 且

$$
B^*JB=cQ^*+c^{-1}Q.
$$

展开得

$$
M^*JM-J=N^*\bigl(-cD-c^{-1}D^*+D^*(cQ^*+c^{-1}Q)D\bigr)N .
$$

若 $Q$ 可逆，括号中各项用 $QD=DQ=1$ 相消。若 $Q$ 奇异，$D=0$ 也给出零。由 $J$ 可逆及 $M^*JM=J$，$M$ 可逆，故 $M$ 是 $J$ 的有理酉群元素。将它嵌入阿代尔群即定义所需的 Cayley 映射。 [有理 Gram 矩阵可逆](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceGram.lean#l37-spaceisunit_j) · [有理酉群在标架内的嵌入](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l282-spaceratembed)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FLandherr%2FWeakApprox.lean&view=source&end=24#L19)

### L26 Space.eventually_tendsto_cayleyMap

设 $g$ 为阿代尔酉群元素，$\Gamma=Xg_0X^{-1}$ 是其 $J$ 坐标。取到赋范域 $K$ 的连续环同态 $f:\mathbb A_E\to K$，以及 $e\in\mathbb A_E$，满足 $f(e)=f(\bar e)=0$。设 $\iota=f|_E$。考虑有理矩阵 $A$ 和阿代尔矩阵 $C$，沿着 $A_{\mathbb A}+eC\to\Gamma$ 的邻域滤子。由于 $f$ 连续且消去两种修正，相应矩阵对 $(\iota(A),\iota(A^*))$ 趋于 $(f(\Gamma),f(\Gamma^*))$。这里将两份矩阵分别映射，无需让 $f$ 与共轭交换。

在极限处，$\Gamma^*J_{\mathbb A}\Gamma=J_{\mathbb A}$ 给出 $Q=N$，其经 $f$ 后的值为 $(\iota(c)1-f(\Gamma^*))\iota(J)$。若 $\iota(c)$ 不是 $f(\Gamma^*)$ 的特征值，该极限矩阵可逆。例外只有有限个 $c$，因为特征多项式的根集有限，且域嵌入 $\iota$ 单射。对其余 $c$，映射后的行列式趋于非零值，因此原矩阵 $Q$ 最终也可逆，取逆与 $\iota$ 相容。由矩阵逆的连续性，Cayley 公式中的 $1-DN$ 经映射后趋于零。于是 $f(M_{\mathbb A})\to f(\Gamma)$。最后用 $f(X)$ 换坐标，得到 Cayley 映射在 $f$ 所读分量上趋于 $f(g_0)$。 [Cayley 矩阵的公式](#l19-spacecayleymap)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FLandherr%2FWeakApprox.lean&view=source&end=40#L26)

### L47 Space.weak_approximation

设 $S$ 是有限位点的有限集合，$T=S\cup\bar S$。要证明有理酉群点右乘有限阿代尔群中在 $S$ 处为 $1$ 的元素后，所得集合在全阿代尔酉群中稠密。

任取阿代尔群元素 $g$，记 $\Gamma=Xg_0X^{-1}$。令 $e$ 为只在 $T$ 外有限位点取 $1$ 的阿代尔幂等元。由矩阵的加法强逼近，$A_{\mathbb A}+eC$ 的值域稠密，其中 $A$ 有理、$C$ 为阿代尔矩阵。因此将 $\Gamma$ 的邻域滤子沿这张映射拉回所得滤子非平凡。在每个无穷位和每个 $w\in T$，该处的求值都消去 $e$ 与 $\bar e$。由上一引理，每个位点只排除有限个范数一标量 $c$。位点数有限，范数一群无限，故可为所有位点同时选取一个 $c$。相应的有理点 $x=\operatorname{Cayley}_c(A)$ 在这些位点的矩阵趋于 $g$ 的矩阵。 [矩阵的加法强逼近](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FMatrixApprox.lean#l41-denserange_rat_matrix_add) · [Cayley 公式在各位点的极限](#l26-spaceeventually_tendsto_cayleymap)

令 $\pi$ 保留无穷分量和 $T$ 上的有限分量，其余分量改成 $1$。这是群同态。由于 $T$ 有限，$\pi(x)\to\pi(g)$ 在阿代尔拓扑中成立。具体地，截断后每个有限矩阵元等于常数矩阵元加上有限多个单处阿代尔之和，各项由相应完备化连续嵌入。因此逐位收敛传给截断后的阿代尔矩阵，再通过群的矩阵嵌入传给群元素。 [有限位点的群截断](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean#l97-gfcomponenton "从这组定义或引理的第一条中文小节开始") · [单处阿代尔的连续性](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l74-continuous_singleadele "从这组定义或引理的第一条中文小节开始") · [阿代尔群的矩阵嵌入](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l218-gtounitary "从这组定义或引理的第一条中文小节开始")

将这些截断点右乘固定元素 $\pi(g)^{-1}g$，所得 $\pi(x)\pi(g)^{-1}g$ 趋于 $g$。它与 $x$ 在无穷位和 $S$ 上相同，所以可以写成 $x(1,h)$，其中 $h$ 是有限阿代尔酉群元素，且在 $S$ 上为 $1$。每个 $x$ 都来自有理酉群，于是 $g$ 属于所求集合的闭包。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FLandherr%2FWeakApprox.lean&view=source&end=59#L47)
