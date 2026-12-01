# Auerbach 基、嵌入扩张与共同特征向量

## 在一族线性泛函中选基

### L19 exists_auerbach

设 $U$ 是有限维 $K$ 向量空间，$A$ 是紧空间，线性形式 $\ell_a$ 的共同零点只有 $0$。给定域嵌入 $\phi:K\to L$，其中 $L$ 带范数，并假定每个 $u\in U$ 的函数 $a\mapsto\phi(\ell_a(u))$ 连续。要选 $\ell_{a_i}$ 作为一组基 $z_i$ 的坐标泛函，且 $|\phi(\ell_a(z_i))|\le1$ 对所有 $a,i$ 成立。

固定 $U$ 的基 $b_j$。由共同核为零，$\ell_a$ 张成对偶空间，因而存在一组使矩阵 $(\ell_{a_i}(b_j))_{ij}$ 的行列式非零。将行列式经 $\phi$ 映到 $L$ 后取范数，这是指标元组 $a=(a_i)$ 上的连续函数。由有限乘积 $A^{\dim U}$ 的紧性，取范数最大的一组 $a_i$。最大值为正，故这些泛函独立，取其对偶基 $z_i$。 [Lean 源码 · 找到非零行列式并取最大值](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean&view=source&end=31#L16)

将矩阵第 $i$ 行换成 $\ell_a$ 在 $b_j$ 上的取值。因 $\ell_a=\sum_j\ell_a(z_j)\ell_{a_j}$，新的行列式等于原行列式乘 $\ell_a(z_i)$。由最大性，经 $\phi$ 取范数后的比至多为 $1$，这就是所需条件。零维时基为空，逐项条件为空。 [Lean 源码 · 换一行并比较行列式](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean&view=source&end=33#L29)

[Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean&view=source&end=33#L19)

## 扩张域嵌入

### L38 exists_ringEquiv_extend

设 $K$ 是可数交换环，$f:K\hookrightarrow\mathbb C$、$g:K\hookrightarrow L$ 为嵌入，其中 $L$ 是代数闭域且与 $\mathbb C$ 基数相同。两个嵌入将 $K$ 变为两个域中的子整环，延拓后得到其分式域 $K_0$ 的两个拷贝。$K_0$ 可数。分别选 $\mathbb C$、$L$ 在 $K_0$ 上的超越基。由于两个域不可数且都是相应纯超越扩张的代数闭包，两个超越基的基数分别等于所在域的基数，因此相等。将两个超越基逐个配对，得到纯超越子域之间延拓 $g\circ f^{-1}$ 的同构。由代数闭包的同构扩张，将它延拓到 $\mathbb C\simeq L$，记为 $\sigma$，有 $\sigma\circ f=g$。 [Lean 源码 · 超越基基数与代数闭包扩张](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean&view=source&end=47#L35)

### L49 exists_ringHom_complex_extend

设 $D$ 可数，$f:D\hookrightarrow K$、$\phi:D\hookrightarrow\mathbb C$ 为嵌入，$K$ 为基数不大于连续统的域。令 $L$ 为 $K(X_c:c\in\mathbb C)$ 的代数闭包。变量数为连续统，而每个多项式只涉及有限多个变量，故纯超越扩张及其代数闭包的基数都等于连续统。令 $i:K\hookrightarrow L$ 为自然嵌入。用上一条把 $\phi$ 和 $i\circ f$ 对齐，得到 $\sigma:\mathbb C\simeq L$，满足 $\sigma\circ\phi=i\circ f$。于是 $\psi=\sigma^{-1}\circ i:K\hookrightarrow\mathbb C$ 满足 $\psi\circ f=\phi$。 [Lean 源码 · 构造同基数代数闭域再取逆同构](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean&view=source&end=56#L49)

## 行列式、齐次化与排序

### L62 IsTraceNondeg

设 $A$ 为表示矩阵 $r(g)$ 在 $k$ 上的线性张成空间。定义 `IsTraceNondeg` 为以下条件。若 $x\in A$ 且对每个 $g$ 都有 $\operatorname{tr}(xr(g))=0$，则 $x=0$。由于迹配对对第二个变量线性，测试这些生成元等价于测试整个 $A$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean&view=source#L62)

### L66 FreeInts

给定整数族 $e_i$，赋单项式指数 $\alpha$ 权重 $\sum_i\alpha_i e_i$。性质 `FreeInts` 要求对每个 $d\le(n+1)^2$，权重在所有总次数为 $d$ 的非负整数指数上单射。这里每次比较的两个指数具有同一个总次数。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean&view=source#L66)

### L71 minors_eq_zero_iff

设 $v_1,\ldots,v_n:X\to k$ 是有限族函数。若函数族线性相关，同一组非零系数对每个点求值后仍给出关系，所以对任意 $x_1,\ldots,x_n$，矩阵 $(v_j(x_i))_{ij}$ 的行列式为零。反之，若函数族独立，则求值向量 $(v_j(x))_j$ 张成 $k^n$。否则有非零线性形式消灭其张成，给出函数之间的非零线性关系。从求值向量中选一组基，得到非零行列式。 [Lean 源码 · 求值向量张成与列相关](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean&view=source&end=75#L68)

### L79 exists_homogenization

设 $P$ 的总次数至多为 $N$，$F$ 是一次齐次形式。将 $P$ 写成齐次分量之和 $P=\sum_{d=0}^N P_d$，取 $G=\sum_{d=0}^N F^{N-d}P_d$。每项齐次次数为 $N$，故 $G$ 齐次。对任意满足 $\phi(F)=1$ 的系数环代数同态 $\phi$，每一项的像都是 $\phi(P_d)$，因此 $\phi(G)=\phi(P)$。 [Lean 源码 · 齐次分量与次数补齐](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean&view=source&end=83#L77)

### L88 exists_antitone_of_swap

设有限序列 $f$ 有一个符合条件 $P$ 的排列，且在这种排列中交换任意一对相邻的严格升序项仍符合 $P$。在所有符合 $P$ 的排列中选使排列后的序列按字典序最大的一个。若仍有相邻升序项，按条件交换后第一个发生变化的值严格增加，矛盾。因此每对相邻项不升，由传递性整个序列不升。 [Lean 源码 · 取字典序极大并排除相邻升序](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean&view=source&end=92#L88)

## 交换算子族

### L97 exists_eigenvector_of_commute

设 $S$ 是代数闭域 $k$ 上的有限维不变子空间，算子 $\phi_a$ 在 $S$ 上彼此交换。给定真子空间 $U\subsetneq S$，要找一个联合广义特征空间不包含于 $U$ 的特征值族 $\chi$，并找到相应的共同非零特征向量。

若某个算子在 $S$ 上有多个特征值，按该算子分解成广义特征空间。其余算子因交换而保持这些空间。对每一块继续作同样的分解，每次分解使各块维数严格下降。最后得到若干个共同不变块，在每个块上，每个 $\phi_a$ 只有一个特征值 $\chi_a$。该块包含在相应的联合广义特征空间。所有块的和是 $S$，故有一块不包含于 $U$。

在这块中取一个维数最小的非零共同不变子空间。在该子空间上，每个 $\phi_a$ 的普通特征空间非零，且因交换而对其余算子不变。因此该普通特征空间等于这整个最小子空间，其中每个非零向量都是相应的共同特征向量。Lean 用交换算子生成的交换 Lie 代数与广义权空间给出相同的分解。 [Lean 源码 · 广义权空间及共同特征向量](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean&view=source&end=104#L94)

### L106 exists_eigenvector_of_functional'

再设线性泛函 $\ell$ 在 $S$ 上非零，且 $\ell(\phi_a x)=\eta_a\ell(x)$。应用上一条，取一个联合广义特征空间不包含于 $\ker(\ell|_S)$ 的特征值族 $\chi$。从此空间取 $u$ 满足 $\ell(u)\ne0$。对每个 $a$，存在正整数 $N$ 使 $(\phi_a-\chi_a I)^N u=0$。施加 $\ell$ 后得 $(\eta_a-\chi_a)^N\ell(u)=0$，故 $\eta_a=\chi_a$。上一条的共同特征向量因而有指定的特征值 $\eta_a$。 [Lean 源码 · 用泛函排除其他特征值](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean&view=source&end=111#L106)

### L116 exists_words_comb_eq_zero

设 $W$ 是代数闭域 $k$ 上的有限维向量空间。令字 $L$ 取值为算子 $\Phi(L)$，且对字母 $a$ 有 $\Phi([a])\Phi(L)=\Phi(L[a])$。假定单字算子交换，并且不存在具有给定特征值 $\eta_a$ 的共同非零特征向量。写 $\eta(L)=\prod_{a\in L}\eta_a$。

在 $k\times\operatorname{End}(W)$ 中，令 $S$ 为 $(\eta(L),\Phi(L))$ 的张成。左乘 $(\eta_a,\Phi([a]))$ 保持 $S$，因为它将生成元送到附加一个字母后的生成元。这些左乘算子交换。第一坐标是特征值为 $\eta_a$ 的公共特征泛函，且在空字对应的向量上取 $1$。上一条给出 $S$ 中的共同非零特征向量 $(z,T)$。于是 $\Phi([a])T=\eta_a T$ 对每个 $a$ 成立。对任意 $w\in W$，$Tw$ 是满足所有指定特征值方程的向量，假设迫使 $Tw=0$，所以 $T=0$。由 $(z,T)\ne0$，可除以 $z$。将 $(1,0)\in S$ 写成有限线性组合，便得到所需的有限支撑系数 $c_L$，使

$$
\sum_L c_L\eta(L)=1,\qquad
\sum_L c_L\Phi(L)=0 .
$$

[Lean 源码 · 在算子对的张成空间应用特征泛函](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean&view=source&end=125#L113)

### L129 exists_eigencharacter

设 $W$ 是代数闭域上的向量空间，$\rho$ 是交换幺半群在 $W$ 上的表示，$S\ne0$ 是有限维不变子空间。各 $\rho(m)$ 交换，因此存在共同非零特征向量 $x\in S$，记特征值为 $\chi(m)$。由 $\rho(1)x=x$，得 $\chi(1)=1$。由 $\rho(ab)x=\rho(a)\rho(b)x$，得 $\chi(ab)x=\chi(a)\chi(b)x$。因 $x\ne0$ 可消去 $x$，故 $\chi$ 是乘法特征标。 [Lean 源码 · 从特征向量推出乘法性](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean&view=source&end=133#L127)
