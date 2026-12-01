# 有理基的阿代尔规约与有限 Gram 数据

这里 $E$ 是 CM 域，$d$ 是无穷位数。记 $2_\infty$ 为无穷位等于 $2$、有限位等于 $1$ 的 idèle，$D_x=\operatorname{diag}(2_\infty^{x_i})$。 [数学证明 · 对角伸缩和它的行列式](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l135-dyadicdiag)

### L16 exists_eq_zero_of_zpow_mul_mem

给定阿代尔紧集 $B$，取 $\mathcal C$ 为无穷坐标的闭单位盒与有限整部之积。由有理格的离散性，有理元素落在 $\mathcal C B$ 内只可能有有限多个，记这个有限集为 $F$。取正整数 $N$，使 $N$ 不等于任何 $a_1/a_2$（$a_1,a_2\in F$、$a_2\ne0$）。可选整数 $c$，使 $e<c$ 时 $N2^e\le1$ 和 $2^e\le1$。若 $2_\infty^{-e}a\in B$，则 $a$ 和 $Na$ 都落在 $\mathcal C B$，因为 $2_\infty^e$ 和 $N2_\infty^e$ 都在 $\mathcal C$ 内。若 $a\ne0$，会得到所排除的商 $(Na)/a=N$，所以 $a=0$。 [数学证明 · 有理格在紧集内只有有限个点](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l119-iscovolonelatticefinite_preimage) · [Lean 源码 · 选取商集外的正整数](/?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean&view=source&end=24#L14)

### L28 isCompact_setOf_le_ideleAbs_det

设 $M$ 是阿代尔矩阵中的紧集，$c>0$。考虑所有 $A\in M\cap\operatorname{GL}_n(\mathbb A_E)$，满足 $|\det A|_{\mathbb A}\ge c$。选正整数 $N$，使 $c\,|2_\infty^N|_{\mathbb A}$ 大于一维 Minkowski 格点引理的常数。对每个 $A$，可取非零 $\xi\in E$，使 $b=\xi/(2_\infty^N\det A)$ 落在单位盒内。于是 $\xi$ 落在固定紧集 $2_\infty^N(\det M)\mathcal C$ 内，只有有限种可能。

由于 $(\det A)^{-1}=2_\infty^N b/\xi$，这些逆行列式都落在紧集内。伴随矩阵是 $A$ 的多项式函数，故 $A^{-1}=(\det A)^{-1}\operatorname{adj}(A)$ 也落在固定紧集。用 $(A,A^{-1})$ 实现一般线性群为矩阵对空间中的闭子空间。条件 $A\in M$ 和 $|\det A|_{\mathbb A}\ge c$ 在此群内闭，因此所求子集在两紧集乘积内闭，故紧。 [数学证明 · 非零短格点的存在](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l48-exists_ne_zero_inv_mulvec_mem) · [Lean 源码 · 用有限个有理标量控制逆矩阵](/?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean&view=source&end=39#L26)

### L43 exists_compact_gram_entry

设 $Y$ 是 $y$ 的有理基，且 $B=y^{-1}YD_x^{-1}\in M$，$y^*Jy\in K$。代入 $Y=yBD_x$ 得

$$
D_x^{-*}(Y^*JY)D_x^{-1}=B^*(y^*Jy)B .
$$

右侧是由紧集 $M\times K$ 经连续映射得到的紧矩阵族。左侧第 $(i,j)$ 项是把有理 Gram 项乘 $2_\infty^{-(x_i+x_j)}$。取所有有限个矩阵坐标的像之并，便得到一个适用于每个 $i,j$ 的紧集。 [Lean 源码 · 展开缩放后的 Gram 项](/?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean&view=source&end=48#L43)

### L54 exists_isCompact_profileBases

阿代尔 Minkowski 第二定理为 $y$ 给出有理基 $Y$ 和整数指数 $x_i$，使归一化后的列 $B=y^{-1}YD_x^{-1}$ 有限处整、无穷处在闭单位盒内。另外 $|\det y|_{\mathbb A}2^{2d\sum_i x_i}\le C$，其中 $C\ge1$ 与 $y$ 无关。由有理行列式的乘积公式，

$$
|\det B|_{\mathbb A}=\frac1{|\det y|_{\mathbb A}2^{2d\sum_i x_i}}\ge C^{-1}.
$$

对闭单位矩阵盒应用本页的行列式紧性引理，得到一个包含所有此类 $B$ 的固定紧集。当 $|\det y|_{\mathbb A}\ge1$ 时，进一步有 $2^{2d\sum_i x_i}\le C$，取整对数便统一限制 $\sum_i x_i$。 [数学证明 · 阿代尔 Minkowski 第二定理](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l161-minkowski_second) · [数学证明 · 行列式下界给出紧性](#l28-iscompact_setof_le_ideleabs_det) · [Lean 源码 · 选取统一紧集和总指数上界](/?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean&view=source&end=61#L50)

### L66 exists_finite_gram

设 $y^*Jy$ 落在给定紧集 $K$。取规约基 $Y$、指数 $x$，使 $B=y^{-1}YD_x^{-1}$ 落在统一紧集中。缩放后的 Gram 项也在固定紧集中。选阈值 $b$，使 $x_i+x_j<b$ 时 $(Y^*JY)_{ij}=0$。取 $d_i=0$ 若 $x_i<\lfloor b/2\rfloor$，否则 $d_i=1$。于是 $d_i,d_j\ne1$ 时，选出的列之间的 Gram 项为零，包括相同列的情形。 [数学证明 · 规约基的紧性](#l54-exists_iscompact_profilebases) · [数学证明 · 缩小方向的有理项必须为零](#l16-exists_eq_zero_of_zpow_mul_mem) · [Lean 源码 · 以阈值选出两两正交的列](/?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean&view=source&end=79#L71)

记 $\Delta=\operatorname{diag}(d_i)$、$W=(Y^*J)^{-1}$、$Z=W\Delta$。因为 $D_x$ 在有限位恒为单位矩阵，$(W^{-1}y)_f=(Y^*Jy)_f$ 是 $(B^*y^*Jy)_f$，故在固定紧集内。又有

$$
y^{-1}Z=(B^*y^*Jy)^{-1}D_x^{-*}\Delta.
$$

$D_x^{-*}\Delta$ 的非零对角元只有 $x_i\ge\lfloor b/2\rfloor$ 时的 $2_\infty^{-x_i}$，故在固定紧盒内。其余因子由两个可逆紧矩阵族经取逆及乘法得到，所以 $y^{-1}Z$ 也在固定紧集。最后

$$
Z^*JZ=(y^{-1}Z)^*(y^*Jy)(y^{-1}Z)
$$

在固定紧集内且为有理矩阵，由离散性只有有限种可能。$\Delta$ 的每个对角元也只有两种取值，故 $(\Delta,Z^*JZ)$ 组成有限集。 [Lean 源码 · 控制有限分量和归一化的 $Z$，再数有理 Gram 矩阵](/?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean&view=source&end=83#L74)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean&view=source&end=83#L66)
