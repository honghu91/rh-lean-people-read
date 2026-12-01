# Schur 多项式的系数提取与有限平均

### L16 sum_lagrange_smul_rootCoeffEval

记 $V(r)$ 为普通 Vandermonde 矩阵，$A(r)$ 为第 $(k,j)$ 项等于 $r_k^{l_j}$ 的矩阵。把 $r_k$ 看成常多项式后，$V(r)$ 的行列式非零，因为节点两两不同。将待证式乘此行列式，并用 `rootCoeffEval_genericSchur_mul_det` 把 Schur 因子同 Vandermonde 行列式的积改写成 $\det A(r)$。这里常多项式的嵌入与 `rootCoeffEval` 交换。

对左边第 $i$ 项，令 $r^{(i)}$ 由把 $r_i$ 换成 $Xr_i$ 得到。用 Lagrange 插值处理每个次数小于 $a$ 的列幂。新行是原来各行的线性组合，系数为相应 Lagrange 基函数在 $Xr_i$ 的取值。按第 $i$ 行的多线性展开，取其他行的项有重复行而为零，故新 Vandermonde 行列式等于旧行列式乘第 $i$ 个插值系数。由前述积公式，乘过行列式的第 $i$ 项就是 $\det A(r^{(i)})$。

按排列展开这些行列式。固定一个排列时，换第 $i$ 行会将该项乘以 $X^{l_j}$，其中 $j$ 为排列在该行所用的列。遍历 $i$，各 $j$ 恰出现一次。所以行列式之和为 $\det A(r)\sum_j X^{l_j}$，这正是乘过 Vandermonde 行列式的右边。在整环 $K[X]$ 中消去非零的 Vandermonde 因子，得到所求等式。 [Schur 值乘 Vandermonde 行列式](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l36-rootcoeffeval_genericschur_mul_det) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source&end=27#L16)

### L34 algebraicIndependent_emb

设复系数多项式 $P$ 给出这些函数之间的关系。以 $\mathcal O_E$ 的整数基写各 $\alpha_i$，设 $z_{ik}$ 是其系数。把 $P$ 的变量 $(i,\sigma)$ 换成 $2\sum_k z_{ik}\sigma(b_k)$，得到多项式 $Q$。对任意自然数系数族 $z_{ik}$，它们给出一族代数整数，故关系表明 $Q(z)=0$。每个坐标的自然数在 $\mathbb C$ 中构成无限集，由 `MvPolynomial.funext_set` 得 $Q=0$。

在 `canonicalEmbedding.latticeBasis` 中，嵌入后的 $b_k$ 是所有嵌入坐标的复基。对任意一组复数 $v_{i,\sigma}$，用该基写出 $(v_{i,\sigma}/2)_\sigma$ 的坐标，便得到一组复数 $z_{ik}$，使上述变量替换的值恰为 $v_{i,\sigma}$。故 $P$ 在任意复数取值上为零，由多项式外延性得 $P=0$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source&end=41#L34)

### L46 map_prod_rootCoeffEval_eq_zero

记 $e_{\sigma k}(j)=(-1)^k e_k(x_{j,\sigma})$ 为带符号的基本对称函数，$M_\sigma$ 为它们的 $K$-线性张成。由 Vieta 公式，
$\prod_{t\in x_{j,\sigma}}(1-c_{i,\sigma}(\alpha)t)$ 展开为 $\sum_{k=0}^a c_{i,\sigma}(\alpha)^k e_{\sigma k}(j)$。将所有因子展开并施加 $L$，所得对每个 $\alpha$ 为零的表达式是 $c_{i,\sigma}$ 单项式的线性组合。不同的指数选择给不同单项式，而代数独立性保证它们线性独立。因此 $L$ 杀掉每个 $\prod_{i,\sigma}e_{\sigma,k(i,\sigma)}$，也就杀掉它们张成的 $\prod_\sigma M_\sigma^{\#\iota}$。

对每个 $\sigma$，`rootCoeffEval` 把 $q_\sigma$ 的变量送到根多项式的系数，即相应的带符号基本对称函数。每个单项式的次数至多 $\#\iota$，可用 $e_{\sigma0}=1$ 补足因子数，所以其值属于 $M_\sigma^{\#\iota}$。对单项式连同系数求和后仍属于该子模。取各 $\sigma$ 的乘积即落在已证被 $L$ 杀掉的子模中。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source&end=66#L46)

### L74 finMean

将有限集上 $f$ 的值求和，再在 $\mathbb C$ 中除以该集合的自然数基数。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source#L74)

### L78 classInner

逐点先形成 $\overline{f(g)}h(g)$，再对这个复值函数取 L74 的有限平均。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source#L78)

### L82 groupAlgElem

由有限性，将函数 $f:G\to\mathbb C$ 视为有限支撑系数族。相应群代数元素为 $\sum_g f(g)[g]$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source#L82)

### L86 IsChar

要求存在一个有限维复表示，其特征函数即为给定的 $f$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source#L86)

### L89 IsClassFunction

要求对任意 $g,x\in G$，$f(xgx^{-1})=f(g)$。因此 $f$ 在每个共轭类上取同一值。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source#L89)

### L93 IsIrrChar

要求 $f$ 是 L86 的特征函数且 $\langle f,f\rangle=1$。再要求对每个类函数 $h$ 以及每个 $y\in G$，
$$
f(1)\operatorname{avg}_{t}\bigl(\overline{f(t)}h(ty)\bigr)
=\langle f,h\rangle f(y).
$$

[Lean 源码](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source&end=94#L93)

### L101 finMean_eq

有限类型上的有限支撑求和等于在全部元素上的普通有限和，`Nat.card` 与给定有限类型结构的基数一致。代回 L74 就得到公式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source#L101)

### L103 finMean_const_mul

将常数 $c$ 从分子的有限和中提出，再用 $(ca)/b=c(a/b)$。分母是同一指标集的基数。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source#L103)

### L105 finMean_sum

先展开平均的分子，将关于 $x$ 与关于 $i\in s$ 的有限和交换，再把相同的分母分配到每个关于 $i$ 的项上。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source&end=106#L105)

### L108 finMean_const

常值函数的和为 $\#\alpha$ 乘 $c$。由有限集非空，其基数在 $\mathbb C$ 中非零，故可消去。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source#L108)

### L110 finMean_conj

复共轭保持求和和除法，且固定由自然数给出的分母。故可将共轭移到整个平均值之外。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source#L110)

### L112 finMean_equiv

沿双射 $e$ 重编号 $f$ 的求和。由假设，重编号后每一项为 $g(x)$，两个基数由双射相等，因此平均值相等。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source&end=113#L112)

### L115 finMean_prod

用乘积集合的基数 $\#(\alpha\times\beta)=\#\alpha\,\#\beta$，把乘积上的和写成迭代和。分别除以两个基数即为两次平均。若有空因子，两边也都在相应的空和中为零。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source#L115)

### L117 finMean_comp_surjective

由满射性，每个 $b\in\beta$ 的纤维有代表。平移这个代表将 $\ker p$ 与该纤维一一对应，故 $\alpha$ 可重编号为 $\beta\times\ker p$，且 $f\circ p$ 变成仅依赖第一坐标的函数。由 L112 和 L115，再用 L108 在非空的核上对常值取平均，得结果。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean&view=source&end=120#L117)
