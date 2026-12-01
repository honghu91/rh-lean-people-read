# Ax 逼近定理与分解群的局部化

### L17 norm_pow_sub_one_le_norm_sub_one

$\|\zeta\|\le1$ 意味着 $\zeta$ 在赋值环内。在该环中，$\zeta-1$ 整除 $\zeta^a-1$，因为后者可因式分解为 $\zeta-1$ 乘一个几何和，$a=0$ 时为零。赋值环内的整除蕴含被除数的范数至多为除数的范数。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean&view=source&end=18#L17)

### L22 norm_zeta_sub_one_pow

令 $n=p^{m+1}$。任意两个原始 $n$ 次单位根都是彼此的幂，且范数为 $1$。双向使用 L17，得所有原始根 $\xi$ 有 $\|1-\xi\|=\|\zeta-1\|$。圆分多项式在 $1$ 的值是 $p$，也等于所有 $1-\xi$ 的积。取范数并用原始根共有 $\varphi(n)$ 个，即得所求。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean&view=source&end=26#L22)

### L30 pow_le_norm_aeval

若 $f=0$，两边都是零。否则在代数闭域 $K$ 中把 $f$ 分解为首项系数 $a$ 乘各根对应的线性因子的积，根按重数计数。代入 $x$ 后，每个因子范数至少为 $r$，故由范数乘法性，$\|f(x)\|\ge\|a\|r^{\deg f}$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean&view=source&end=34#L30)

### L40 ax_exists_near_fixed

设 $x\in\mathbb C_p$ 被 $J$ 固定。反设存在 $\varepsilon>0$，使每个被 $J$ 固定的 $y\in\overline{\mathbb Q}_p$ 都满足 $\|x-y\|\ge\varepsilon$。对 $k\ge0$ 令
$$
R_k=\frac{\varepsilon}{16}\,2^{(2k+4)/2^k}.
$$
证明若一个 $J$ 稳定的有限多重集合 $S$ 至多含 $2^k$ 个不同的点，则其每个点 $z$ 都满足 $\|x-z\|\ge R_k$。$k=0$ 时，任一 $z\in S$ 是唯一的点，因而被 $J$ 固定，且 $R_0=\varepsilon$。

从 $k$ 推到 $k+1$。在 $S$ 中取与 $x$ 的距离等于 $d=\|x-z\|$ 的不同点组成的集合 $T$。它含 $z$。由于 $J$ 固定 $x$ 且等距作用，$J$ 置换 $T$。令 $D=2^k$，取
$$
f(X)=\sum_{t\in T}(X-t)^D .
$$
它的首项系数为 $|T|$，在特征零中非零，故次数恰为 $D$。$J$ 保持系数，所以 $f$ 的根集 $J$ 稳定，且至多有 $D$ 个不同的根。归纳假设给这些根与 $x$ 的距离至少是 $R_k$。用 L30 得 $\|f(x)\|\ge\||T|\|_p R_k^D$。因 $p^{v_p(|T|)}\mid |T|$ 且 $1\le |T|\le 2^{k+1}$，有 $\||T|\|_p\ge 2^{-(k+1)}$。另一方面，$f(x)$ 的每个加项范数为 $d^D$，故超度量性给 $\|f(x)\|\le d^D$。由 $R_{k+1}^D=2^{-(k+1)}R_k^D$，比较正整数次幂即得 $d\ge R_{k+1}$。

由 $\overline{\mathbb Q}_p$ 在 $\mathbb C_p$ 中稠密，选 $\|x-z\|<\varepsilon/16$ 的代数元 $z$。其在 $\mathbb Q_p$ 上的最小多项式的根构成 $J$ 稳定有限集，包含 $z$。取足够大的 $k$，上述结论给 $\|x-z\|\ge R_k\ge\varepsilon/16$，矛盾。因此对任意正半径都存在 $J$ 固定的代数元落在相应球内。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean&view=source&end=59#L40)

### L63 exists_algebraic_of_fixed_near_one

由 Krull 拓扑的单位元邻域基，取有限扩张 $E/\mathbb Q_p$，使其点态固定群都固定 $x$。L40 将 $x$ 放在该群固定域 $E$ 在 $\mathbb C_p$ 中的像的闭包。这个像是有限维 $\mathbb Q_p$ 线性子空间，底域完备使它闭，因此 $x$ 来自 $E$ 中的代数元。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean&view=source&end=66#L63)

### L72 valuation_comap_intQpBar_lt_one

拉回赋值环后，$p$ 的赋值小于 $1$ 等价于其像在 $\overline{\mathbb Q}_p$ 中范数小于 $1$。环同态把整数 $p$ 送到 $p$，其范数为 $p^{-1}<1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean&view=source&end=73#L72)

### L75 residueCard_padic

$\overline{\mathbb Q}_p$ 的赋值环限制到 $\mathbb Q_p$ 得 $\mathbb Z_p$，两者都以范数至多 $1$ 为成员条件。$\mathbb Z_p$ 的剩余域为 $\mathbb Z/p$，转移此同构并取基数得 $p$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean&view=source&end=77#L75)

### L79 isLocalGalois_padic

已有的 $G_p$ 绝对 Galois 群结构给紧性、全不连通和开稳定子等条件。$G_p$ 在 $\overline{\mathbb Q}_p$ 上等距作用，所以保留范数至多 $1$ 的赋值环。底域中的赋值环如 L75 所述为 $\mathbb Z_p$，因而离散，剩余域也有有限的 $p$ 个元素。合起来给出局部 Galois 结构。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean&view=source&end=82#L79)

### L86 padic_mem_topologicalClosure

设 $S\subseteq F$ 为子域，必含 $\mathbb Q$ 的像。$\mathbb Q$ 在 $\mathbb Q_p$ 中稠密，且 $\mathbb Q_p\to F$ 连续，故每个 $\mathbb Q_p$ 元素的像都落在 $\mathbb Q$ 的像的闭包内，从而也在 $S$ 的闭包内。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean&view=source&end=88#L86)

### L91 denseRange_emb_padicAlgCl

令 $L$ 是 $\iota(\Omega)$ 在 $\mathbb C_p$ 中的闭包，视作闭子域。由 L86，$L$ 包含 $\mathbb Q_p$ 的像。它完备，且其中有稠密的代数闭子域 $\iota(\Omega)$，故 `IsAlgClosed.of_denseRange` 给出 $L$ 代数闭。对任意 $x\in\overline{\mathbb Q}_p$，它在 $\mathbb Q_p$ 上的最小多项式已在 $L$ 中分裂，所以 $x$ 在 $\mathbb C_p$ 中的像也属于 $L$。$\overline{\mathbb Q}_p\to\mathbb C_p$ 诱导原拓扑，把闭包条件拉回得到 $\iota(\Omega)$ 在 $\overline{\mathbb Q}_p$ 中稠密。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean&view=source&end=96#L91)

### L100 IsCompletionGroup

对嵌入 $e:K\to\overline{\mathbb Q}_p$ 和同态 $j:\Gamma\to G_p$，这个条件要求 $j$ 是开嵌入，并要求其像恰好由逐点固定 $e(K)$ 的自同构组成。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean&view=source#L100)

### L105 isLocalGalois_localFieldOf

$j(\Gamma)$ 是 $G_p$ 的开子群，因而也是闭的，对应于 $\overline{\mathbb Q}_p$ 中一个有限扩张 $L/\mathbb Q_p$。由 `IsLocalGalois.of_finite`，L79 的结构限制到 $j(\Gamma)$ 后给出 $L$ 上的局部 Galois 结构。再沿 $\Gamma\simeq j(\Gamma)$ 搬回群结构、紧性、全不连通及 Galois 作用。每个 $j(g)$ 稳定赋值环，而元素稳定群在 $\Gamma$ 中是相应开稳定群的逆像。故得到 $\Gamma$ 对 $L$ 的所需结构。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean&view=source&end=112#L105)

### L116 InducesPlace

要求 $e:\Omega\to\overline{\mathbb Q}_p$ 将局部赋值环拉回到 $A$。再要求分解群同态 $j$ 与 $e$ 等变，即 $j(g)(e(x))=e(gx)$。最后对 $e|_K$ 和 $j$ 施加 L100，因此 $j$ 的像正是固定 $e(K)$ 的局部自同构群。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean&view=source&end=118#L116)

### L125 exists_inducesPlace

记 $k=\iota|_K$，$L=\mathbb Q_p(k(K))\subseteq\overline{\mathbb Q}_p$，$U$ 为 $L$ 的固定群。$K$ 是数域，故 $L/\mathbb Q_p$ 有限，$U$ 开。由于 $U$ 固定 $k(K)$，`exists_galois_restrict` 给出连续限制同态 $f:U\to\Gamma$，满足 $\iota(f(g)x)=g(\iota x)$。局部自同构保留赋值环，故借这个等式和 $\iota^{-1}(\mathcal O_{\overline{\mathbb Q}_p})=A$，得到 $f(U)\subseteq\operatorname{Dec}(A)$。若两个 $g$ 的限制相同，它们便在 $\iota(\Omega)$ 上相同，由 L91 的稠密性及连续性，在整个 $\overline{\mathbb Q}_p$ 上相同。因此 $f$ 单射。

为证满射，由 $U$ 紧及 $\Gamma$ Hausdorff 知 $f(U)$ 闭。按 Galois 对应，只须证任意 $\sigma\in\operatorname{Dec}(A)$ 固定 $\Omega^{f(U)}$ 的每个 $x$。这样的 $\iota x$ 被 $U$ 固定，故属于 $L$。由 L86，$k(K)$ 的闭包包含 $\mathbb Q_p$，因而包含 $L$。$\sigma$ 保持 $A$ 且固定 $p$，所以比较一个元素和素数范数的有理次幂所得的不等式在作用下保持，即经 $\iota$ 取的局部范数保持。对任意 $a\in K$，$\sigma$ 固定 $a$，于是 $\iota(\sigma x)$ 与 $\iota x$ 到 $k(a)$ 的距离相同。由连续性，距离等式延到闭包。取其中的点 $\iota x$，得 $\iota(\sigma x)=\iota x$，故 $\sigma x=x$。因此 $f$ 的像就是分解群。

连续双射 $U\to\operatorname{Dec}(A)$ 从紧空间到 Hausdorff 空间，故为同胚。令 $j$ 为其逆再包含到 $G_p$，则 $j$ 是开嵌入，像为 $U$。由于 $G_p$ 已经固定 $\mathbb Q_p$，固定 $L$ 等价于固定 $k(K)$。$f$ 的等变等式给出 $j$ 的等变性，连同 $A$ 的拉回条件，得到 L116。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean&view=source&end=141#L125)
