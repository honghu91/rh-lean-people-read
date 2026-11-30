# Higman 投射模的平凡化余循环计数

### L15 SplitPlaces.card_trivialised_of_isHigmanProjective

假设 $V$ 有限，被素数 $\ell$ 消去，$U$ 作用平凡，且 $\rho(z)-n$ 在 $V$ 上单射。假设任一固定于全部指定 Frobenius 的 $\ell$ 次根 $w$，只要 $\ell w$ 是固定域的 $N$ 单位，就有 $zw-nw$ 被 $U$ 固定，此处单位群按加法写。令 $\Delta=G/U$，$E$ 为 $\Omega^U$ 的 $N$ 单位群，$X$ 为 `PlaceAboveS` 的 $U$ 轨道集。因为 $U$ 在 $V$ 上作用平凡，$G$ 的表示下降为 $\Delta$ 的表示 $W$。因 $\ell V=0$，$V$ 是 $\mathbb F_\ell$ 向量空间。Higman 条件给一个加法映射 $\tau:V\to V$，满足
$$
\sum_{\delta\in\Delta} W_\delta\tau(W_{\delta^{-1}}a)=a
\qquad(a\in V).
$$
用 `exists_isTameGeneratorFor` 选每个 $\gamma_i$，再用 `power_residue_reciprocity` 得幂剩余符号 $b$ 及其判零、关系和逆向构造。这些 $\gamma_i$ 都属于 $U$。 [幂剩余互反律](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSplitPrimeReciprocity.lean#l47-splitplacespower_residue_reciprocity)

记 $H=\operatorname{Hom}_\Delta(E\times\mathbb Z,V)$，$\Delta$ 平凡作用于整数因子。令 $d:V\to(G\to V)$ 为余边界 $d(v)(g)=\rho(g)v-v$，于是 $\ker d$ 是不动点群。定义 $\beta(y)_{i,\delta}=b(\delta y)_i$，以及
$$
j:(\iota\to V)\times\ker d\longrightarrow H,\qquad
j(a,v)(y,k)=\sum_{i,\delta}\beta(y)_{i,\delta}W_{\delta^{-1}}a_i+k v.
$$
对 $g\in\Delta$，把求和下标从 $\delta$ 改为 $\delta g$，并用 $v$ 不动，就得 $j(a,v)(gy,k)=W_g j(a,v)(y,k)$。

**$j$ 为满射。** 给 $h\in H$。若 $\beta(y)=0$，取 $w$ 满足 $\ell w=y$，这里单位按加法写。取 $\delta=1$ 的各坐标，幂剩余符号公式给每个 $\phi_i$ 固定 $w$。由题设，$c=zw-nw$ 被 $U$ 固定，而且 $\ell c=zy-ny$ 是 $N$ 单位，由 `mem_sUnits_of_nsmul_mem`，$c$ 也是 $N$ 单位。因此 $h(zy-ny,0)=\ell h(c,0)=0$。等变性给 $(\rho(z)-n)h(y,0)=0$，由单射性得 $h(y,0)=0$。于是 $h(y,0)$ 通过 $\beta$ 的像分解。这个像是 $\mathbb F_\ell$ 子空间，诱导映射是线性的，故可延拓为整个坐标空间上的线性映射 $v_0$。记坐标向量为 $e_{i,\delta}$。取
$$
a_i=\sum_\gamma W_\gamma\tau(v_0(e_{i,\gamma})),\qquad v=h(0,1).
$$
$v$ 因 $h$ 等变而在 $\ker d$。按坐标展开 $v_0\beta$，在 Higman 和式 $\sum_\eta W_\eta\tau(h(\eta^{-1}y,0))$ 中令 $\eta=\delta^{-1}\gamma$，便有 $\beta(\eta^{-1}y)_{i,\gamma}=\beta(y)_{i,\delta}$。所得和正是 $j(a,v)(y,0)$，而原和等于 $h(y,0)$。整数因子的值由 $v=h(0,1)$ 给出，故 $j(a,v)=h$。

**余循环一侧的计数。** 记带平凡化的余循环群为 $T$。映射 $r:T\to\ker j$ 送 $(u,c)$ 到 $((c(\gamma_i))_i,0)$，由互反关系确实取值于 $\ker j$。若 $(u,c)\in\ker r$，互反律的判零部分给 $c|_U=0$，故 $u$ 下降为 $X$ 上的函数，仍满足 $W_g u(x)=u(gx)+c(g)$，此处 $W_g$ 指 $g$ 在 $\Delta$ 中的像的作用。固定一个轨道 $x_0$，令
$$
a=\sum_{\delta}W_\delta\tau(W_{\delta^{-1}}u(\delta x_0)).
$$
将 $W_g a$ 中的下标改为 $g\delta$，用平凡化公式把 $W_g u(\delta x_0)$ 换成 $u(g\delta x_0)+c(g)$。Higman 和式把新增项化为 $c(g)$，从而 $W_g a=a+c(g)$。因此取第二分量给同态 $p:\ker r\to\operatorname{im}d$。它是满射，因为 $d(a)$ 有常函数 $a$ 作平凡化，且 $I$ 与各 $\gamma_i$ 都在 $U$ 中，使这个余边界在这些元素上为零。

$\ker p$ 恰由 $(u,0)$ 组成，其中 $u$ 下降为 $X\to V$ 的等变函数。由 `dirichlet_fixedSUnits`，$E$ 有限生成，$E\times\mathbb Z$ 上有以 $X$ 为指标、等变且实线性独立的对数形式，其秩至多 $|X|$。应用 `card_hom_lattice_eq_card_equivariant`，知 $|\ker p|=|H_0|$，其中 $H_0$ 是 $H$ 中消去 $E\times\mathbb Z$ 的扭元的映射。$H$ 因 $j$ 满射而有限。由这两个核与像的计数公式，两边分别为
$$
|T|=|H_0|\,|\operatorname{im}d|\,|\operatorname{im}r|,
\qquad
|V|^{|\iota|+1}=|H|\,|\operatorname{im}d|\,|\ker j|.
$$
右式用 $|V|=|\ker d|\,|\operatorname{im}d|$ 和 $j$ 的满射性。由 $H_0\subseteq H$、$\operatorname{im}r\subseteq\ker j$ 得上界。各因子有限，零余循环给 $|T|\ge1$。 [格与等变函数的计数引理](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean#l64-card_hom_lattice_eq_card_equivariant)

**取等。** 再设 $z$ 在 $\mu_\ell$ 上按 $n$ 次幂作用，且 $K$ 全虚。若 $y$ 是 $E\times\mathbb Z$ 的扭元，其整数分量为零，单位分量为某个 $s$ 次单位根。$z$ 在 $\mu_{\ell s}$ 上由某整数指数作用，该指数模 $\ell$ 为 $n$，故对任何等变 $h$ 有 $\rho(z)h(y)=nh(y)$，于是 $h(y)=0$。这给 $H_0=H$。

对 $(a,v)\in\ker j$，在 $(0,1)$ 求值得 $v=0$。取 $V$ 的 $\mathbb F_\ell$ 基 $(e_k)_k$，令 $f_k(i,\delta)$ 为 $\tau(W_{\delta^{-1}}a_i)$ 的第 $k$ 个坐标。在 $(y,0)$ 上对 $j(a,0)=0$ 应用 $\tau$ 并取该坐标，得到 $\sum_{i,\delta}\beta(y)_{i,\delta} f_k(i,\delta)=0$。$K$ 全虚故 $\Omega^U$ 也全虚。互反律的逆向部分对每个 $f_k$ 和 $e_k$ 给一个平凡化余循环，在 $\gamma_i$ 的值为 $\sum_\delta W_\delta(f_k(i,\delta)e_k)$。将这些余循环相加，先按基展开再用 Higman 恒等式，所得值恰为 $a_i$。因此 $r$ 对 $\ker j$ 满射，两个计数公式的各因子分别相等，给出精确计数。 [由幂剩余关系构造余循环](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSplitPrimeReciprocity.lean#l47-splitplacespower_residue_reciprocity) · [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FProjectiveCount.lean&view=source&end=81#L15)
