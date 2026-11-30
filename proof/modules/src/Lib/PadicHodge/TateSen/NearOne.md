# 单位元邻域与 Tate–Sen 论证

### L25 exists_norm_normalizedTrace_le

记 $T$ 为 $\overline{\mathbb Q}_p\to\mathbb Q_p$ 的正规化迹。取 $C>0$ 界住有限多个 $p$ 次单位根的迹范数。若 $\eta^{p^{n+1}}=1$ 而 $\eta^p\ne1$，则每个 $\eta^{1+pi}$ 与 $\eta$ 共轭（exists_inertia_cyclotomicGp_eq），故其迹都等于 $T\eta$。对 $0\le i<p^n$ 求和，几何级数 $\eta\sum_i(\eta^p)^i=0$，所以 $p^nT\eta=0$，即 $T\eta=0$。因此 $C$ 界住所有 $p$ 幂阶单位根的迹范数。

若 $z$ 被圆分特征 $\chi$ 的核固定，则有某个 $p^{n+1}$ 次本原根 $\zeta$，使固定 $\zeta$ 的每个 Galois 元素都固定 $z$。否则闭集 $\{g:g(z)\ne z\}$ 在每层都含固定该层根的元素，exists_cyclotomicGp_eq_of_isClosed 给出其中有 $\chi(g)=1$ 的元素，矛盾。由无限 Galois 对应，$z\in\mathbb Q_p(\zeta-1)$。设 $\pi=\zeta-1$ 和 $e=\varphi(p^{n+1})$。首一多项式 $\Phi_{p^{n+1}}(X+1)$ 消去 $\pi$，故可写 $z=\sum_{i<e}a_i\pi^i$，其中 $a_i\in\mathbb Q_p$。由 norm_zeta_sub_one_pow，$0<\|\pi\|<1$ 且 $\|\pi\|^e=p^{-1}$。每个非零项的范数是 $\|\pi\|^{e v_p(a_i)+i}$。指数模 $e$ 互异，故由超度量性，非零项的最大范数等于 $\|z\|$。若无非零项，结论直接成立。

二项式展开把 $\pi^i$ 写成 $\zeta^j$ 的整数线性组合。用先前的单位根界及超度量不等式，$\|T(\pi^i)\|\le C$。由于 $i<e$，有 $\|\pi\|^i\ge p^{-1}$，所以 $\|T(a_i\pi^i)\|\le Cp\|a_i\pi^i\|\le Cp\|z\|$。再次用超度量不等式，常数 $Cp$ 给出所求界。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean&view=source&end=51#L25)

### L57 tate_eq_zero_of_chi_twist

令 $d=v-u\ne0$。在 $1$ 附近给定的等式可改写成 $g(x)=\chi(g)^d x$。非阿基米德性给出满足它的一个开子群 $U$。把 Galois 作用扭成 $y\mapsto\chi(g)^{-d}g(y)$，这是关于 $\overline{\mathbb Q}_p$ 的半线性作用，且 $x$ 被 $U$ 固定。由开子群的固定域对应和 mem_span_fixed，$x$ 属于全群不动向量的 $\overline{\mathbb Q}_p$ 线性张成，只须证全群不动向量为零。

设 $y$ 为这样的向量，且 $y\ne0$，于是 $y^{-1}$ 被 $H=\ker\chi$ 固定。记前一条正规化迹界的常数为 $C$。先证对任意被 $H$ 固定的代数元 $w$，有 $1\le C\|1-yw\|$。选 $\chi$ 值为 $p+1$ 的元素（exists_inertia_cyclotomicGp_eq）。$w$ 的稳定子开且有限指数，故该元素有正整数次幂 $\gamma$ 固定 $w$。$p+1$ 在 $\mathbb Z_p^\times$ 中无限阶，所以 $b=\chi(\gamma)^d\ne1$。置 $z=yw/(b-1)$，它被 $H$ 固定且 $\gamma(z)-z=yw$。对每个被 $H$ 固定的代数元 $t$，$1-(\gamma(t)-t)$ 也被 $H$ 固定，因为 $H$ 正规。其正规化迹是 $1$，由迹的线性性与 Galois 不变性。因而 $1\le C\|1-(\gamma(t)-t)\|$。

由 ax_exists_near_fixed，被 $H$ 固定的代数元在 $\mathbb C_p$ 的 $H$ 不动部分稠密。上一个不等式的条件在 $\mathbb C_p$ 中闭（Galois 作用和范数均连续），故可代入 $t=z$，得到所需的 $1\le C\|1-yw\|$。再次用同一稠密性和闭性，将此界从代数 $w$ 延伸到 $w=y^{-1}$，得到 $1\le0$ 的矛盾。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean&view=source&end=75#L57)

### L84 le_of_echelon

记 $w_i=(bw)_i$，按有限支撑的严格包含作良基归纳，同时证明 $w\in W'$，以及每个非零 $w\in W$ 都有题述的、支撑包含于其支撑且有单位坐标的 $u$。若有支撑包含于 $w$ 的 $y\in W$ 和 $k$ 使 $w_k y\ne y_k w$，则 $w_k\ne0$，否则 $y_k$ 也为零。非零向量 $y_k w-w_k y$ 在 $W$ 中，其支撑严格更小，因为第 $k$ 项已消去。由归纳它的 $u$ 也适用于 $w$。若不存在这样的 $y,k$，直接用题设 $h_P$ 得到 $u$。

现在 $w=0$ 时显然属于 $W'$。对非零 $w$，选所得 $u$ 的一个坐标 $u_k=1$。由支撑条件 $w_k\ne0$（否则 $1=0$ 会迫使 $w=0$）。消去式 $w-w_ku$ 属于 $W$ 且支撑严格更小，故由归纳属于 $W'$。加回 $w_ku\in W'$ 得结论。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean&view=source&end=91#L84)

### L96 le_of_hodgeTate_stable

对 $W$ 应用 le_of_echelon。给定满足其中交叉相乘条件的非零 $v\in W$，取非零坐标 $v_k$ 使其范数在有限支撑上最大。置 $w=v_k^{-1}v\in W$，有 $w_k=1$ 且各坐标范数不超过一。沿滤子 $\mathcal F$ 最终成立的扭转向量在 $W$ 中，支撑包含于 $v$ 的支撑。对此向量与 $v$ 在第 $k$ 坐标作交叉相乘，消去 $v_k$，得逐坐标关系 $\chi(g)^{u_i}g(w_i)=\chi(g)^{u_k}w_i$。由 $\mathcal N(1)\le\mathcal F$，此式也在 $1$ 附近成立。若权不同，用 tate_eq_zero_of_chi_twist 得 $w_i=0$。若权相同，直接在原滤子的等式中消去相同的单位标量。两种情形均有 $g(w_i)=w_i$ 沿 $\mathcal F$ 最终成立。

由 exists_algebraic_of_fixed_near_one，各 $w_i$ 可表示为代数元 $a_i$ 的像。嵌入保范数且单射，故 $a$ 满足题设的整性、权、单位坐标和逐坐标固定条件。由 $H$ 得 $w\in W'$。这个 $w$ 也在 $W$，并与 $v$ 支撑相同，满足 le_of_echelon 的所需的向量条件。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean&view=source&end=110#L96)

### L114 flat_padicInt_of_algebra_padic

$\mathbb Q_p$ 是 $\mathbb Z_p$ 的分式域，因局部化而平坦。$B$ 是 $\mathbb Q_p$ 上的模，因基环是域而平坦。给定的标量塔使两种标量作用相容，Flat.trans 推出 $B$ 在 $\mathbb Z_p$ 上平坦。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean&view=source&end=115#L114)

### L117 nearOne_eq_nhds_one

nearOne 是沿 $j=\mathcal J.\mathrm{toGp}$ 拉回的单位元邻域滤子。开嵌入满足 IsOpenEmbedding.nhds_eq_comap 且 $j(1)=1$，故该拉回正是 $\Gamma$ 上单位元的邻域滤子。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean&view=source&end=118#L117)

### L121 localFieldOf

localFieldOf 定义为 $\overline{\mathbb Q}_p$ 中被 $\mathcal J.\mathrm{toGp}$ 的像逐点固定的中间域。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean&view=source#L121)

### L123 mem_localFieldOf

展开固定域的成员条件。像中的元素恰是某个 $g\in\Gamma$ 的像，因此条件等价于对所有 $g$ 都有 $\mathcal J.\mathrm{toGp}(g)(x)=x$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean&view=source#L123)

### L125 exists_gp_eq_algHom

先用 extendScalarsOfIsLocalization 把 $\mathbb Z_p$-代数嵌入 $\gamma:\overline{\mathbb Q}_p\to\mathbb C_p$ 视为 $\mathbb Q_p$-代数嵌入。$\overline{\mathbb Q}_p/\mathbb Q_p$ 正规，故 restrictNormal' 将它限制为 $\overline{\mathbb Q}_p$ 的 $\mathbb Q_p$-自同构 $s$。按该限制的定义，$s(x)$ 再嵌入 $\mathbb C_p$ 给出原来的 $\gamma(x)$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean&view=source&end=126#L125)

### L128 nhds_one_le_map_nearOne

$j(\Gamma)$ 是含单位元的开子群，因此属于 $G_p$ 的单位元邻域滤子。设 $U$ 属于沿 $j$ 推前的拉回滤子。按定义，存在单位元邻域 $V$ 使 $j^{-1}(V)\subseteq j^{-1}(U)$，于是 $V\cap j(\Gamma)\subseteq U$。交集仍是单位元邻域，故 $U$ 属于原邻域滤子。这就是 `map_comap_of_mem` 在此所给出的滤子不等式。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean&view=source&end=129#L128)
