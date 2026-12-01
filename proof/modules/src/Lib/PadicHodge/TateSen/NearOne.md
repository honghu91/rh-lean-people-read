# 单位元邻域与 Tate–Sen 论证

### L25 exists_norm_normalizedTrace_le

记 $T$ 为 $\overline{\mathbb Q}_p\to\mathbb Q_p$ 的正规化迹。取 $C>0$ 界住有限多个 $p$ 次单位根的迹范数。若 $\eta^{p^{n+1}}=1$ 而 $\eta^p\ne1$，对每个 $0\le i<p^n$，$1+pi$ 是模 $p^{n+1}$ 的单位，可由某个惯性群元素的圆分特征实现。故 $\eta^{1+pi}$ 与 $\eta$ 共轭，迹同为 $T\eta$。将这些共轭元求和，几何级数 $\eta\sum_i(\eta^p)^i=0$，所以 $p^nT\eta=0$，即 $T\eta=0$。因此 $C$ 界住所有 $p$ 幂阶单位根的迹范数。 [惯性群中实现圆分特征值](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicRamification.lean#l25-exists_inertia_cyclotomicgp_eq)

若 $z$ 被圆分特征 $\chi$ 的核固定，则有一个 $p^{n+1}$ 次本原根 $\zeta$，使固定 $\zeta$ 的每个 Galois 元素都固定 $z$。否则闭集 $\{g:g(z)\ne z\}$ 在每层都含固定该层单位根的元素。应用圆分塔闭集引理，就会找到其中满足 $\chi(g)=1$ 的元素，矛盾。由 Galois 对应，$z\in\mathbb Q_p(\zeta-1)$。设 $\pi=\zeta-1$ 和 $e=\varphi(p^{n+1})$。首一多项式 $\Phi_{p^{n+1}}(X+1)$ 在 $\pi$ 处取零。因此 $z=\sum_{i<e}a_i\pi^i$，其中 $a_i\in\mathbb Q_p$。由本原单位根的范数公式，$0<\|\pi\|<1$ 且 $\|\pi\|^e=p^{-1}$。每个非零项的范数是 $\|\pi\|^{e v_p(a_i)+i}$。指数模 $e$ 互异，故超度量性保证最大项的范数就是 $\|z\|$。若所有项为零，所求界显然成立。 [圆分塔的闭集引理](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicRamification.lean#l14-exists_cyclotomicgp_eq_of_isclosed) · [本原单位根减一的范数](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean#l22-norm_zeta_sub_one_pow)

二项式展开把 $\pi^i$ 写成 $\zeta^j$ 的整数线性组合。用先前的单位根界及超度量不等式，$\|T(\pi^i)\|\le C$。由于 $i<e$，有 $\|\pi\|^i\ge p^{-1}$，所以 $\|T(a_i\pi^i)\|\le Cp\|a_i\pi^i\|\le Cp\|z\|$。再次用超度量不等式，常数 $Cp$ 给出所求界。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean&view=source&end=51#L25)

### L57 tate_eq_zero_of_chi_twist

令 $d=v-u\ne0$。给定等式在单位元附近可改写为 $g(x)=\chi(g)^d x$。Galois 群的非阿基米德性给出满足等式的一个开子群 $U$。将作用扭成 $y\mapsto\chi(g)^{-d}g(y)$。这仍是关于 $\overline{\mathbb Q}_p$ 的半线性作用，且 $U$ 固定 $x$。由开子群的固定域对应与不动向量的张成引理，$x$ 属于全群不动向量的 $\overline{\mathbb Q}_p$-线性张成。只需证明全群不动向量为零。 [半线性作用的不动向量张成](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FNonUnitalUnits.lean#l22-mem_span_fixed)

设 $y$ 为全群不动的向量，且 $y\ne0$，则 $y^{-1}$ 被 $H=\ker\chi$ 固定。记正规化迹界的常数为 $C$。先对任意被 $H$ 固定的代数元 $w$ 证明 $1\le C\|1-yw\|$。取圆分特征值为 $p+1$ 的元素。$w$ 的稳定子开且有限指数，故该元素有正整数次幂 $\gamma$ 固定 $w$。由于 $p+1$ 在 $\mathbb Z_p^\times$ 中无限阶，$b=\chi(\gamma)^d\ne1$。置 $z=yw/(b-1)$。因 $b$ 是 $\mathbb Q_p$ 中的标量，$z$ 被 $H$ 固定，且 $\gamma(z)-z=yw$。对每个被 $H$ 固定的代数元 $t$，$1-(\gamma(t)-t)$ 也被 $H$ 固定，因为 $H$ 正规。其正规化迹由线性性与 Galois 不变性等于 $1$，故 $1\le C\|1-(\gamma(t)-t)\|$。 [正规化迹的范数界](/proof/notes?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean#l25-exists_norm_normalizedtrace_le)

由 Ax 的逼近定理，被 $H$ 固定的代数元在 $\mathbb C_p$ 的 $H$ 不动部分稠密。Galois 作用和范数连续，故上一个不等式可以延伸到该不动部分。代入 $t=z$ 得 $1\le C\|1-yw\|$。再用同一稠密性和连续性，将此界从代数 $w$ 延伸到 $w=y^{-1}$，得到 $1\le0$ 的矛盾。 [Ax 的不动元逼近定理](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean#l40-ax_exists_near_fixed) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean&view=source&end=75#L57)

### L84 le_of_echelon

设 $W,W'$ 是同一个自由模的子模，坐标由同构 $b$ 给出。假设每个非零 $v\in W$ 若对支撑包含于其支撑的所有 $y\in W$ 及所有 $k$ 满足 $v_k y=y_k v$，则存在 $u\in W\cap W'$，其支撑包含于 $v$ 的支撑且有一个坐标等于 $1$。记 $w_i=(bw)_i$，按有限支撑的严格包含归纳，同时证明 $W$ 中的 $w$ 都在 $W'$ 中，且非零 $w$ 都有这样的见证 $u$。若某个支撑包含在 $w$ 的支撑中的 $y\in W$ 与某个 $k$ 满足 $w_k y\ne y_k w$，则 $w_k\ne0$，否则 $y_k$ 也为零。非零向量 $y_k w-w_k y$ 在 $W$ 中，且其第 $k$ 坐标已消去，故支撑严格更小。归纳给出的见证也适用于 $w$。若不存在这样的 $y,k$，则直接应用题设取见证。

若 $w=0$，则 $w\in W'$。若 $w$ 非零，取见证 $u$ 的一个坐标 $u_k=1$。因 $u$ 的支撑包含在 $w$ 的支撑中，$w_k\ne0$。消去该坐标，得 $w-w_ku\in W$ 且其支撑严格更小，由归纳属于 $W'$。再加回 $w_ku\in W'$ 得结论。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean&view=source&end=91#L84)

### L96 le_of_hodgeTate_stable

对 $W$ 应用支撑消元引理。给定满足其中交叉相乘条件的非零 $v\in W$，选范数最大的非零坐标 $v_k$。置 $w=v_k^{-1}v\in W$，则 $w_k=1$ 且各坐标范数至多一。沿滤子 $\mathcal F$ 最终成立的扭转向量 $\widetilde w_i=\chi(g)^{u_i}g(w_i)$ 在 $W$ 中，支撑包含于 $v$ 的支撑。第 $k$ 坐标的交叉相乘式是 $v_k\widetilde w_i=\widetilde w_k v_i$。消去 $v_k$ 并用 $w_k=1$，得 $\chi(g)^{u_i}g(w_i)=\chi(g)^{u_k}w_i$。由 $\mathcal N(1)\le\mathcal F$，此式也在单位元附近成立。若权不同，Tate 的扭转消失定理给出 $w_i=0$。若权相同，在原滤子上的等式中消去相同的单位标量。两种情形均有 $g(w_i)=w_i$ 沿 $\mathcal F$ 最终成立。 [有限支撑的消元引理](/proof/notes?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean#l84-le_of_echelon) · [Tate 的扭转消失定理](/proof/notes?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean#l57-tate_eq_zero_of_chi_twist)

每个 $w_i$ 在单位元附近固定，因此是某个代数元 $a_i$ 的像。嵌入保范数且单射，故 $a$ 满足题设的范数界、权条件、值为一的坐标及逐坐标固定条件。由 $H$ 得 $w\in W'$。因 $w$ 也在 $W$ 中，且与 $v$ 支撑相同，它满足消元引理的见证条件。 [在单位元附近固定的元素是代数元](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean#l63-exists_algebraic_of_fixed_near_one) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean&view=source&end=110#L96)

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
