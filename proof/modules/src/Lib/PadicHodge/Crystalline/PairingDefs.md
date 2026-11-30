# 晶格的对偶和张量对 Frobenius 的影响

### L19 Lift.InClass.of_cyclotomic_pow

若群作用是 $\chi^c$ 的标量作用，`isAdmissible_of_cyclotomicGp_zpow` 给相应滤子上的可容许性。`hasJumps_of_cyclotomicGp_zpow` 给每个跳跃都是 $-c$，按格秩重复，所以非零重数的权落在单元素集合中。消去关系取空关系，该条件自动。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FPairingDefs.lean&view=source&end=21#L19)

### L25 Lift.jump_tateDual

用 Tate 对偶与 $L$ 的求值配对。它是完美 $O$ 线性配对，并满足 $\langle g\lambda,gx\rangle=\chi(g)\langle\lambda,x\rangle$。在 `jump_eq_of_pairing` 中扭转指数取 $1$，得到对偶的权 $u$ 的重数就是原格的 $-u-1$ 的重数。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FPairingDefs.lean&view=source&end=26#L25)

### L33 Lift.InClass.of_jointly_injective

沿 $\operatorname{nearOne}\sqcup F$ 应用 `IsAdmissible.of_jointly_injective`。各 $f_i$ 等变，共同核为零，且各目标格可容许，给出 $Y$ 可容许。对 $Y$ 的任一非零重数的跳跃，`exists_jump_of_jointly_injective` 给某个目标格也有该跳跃，故它在指定的 $U$ 中。最后给定满足 $K(s,Q)$ 的惯性 Weil 对，$Q$ 消去所有目标格。将 $f_i$ 限制成 $\mathbb Z_p$ 线性，用 `IsKilledBy.of_jointly_injective` 把消去性质传回 $Y$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FPairingDefs.lean&view=source&end=38#L33)

### L43 Lift.InClass.dual

对 Tate 对偶用求值配对，目标扭转指数为 $1$。`IsAdmissible.of_pairing` 给同一滤子的可容许性，而且原格上消去 $(s,0)$ 的多项式在对偶上消去 $(s^{-1},0)$。惯性对取逆封闭，所以消去关系变成 $K(s^{-1},Q)$。由 L25，对偶的权 $u$ 非零重数时原格的 $-u-1$ 在 $U$ 中，解回 $u$ 正是把 $U$ 逐项送到 $-u-1$ 的像。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FPairingDefs.lean&view=source&end=45#L43)

### L50 Lift.InClass.tensor

纯张量映射 $Y\times L\to Y\otimes_O L$ 等变，其值在限制标量后仍张成目标。因此 `IsAdmissible.of_bilinear` 将同一滤子的可容许性传到张量积。

固定嵌入 $g$，分别取两格的 Hodge–Tate 框架，记其行权为 $k_i,l_j$。在两个框架等式都成立的单位元邻域，张量积的表示矩阵及两框架逆矩阵都取 Kronecker 积。逐项相乘，圆分特征的因子按指数加法合并，所以得到行权 $k_i+l_j$ 的框架等式。由 `hasJumps_of_rows`，张量积出现的跳跃都来自某对 $(i,j)$ 的和，而 $k_i,l_j$ 分别出现在原两格中，故落在允许集合的相加像。消去关系取空关系。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FPairingDefs.lean&view=source&end=60#L50)

### L64 Lift.exists_isKilledBy_tateDual_tensor

由两格的类条件，$q,r$ 分别消去两格在 $(s,0)$ 的线性 Frobenius。令
$$
A=\mathbb Z_p[X]/(q)\otimes_{\mathbb Z_p}\mathbb Z_p[X]/(r),\qquad t=\bar X\otimes\bar X .
$$
首一性使两个商分别有幂基，故 $A$ 有秩 $\deg(q)\deg(r)$ 的乘积基。取乘 $t$ 的矩阵的特征多项式 $e$。它首一且有要求的次数界，Cayley–Hamilton 应用于 $1\in A$ 给 $e(t)=0$。

写 $\beta_Y,\beta_L,\beta$ 分别为两格及其张量积在 $(s,0)$ 的线性 Frobenius。对固定的 $a\in Y,b\in L$，定义线性映射把商中的纯张量 $u(\bar X)\otimes v(\bar X)$ 送到 $u(\beta_Y)(1\otimes a)$ 和 $v(\beta_L)(1\otimes b)$ 的周期配对。用首一余式可构造此映射，且消去 $q,r$ 使求值对代表元独立。对 $t^n$，`linearFrob_baseChangePairing` 应用于 $(s^n,0)$，再用 `linearFrob_pow`，识别所得值为 $\beta^n(1\otimes(a\otimes b))$。于是 $e(t)=0$ 映成 $e(\beta)(1\otimes(a\otimes b))=0$。这些元素在周期环上线性张成，故 $e$ 消去张量格。其潜在晶性由 L50。以「该多项式消去对应惯性元素」作张量格的关系，再用 L43 把此消去结论传到 Tate 对偶上的 $(s^{-1},0)$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FPairingDefs.lean&view=source&end=81#L64)
