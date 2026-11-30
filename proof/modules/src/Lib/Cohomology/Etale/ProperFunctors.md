# 固有点函子、赋值覆盖与上同调连续性

### L18 IsProperOver.isRelAffine_pointMap

用固有性的闭对角线条件，在任意一对点的基环上选理想 $I$。两点沿环映射取像后相等，当且仅当该映射消去 $I$。因此对角线像只由零化方程切出，单位约束为空。由 `isRelAffine_of_zero_unit_locus`，其包含相对仿射。对角线通过这个像的同构以及标准乘积同构得到，基变换保持相对仿射性。再用 `of_diag`，点 $y$ 诱导的可表函子到 $Z$ 的映射相对仿射。 [零化和单位轨迹的相对仿射性](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FAcyclicTests.lean#l31-isrelaffine_of_zero_unit_locus) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FProperFunctors.lean&view=source&end=22#L18)

### L26 IsProperOver.of_isPullback

由拉回的逐点刻画，$V$ 中两点相等当且仅当它们在 $Z,Y$ 的两个投影均相等。对两个投影各取闭对角线理想，取其和作为 $V$ 的理想。环映射消去这个和正等价于同时消去两理想。

取 $Z,Y$ 的统一赋值覆盖点 $a\in Z(S),c\in Y(R)$。L18 使 $S,R$ 所代表的函子经 $u(a),p(c)$ 在 $W$ 上的拉回可由一个环 $B$ 表示。对应映射 $S,R\to B$ 使两个点在 $W(B)$ 中相等，故在 $V(B)$ 合为点 $x$。现在给定代数闭域 $K$、赋值子环 $O$ 和结构映射取值于 $O$ 的 $z\in V(K)$。$Z$ 投影仍满足该条件。$Y$ 投影的基环映射等于把 $z$ 的基环映射预合成 $\psi$，也满足。各赋值覆盖给出 $S,R\to O$。它们在 $W(K)$ 中给同一点，由 `injective_map_valuationSubring` 在 $W(O)$ 中也相同，所以来自同一 $B\to O$。该映射送 $x$ 到泛纤维上的 $z$，因为两个投影都是给定的投影。这正是所需的统一赋值覆盖。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FProperFunctors.lean&view=source&end=37#L26)

### L41 IsProperOver.baseChange

先证明恒等映射下的可表函子 $h_D$ 固有。对两环映射 $f,g:D\to C$ 取各差 $f(d)-g(d)$ 生成的理想。沿箭头后相等恰等价于消去这些差。统一覆盖点取 $\mathrm{id}_D$。若 $D\to K$ 的像落入赋值子环 $O$，直接限制陪域即可给 $D\to O$。对基变换的拉回应用 L26，其中两个表示基的函子都用这个固有性，结构相容式是定义等式。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FProperFunctors.lean&view=source&end=44#L41)

### L49 IsProperOver.hasCohomDenseImage_of_surjective

取 $Y$ 的统一覆盖点 $a\in Y(T)$。给定代数闭域 $K$ 的赋值子环 $O$ 及 $y\in Z(O)$，先用满射性把 $y_K$ 提升为 $x\in Y(K)$。$x$ 的基环映射经 $y_K$ 分解，故取值于 $O$。由 $Y$ 的赋值覆盖得到 $T\to O$ 实现 $x$。$c(a)$ 在该映射下的像与 $y$ 在 $K$ 中相等，由 $Z$ 的 `injective_map_valuationSubring`，两者在 $O$ 中就相等。由 L18 和 `hasCohomDenseImage_of_lifts`，$c(a)$ 的点映射对于局部常值系数有稠密像。自然性使这个像包含在 $c$ 的像中，故 $c$ 也有稠密像。 [赋值点提升推出上同调稠密](/proof/notes?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean#l522-isrelaffinehascohomdenseimage_of_lifts) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FProperFunctors.lean&view=source&end=53#L49)

### L58 IsProperOver.exists_placeSpace_cover

取 $Z$ 的统一覆盖点 $a\in Z(T)$。对每个 $q\in\operatorname{Spec}T$ 取 $K_q=\overline{\kappa(q)}$，令 $P=\prod_qK_q$，以 $\xi$ 记 $a$ 在 $P$ 上的像。域的积绝对平坦。各因子都是代数闭域，所以 $P$ 上的任一首一多项式可逐坐标取根。余类域上的首一多项式可提升为这样的首一多项式，故每个剩余域也代数闭。对 $P$ 的每个允许的剩余位 $j$，$a$ 在其剩余域的像的结构映射落入 $O_j$。用赋值覆盖选 $u_j:T\to O_j$ 实现此点。把所有 $u_j$ 取积并作用于 $a$，得 $\prod_jO_j$ 上的点 $z$。沿各剩余域坐标，$z$ 与 $\xi$ 的像相等。各坐标联合单射，故 `ext_of_jointly_injective` 给出所需交换式。

位空间本身固有（`isProperOver_placeSpace`），由 L49 只需其位空间映射在各代数闭域 $L$ 上满射。任取 $y\in Z(L)$，用整个 $L$ 作赋值环得到实现 $y$ 的 $T\to L$。用 `exists_factor_residueField` 把它经某个 $\kappa(q)$ 分解，再用 `IsAlgClosed.lift` 延到 $K_q\to L$。经投影得到 $P\to L$，再经其核对应的剩余域分解。取这个剩余域的平凡赋值位，把 $\prod_jO_j$ 投影到该位再送入 $L$。它的商类在位空间中，且由 $z,\xi$ 的交换式、剩余域分解和延拓的相容性，其像正为 $y$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FProperFunctors.lean&view=source&end=75#L58)

### L80 IsProperOver.isCohomContinuous

取 $Z$ 的统一赋值覆盖点 $a$，L18 给点映射的相对仿射性。给定赋值子环上的点 $y$，先用覆盖性找环映射使 $a$ 在分式域中实现 $y$ 的像。由赋值子环到分式域的点映射单射，这个环映射已在子环上实现 $y$。`hasCohomDenseImage_of_lifts` 给出稠密像，再用 `IsCohomContinuous.of_atlas` 得到局部常值系数下的过滤极限连续性。 [从稠密的可表图册推出连续性](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FContinuityAtlas.lean#l92-iscohomcontinuousof_atlas) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FProperFunctors.lean&view=source&end=82#L80)
