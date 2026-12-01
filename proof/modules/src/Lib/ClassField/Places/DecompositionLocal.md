# 分解群、完备化与塔中的分歧

### L13 EmbeddedNumberField

这个类把数域结构和指定的嵌入 $K\to\Omega$ 打包。嵌入由域上的代数映射给出，单射来自域同态的单射性。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source#L13)

### L15 类型类实例 L15

把已给出的 `NumberField K` 和 `Algebra K Ω` 分别用作两个父类字段，就得到 `EmbeddedNumberField K`。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source#L15)

### L23 IsPadicAt

记 $i:K_v\to\overline{\mathbb Q}_p$ 为给定代数映射。该结构记录 $i$ 连续、$i^{-1}(\mathcal O_{\overline{\mathbb Q}_p})=\mathcal O_v$、$j^{-1}(\mathcal O_{\overline{\mathbb Q}_p})=A$，以及 $j$ 与 $i$ 在 $K$ 的像上相容。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=27#L23)

### L31 IsCompletionEmb

在 `IsPadicAt` 的条件上记录分解群 $D_A$ 在 $\overline{\mathbb Q}_p$ 上的环作用及其相对于 $K_v$ 和 $\mathcal O_{\overline{\mathbb Q}_p}$ 的 `IsLocalGalois` 结构。另要求 $j(gx)=g\,j(x)$ 对所有 $g\in D_A$ 和 $x\in\Omega$ 成立。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=33#L31)

### L37 isPlaceOver_placeOfEmb

对任意 $x\in\mathcal O_K$，用 `val_comap_lt_one`，$x$ 在拉回赋值下的值小于 $1$，等价于其像在 $\overline{\mathbb Q}_p$ 中的值小于 $1$。后者正是 $x$ 属于 `placeOfEmb` 所定义的素理想的条件。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=38#L37)

### L42 exists_comap_intQpBar_eq

由 `exists_rat_place_of_prime` 取 $\mathbb Q$ 上对应于 $p$ 的有限处 $v_p$。任取嵌入 $\iota:\Omega\to\overline{\mathbb Q}_p$。由 `valuation_comap_intQpBar_lt_one`，其拉回赋值对 $p$ 的值小于 $1$，故该赋值环与 $A$ 都位于 $v_p$ 之上。用 `IsPlaceOver.exists_smul` 取 $g\in\operatorname{Gal}(\Omega/\mathbb Q)$ 将 $\iota$ 拉回的赋值环送到 $A$。由 `smul_eq_comap`，此作用等于沿 $g^{-1}$ 再拉回，所以 $e=\iota\circ g^{-1}$ 拉回的整数环就是 $A$。 [有理素数对应的有限位点](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean#l97-exists_rat_place_of_prime) · [上方位点的 Galois 传递性](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean#l142-isplaceoverexists_smul) · [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=44#L42)

### L49 nonempty_isCompletionEmb_of_isPadicAt

设 $i:K_v\to\overline{\mathbb Q}_p$ 为给定的连续嵌入，$C=i(K_v)$。由 `continuousSMul_of_algebraMap`，目标域上的 $K_v$ 标量作用连续。$C$ 是有限维 $K_v$ 线性子空间，因 $K_v$ 完备而闭。由 `padic_mem_topologicalClosure`，$C$ 包含 $\mathbb Q_p$，因此 $\overline{\mathbb Q}_p/\mathbb Q_p$ 的 Galois 性给出 $\overline{\mathbb Q}_p/C$ 的 Galois 性，也就给出经 $i$ 视作 $K_v$ 上的 Galois 性。

由 $j^{-1}(\mathcal O_{\overline{\mathbb Q}_p})=A$ 和 `exists_inducesPlace`，取开嵌入 $J:D_A\to G_p$，其像恰是固定 $j(K)$ 的自同构，并有 $J(g)(j(x))=j(gx)$。沿 $J$ 取作用；`isLocalGalois_localFieldOf` 给出该开群像的局部 Galois 结构。每个 $J(g)$ 固定 $i(K)$，因为 $j$ 与 $i$ 在 $K$ 上相容，而 $D_A$ 固定 $K$。由 $K$ 在 $K_v$ 中稠密及两个映射 $i,J(g)\circ i$ 的连续性，$J(g)$ 固定 $C$。反过来，固定 $C$ 的任一 $G_p$ 元素固定 $j(K)$，因而属于 $J$ 的像。由 `fixedFieldOf_fixingSubgroup`，这些自同构的共同固定域恰为 $C$。

群作用固定 $C$，因而与 $K_v$ 的标量乘法交换。$i$ 拉回的赋值环是 $\mathcal O_v$，所以该环是离散赋值环且剩余域有限。开嵌入提供群拓扑和赋值环稳定性，再结合固定域及等变等式，得到 `IsCompletionEmb`。 [分解群的局部开嵌入](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean#l125-exists_inducesplace) · [开子群固定域的局部 Galois 结构](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean#l105-islocalgalois_localfieldof) · [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=61#L49)

### L63 IsPadicAt.residueCard_eq

展开 `residueCard`，用 $i^{-1}(\mathcal O_{\overline{\mathbb Q}_p})=\mathcal O_v$ 把剩余域换成 $\mathcal O_v$ 的剩余域，再用 `card_ResField` 得到基数 $v.q$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=64#L63)

### L66 IsPadicAt.isUniformiser_iff

由诱导的两个赋值环相同，`isEquiv_iff_valuationSubring` 给出拉回的赋值与 $K_v$ 的标准赋值等价。后一赋值有一个值为 $\exp(-1)$ 的元素，由 `v_uniformizer` 给出。用 `isUniformiser_iff_of_isEquiv`，得到 $\pi$ 是所求一致化元当且仅当其标准赋值为 $\exp(-1)$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=68#L66)

### L73 IsPlaceOver.exists_isCompletionEmb

由 `exists_prime_and_absNorm_eq_pow`，取落在 $v$ 的素理想中的有理素数 $p$。用给定的 $A$ 在 $v$ 之上，得 $A(p)<1$。由 `exists_comap_intQpBar_eq`，取诱导 $A$ 的 $j:\Omega\to\overline{\mathbb Q}_p$。引理 `isPlaceOver_placeOfEmb` 表明 $A$ 也位于 $j|_K$ 所定义的处之上，由 `IsPlaceOver.unique`，这个处就是 $v$。

由 `exists_placeOfEmb_extension`，$j|_K$ 延拓为连续域同态 $i:K_v\to\overline{\mathbb Q}_p$，其拉回赋值与 $K_v$ 的标准赋值等价。比较赋值是否至多为 $1$，即得 $i$ 拉回的环是 $\mathcal O_v$。用 $i$ 给出代数结构，连同连续性、$j$ 的赋值环拉回等式及两映射在 $K$ 上相容，得到 `IsPadicAt`。应用 `nonempty_isCompletionEmb_of_isPadicAt` 得所求。 [处所对应的嵌入延拓到完备化](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean#l63-exists_placeofemb_extension) · [完备化嵌入给出分解群作用](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean#l49-nonempty_iscompletionemb_of_ispadicat) · [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=80#L73)

### L86 cocycleKer

令 $H=\{g:x(g)=0\}$。因 $a(1)=1$，余循环恒等式给 $x(1)=x(1)+x(1)$，所以 $1\in H$。若 $g,k\in H$，将 $g=(gk^{-1})k$ 代入，得 $0=x(g)=x(gk^{-1})+a(gk^{-1})x(k)=x(gk^{-1})$。由 `Subgroup.ofDiv`，$H$ 为子群。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=88#L86)

### L95 sah

设 $t=(\gamma g)^{-1}(g\gamma)$ 且 $x(t)=0$。由 $g\gamma=(\gamma g)t$ 和余循环恒等式，$x(g\gamma)=x(\gamma g)$。分别展开两边得 $x(g)+a(g)x(\gamma)=x(\gamma)+a(\gamma)x(g)$，移项就有 $(a(\gamma)-1)x(g)=(a(g)-1)x(\gamma)$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=96#L95)

### L100 cocycle_conj_eq_smul

记 $y=x(\gamma^{-1})$，假设 $a(g)y=y$，则 $x(g\gamma^{-1})=x(g)+y$。把余循环公式先用于 $(1,g\gamma^{-1})$，再用于 $(1,\gamma^{-1})$，两式相减并利用标量作用可加，得 $x(g)=a(1)x(g)$。对 $(1,g)$ 用同一公式并消去 $x(g)$，得 $x(1)=0$。因此 $x(\gamma)+a(\gamma)y=x(\gamma\gamma^{-1})=0$。最后展开
$$
x(\gamma g\gamma^{-1})=x(\gamma)+a(\gamma)\bigl(x(g)+y\bigr)=a(\gamma)x(g).
$$

[Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=101#L100)

### L116 IsPlaceOver.decompGroup_spec

设 $D=\operatorname{Dec}_\Gamma(A)$、$F=\Omega^D$。由 `IsPlaceOver.exists_isCompletionEmb` 选取等变嵌入 $j:\Omega\to\overline{\mathbb Q}_p$ 以及 $i:K_v\to\overline{\mathbb Q}_p$。$j(F)$ 被 $D$ 固定，所以借 `ringEquivFixedPoints` 得到 $\phi:F\to K_v$，满足 $i\circ\phi=j|_F$。对 $x\in K$，相容性给 $i(\phi(x))=i(x)$，由 $i$ 单射得 $\phi|_K$ 是完备化映射。

由 $j$ 和 $i$ 的赋值环拉回等式，$A\cap F=\phi^{-1}(\mathcal O_v)$，即 $K_v$ 标准赋值沿 $\phi$ 拉回的赋值环。$K$ 中存在 $v$ 赋值为 $\exp(-1)$ 的元素，所以拉回的赋值有非平凡值。其值群为循环离散值群的非平凡子群，赋值环因此是离散赋值环。复合 $A\cap F\xrightarrow{\phi}\mathcal O_v\to k_v$ 满射，因为由 `algebraMap_ResField_surjective`，$\mathcal O_K$ 的元素已给出 $k_v$ 的全部剩余类。满射的核是源环的极大理想，由 `quotientKerEquivOfSurjective` 得剩余域同构，故基数等于 $v.q$。$D$ 是闭分解群，对 $F$ 有已有的绝对 Galois 结构且保持 $A$，因此连同离散性和有限剩余域得到 `IsLocalGalois`。

最后设 $\pi\in K^\times$ 是 $A\cap K$ 的一致化元。由 `IsPlaceOver.isUniformiser_iff`，$\pi$ 的 $v$ 赋值为 $\exp(-1)$。$\phi$ 在 $K$ 上相容，所以 $\pi$ 的像在拉回赋值下仍有该值。比较同一赋值环上的等价赋值，并用 `isUniformiser_iff_of_isEquiv`，可知它在 $A\cap F$ 仍是一致化元。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=132#L116)

### L134 IsPlaceOver.exists_uniformiser

用 `valuation_exists_uniformizer` 取 $x\in K$，其 $v$ 赋值为 $\exp(-1)$。这个值非零，故可取单位群元素 $\pi=x$。由 `IsPlaceOver.isUniformiser_iff`，它是一致化元；由 `decompGroup_spec` 的第三项，其像在分解域中仍是一致化元。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=136#L134)

### L138 IsPlaceOver.ordRat_fixedFieldOf_decompGroup

`ordRat` 用选择算子从一条性质选取同态：对每个一致化元 $\pi$，$A(x)^n=A(\pi)^a$ 当且仅当 $n\,\operatorname{ord}(x)=a$。证明在 $K$ 与分解域 $F$ 上用于选择的谓词相同。若对 $F$ 的一致化元满足该性质，则对 $K$ 的也满足，因为 `decompGroup_spec` 保持一致化元。反之取 `exists_uniformiser` 给出的 $K$ 中的 $\pi_0$，其像在 $F$ 中仍是一致化元。任意 $F$ 的一致化元 $\pi$ 与 $\pi_0$ 赋值相同：两者值均小于 $1$，将它们分别代入对方的一致化元条件得两个反向不等式。所以对 $\pi_0$ 的等式也适用于任意 $\pi$。两谓词等同，选择给出的同态即相等。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=141#L138)

### L143 IsPlaceOver.exists_isFrob

在分解域的 `IsLocalGalois` 结构上用 `frobenius_spec`，取 $D$ 中的算术 Frobenius。`decompGroup_spec` 给分解域的剩余域大小为 $v.q$，代入并将群元素视为 $\Gamma$ 的元素即得。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=144#L143)

### L146 IsPlaceOver.ordRat_eq_zero_iff

由 `ordRat_fixedFieldOf_decompGroup`，把 $\operatorname{ord}_K$ 换为相对于分解域的阶。在分解域的局部 Galois 结构上用 `IsLocalGalois.ordRat_eq_zero`，即可得到阶为零与乘法赋值为 $1$ 等价。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=147#L146)

### L149 IsPlaceOver.ordRat_nonneg_iff

对 $x\in\Omega^\times$，写 $\operatorname{ord}_K(x)=a/d$，其中 $d>0$。取 `exists_uniformiser` 给出的分解域一致化元 $\pi$。由 `val_pow_eq_iff_mul_ordRat` 和两归一化阶相同，$A(x)^d=A(\pi)^a$。因 $0<A(\pi)<1$，右侧至多为 $1$ 当且仅当 $a\ge0$，即 $\operatorname{ord}_K(x)\ge0$。因 $d>0$，左侧至多为 $1$ 当且仅当 $A(x)\le1$，即 $x\in A$。 [乘法赋值的幂等式与有理阶](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean#l54-isuniformiserval_pow_eq_iff_mul_ordrat) · [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=152#L149)

### L156 IsPlaceOver.ordRat_ofBase

设 $\pi$ 是 `exists_uniformiser` 给出的一致化元，$a=-\log(v(x))\in\mathbb Z$。因为 $x\ne0$，由 $v(\pi)=\exp(-1)$ 得 $v(\pi^a)=\exp(-a)=v(x)$。`IsPlaceOver.isEquiv` 将等值关系传到 $A$，故 $x$ 和 $\pi^a$ 在 $\Omega$ 的像有相同赋值。将 `val_pow_eq_iff_mul_ordRat` 用于分解域并取左边幂指数 $1$，得到 $x$ 的像的阶为 $a$；用 `ordRat_fixedFieldOf_decompGroup` 换回 $K$ 的归一化。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=159#L156)

### L163 IsPlaceOver.ordRat_smul

任取有理数 $q=a/d$，其中 $d>0$，并取 $K$ 中的一个一致化元 $\pi$。由 `ordRat_ofBase`，$\pi$ 在 $A$ 与 $gA$ 上归一化后的阶都为 $1$，因为 $gA$ 仍在 $v$ 之上。对 $y=x^d/\pi^a$，有 $q\le \operatorname{ord}_A(x)$ 当且仅当 $\operatorname{ord}_A(y)\ge0$。因 $g$ 固定 $\pi$，同理 $q\le\operatorname{ord}_{gA}(gx)$ 当且仅当 $\operatorname{ord}_{gA}(gy)\ge0$。由 `ordRat_nonneg_iff`，这两个非负条件分别是 $y\in A$ 与 $gy\in gA$，而 `smul_mem_pointwise_smul_iff` 说明它们等价。两个阶对任意有理下界有相同判定，故相等。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=167#L163)

### L169 IsPlaceOver.ordRat_int_of_inertia_fixed

先由 `ordRat_fixedFieldOf_decompGroup` 把阶归一化到分解域。分解群内的惯性作用是原惯性作用的限制，所以假设给出 $x$ 被分解域的全部惯性元素固定。对 `decompGroup_spec` 给出的局部 Galois 结构应用 `IsLocalGalois.exists_ordRat_eq_intCast`，得到所需整数。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=171#L169)

### L176 IsPlaceOver.ramification_in_tower

设 $U$ 是 $\Gamma$ 的开子群，$L$ 是其固定域。令 $D=\operatorname{Dec}_\Gamma(A)$。因 $A$ 在 $v$ 和 $w$ 之上，由 `IsPlaceOver.unique` 知 $w$ 位于 $v$ 之上，可比较分歧指数及剩余次数。取 $V=U\cap D$，它是 $D$ 的开子群，正是 $A$ 对于 $L$ 的分解群，所以其固定域是 $L$ 上的分解域。对 $K$ 上的分解域及 $V$ 用 `IsLocalGalois.of_finite`。由两个位点的 `decompGroup_spec` 和 `ordRat_fixedFieldOf_decompGroup` 识别剩余域基数及归一化阶。得到自然数 $e',f'$ 满足
$$
[D:V]=e'f',\qquad q_w=q_v^{f'},\qquad \operatorname{ord}_L=e'\operatorname{ord}_K,
$$
且若惯性群包含于 $V$ 则 $e'=1$。

由 `absNorm_pow_inertiaDeg`，$q_w=q_v^f$，其中 $f$ 是 $w/v$ 的剩余次数。$q_v>1$，所以 $f'=f$。取 $K$ 中 $v$ 赋值为 $\exp(-1)$ 的一致化元 $\pi$。它经 $K\to\Omega$ 与 $K\to L\to\Omega$ 的像相同。由 `ordRat_ofBase`，其 $K$ 归一化阶是 $1$，所以同一个像的 $L$ 归一化阶是 $e'$。另一方面，`valuation_liesOver` 把 $w$ 对此像的赋值写成 $\exp(-e)$，其中 $e$ 是分歧指数；再次用 `ordRat_ofBase`，此阶等于 $e$。故 $e'=e$。

相对指数为 $\operatorname{relIndex}_D(U)=[D:U\cap D]=ef$。若 $U$ 包含惯性群，则惯性群同时包含于 $D$，所以包含于 $V$，于是 $e=1$。若 $U$ 包含 $D$，则 $V=D$，由 $ef=1$ 得 $e=f=1$。此时 $q_w=q_v$ 且 $\operatorname{ord}_L=\operatorname{ord}_K$。 [局部域有限扩张的分歧指数与剩余次数](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FLocalExtension.lean#l19-islocalgaloisof_finite) · [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=191#L176)

### L193 IsPlaceOver.decompGroup_le

由 `IsFrob`，$\phi$ 属于 $D=\operatorname{Dec}_\Gamma(A)$。由 `decompGroup_spec`，它恰是对分解域剩余域基数 $v.q$ 的算术 Frobenius，所以 `frobenius_spec` 给出 $\phi^n i$（$n\in\mathbb N$，$i$ 属惯性群）在 $D$ 中稠密。由 $\phi\in U$ 和惯性群包含于 $U$，所有这些乘积都在 $D\cap U$。开子群 $U$ 也是闭的，故 $D\cap U$ 在 $D$ 中闭，包含稠密子集即包含整个 $D$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean&view=source&end=196#L193)
