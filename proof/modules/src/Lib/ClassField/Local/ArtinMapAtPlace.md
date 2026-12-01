# 局部 Artin 映射、范数与驯惯性

### L21 isOpen_of_forall_pow_mem

在特征零的完备赋范域 $K_w$ 上，$y\mapsto y^n$ 在 $1$ 处的严格导数是非零的 $n$。由 `HasStrictDerivAt.map_nhds_eq`，该映射的值域是 $1$ 的邻域。沿 $K_w^\times\to K_w$ 拉回此邻域，其中每个元素都有 $n$ 次根，而根因其 $n$ 次幂非零也非零。于是这个邻域包含于 $T$，由 `Subgroup.isOpen_of_mem_nhds`，$T$ 开。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=24#L21)

### L28 continuous_hom_locField_units

由 `continuous_iff_isOpen_ker`，对任一连续有限阶特征 $\chi$，只须证明 $\chi\circ f$ 的核开。其在目标中的导出特征 $\bar\chi$ 有开核，因为值域采用离散拓扑。目标紧，开核的指数 $n$ 有限且正；目标的每个 $n$ 次幂都在核中。由 $f$ 保持幂，$\chi\circ f$ 的核也含源群的全部 $n$ 次幂。用 `isOpen_of_forall_pow_mem` 即得。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=32#L28)

### L38 inertiaAbove

一个 Galois 元素属于 `inertiaAbove S`，当且仅当存在 $v\in S$ 及一个位于 $v$ 之上的 $\Omega$ 的赋值环 $A$，使该元素属于 $A$ 的惯性群。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=39#L38)

### L50 IsPlaceOver.isLocalArtin_localArtin

记 $D=\operatorname{Dec}_\Gamma(A)$、$F_0=\Omega^D$、$W=K_w$，并以 $c_{F_0},c_W$ 表示 `classOfInv`。由 `classOfInv_bijective` 和 `exists_hom_abelianLift_eq`，将关于 $(\chi,y)$ 双加性的 $-c_W^{-1}((\chi,y)_W)$ 表示为 $\chi$ 在某群同态 $f(y)\in D^{\mathrm{ab}}$ 上的值。因此 $c_W(\chi(f(y)))=-(\chi,y)_W$。

对 $x\in K^\times$，用 $j$ 将 $F_0$ 的循环类送到完备化中的类。等变性和两嵌入在 $K$ 上相容，保证逐个余循环值的像正是 $(\chi,x)_W$。取 $K$ 中 $w$ 赋值为 $\exp(-1)$ 的一致化元，它在 $F_0$ 和 $W$ 的归一化阶都为 $1$（分别用 `exists_uniformiser` 与 `IsPadicAt.isUniformiser_iff`），且两剩余域大小都是 $w.q$。故用 `pairMapH2_classOfInv`，此映射将 $c_{F_0}(r)$ 送到 $c_W(r)$。将 $-(\chi,x)_{F_0}$ 写成 $c_{F_0}(r)$ 并在 $W$ 中比较，由 $c_W$ 单射得 $r=\chi(f(x))$，因而 $f$ 在 $K^\times$ 上也满足 $F_0$ 的公式。

这证明定义 `localArtin` 时使用的选择谓词有见证，故所选同态也满足 $F_0$ 的公式。由 $c_{F_0}$ 单射及 `abelianization_ext`，它和 $f$ 在 $K^\times$ 上一致。两者都由 `continuous_hom_locField_units` 连续，而 $K^\times$ 在 $W^\times$ 中稠密，故两者相等。这同时给出完备化和分解域的两个公式。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=68#L50)

### L76 IsPlaceOver.localArtin_adeleNorm

记 $u=w|_k$、$V=k_u$、$W=K_w$。配置由局部域嵌入组成的塔。对自然映射 $V\otimes_{\mathbb A_{k,f}}\mathbb A_{K,f}\to W$，在 $w$ 处取值，$1\otimes\operatorname{singleAdele}_w(x)$ 的像为 $x$，所以它满射。令 $M$ 为乘以只在 $w$ 处取 $y$ 的伊代尔所诱导的线性映射。由于 $\mathbb A_{k,f}\to V$ 满射，每个张量积元素可写成 $1\otimes z$；若它在取值核中，则 $z_w=0$。此时 $M(1\otimes z)=1\otimes z$，因为其他处的伊代尔分量都是 $1$。商空间与 $W$ 同构，$M$ 在商上是乘以 $y$。由 `det_eq_det_mul_det` 和 `det_baseChange`，$\operatorname{localNorm}(y)$ 等于域范数 $N_{W/V}(y)$，商空间构造也给出 $W/V$ 有限。

取 $W\hookrightarrow\overline{\mathbb Q}_p$ 的完备化嵌入和 $i:\Omega\to\overline{\mathbb Q}_p$。把前者限制到 $V$，后者改为 $i\circ j$。由 `v_locMap_le_one`，拉回的整数环为 $\mathcal O_u$；域嵌入相容性给出对 $k$ 的相容公式，拉回的处为 $A'=j^{-1}(A)$，位于 $u$ 之上。因此 `nonempty_isCompletionEmb_of_isPadicAt` 给出 $V$ 的完备化嵌入结构。两分解群 $D,D'$ 分别在 $\overline{\mathbb Q}_p$ 上作为 $W,V$ 的 Galois 群作用。由 `exists_galois_restrict`，取连续同态 $\phi:D\to D'$，在 $\overline{\mathbb Q}_p$ 上给出同一个自同构。它的像 $I$ 是 $W$ 的点态固定群，且开。利用 $i,j$ 单射、两个嵌入的等变性和 $j(\psi(g)x)=g\,j(x)$，可知 $\psi(g)$ 和 $\phi(g)$ 在 $\Omega$ 上作用一致，故相等。

现证范数的符号等式。任取 $D'$ 上的特征 $\chi$。由 `exists_resH2_classOfInv_eq`，把 $I$ 上的循环类 $(\chi|_I,y)$ 写成 $V$ 中某 $c_V(r)$ 的限制。令 $d=[D':I]=ef$，后一个等式由 `IsLocalGalois.of_finite`。对该限制类用 `cyclicClass_corestrictH0`，并用 `corestrictH0_ofBase_eq_norm`，得到 $(\chi,N_{W/V}y)=c_V(dr)$。另一方面，`pairMapH2_classOfInv` 把 $c_V(r)$ 送到 $c_W(dr)$，因为底层一致化元在 $W$ 的阶为 $e$、剩余域基数升到 $f$ 次幂。沿 $\phi$ 拉回正好是先限制到 $I$ 再利用 $D\simeq I$，故 $(\chi\circ\phi,y)=c_W(dr)$。根据两处 Artin 公式，$c_V,c_W$ 的单射性给出 $\chi$ 在 $N_{W/V}y$ 的符号和在 $\phi(g)$ 的类上的值同为 $-dr$。连续特征分离拓扑交换化的点，故两个符号相等。

最后，若 $\ker\chi=I$ 且 $\chi$ 杀掉 $x$ 的符号，由 $V$ 的 Artin 公式有 $(\chi,x)=0$。因为 $I$ 的固定域为 $W$，`cyclicClass_eq_zero_iff_norm` 给出 $x=N_{W/V}y$。代回最开始的范数等式，得到所需的局部范数原像。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=120#L76)

### L124 IsPlaceOver.denseRange_localArtin

取诱导 $A$ 的完备化嵌入。由 `mem_of_forall_abelianLift`，只须证明任何在像的闭包上平凡的连续特征 $\chi$ 本身平凡。对每个 $y\in K_w^\times$，该特征在 $\operatorname{Art}(y)$ 上的值为零，所以 `isLocalArtin_localArtin` 使 $(\chi,y)=0$。用 `char_eq_zero_of_cyclicClass_eq_zero` 得 $\chi=0$，从而像的闭包是整个拓扑交换化。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=128#L124)

### L132 IsPlaceOver.exists_frob_inv_eq_localArtin

在完备化嵌入中，`IsPadicAt.isUniformiser_iff` 把 $v(x)=\exp(-1)$ 变成一致化元条件。由 `IsLocalArtin.exists_frob_of_isUniformiser`，$x$ 的符号是某算术 Frobenius $s$ 的逆。用 `IsFrob.map` 沿等变嵌入拉回，再代入赋值环拉回等式和 `IsPadicAt.residueCard_eq`，得到 $s$ 是 $A$ 上的 $w.q$-Frobenius。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=135#L132)

### L139 IsPlaceOver.exists_inertia_eq_localArtin

设 $\pi$ 是完备化的一致化元。因为 $v(x)=1$，$x\pi$ 也是一致化元。由 `exists_frob_inv_eq_localArtin`，$\pi,x\pi$ 的符号分别为 $[\phi^{-1}],[\psi^{-1}]$，其中 $\phi,\psi$ 都是 $w.q$-Frobenius。由乘法性，$x$ 的符号为 $[\psi^{-1}\phi]$。它对剩余域作用平凡，因为两个 Frobenius 的剩余作用相同，故代表元属于惯性群。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=142#L139)

### L146 IsPlaceOver.exists_localArtin_eq

取 $\pi$ 的符号为 $[\phi^{-1}]$，其中 $\phi$ 是 $w.q$-Frobenius。设 $s=g\phi^n$；由 $g^{-1}$ 与 $\phi^n$ 对剩余域的作用同为 $w.q^n$ 次幂，$s$ 属于惯性群。令 $H$ 为整局部单位群的 Artin 像。每个整单位都能嵌成整单位伊代尔，反过来整单位伊代尔在 $w$ 的分量也是整单位。由 `isCompact_idelesUnitOff_empty` 及分量映射和 Artin 映射的连续性，$H$ 紧且闭。

任取杀掉 $H$ 的连续特征 $\chi$。用 `existsUnique_unramified_char` 取惯性上平凡且在 $\phi$ 上与 $\chi$ 取值相同的特征 $\psi$。两者在 $\pi$ 的符号上相同；在整单位的符号上也都平凡，其中 $\psi$ 的平凡性用 `exists_inertia_eq_localArtin`。每个 $K_w^\times$ 元素是整单位乘 $\pi$ 的整数次幂，所以两特征在整个 Artin 像上一致。由 `denseRange_localArtin` 和连续性，它们处处相同。于是 $\chi([s])=\psi([s])=0$。由闭子群的特征判据，$[s]\in H$。取符号为 $[s]$ 的整单位 $a$，则 $a\pi^n$ 的赋值是 $\exp(-n)$，符号为 $[s][\phi]^{-n}=[g]$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=159#L146)

### L163 IsPlaceOver.artinAt_eq_of_localArtin_eq

由 `IsPlaceOver.exists_smul`，取 $t\in\Gamma$ 把 $A$ 送到 $w$ 的选定处 $A_w$。由 `smul_eq_comap`，$A_w$ 等于沿 $t^{-1}$ 拉回的 $A$。取 $k=K$、$j=t^{-1}$、$\psi(g)=tgt^{-1}$ 应用 `localArtin_adeleNorm`。等变关系来自群乘法；同一域上的局部范数是恒等映射，由 `adeleNorm_finAdeleIncl` 取局部分量并用扩张次数 $1$ 可见。因此 $x$ 在 $A_w$ 的符号为 $[tgt^{-1}]$。再映入 $\Gamma$ 的拓扑交换化时，共轭代表具有同一像，所以 $\operatorname{artinAt}(w,x)=[g]$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=170#L163)

### L172 IsPlaceOver.abelianLift_artinAt

取局部 Artin 符号的任一分解群代表 $g$。由 `artinAt_eq_of_localArtin_eq`，$\operatorname{artinAt}(w,x)$ 在 $\Gamma$ 的交换化中也由 $g$ 代表。两边均等于 $\chi(g)$（用乘法记号）。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=174#L172)

### L176 IsPlaceOver.abelianLift_artinAt_principal

由 `abelianLift_artinAt`，左边的特征值可在 $A$ 的分解群中计算。取一个 `IsCompletionEmb` 并对 $x\in K^\times$ 应用 `isLocalArtin_localArtin` 的分解域公式。主伊代尔在 $w$ 处的分量是 $x$ 的像。循环类由特征和系数余循环构成，限制到分解群等于使用限制后的特征与同一个 $x$，因此给出右边的负限制类。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=180#L176)

### L182 IsPlaceOver.abelianLift_artinAt_eq_one_iff

由 `IsClassOfInv`，将特征值以加法记号送入 `classOfInv` 时，所得类为零当且仅当原乘法特征值为 $1$。由 `abelianLift_artinAt_principal`，所得类是上述限制类的相反数；其为零当且仅当限制类为零。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=185#L182)

### L192 IsPlaceOver.localArtin_tame_symbol

取完备化嵌入 $i:K_w\to\overline{\mathbb Q}_p$ 和 $j:\Omega\to\overline{\mathbb Q}_p$，记目标赋值为 $B$。把 $\pi,u,y$ 分别送到目标中的相应元素。由两嵌入在 $K$ 上相容及 `IsPadicAt.isUniformiser_iff`，$\pi$ 在 $K_w$ 中的像仍是一致化元。令 $q=w.q$、$n=q-1$。由剩余域大小与 `valuation_residueCard_lt_one`，$B(q)<1$，故 $B(n)=1$。又 $q>1$，所以 $n>0$，且 $j(y)^n=i(\pi)$ 给出 $j(y)\ne0$。

由 `IsLocalArtin.exists_frob_of_isUniformiser`，取 $\phi$ 为 $q$-Frobenius，$\pi$ 的符号为 $[\phi^{-1}]$。模 $n$ 的圆分特征在惯性群上为 $1$，因为 $n$ 在赋值环中是单位；在 $\phi$ 上也为 $1$，因为 $q\equiv1\bmod n$。由 `frobenius_spec`，Frobenius 幂与惯性元素的乘积稠密，且圆分特征的核开而闭，所以该特征处处平凡。于是 `exists_kummer_cocycle` 为每个 $z\in K_w^\times$ 给出 Kummer 特征 $f_z$，其在 $g$ 处的值对应于 $g(r_z)/r_z$，其中 $r_z^n=i(z)$。选择不同的根给出同一比值。

以 $\chi_z$ 表示 $f_z$ 通过 $\mathbb Z/n\hookrightarrow\mathbb Q/\mathbb Z$ 所给的特征。Kummer 杯积 `kummer_cup_eq_neg_cyclicClass` 给出 $f_u\cup f_\pi=-(\chi_\pi,u)$ 和 $f_\pi\cup f_u=-(\chi_u,\pi)$，配对使用 $\mathbb Z/n$ 中的乘法和单位根映射。由乘法配对对称及 `cupProduct_flip`，这两个杯积互为相反数。代入 Artin 不变量公式及 $\operatorname{Art}(u)=[s]$、$\operatorname{Art}(\pi)=[\phi^{-1}]$，由 `classOfInv` 和 $\mathbb Z/n\hookrightarrow\mathbb Q/\mathbb Z$ 的单射性得 $f_\pi(s)=f_u(\phi)$。所以 $s(j(y))/j(y)=\phi(r_u)/r_u$。 [Kummer 杯积与循环类的符号公式](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean#l113-kummer_cup_eq_neg_cyclicclass)

因为 $B(i(u))=1$ 且 $n>0$，$r_u$ 的赋值为 $1$。Frobenius 条件给出 $\phi(r_u)-r_u^q$ 的赋值小于 $1$；除以 $r_u$ 后，因 $r_u^{q-1}=i(u)$，得到 $s(j(y))/j(y)\equiv i(u)$ 模目标极大理想。值小于 $1$ 的元素组成加法群，所以减去同一个 $i(x)=j(x)$，两差值同时落在该群中或同时不落在其中。利用 $i$ 拉回的是 $K_w$ 的等价赋值、$j$ 拉回的是 $A$，以及 $j$ 的等变性，这恰是所需的双向等价。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=220#L192)

### L234 IsPlaceOver.exists_tameGenerator

固定 $K$ 中的一致化元 $\pi$，对每个满足 $A(n)=1$ 的 $n$ 选 $y_n$ 使 $y_n^n=\pi$。这样的 $n$ 正，且 $y_n\ne0$。记 $C_n$ 为所有使 $g(y_n)/y_n$ 成为原始 $n$ 次单位根的 $g$。$g$ 对 $y_n$ 的取值按离散拓扑连续，由 `isClosed_setOf_smul`，$C_n$ 闭；惯性群闭且紧。

对任意有限组指数取积 $N$，则 $A(N)=1$。取原始 $N$ 次单位根 $\zeta$。$\zeta y_N$ 与 $y_N$ 同为 $\pi$ 的 $N$ 次根，由 `exists_inertia_smul_eq_of_pow_eq`，取惯性元素 $s$ 使 $s(y_N)=\zeta y_N$。对组内 $n$ 写 $N=kn$，则 $y_N^k$ 与 $y_n$ 都是 $\pi$ 的 $n$ 次根。由 `smul_root_eq_ratio_mul`，惯性对两根给出同一个比值，故 $s(y_n)/y_n=\zeta^k$，它的阶恰是 $n$。因此 $s$ 同时属于该有限组的所有 $C_n$。用紧空间中闭集的有限交性质，取公共的惯性元素 $\gamma$；配以上述 $\pi,y_n$ 即得全部条件。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=245#L234)

### L249 IsPlaceOver.tameGenerator

从 `exists_tameGenerator` 所得存在性里选取惯性元素。该选择的见证性质给出它对每个在 $A$ 处为单位的正整数指数所满足的原始根条件。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source#L249)

### L254 IsPlaceOver.tame_inertia

由选定驯生成元的性质取 $\pi,y$，使 $y^n=\pi$ 且生成元在 $y$ 上给出原始 $n$ 次单位根。由 `decompGroup_spec`，$\pi$ 在分解域仍是一致化元。把 $f$ 限制到该分解群内的惯性群；近 $1$ 平凡的假设沿包含映射拉回，故限制的核是开子群，而 $f^n=1$ 的假设仍成立。对分解域用 `IsLocalGalois.tame_inertia`，由原始根条件得任意 $f(s)$ 是生成元像的自然数次幂。若 $\phi$ 是 $q$-Frobenius，则它属于分解群，局部定理的共轭公式给出 $f(\phi s\phi^{-1})=f(s)^q$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=261#L254)

### L265 IsPlaceOver.exists_localArtin_eq_tameGenerator

记 $\gamma$ 为所选驯生成元、$q=w.q$。$\gamma^{-1}$ 属于惯性群，因此在剩余域上作用为恒等。用 `exists_localArtin_eq` 的 $n=0$ 情形，得到赋值为 $1$、符号为 $[\gamma]$ 的 $u$，赋值条件使它属于 $\mathcal O_w^\times$。因为 $A(q)<1$，$A(q-1)=1$。由驯生成元的性质，取一致化元 $\pi$ 和 $y^{q-1}=\pi$，使 $\zeta=\gamma(y)/y$ 为原始 $q-1$ 次单位根。

令 $r$ 为 $u$ 的剩余类、$d$ 为 $r$ 的阶。$u^d$ 模 $w$ 同余于 $1$，其局部符号为 $[\gamma^d]$。由 `localArtin_tame_symbol` 和 `inertia_pow_smul_div`，有 $\zeta^d=\gamma^d(y)/y\equiv1$ 模 $A$ 的极大理想。因 $q-1$ 在 $A$ 处是单位，`eq_of_val_sub_lt_one` 使两个同余的 $q-1$ 次单位根实际相等。因此 $\zeta^d=1$，从原始性得 $q-1\mid d$。而剩余乘法群大小为 $q-1$，$r$ 的生成子群大小为 $d$，故等于整个群。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=276#L265)
