# 配对范畴、平方零提升和收缩类

### L17 类型类实例 L17

moduleCoeff 由给定函子与取底层加法群的函子组成。它们都在态射上保持加法，故复合仍为加性函子。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=18#L17)

### L22 PadicTest.nearZeros

对 $y$ 取见证 $a\in I$，要求凡使 $1-a$ 成为单位的测试态射都使 $y$ 落在相应的 $\kappa$ 中。零向量可取 $a=0$。若 $y,z$ 分别有见证 $a,b$，和可取 $1-(1-a)(1-b)=a+b-ab$，它仍属于 $I$。一个乘积成为单位时两个因子均为单位，故和落在对应子模。标量倍数沿用原见证，因每个 $\kappa$ 都对子模标量乘封闭。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=24#L22)

### L30 genericTestOver

先取测试的泛纤维代数 $S[1/p]$，再沿 $\Omega\to\mathbb C_p$ 限制标量。测试环性质在局部化下保持，故泛纤维确实给出 TestOver $\Omega$ 的对象。态射和函子律沿原泛纤维函子取得。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=31#L30)

### L41 HodgeTatePair

一个 Hodge–Tate 配对包含 $p$ 进测试 $S$ 与自然数秩 $n$，约定其模为 $T^n$，其中 $T=S[1/p]$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=43#L41)

### L48 HodgeTatePair.GenericRing

对配对忘去秩，由 genericOver 取其底层测试的泛纤维 $k$-代数。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source#L48)

### L50 HodgeTatePair.instCategory

配对间的态射由底层测试态射 $f:S\to S'$ 与沿泛纤维映射半线性的 $\phi=(\phi_0,\phi_1):M\to T'\times M'$ 组成。恒等态射取 $(0,\mathrm{id})$。若下一态射为 $(g,\psi)$，则模分量取 $m\mapsto(g_T(\phi_0(m)),0)+\psi(\phi_1(m))$。这一公式保持加法并沿 $g_Tf_T$ 半线性。逐分量代入，恒等公理由零分量和恒等分量得出，结合律由标量映射的函子性及加法结合律得出。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=56#L50)

### L59 HodgeTatePair.toTest

对象只保留测试，态射只保留底层测试态射。恒等和复合的第一分量按测试范畴定义，故遗忘给出函子。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source#L59)

### L63 HodgeTatePair.toHodgeTest

把 $(S,M)$ 送到 $(T,M)$，态射用泛纤维环映射与半线性映射的第二分量。配对的复合公式在第二分量化成这两个半线性映射的复合，恒等也化成恒等。由 HodgeTest.hom_ext 得函子律。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=64#L63)

### L68 HodgeTatePair.PairRing

取加厚环 $B_S$ 到 $T$ 的投影与平凡平方零扩张 $T\oplus M\to T$ 的投影之环拉回。元素形如 $(b,(t,m))$，其中 $b$ 投影为 $t$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=69#L68)

### L73 HodgeTatePair.pairAlg

配对态射 $(f,\phi_0,\phi_1)$ 将 $(b,(t,m))$ 送到 $(f_B(b)+\mathrm{mulMu}(\phi_0(m)),(f_T(t),\phi_1(m)))$。加厚增量投影为零，由投影的自然性，像仍在拉回中。公式保持和、$1$ 及 $k$ 的像。验证乘法时，两个加厚增量的积为零，因为它们在平方零核中。增量乘加厚环元素只依赖该元素的投影，因此乘法中的两个交叉项恰好对应平方零扩张模分量的乘法，这用到 $\phi$ 的半线性。恒等态射的增量为零。复合时，乘 $\mu$ 映射的自然性把第一个增量沿下一态射传过去，两项之和就是配对复合的标量分量所给的增量。 [乘 μ 的增量投影为零](/proof/notes?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean#l178-thickeningoverproj_mulmu) · [加厚环的作用通过投影](/proof/notes?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean#l181-thickeningovermulmu_proj_mul) · [乘 μ 映射的自然性](/proof/notes?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean#l185-thickeningovermap_mulmu) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=82#L73)

### L85 HodgeTatePair.toSqZero

取环拉回的第二投影。pairAlg 的第二分量正按平方零扩张函子的态射作用，故投影为自然变换。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=86#L85)

### L89 HodgeTatePair.toGeneric

先取 toSqZero 的第二投影，再取 $T\oplus M\to T$ 的底代数投影，两次投影的自然性给出该自然态射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source#L89)

### L93 HodgeTatePair.formCoeff

通过 toHodgeTest 取 $(T,M)$，再应用 Hodge 系数函子，得到 $\bigwedge_T M$ 的底层阿贝尔群。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source#L93)

### L97 HodgeTatePair.scalarCoeff

沿遗忘到底层测试的函子限制 genericCoeff，每个配对取得其泛纤维 $T$ 的加法群。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source#L97)

### L99 HodgeTatePair.instActF

genericCoeff 上 $k$ 的作用给出自然自态射。预合成到配对范畴，将自然自态射送到限制后的自然自态射，并保持恒等与复合，所以得到 scalarCoeff 的系数作用。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=100#L99)

### L106 HodgeTatePair.contractionCocycle

对态射 $f$，记 $A_f$ 为模分量诱导的外代数映射，$D_f$ 为用标量分量定义的收缩。若 $v$ 是一次生成元，则 $A_f(vx)=\phi_1(v)A_f(x)$，$D_f(vx)=\phi_0(v)A_f(x)-\phi_1(v)D_f(x)$。对可复合的 $f,g$，证明 $A_{gf}=A_gA_f$ 和 $D_{gf}=A_gD_f+D_gA_f$。对标量，外代数映射给出底环映射的复合而收缩为零。对和用可加性。对 $vx$，把两条公式代入，并用上一节的态射复合公式合并标量分量与模分量。由左乘归纳得到两个恒等式，第二个就是收缩的余循环律。 [配对态射的复合公式](/proof/notes?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean#l50-hodgetatepairinstcategory) · [左乘一次生成元的收缩公式](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l521-contraction_iota_mul) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=111#L106)

### L115 HodgeTatePair.contractionPow

零次取外代数到零次标量部分的投影所给的态射类。模映射保持外代数次数，故投影自然。第 $h+1$ 次是一次收缩余循环的类与第 $h$ 次的 Yoneda 复合，即先收缩一次再施用已有类。 [零次投影与外代数映射相容](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l507-algebramapinv_exteriormap) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=118#L115)

### L121 HodgeTatePair.wedgePairing

在每个配对上取外代数乘法诱导的双线性配对。它是 exteriorAlg.mulPairing 沿 toHodgeTest 的限制，所以自然。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=122#L121)

### L124 HodgeTatePair.act_comp_contractionPow

对 $h$ 归纳。零次是取标量部分，algebraMapInv 的 $k$ 线性使作用移到输出。归纳步中，半线性映射所用的泛纤维环同态保持 $k$ 的像，所以一次收缩与乘 $t$ 交换。由 contractionCocycle.cohomClass_naturality 在类上得到同一交换方块。把作用移过这一次收缩，再用归纳假设与复合对标量的线性，得到整体的 $t$ 倍。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=131#L124)

### L133 HodgeTatePair.scaleModule_comp_contractionPow

对 $h$ 归纳。零次投影仅取外代数的零次部分，缩放模对它无影响。记 $s_t$ 为各外代数上由模乘 $t$ 诱导的映射。它在齐次次数 $r$ 上乘 $t^r$。态射的外代数映射 $A_f$ 保持次数并相对于保 $t$ 的环映射半线性，故 $A_fs_t=s_tA_f$。收缩 $D_f$ 将正次数降低一次且杀掉标量，所以在正次数上 $D_fs_t=t\,s_tD_f$，两边在零次都为零。由余循环类的自然性，这些交换关系也成立于类。展开第 $h+1$ 次，把缩放移过第一次收缩并由标量作用引理提出一个 $t$，余下的缩放由归纳假设给出 $t^h$。总因子是 $t^{h+1}$。 [收缩的定义](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l512-contraction) · [收缩幂上的标量作用](/proof/notes?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean#l124-hodgetatepairact_comp_contractionpow) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean&view=source&end=145#L133)
