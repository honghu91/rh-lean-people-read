# 一阶提升上的限制与 Galois 扭转

### L17 PairRestrictBijective

PairRestrictBijective 要求由遗忘到测试的函子与 $B_{S,M}\to T$ 给出的限制比较，对系数对象 $N$ 在各次数的上同调都双射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGaloisTwist.lean&view=source&end=18#L17)

### L20 PairRestrictBijective.injective_restrictToPairs

$H$ 的第 $n$ 次条件使底层限制映射单射。restrictToPairs 再把该值送入总次数的分次直和，分次嵌入 of 仍单射，故复合单射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGaloisTwist.lean&view=source&end=21#L20)

### L26 PairRestrictBijective.exists_hodgeTateMap_eq

先对 $h$ 归纳说明 contractionPow $h$ 是纯分次 $h$ 的类。零次由定义，归纳步将纯分次类和一次收缩类复合，次数相加（comp_of）。再与次数 $q$ 的 Hodge 类复合，得到 $q+h$ 次的单一分量。$H$ 在这个次数满射，取该分量的原像，嵌回总分次即得到所求的 $\xi$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGaloisTwist.lean&view=source&end=29#L26)

### L31 HodgeTatePair.existsUnique_hom

固定底层测试态射 $f$。源的模是有限自由模，所以用 semilinearOfBasis 定义唯一的半线性映射，把第 $i$ 个标准基向量送到 $v_i$。与 $f$ 组成所求配对态射。任一具有这些数据的态射在底层相同，半线性分量又由基上的值决定，故相等。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGaloisTwist.lean&view=source&end=33#L31)

### L35 HodgeTatePair.isSquareZero_toGeneric

由 exact_mulMu_proj 的满射性，将 $t\in T$ 提升到加厚环，并在平方零扩张的模部取零，得 $B_{S,M}\to T$ 满射。核中的元素在第一因子中属于加厚投影的核，在第二因子中只有平凡平方零扩张的模分量。两核元素相乘，第一分量由 ker_thickeningProj_sq 消失，第二分量也因平方零乘法为零，故核平方为零。 [加厚上的短正合列](/proof/notes?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean#l191-thickeningoverexact_mulmu_proj) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGaloisTwist.lean&view=source&end=39#L35)

### L43 IsChartCovered.pairRestrictBijective

令 $V$ 为所有图的像子函子之并。每个域值点进一张开图，由 isLocallyEverything_of_open_cover 得 $V$ Zariski 局部包含所有点。测试上的泛纤维系数有幂等分解性质（hasPartitions_periodAlg）。配对上的同一性质由沿幂等元切割测试并保留秩得到。切割的配对态射在模上送标准基到对应基，底层分解和 existsUnique_hom 使其具有唯一分解性质，乘积分解由测试系数继承。故可在测试侧用 hasZariskiDescent_genericOver 代入 $V(T)$，配对侧代入其在 $X(B_{S,M})$ 中的逆像，两次替换都保持上同调。

剩下的限制用 HasUnivPoints.isBijective。对 $S$ 上 $T$ 值的图中点，选图 $a$ 和其表示 $\zeta:R_a\to T$。提升每个坐标值到加厚环，并赋予配对 $(S,T^n)$ 的第 $i$ 个标准基向量作模分量。toGeneric 的核平方为零，故由 etale_polyEval_iff 有唯一图坐标环提升 $s:R_a\to B_{S,T^n}$ 满足这些坐标值。其图中点降回给定点，而且配对系数与原测试的标量系数相同。 [由通用点得到比较双射](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean#l191-comparisonhasunivpointsisbijective) · [平展图在平方零扩张上的提升](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean#l55-etale_polyeval_iff)

若在目标配对 $D$ 上有一点，其约化沿 $f:S\to D.\mathrm{test}$ 来自给定点，则图的开性与平方零性质使整个提升仍在同一张图（IsOpenSub.mem_of_isSquareZero）。选其环态射 $\psi$。图点的单射性保证 $\psi$ 与沿 $f$ 的 $s$ 有同一约化。每个坐标的加厚分量之差落在投影核，由 exact_mulMu_proj 唯一写为 $\mathrm{mulMu}(t_i)$。模分量直接给出目标模元素 $m_i$。于是配对态射必须送第 $i$ 个基向量到 $(t_i,m_i)$，由 existsUnique_hom 唯一存在。比较坐标，再用平展提升的唯一性，得该态射把通用图点送到给定点。由此满足所需通用性，最后沿前述两个上同调等价传回原限制比较。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGaloisTwist.lean&view=source&end=72#L43)

### L78 PadicTest.structMap_twist

两边看作从 $O_C[1/p]=\mathbb C_p$ 出发的环同态。在整数环上，由 structMap_coe 和 twist 的定义，它们逐元素一致。用 IsLocalization.ringHom_ext 得到在任意 $z$ 上的等式。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGaloisTwist.lean&view=source&end=80#L78)

### L84 thickeningOver.mulMu_twist

把 $t$ 写成加厚环中元素 $x$ 的投影。由 mulMu_thickeningProj，$\mathrm{mulMu}_c(t)$ 是 $x$ 乘 $\mu$ 的像。扭转后的结构映射等于在 $A_{\inf}$ 上先施 $g$ 再映入原加厚环，这由 Witt 系数上的 tiltMap_comp 给出。Lift.mu_sq_dvd_smul_mu_sub 给出 $g^{-1}\mu=\chi(g^{-1})\mu+\mu^2 a$。其中 $\mu^2$ 在扭转后的加厚环消失，因为 $\mu$ 属于投影的核且核平方为零。于是原乘 $\mu$ 的像变成扭转后乘 $\chi(g^{-1})\mu$ 的像。用唯一提升把该标量的加厚环乘法下推到 $T$（mulMu_proj_mul），得到公式中的 $c.\mathrm{structMap}(\chi(g^{-1}))\,t$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGaloisTwist.lean&view=source&end=93#L84)

### L97 twistGenericCoeff

每个分量是在同一泛纤维环 $R[1/p]$ 的加法群上的恒等。扭转只更改结构映射，同一环态射仍给出两侧泛纤维的映射，所以这些分量自然。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGaloisTwist.lean&view=source&end=98#L97)

### L102 HodgeTatePair.galTwist

将配对的底层测试按 $g$ 扭转而保持秩。态射的底层部分按测试扭转，半线性分量保持原值。底层扭转保持恒等与复合，模的运算保持不变，故给出配对范畴的自函子。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGaloisTwist.lean&view=source&end=103#L102)

### L107 HodgeTatePair.twistForms

每对 $(S,n)$ 的底层泛纤维环和自由模均保持，故外代数的分量取恒等。态射对这些模分量的作用在扭转前后相同，所以得到自然变换。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGaloisTwist.lean&view=source&end=108#L107)

### L110 HodgeTatePair.contractionPow_galTwist

对 $h$ 归纳。$h=0$ 时是到外代数零次的投影所给的态射类。限制和两个恒等分量的复合保留该投影（map_homClass 与 homClass_comp）。归纳步展开 contractionPow，用 map_comp_assoc 和 Cocycle.map_cohomClass_restrict 处理复合与限制。contractionCocycle.cohomClass_naturality 的交换方块使比较映射越过一次收缩类，该方块逐分量由定义成立。对余下 $h$ 次收缩用归纳假设，所得就是原来的 $h+1$ 次收缩类。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGaloisTwist.lean&view=source&end=116#L110)
