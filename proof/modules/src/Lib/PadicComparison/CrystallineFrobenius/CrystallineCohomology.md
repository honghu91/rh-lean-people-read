# 整系数上同调、周期比较与晶体 Frobenius 同余

### L51 finite_padic_cohomology

选 $\Omega\to\mathbb C_p$ 的代数嵌入。原始比较的有限性结论配合几乎系数的无环性，给这里常系数模 $p$ 上同调的有限性。再用整系数有限性引理得到 $\mathbb Z_p$ 系数上同调有限生成。 [原始比较与有限性](/proof/notes?file=src%2FLib%2FPadicComparison%2FPrimitive%2FPrimitiveComparison.lean#l58-finite_and_primitive_comparison) · [整系数上同调的有限性](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FEllAdicCohomology.lean#l81-finite_h_elladiccoeff) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystallineFrobenius%2FCrystallineCohomology.lean&view=source&end=54#L51)

### L56 类型类实例 L56

有理上同调由整系数上同调沿 $\mathbb Z_p\to\mathbb Q_p$ 基变换得到。L51 给出的有限生成性在该基变换下保持。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystallineFrobenius%2FCrystallineCohomology.lean&view=source&end=57#L56)

### L64 ellAdicCohom.continuous_galoisAction

把 $x$ 写成有限个纯张量之和即可。对一项 $a\otimes t$，在 $g_0$ 处平移到单位元，令 $L$ 为 $s\mapsto l(g_0(a\otimes s))$。整上同调有限生成，故其在 $L$ 下的像紧。给定零邻域，由其有界性和 $p^k\to0$ 选 $k$，使 $L(p^kH)$ 落入该邻域。整系数模 $p^k$ 短正合列把模 $p^k$ 化为一次系数映射，并给出其核在 $p^kH$ 中的判据。由真性所给的上同调连续性，$t$ 的模 $p^k$ 像从 $R$ 上添加有限个 $\Omega$ 元素的子代数拉回。固定这些元素的 Galois 元素构成单位邻域，因此在这个邻域上 $gt-t$ 的模 $p^k$ 像为零。于是 $L(gt-t)$ 落在所给零邻域，得到每一项、进而整个有限和的连续性。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystallineFrobenius%2FCrystallineCohomology.lean&view=source&end=81#L64)

### L94 toTwistAlg

逐测试环在底层环上用恒等映射。扭转后与 $R$ 的两条结构映射一致，因为 $e$ 与 $R$ 的结构映射相容，而且 $j(g)e(x)=e(gx)$，而 $g$ 固定 $R$ 的像。于是得到自然的 $R$ 代数映射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystallineFrobenius%2FCrystallineCohomology.lean&view=source&end=96#L94)

### L98 类型类实例 L98

由 $\mathbb Q_p$ 是 $\mathbb Z_p$ 的分式环，应用 IsLocalization.tensorProduct_compatibleSMul，得到在这些张量积上使用两种标量作用的相容性。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystallineFrobenius%2FCrystallineCohomology.lean&view=source&end=99#L98)

### L106 exists_period_map

先用标量作用相容及 cancelBaseChange，把定义域识别为整系数上同调沿 $K$ 的基变换。原始周期比较给出系数映射。$J_Y$ 依次作上同调基变换和沿该比较映射的拉回。在纯张量 $a\otimes x$ 上，它先在系数处乘 $a$，再作比较。沿 $W\to Y$ 的自然性来自拉回与系数映射交换。对 Galois 扭转，在自由生成元上用 toTwistAlg 和 $j(g)e=eg$ 核对两种几何点映射。比较将常系数送到 Witt 向量，各分量取值于 $\mathbb F_p$，所以在 $p$ 次幂下固定。$\beta$ 的假设遂给纯张量上所需的系数等式，由张量的加法推广到全部元素。若 $Y$ 真且有坐标，原始比较给模 $p$ 双射，测试点可仿射覆盖，整系数上同调由 L51 有限生成，且 $K$ 平坦。周期比较的平坦基变换结论给 $J_Y$ 双射。 [原始周期比较](/proof/notes?file=src%2FLib%2FPadicComparison%2FPrimitive%2FPrimitivePeriods.lean#l25-exists_primitive_period_comparison) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystallineFrobenius%2FCrystallineCohomology.lean&view=source&end=134#L106)

### L148 ellAdicCohom.frobEnd

$U(B)$ 有点时，由假设 $p=0$ 于 $B$，对该点施行环自同态 $b\mapsto b^{p^j}$ 的函子作用。环同态保幂，故这个逐点定义与所有测试环映射交换。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystallineFrobenius%2FCrystallineCohomology.lean&view=source&end=149#L148)

### L154 ellAdicCohom.ellAdicPull_frobEnd

用元素范畴的典范比较 hasUnivPoints_elements.isBijective 将等式移到单点拉回。在元素范畴上，逐对象的 $p^j$ 次幂给从原点到 Frobenius 像点的自然变换。其系数映射在各位置逐分量核对是恒等：对素理想，元素的正整数次幂属于它当且仅当该元素属于它，故用来取局部常值系数的谱映射为恒等。由 pull_whiskerRight 和恒等拉回，整系数算子为恒等；张量化仍为恒等。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystallineFrobenius%2FCrystallineCohomology.lean&view=source&end=159#L154)

### L169 ellAdicCohom.congruence_relation

由泛纤维上同调比较的满射性，将 $x$ 从 $A$ 上的类得到。对每个 $i$ 取 $g^{-e_i}$ 在 $A$ 上的自同态 $\sigma_i$，把 $u_i$ 的映射和该基变换复合，再在特殊纤维的点上先施加 $p^{e_i f}$ 次 Frobenius。$g$ 的 Frobenius 条件说明 $\sigma_i(b)^{p^{e_i f}}$ 与 $b$ 有相同剩余类；所以一旦题设中的两项在特殊纤维重合，它们带 $A$ 结构的像也重合。由 h 及 isCohomDense_of_coincidences，关系在上同调稠密的点子函子上成立，形式和经拉回为零。L154 删除特殊纤维上的绝对 Frobenius，真基变换和稠密限制的单射性让等式回到 $A$，再经泛纤维比较得到所求算子和为零。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystallineFrobenius%2FCrystallineCohomology.lean&view=source&end=192#L169)

### L200 ellAdicCohom.galoisAction_eq_one_of_inertia

在 congruence_relation 中取 $f=0$，用 $g^{-1}$ 的惯性条件作 $p^0$-Frobenius 条件。取两个恒等映射，指数分别为 $0,1$，系数为 $-1,1$；相应特殊纤维点相同，形式和为零。因此任一类 $x$ 满足 $-x+g x=0$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystallineFrobenius%2FCrystallineCohomology.lean&view=source&end=202#L200)

### L218 ellAdicCohom.isCrystalline_and_linearFrob_rel

由 Kummer 图表选定位置嵌入，将 $R$ 映入 $\mathcal O_{\mathbb C_p}$，记闭点的逆像为 $\mathfrak p$。Weil 对 $(\gamma,a)$ 的条件使 $p^a$ 次幂在 $R/\mathfrak p$ 上为恒等。取图表给出的一个正指数 $f$，则 $R/\mathfrak p$ 中每个元素都是同一个非零多项式 $X^{p^f}-X$ 的根。因此这个整域有限，是特征 $p$ 的域 $k$。局部 Frobenius 消去引理给出指数界 $M$。因 $R$ Noether，$\mathfrak p\mathcal O_{\mathbb C_p}$ 有限生成，故在赋值环中主生成。取其生成元的 $(M+1)$ 次根 $x$，则 $x^{M+1}$ 整除 $\mathfrak p$ 的像，且 $x$ 的某幂被 $p$ 整除。取相应晶体周期代数，其中 $x$ 在 PD 商中为零。Witt 提升的唯一性给出 $W(k)$ 的结构映射。对每个在 $k$ 上为恒等的 Frobenius 幂，构造到晶体点函子的映射 $v_a$。它在 PD 商上施加 $p^a$ 次幂，且该幂固定 $k$，所以保持结构映射。 [Frobenius 形式和的局部消去](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystallineFrobenius%2FDenseRelation.lean#l44-exists_cancels_frobpow_locally) · [晶体周期代数的构造](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean#l44-exists_crysperiodalgebra)

在 $Y$ 的有坐标子函子 $V$ 上，周期比较和 Zariski 稠密性给线性同构 $E$。记 $P_a$ 为沿 $v_a$ 拉回晶体比较所得的映射，取 $C(z)$ 使 $E(C(z))=P_0(z)$。需核对 $E((\varphi^a,\gamma)C(z))=P_a(z)$，左侧的作用同时包含表示的 Galois 作用。在测试周期环上，系数施 $(a,\gamma)$ 的作用，倾斜 Witt 向量施 Frobenius 幂，再延到完备化及 $B_{\rm cris}$。纯张量公式给周期比较所需的扭转相容性。Witt 提升的唯一性保证这一作用固定 $W(k)$ 的像。沿它拉回晶体比较，用 Teichmüller 元的像及 untilt 的满射性在 PD 商中识别点映射为 $v_a$，故得相容式。晶体比较拉回的像张成目标，故 $P_0(z)$ 张成比较目标，$C(z)$ 张成周期张量积。取 $a=0$，由相容式和 $E$ 的单射性，所有 $C(z)$ 固定，得到晶体性。 [周期比较的同构与自然性](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystallineFrobenius%2FCrystallineCohomology.lean#l106-exists_period_map) · [晶体比较拉回的张成性](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineClasses.lean#l124-span_range_cryscomparison_pull_eq_top)

算子和为零只需在这些张成向量上验证。将周期像限制到 $W$ 上全部 $u_i^{-1}(V)$ 的交；该交仍上同调稠密，且 $W$ 的周期比较单射。在 $C(z)$ 上用 linearFrob_apply 和相容式，把每项变成沿 $u_i$ 与 $v_{a_i}$ 的复合拉回。在测试环局部化使上述局部消去引理所给的元素可逆，PD 商杀掉 $x$，引理的两项重合关系即适用。Zariski 下降使该关系所在子函子上同调稠密，由 H.sum_map_eq_zero_of_relationLocus 得拉回和为零。依次用稠密限制与周期比较的单射性，即得原算子等式。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystallineFrobenius%2FCrystallineCohomology.lean&view=source&end=325#L218)
