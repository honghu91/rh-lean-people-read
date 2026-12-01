# 测试环上的倾斜与连通分支检测

### L16 IsTest.isRadical_span_idempotent

幂等元 $e$ 的主理想是乘 $1-e$ 的核。若 $x^n$ 落在该核，则由 $(1-e)^2=1-e$，$(x(1-e))^{n+1}=0$。测试环约化，故 $x(1-e)=0$，即 $x\in(e)$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean&view=source&end=18#L16)

### L23 hasPartitions_locConstCoeff

对幂等元 $e\ne1$，由 isRadical_span_idempotent 与 IsTest.quotient，$A/(e)$ 仍是测试环。商映射满射，核为 $(e)$，且杀掉 $e$ 的箭头唯一经商分解。若两箭头给出 $A\simeq B_1\times B_2$，用 primeSpectrumProdHomeo 把谱识别为两个谱的不交并。局部常值函数限制到两支给出一对函数，反过来分支上的两函数可分别定义后拼接。这给出 HasPartitions 的乘积分量双射。 [测试环对根理想取商](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean#l58-istestquotient) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean&view=source&end=30#L23)

### L34 Comparison.coeffCompBij_id_iff_restrict

把模块函子同构 $\theta:\Psi\mathbin{\gg}G\simeq M$ 忘到底层上同调系数，并沿 $\phi$ 限制得到目标系数同构。由 isBijective_iff_of_coeff_iso，在系数同构下交换的两个拉回同时双射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean&view=source&end=38#L34)

### L44 algBaseChangeAdj

对 $k$-代数 $A$ 与 $S$-代数 $B$，以张量泛性质给出同态对应。$S$-代数同态沿 $a\mapsto1\otimes a$ 限制，反向把 $k$-代数同态 $f$ 延为 $s\otimes a\mapsto s f(a)$。这两构造互逆，且在源目标中自然，可在纯张量上核对。用 Adjunction.mkOfHomEquiv。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean&view=source&end=46#L44)

### L50 baseChangeTranspose

把 algBaseChangeAdj 逐对象沿范畴 $C$ 的函子范畴延拓，并取其 Hom 双射。两种转置箭头的自然性来自伴随对应的自然性。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean&view=source#L50)

### L52 pointMap_algBaseChange_unit_bijective

逐对象，pointMap 将 $S\otimes_k B$ 上的箭头与基变换单位 $B\to S\otimes_k B$ 复合。这是 algBaseChangeAdj 的 Hom 双射，经宇宙提升后仍双射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean&view=source&end=54#L52)

### L61 cellPoint

以非空指标集上的各 cell 作直积 $D$，取 $B\to D$ 为各 $y_i$ 的积。用其与 $\mathcal O_C\to B$ 的复合作测试的环结构，所取点是这个积箭头。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean&view=source&end=63#L61)

### L67 PadicTest.isTest

每个 cell 是绝对整闭赋值整环，因而是测试环。由 IsTest.pi，乘积仍约化且各首一多项式可逐坐标取根。两元素整除性的幂等元也逐坐标选择，由赋值整环中的整除可比性选 $0$ 或 $1$。 [测试环对直积封闭](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean#l38-istestpi) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean&view=source#L67)

### L69 PadicTest.instIsAICR

取 PadicTest.isTest 中的绝对整闭性字段。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean&view=source#L69)

### L71 PadicTest.isLeftRegular_p

用 Pi.isLeftRegular_iff 化到每一坐标。每个 cell 是整环且 $p\ne0$，故乘 $p$ 可消去。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean&view=source&end=74#L71)

### L78 PadicTest.tiltPiEquiv

倾斜定义为 Frobenius 相容序列。逐坐标投影给出环同态到各 cell 倾斜的积。商模 $p$ 与这里的直积相容，因为 $p$ 整除可逐坐标检验。相容序列的条件也逐坐标成立，故交换序号与 cell 指标给出逆双射。用 RingEquiv.ofBijective。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean&view=source&end=81#L78)

### L83 PadicTest.dvd_of_untilt_dvd

将 untilt 中的整除沿每个坐标投影。untilt_tiltMap 使其等于对应 cell 中的 untilt 整除。由于各 cell 整闭且为整环，用 untilt_dvd_iff 在各倾斜中取得整除，再用 tiltPiEquiv 与 pi_dvd_iff 合起来。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean&view=source&end=85#L83)

### L89 PadicTest.isPerfectTorsionFree_tilt

倾斜本来具有完美环结构。若 $p^\flat x=0$，对该等式取 untilt，则 $p^\flat$ 的 untilt 的结构像乘 $x^\sharp$ 为零。由 untilt_constantCoeff_xi_dvd_p，此结构像整除 $p$，故 $p x^\sharp=0$。由 isLeftRegular_p 得 $x^\sharp=0$，再用 dvd_of_untilt_dvd 将 $0\mid x^\sharp$ 提回 $0\mid x$，所以 $x=0$。 [零号 Witt 坐标的 untilt 整除素数](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean#l137-untilt_constantcoeff_xi_dvd_p) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean&view=source&end=93#L89)

### L97 PadicTest.ker_theta

令 $\xi_D$ 为 $\xi$ 在测试 Witt 环中的像。由 θ 的自然性及 theta_xi，$\xi_D$ 落在核中。反过来，用 Witt.dvd_of_mem_of_constantCoeff_dvd 在此核内作除法。其分离条件用 $D$ 中乘 $p$ 正则。对任一核元素，θ 的模 $p$ 公式 mk_fontaineTheta 表明其零号 Witt 坐标的 untilt 被 $p$ 整除。由 untilt_constantCoeff_xi_dvd_p，$\xi_D$ 的零号坐标的 untilt 整除它。再用 dvd_of_untilt_dvd 得所需坐标整除性。该 Witt 除法引理于是表明每个核元素都被 $\xi_D$ 整除。 [由零号坐标整除推出 Witt 向量整除](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean#l53-wittdvd_of_mem_of_constantcoeff_dvd) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean&view=source&end=103#L97)

### L107 PadicTest.exists_isIdemQuotient

将指标集限制为满足 $e_i\ne1$ 的指标。因 $e\ne1$，此指标集非空。各 cell 为整环，幂等分量在保留的坐标是 $0$，其余为 $1$。坐标限制 $D\to D'$ 满射，且核恰为 $(e)$：核中的 $x$ 满足 $x=ex$，而 $e$ 在目标为零。故所有杀掉 $e$ 的测试箭头均唯一经坐标限制分解。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean&view=source&end=114#L107)

### L120 PadicTest.thetaIso

各测试上由 θ 构造 $a\otimes w\mapsto a\,\theta(w)$。自然性来自 fontaineTheta_map_tiltMap，这些映射由代数基变换伴随组成自然变换。由 fontaineTheta_surjective_of_isAIC，目标任一元素有形为 $1\otimes w$ 的原像。又由 $\theta:A_{\mathrm{inf}}\to\mathcal O_C$ 满射，源中任意元素都可写成 $1\otimes w$。若它映为零，由 ker_theta，$w$ 被 $\xi_D$ 整除。而 $\xi_D$ 在基变换中为零，因为 $\xi$ 的结构像在 $\mathcal O_C$ 为零。故核为零，逐对象双射给出自然同构。 [绝对整闭情形下 Fontaine 映射的满射性](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean#l62-fontainetheta_surjective_of_isaic) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean&view=source&end=126#L120)

### L128 PadicTest.thetaIso_hom_one_tmul

thetaIso 的分量在纯张量上为 $a\otimes x\mapsto a\,\theta(x)$。取 $a=1$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean&view=source&end=129#L128)

### L133 IsRelAffine.preimage

拉回子函子是原包含 $U\hookrightarrow Y$ 沿 $f$ 的纤维积。由逐对象拉回的唯一性得到相应拉回方块，再由 IsRelAffine.baseChange。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean&view=source&end=135#L133)

### L140 HV.mayer_vietoris_injective

由稠密性，$W$ 的上同调限制到 $U\cup V$ 双射。对 $U\cup V$ 使用 mayer_vietoris_shortExact，按两开部的直和识别，交上的箭头是两限制之差。若题设的低次数差映射满射，则长正合列的连接同态为零，故次数 $n$ 到两开部的联合限制单射。在 $n=0$ 使用长正合列起始处的单射。如果交只在零环上有点，则由 HasPartitions.eq_zero_of_zero_ring，它在这些系数下各次无环。Mayer–Vietoris 给次数 $n$ 的联合限制双射。 [Mayer–Vietoris 短正合列](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean#l19-mayer_vietoris_shortexact) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean&view=source&end=152#L140)

### L154 zorn_injective_and_surjective

先证单射。若 $\pi_a$ 杀掉某非零 $x$，在所有 $b\ge a$ 中考虑 $x$ 的像尚未死亡的那些指标。它包含 $a$。对其中非空链使用 $h_c$ 取上界 $m$。若 $x$ 在 $m$ 时死亡，由 $G$ 的过滤余极限的核判据，$x$ 从链某一阶段出发，会在链中更后一阶段死亡，矛盾。因此 $m$ 仍在该集合，由 Zorn 取最大成员。该阶段的 $x$ 像非零且被 $\pi$ 杀掉（自然性），而到每个严格更大的指标均为零，与单射侧的局部条件矛盾。

满射同理，固定 $y\in K(a)$，考虑所有 $b\ge a$ 中 $y$ 的像仍无 $\pi_b$ 原像的指标。对非空链取 $h_c$ 的上界 $m$。若 $y$ 在 $m$ 有原像，则由 $G$ 的余极限表示性，原像来自链中某个 $b$ 的 $x_b$。在 $K(b)$ 中取 $\pi_b(x_b)$ 与 $y$ 的像之差，该差在 $m$ 为零。由 $K$ 的过滤余极限的核判据，差在链中稍后阶段也为零，给出该阶段的原像，矛盾。因此 Zorn 给出最大坏指标；在每个严格后继该像都有原像，由满射侧的局部条件，在该最大指标也有原像，矛盾。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean&view=source&end=168#L154)

### L173 Components.isCohomEquiv_of_connected

固定次数 $n$。对每个理想 $a$，记 $Y_a=U_a$，$X_a=X\times_Y U_a$。由反单调性，包含 $a\subseteq b$ 给出从 $a$ 到 $b$ 的上同调限制。$X_a$ 相对仿射由 IsRelAffine.preimage 给出。对非空有向理想族，因 $x\in U_a$ 等价于 $a$ 的每个元素都在 $N(x)$，取上确界的子函子即族的交。分别用两边的 IsCohomContinuous，得到上同调关于这样的链满足 zorn_injective_and_surjective 所需的过滤余极限条件。

若 $a$ 含有每个幂等元 $e$ 或其补元 $1-e$，则在 $a$ 为真理想时用假设 $h$。在 $a$ 为全环时，每个允许的测试点满足 $1\in N(x)$，测试环为零环，故两边的上同调都为零。在这两种情况下比较皆双射。

否则取 $e$ 使 $e$ 与 $1-e$ 都不在 $a$，置 $a_0=a+(e)$、$a_1=a+(1-e)$，二者都严格大于 $a$。由 $m$ 及理想加法条件，原幂等分割拉回到 $Y_a$ 与 $X_a$ 分别给出这些较小的子函子。两支的并在各自的母子函子中仍上同调稠密。交叠上的点有 $e,1-e\in N(x)$，从而 $1\in N(x)$，故只在零环上有点。由 HV.mayer_vietoris_injective 的双射部分，两边次数 $n$ 的上同调分别等于分割后两支的积。对单射判据，若一个核元素在所有严格后继都为零，则在两支为零，由联合限制单射知它为零。对满射判据，若两支均有原像，则用 $Y_a$ 上的联合限制双射拼成一个原像，再由 $X_a$ 上的联合限制单射验证其像。由 Zorn 判据，对每个 $a$ 的比较双射。取 $a=0$，由 $m$ 此处覆盖整个 $Y$，故得原比较。 [交仅有零环点时的 Mayer–Vietoris 双射](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean#l140-hvmayer_vietoris_injective) · [由严格后继上的比较推出全局双射](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean#l154-zorn_injective_and_surjective) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean&view=source&end=195#L173)
