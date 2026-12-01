# 晶体比较的周期代数与 étale 情形

### L19 类型类实例 L19

$B_{\mathrm{cris}}$ 是 $A_{\max}$ 的相应局部化，由 Localization.flat 得到所需的平坦性。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source#L19)

### L23 crysPeriodCoeff

将测试代数 $D$ 视为 $A_{\max}$-模，换基到 $B_{\mathrm{cris}}$ 后取底层阿贝尔群。箭头由代数态射在张量积的 $D$ 因子上诱导。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source&end=24#L23)

### L28 CrysPeriodAlgebra

在 $A_{\inf}$-代数结构及 IsPeriodRingPair 数据之上，要求 $\mu$ 在 $A_{\max}$ 中的像可被 $p^3$ 整除，而且它在 $B_{\mathrm{cris}}$ 中的像是单位。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source&end=30#L28)

### L34 ocToAmaxModPd

先取 $A_{\inf}\to A_{\max}/\mathfrak d(A_{\max})$。$\theta$ 的核由 $\xi$ 生成。$\xi$ 的像被 $p$ 整除，而 $p\in\mathfrak d(A_{\max})$，故该复合消去 $\ker\theta$。因 $\theta$ 满射，商的泛性质给出经 $O_C$ 的唯一因子分解。 [Fontaine 映射的核](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean#l159-theta_eq_zero_iff_xi_dvd) · [除幂理想包含 p](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean#l25-iscompletetorsionfreep_mem_pdideal) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source&end=36#L34)

### L38 ocToAmaxModPd_untilt

Fontaine 映射满足 $\theta([t])=t^\sharp$。在上节的因子分解中代入 $[t]$，知 $t^\sharp$ 映到 $[t]$ 在周期代数中的像模 $\mathfrak d(A_{\max})$ 的剩余类。 [Fontaine 映射在 Teichmüller 元上的值](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean#l45-theta_teichmuller) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source&end=39#L38)

### L44 exists_crysPeriodAlgebra

设 $m=\max(N,3)$，将第 $m$ 次 Frobenius 迭代 $\sigma=\varphi^m$ 后合通常的 $A_{\inf}\to A_{\max}$，得到扭转后的代数结构。通常映射把 $(p,\xi)^j$ 送入 $(p^j)$。因 $\sigma(\xi)\in(p,\xi)$，扭转后 $\xi$ 的像仍被 $p$ 整除。由 $\mu=[\varepsilon]-1=\xi\tau$，对 $[\varepsilon]$ 和 $1$ 应用两幂之差的整除引理，得到 $\sigma(\mu)\in(p,\xi)^m$。因此 $p^3$ 整除扭转后 $\mu$ 的像。因 $\tau$ 和 $\mu$ 都是 $\mu$ 的因子，它们的扭转像在 $B_{\mathrm{cris}}$ 中为单位。$A_{\max}$ 原有的 $p$-正则性与完备性仍适用。 [扭转后的 ξ 落在生成理想中](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean#l235-smul_xi_mem_span) · [两幂之差落在相应理想幂中](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean#l69-liftpow_p_pow_sub_mem_of_xi_dvd) · [扭转后在周期环中的可逆性](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean#l246-isunit_smul_of_dvd_mu)

$\sigma$ 固定 $\mathbf Z_p$ 并与 Frobenius 和伽罗瓦作用交换，故扭转后的结构映射与这些作用相容。给定 $p\mid y^N$，取 $t$ 使 $y=t^\sharp$。$\sigma([t])$ 的常数系数取 untilt 得 $y^{p^m}$。因为 $p^m\ge N$，这个量被 $p$ 整除，从而被 $\xi$ 的常数系数的 untilt 整除。由 untilt 的整除判据及 Witt 向量的理想成员判据，$\sigma([t])\in(p,\xi)$。其像被 $p$ 整除，故在除幂商中为零。代入 $y=t^\sharp$ 的取值公式得所求消去结论。 [ξ 的常数系数的整除性质](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean#l137-untilt_constantcoeff_xi_dvd_p) · [除幂商上的取值公式](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean#l38-octoamaxmodpd_untilt) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source&end=58#L44)

### L68 exists_etale_lift

设 $C\to D$ 满射，$B$ 是 $D$ 上的 étale 代数。将 $B$ 写为标准光滑、相对维数为零的有限呈示 $P$ 的模型。利用满射，把呈示系数提升到 $C$，得到呈示 $Q$。把其模型在雅可比行列式处局部化为 $T$。局部化使行列式成为单位，并各增加一个生成元和一个关系，故 $T$ 为相对维数零的标准光滑代数，因而 étale。将 $Q$ 的模型换基到 $D$，得到 $P$ 的模型。由雅可比的换基公式，待倒置的元素在该模型中是单位。张量积与局部化交换，所以 $D\otimes_C T\simeq B$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source&end=81#L68)

### L85 perfectRing_of_etale

设 $C$ 是满足 $p=0$ 的完美环，$D$ 是 $C$ 上的 étale 代数。记绝对 Frobenius 为 $F_C,F_D$，以 $F_D$ 将第二个 $D$ 视为第一个 $D$ 上的代数。限制标量到 $C\to D$ 后的结构映射是 $F_D\circ(C\to D)=(C\to D)\circ F_C$。因 $F_C$ 是同构，这个复合是 étale。由 étale 态射的消去性质，$F_D$ 是 étale 的，因而平坦。任一素理想沿 $F_D$ 拉回仍是自身，因为 $x^p$ 属于该素理想当且仅当 $x$ 属于它。故谱映射满射，忠实平坦性给出 $F_D$ 的单射性。

在依 $F_D$ 取的 $D\otimes_D D$ 上，Frobenius 是乘法映射后合结构映射，这在纯张量上由 $(x\otimes y)^p=x^p\otimes y^p$ 及张量平衡关系验证。取形式非分歧的对角元 $e$。其乘法像为 $1$，且 $e(1\otimes z)=e(z\otimes1)$。所以 $e^p=1$，可以消去 $e$。由忠实平坦的等化子性质 IsEffective.of_faithfullyFlat，每个满足 $1\otimes z=z\otimes1$ 的 $z$ 都在 $F_D$ 的像内，故 $F_D$ 满射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source&end=95#L85)

### L104 crysThickening

对测试环 $S$，取倾斜的 Witt 环 $W(S^\flat)$，经换基和 $p$-进完备化得 $D_S=\widehat{A_{\max}\otimes_{A_{\inf}}W(S^\flat)}$。因倾斜完美且 $p^\flat$-无挠，结合 $A_{\max}$ 上的 $p$-正则性，可先证明张量积的 $p$-正则性，再得 $D_S$ 无 $p$ 挠且 $p$-进完备。因此它是晶体测试代数。 [Witt 换基后的正则性](/proof/notes?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean#l494-issmulregular_tensor_witt) · [完备化保持无挠性](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineTests.lean#l53-iscompletetorsionfree_completion) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source&end=106#L104)

### L110 toPdReduction

对每个 $E$ 用除幂商映射 $E\to E/\mathfrak d(E)$。它作为 $A_{\inf}$-代数映射的条件，正是 L34 构造的因子分解在基环上的等式。晶体代数的箭头诱导商环箭头，故这些商映射组成自然变换。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source&end=112#L110)

### L116 testToThickening

在 $A_{\inf}$ 上将 $W(S^\flat)$ 送入厚化 $D_S$，即先取 $x\mapsto1\otimes x$ 再取完备化，随后投影到除幂商。用换基伴随延拓为 $O_C$-代数映射，并经 $\theta$ 给出的同构 $O_C\otimes_{A_{\inf}}W(S^\flat)\simeq S$ 识别源。各步都是自然的。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source&end=119#L116)

### L124 testToThickening_theta

$\theta$ 诱导的同构把 $1\otimes x$ 送到 $\theta(x)$，故定义中的逆同构把它送回。随后，换基伴随给出标量 $1$ 作用在 $1\otimes x$ 于完备化的除幂商中的像上。该标量作用为恒等。 [Fontaine 同构在纯张量上的取值](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean#l128-padictestthetaiso_hom_one_tmul) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source&end=126#L124)

### L131 HasCrysComparison

要求沿 crysThickening 与 testToThickening 的限制，在 $D\mapsto P(D/\mathfrak d(D))$ 和 $S\mapsto P(S)$ 的上同调之间各次数双射。晶体端系数为 $B_{\mathrm{cris}}\otimes_{A_{\max}}D$，测试端取其沿厚化的拉回。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source&end=132#L131)

### L137 hasCrysComparison_of_witt

设 $b$ 是完美且 $p^\flat$-无挠的 $O^\flat$-代数，$k:T\to W(b)$ 是在 $p$-进完备化上诱导双射的 $A_{\inf}$-代数映射。记 $A=\widehat{A_{\max}\otimes_{A_{\inf}}W(b)}$。对于晶体测试代数 $E$，完备化泛性质和换基伴随把 $\operatorname{Hom}_{A_{\max}}(A,E)$ 识别为 $\operatorname{Hom}_{A_{\inf}}(W(b),E)$。模 $\mathfrak d(E)$ 仍给出同态集合上的双射。因为 $p=0$ 在 $E/\mathfrak d(E)$ 中，从 $W(b)$ 到该商的映射经常数系数因子分解到 $b$，再唯一提升到 $E$。把唯一性用于 $W(O^\flat)$，可知提升保持 $A_{\inf}$-代数结构。该商是 $p$-进完备的，故沿 $k$ 前合又给出与 $\operatorname{Hom}_{A_{\inf}}(T,E/\mathfrak d(E))$ 的双射。 [Witt 向量映射的唯一提升](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean#l50-iscompletetorsionfreeexistsunique_witt_lift)

测试端由倾斜和换基伴随识别 $\operatorname{Hom}(b,S^\flat)$ 与 $\operatorname{Hom}_{A_{\inf}}(W(b),S)$。由 $S$ 完备，沿 $k$ 前合得 $\operatorname{Hom}_{A_{\inf}}(T,S)$。这些识别与比较方块相容，因为方块的两条复合都把来自 $W(b)$ 的元素送到相应的 $1\otimes x$ 在厚化商中的像。用比较同态的相容性引理，将双射性归约到识别后的比较。几乎系数下降给出所需的消失。借可表函子的平坦换基、周期环对的性质及倾斜的完美无挠性，把比较结果提升到周期代数系数。两次传递所用的系数变换都是恒等映射。 [厚化映射的取值公式](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean#l124-testtothickening_theta) · [比较的双射性在相容同构下传递](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean#l215-comparisonisbijective_congr) · [几乎系数的消失](/proof/notes?file=src%2FLib%2FPadicComparison%2FDescent%2FAlmostAcyclic.lean#l62-isacyclicat_almostcoeff) · [提升到周期代数系数](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FPeriodLifting.lean#l95-coeffcompbijperiodalg_of_almostcoeff) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source&end=165#L137)

### L171 hasCrysComparison_of_etale

设 $G$ 是带 $\mathbb Q_{\ge0}$-模结构的交换加法幺半群，$B$ 是 $O_C[G]$ 上的 étale 代数，且两层代数结构相容。置 $W=A_{\inf}[G]$。由 $\theta$ 满射，幺半群代数上的映射也满射。将 $B$ 提升为 étale 的 $W$-代数 $T$，使 $O_C[G]\otimes_W T\simeq B$。令 $b=O^\flat[G]\otimes_W T$。因 $O^\flat[G]$ 完美且换基保持 étale，$b$ 完美。又因 $b$ 在 $O^\flat[G]$ 上平坦，而后者在 $O^\flat$ 上平坦，$p^\flat$ 在 $b$ 上正则。 [沿满射提升 étale 代数](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean#l68-exists_etale_lift) · [幺半群代数的完美性](/proof/notes?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean#l394-perfectring_monoidalgebra) · [完美环上的 étale 代数仍完美](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean#l85-perfectring_of_etale)

给 $W(b)$ 赋 $W$-代数结构，系数经 Witt 函子送入，单项式用 Teichmüller 提升。常数系数映射保持这个 $W$-代数结构，是满射，核为 $(p)$，且 $W(b)$ 关于该核完备。由 $T$ 在 $W$ 上形式光滑，将 $t\mapsto1\otimes t$ 提升为 $\kappa:T\to W(b)$，它也是 $A_{\inf}$-代数映射。换基同构把 $b$ 写作 $O^\flat\otimes_{A_{\inf}}T$，所以 $T\to b$ 就是模 $p$ 约化，$\kappa$ 模 $p$ 为同构。对任意目标元素可逐次模 $p$ 选取原像，减去其像后把余项除以 $p$，故 $\kappa$ 模每个 $p^j$ 都满射。反过来，若 $\kappa(t)$ 被 $p^j$ 整除，模 $p$ 的单射性给出 $t=pt_1$。用 $W(b)$ 中 $p$ 的正则性消去一个 $p$ 并归纳，得到 $t$ 被 $p^j$ 整除。各同构与约化相容，故取逆极限后 $\kappa$ 在 $p$-进完备化上双射。 [Witt 环的模 p 约化](/proof/notes?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean#l218-witt_reduction_spec)

对 $(b,\kappa)$ 应用 Witt 情形的比较定理。由 $B\simeq O_C\otimes_{A_{\inf}}T$，换基伴随自然地把 $\operatorname{Hom}_{O_C}(B,-)$ 识别为限制标量后的 $\operatorname{Hom}_{A_{\inf}}(T,-)$。比较双射性在这种自然同构下保持，因此得到所求结论。 [Witt 情形的比较定理](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean#l137-hascryscomparison_of_witt) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source&end=199#L171)
