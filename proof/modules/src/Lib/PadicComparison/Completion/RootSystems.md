# 导出完备性、周期环与根系

### L30 IsDerivedComplete

对 $W$ 模 $X$，$\pi$ 导出完备的定义是序列差分 $D_\pi(x)_j=x_j-\pi x_{j+1}$ 在 $\mathbb N\to X$ 上为双射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source#L30)

### L32 IsDerivedComplete.of_isAdicComplete

$(\pi)$ 进完备性包含分离性。分离性给出序列差分的单射性，完备性给出满射性，合起来就是导出完备性。 [分离性给出差分单射](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FSuccessiveApprox.lean#l13-%E7%B1%BB%E5%9E%8B%E7%B1%BB%E5%AE%9E%E4%BE%8B-l13) · [完备性给出差分满射](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FSuccessiveApprox.lean#l17-%E7%B1%BB%E5%9E%8B%E7%B1%BB%E5%AE%9E%E4%BE%8B-l17) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=33#L32)

### L35 IsDerivedComplete.exists_eq_of_approx

设 $E,X$ 导出 $\pi$ 完备，$f:E\to X$ 线性，$g:F\to X$ 为任意映射。源的序列差分满射，目标的序列差分单射，而线性性保证 $f$ 与 $\pi$ 的倍乘交换。若每个 $g(x)$ 都能写成 $f(n)+\pi g(y)$，逐次逼近引理说明每个 $g(x)$ 属于 $f$ 的像。 [逐次逼近推出属于线性映射的像](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FSuccessiveApprox.lean#l26-mem_range_of_approx) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=37#L35)

### L39 IsDerivedComplete.pi

把 $\mathbb N\to(\iota\to X)$ 的两个参数交换，差分就变成逐个 $\iota$ 坐标施行 $D_\pi$。用 $D_\pi$ 在每个坐标的逆得到整个差分的逆，再交换回参数。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=40#L39)

### L45 IsDerivedComplete.of_retract

设 $E$ 导出 $\pi$ 完备，线性映射 $a:E\to X$、$b:X\to E$ 的复合满足 $ab=\pi^m$，其中 $m$ 为自然数。记 $D=D_\pi$，并设
$$g(y,u)_j=\sum_{i<m}\pi^i y_{j+i}+a(u_{j+m}).$$
由有限和的望远镜消去及 $ab=\pi^m$，有 $g(Dx,bx)=x$，其中 $bx$ 表示逐项作用。若 $Dx=Dx'$，则 $D(bx)=D(bx')$，由 $E$ 上的单射性得 $bx=bx'$，故 $x=x'$。给定 $y$，在 $E$ 中取 $u$ 满足 $Du=by$。将相邻两项相减得 $Dg(y,u)_j=y_j-\pi^m y_{j+m}+a((Du)_{j+m})=y_j$。当 $m=0$ 时有限和为空，同一恒等式成立。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=51#L45)

### L53 IsDerivedComplete.congr

在倍数复合的导出完备性引理中取 $m=0$，并取线性等价及其逆为 $a,b$。它们的复合是恒等，即乘以 $\pi^0$。 [复合为标量幂时传递导出完备性](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l45-isderivedcompleteof_retract) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=54#L53)

### L59 IsDerivedComplete.baseChange

设 $W$ 是以 $\pi$ 为一致化元的离散赋值环，$W$ 和有限秩 $W$-模 $X$ 导出 $\pi$ 完备，$W$-代数 $S$ 对 $\pi$ 在 $S$ 中的像导出完备。取 $X$ 的极大线性无关族。由秩有限，该族有限，线性组合映射 $\tau:W^I\to X$ 单射。先证存在 $m,r$，使每个 $y$ 都有某个 $z$ 满足 $\pi^m(r+\pi^m(y+\pi z))\in\operatorname{im}\tau$。否则对每个 $j,t$ 选出 $y_j(t)$，使这个式子对所有 $z$ 都落在像外。递推 $t_0=0$、$t_{j+1}=t_j+\pi^j y_j(t_j)$。以差分的满射性解 $u_j-\pi u_{j+1}=y_j(t_j)$，归纳得 $u_0=t_j+\pi^j u_j$。极大性给出非零 $o$ 使 $ou_0\in\operatorname{im}\tau$。若 $u_0$ 已在像中，可取 $o=1$。否则将 $u_0$ 加入线性无关族，所得依赖关系中其系数非零，给出所需 $o$。在离散赋值环中，$o$ 是单位乘以 $\pi^j$。消去单位后，取此 $j$、$t=t_j$、$z=u_{j+1}$，便与选出的反例矛盾。
 
将 $y$ 和 $0$ 的上述关系相减，得到 $\pi^{2m}y=\tau(v)+\pi\cdot\pi^{2m}(z_0-z_y)$。以 $y\mapsto\pi^{2m}y$ 为近似的映射，利用 $W^I$ 和 $X$ 的导出完备性，逐次逼近给出 $\pi^{2m}X\subseteq\operatorname{im}\tau$。因 $\tau$ 单射，这唯一确定线性映射 $b:X\to W^I$ 使 $\tau b=\pi^{2m}$。张量到 $S$ 后，有限性给出 $S\otimes_W W^I\simeq S^I$，右侧为导出完备模。张量后的两映射复合为乘以 $\pi^{2m}$ 在 $S$ 中的像。由倍数复合引理，$S\otimes_W X$ 导出完备。 [导出完备性下的逐次逼近](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l35-isderivedcompleteexists_eq_of_approx) · [倍数复合传递完备性](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l45-isderivedcompleteof_retract) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=77#L59)

### L81 IsDerivedComplete.cohomology

设每个 $\Phi(A)$ 都导出 $a$ 完备。在系数函子的可数乘积上逐对象作序列差分。将底层模与宇宙提升后的模认同，各对象的差分为双射，故组成自然同构。上同调推送该同构给出双射。通过上同调与乘积的比较双射，这成为 $H^n(N,\Phi)$ 的序列差分，因为系数推送保持减法和标量作用。因此该差分双射。 [上同调与乘积的比较](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean#l39-hpi_bijective) · [同构诱导上同调双射](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean#l79-hpush_bijective_of_isiso) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=85#L81)

### L89 ModShortExact

$\operatorname{ModShortExact}(a,q)$ 要求存在证据表明 $q$ 与乘 $a$ 的复合为零，且这两个态射组成的短复形是短正合的。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=90#L89)

### L94 modShortExact_of_isReductionMod

逐对象把自然数倍识别成标量 $(m:S)$ 的作用。正则性给出第一箭头单射，模 $m$ 约化给出第二箭头满射且核等于第一箭头的像。逐对象正合推出函子短正合，再沿保持正合性的宇宙提升函子传递。 [函子的逐对象短正合判据](/proof/notes?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean#l69-shortexact_of_app) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=98#L94)

### L100 ModShortExact.exists_smul_eq_of_push_eq_zero

协变上同调长正合序列在 $q$ 的推送处正合，故 $q_*(x)=0$ 时 $x$ 属于前一箭头的像。该箭头是乘 $a$，取其原像 $y$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=101#L100)

### L109 Comparison.IsBijective.of_mod

在两侧以乘 $a$ 和相应约化组成短正合列。比较映射与约化相容，因此诱导两条协变长正合列间的态射。记完整系数的比较为 $b_n$，约化比较为 $k_n$，后者在每次都双射。若 $b_n(x)=0$，由 $k_n$ 单射，$x$ 的约化为零，故 $x=az$，且 $ab_n(z)=0$。当 $n=0$，长正合列首项说明乘 $a$ 单射，故 $b_0(z)=0$。当 $n>0$，$b_n(z)$ 是前一约化次数的连接像。由 $k_{n-1}$ 满射，将该连接像的原像提升到源，并从 $z$ 中减去提升的连接像。这个修正项被 $a$ 杀掉，故新得到的 $z$ 仍满足 $x=az$，且属于核。这样证明核上乘 $a$ 满射，按假设源上同调导出完备。对核的包含应用逐次逼近，取来自目标上同调到源上同调的零映射。两侧均导出完备，核中每个元素又都能用核中的元素作 $a$ 倍近似，故核为零。 [协变上同调长正合列的自然性](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean#l131-comparisonpull_hom_covariant)
 
给定目标中的 $y$，先由 $k_n$ 提升其约化。该提升的连接像在 $b_{n+1}$ 下为零，所以由刚证的单射性已经为零。正合性给出某个 $z$，使 $y-b_n(z)$ 约化为零，即 $y=b_n(z)+aw$。每个 $y$ 都有这样的近似，且源、目标均导出完备，故逐次逼近给出 $b_n$ 满射。 [模约化比较中的原像提升](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean#l91-longexactseqhomexists_preimage_mod_f) · [导出完备性下的逐次逼近](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l35-isderivedcompleteexists_eq_of_approx) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=119#L109)

### L121 IsCompleteTorsionFree.isDerivedComplete

完备无挠条件的第二部分给出 $p$ 进完备性。将 $B$ 上的标量限制到 $S$ 后，仍是关于 $p$ 的进完备性，因此得到导出完备性。 [限制标量后的进完备性](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean#l122-isadiccomplete_over_base) · [进完备推出导出完备](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l32-isderivedcompleteof_isadiccomplete) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=122#L121)

### L124 IsCompleteTorsionFree.isSMulRegular_natCast

等式 $(p:S)x=(p:S)y$ 在 $B$ 上等同于自然数倍 $p x=p y$。用 IsCompleteTorsionFree 的无 $p$ 扭条件消去 $p$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=125#L124)

### L131 IsBijOnCompletion

IsBijOnCompletion 表示 $j$ 在由 $W$ 中的 $(p)$ 定义的进完备化上诱导双射。诱导映射使用 AdicCompletion.map。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source#L131)

### L137 IsBijOnCompletion.of_dvd_sub_of_pow_dvd

设 $\kappa:B\to C$ 满足对每个 $y\in C$ 都可取 $x\in B$ 使 $p\mid y-\kappa(x)$，且能反射所有 $p^n$ 的整除性。第二个条件使模 $p^n$ 的诱导映射单射。第一个条件给出模 $p$ 满射，且可反复使用。若 $y-\kappa(x)=p^n z$，选 $w$ 使 $p\mid z-\kappa(w)$，则 $x+p^n w$ 的像模 $p^{n+1}$ 等于 $y$。因此每层的诱导映射均双射，它们的逆与层间约化相容，取逆极限得到完备化双射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=143#L137)

### L145 isBijOnCompletion_completion

对 $B$ 到其 $p$ 进完备化的自然映射，完备化的第一层给出模 $p$ 的近似，各层商与原环的相应商认同，故自然映射反射各次 $p$ 幂的整除性。应用完备化双射判据。 [完备化双射的整除判据](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l137-isbijoncompletionof_dvd_sub_of_pow_dvd) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=147#L145)

### L152 IsBijOnCompletion.linearMap_comp_bijective

用帽号记 $(p)$ 进完备化。给 $g:X\to Y$，由 $Y\simeq\widehat Y$ 和 $\widehat j$ 的双射性构造延拓
$$E\longrightarrow\widehat E\xrightarrow{\widehat j^{-1}}\widehat X\xrightarrow{\widehat g}\widehat Y\xrightarrow{\sim}Y.$$
完备化自然映射与线性映射交换，故延拓与 $j$ 复合得到 $g$。反过来，若 $g=k\circ j$，则 $\widehat g=\widehat k\circ\widehat j$，上式化为 $k$。这给出预复合映射的两侧逆。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=156#L152)

### L160 IsReductionMod.comp_algebraMap

给定目标值，取完备环中一个 $q$ 原像，再用 exists_approx 把它模 $p$ 近似为来自 $B$ 的元素。两者差为 $p$ 的倍数，故 $q$ 值相同，得复合满射。复合杀掉 $b$ 当且仅当 $b$ 的像是 $p$ 的倍数，由 pow_dvd_iff 当且仅当 $p\mid b$，即复合的核恰为 $pB$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=163#L160)

### L173 FP.isBijective_of_isReductionMod

设 $W$ 是以 $p$ 为一致化元的离散赋值环，$S$ 在 $W$ 上平坦，且 $W,S$ 及系数函子 $\Theta,X$ 的各个值均 $p$ 进完备、无 $p$ 挠。设 $N$ 满足平坦换基，$j$ 是标量延拓后的系数比较。逐对象取商 $q:X\to X/pX$，它是模 $p$ 约化，故按假设 $qj$ 也是。$S$ 平坦使 $\Theta$ 的无 $p$ 挠性在张量后保持。因此 $qj$ 与 $q$ 给出两个短正合列，约化比较是同一商的恒等比较。目标上同调由逐对象完备性而导出完备。若源比较的核上乘 $p$ 满射，假设给出原 $W$ 上同调的有限秩。该上同调先由逐对象完备性导出完备，再由有限秩换基引理使其延拓到 $S$ 后导出完备。平坦换基双射把这一性质传给源上同调。于是比较满足模约化判据，在各次均双射。 [逐对象的模约化短正合列](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l94-modshortexact_of_isreductionmod) · [上同调的导出完备性](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l81-isderivedcompletecohomology) · [有限秩时完备性的换基](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l59-isderivedcompletebasechange) · [由模约化比较推出双射](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l109-comparisonisbijectiveof_mod) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=189#L173)

### L195 algCompletion.of

取每个交换 $S$ 代数到其 $p$ 进完备化的标准代数映射。对任一代数态射，先作用该态射再进入完备化，等于先进入完备化再施行其诱导态射，因此这些标准映射组成自然变换。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=196#L195)

### L199 moduleCompletion

对象取 $p$ 进模完备化，态射取 AdicCompletion.map 后限制标量为 $S$。完备化映射保持恒等和复合，故给出所述模函子。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=200#L199)

### L202 类型类实例 L202

用完备化映射的外延性检查加法。对来自原模的元素，完备化自然映射把 $(f+g)(x)$ 送到 $f(x)$ 和 $g(x)$ 的两个自然像之和，所以诱导映射保持和。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source#L202)

### L206 moduleCompletionIso

将代数的标准完备化映射看作模映射，并取模完备化。由完备化双射引理，所得自然变换逐对象双射。该代数完备化本身是 $p$ 进完备的 $S$-模，故到其模完备化的标准映射也是自然同构。与后一个自然同构的逆复合，即认同模完备化和代数完备化的底层模。 [标准映射诱导完备化双射](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l145-isbijoncompletion_completion) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=209#L206)

### L218 Function.Bijective.map_prod

$f,g$ 给出的映射 $X\to Y\times Z$ 是双射的模态射，因而是同构，所以以 $X$ 为点的锥是积锥。保持有限积的 $U$ 将它送到集合中的极限锥。与集合的标准二元积锥比较，所得同构的函数正是逐分量施行 $U(f),U(g)$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=222#L218)

### L226 bijective_prod_tilt

标准的乘法等价将各倾斜环的底集识别为原完备环中满足 $x_{j+1}^p=x_j$ 的序列。用 $c\to d\times d'$ 的双射逐项作用，再将积中的序列拆成两列。因为该映射单射且两分量保持乘方，源序列的相容条件等价于两列各自相容。因此逐项双射限制为相容序列上的双射，传回倾斜环得结论。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=231#L226)

### L239 IsPeriodRingPair

周期环对条件要求 $S$ 无 $p$ 扭且 $p$ 进完备，$\xi$ 在 $S$ 中的像被 $p$ 整除，并且 $\tau$ 沿 $A_{\inf}\to S\to K$ 的像为单位。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=241#L239)

### L245 isPeriodRingPair_OC

$\mathcal O_C$ 是 $p$ 进完备的特征零整环，故无 $p$ 挠。Fontaine 映射将 $\xi$ 送到零，其像自然被 $p$ 整除。$\tau$ 在 Fontaine 映射下非零，故在域 $\mathbb C_p$ 中的像可逆。 [ξ 在 Fontaine 映射下为零](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean#l124-theta_xi) · [τ 在 Fontaine 映射下非零](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean#l115-theta_tau_ne_zero) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=246#L245)

### L251 hasPartitions_periodAlg

测试环的幂等元商引理给出分割条件。若一对测试环态射给出到两目标之积的底集双射，倾斜的积引理将该双射传给倾斜环。Witt 向量的映射逐系数作用，故按系数将两列合并，便把双射传给 Witt 向量。模上的扩标量、完备化和张量到 $K$ 均保持有限双积，故可逐次使用保持积的函子传递配对双射。模完备化与代数完备化的自然同构将所得系数识别为周期函子的值，再由 $\theta$ 传给 $\Psi$。取遗忘和宇宙提升后仍有双射，这就是所需系数的积条件。 [测试环的幂等元商](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean#l107-padictestexists_isidemquotient) · [倾斜保持二元配对双射](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l226-bijective_prod_tilt) · [积保持函子传递配对双射](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l218-functionbijectivemap_prod) · [模与代数完备化的比较](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l206-modulecompletioniso) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=261#L251)

### L267 IsPeriodRingPair.pFlat_smul_eq_zero

标量 $p^\flat$ 的作用等于乘以 $\xi$ 在张量积中的像，因为 $p^\flat$ 是它在 $\mathcal O^\flat$ 中的像。由 $p\mid\xi$ 在 $S$ 中的像，$\xi$ 的张量像也被 $p$ 整除。$p$ 来自 $\mathcal O^\flat$ 的一侧时为零，故该标量杀掉每个 $x$。 [p♭ 的定义](/proof/notes?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean#l207-pflat) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=269#L267)

### L277 epsNonneg

将 $\epsilon$ 的有理幂乘法特征 epsPow 与 $\mathbb Q_{\ge0}\hookrightarrow\mathbb Q$ 复合，得到非负有理数加法幺半群上的乘法特征。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source#L277)

### L280 underlyingSet

先忘掉交换 $\mathcal O_C$ 代数的结构，取其底集，再提升一个宇宙。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source#L280)

### L284 rootSystems

对象 $A$ 对应所有从非负有理数加法幺半群到乘法幺半群 $(A,\cdot,1)$ 的同态 $r$。令 $e_A(a)$ 为 $(\epsilon^a)^\sharp$ 在 $A$ 中的像，由有理幂与去倾斜的乘法性，它也是这样的同态。箭头 $(f,k):A\to B$ 将 $r$ 送到 $e_B^k(f\circ r)$。恒等箭头的指数为零。对后续箭头 $(g,\ell)$，$g$ 保持结构映射，故 $g\circ e_B=e_{B'}$。两次作用等于 $e_{B'}^{k+\ell}(g\circ f\circ r)$，就是复合箭头的作用。 [非负有理数上的幂特征](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l277-epsnonneg) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=286#L284)

### L289 rootSystems.atOne

逐对象取 $r\mapsto r(1)$。由有理幂在 $1$ 的取值以及倾斜后再去倾斜的公式，$e_B$ 在 $1$ 的值为 $1$。因此乘上 $e_B^k$ 不改变这个坐标。箭头作用后的取值恰为 $f(r(1))$，故取值映射自然。 [有理幂特征在 1 处的值](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean#l79-epspow_one) · [所取倾斜单位的去倾斜值](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean#l83-untilt_epstilt) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=290#L289)

### L294 rootSystemsAt

取根系的在 $1$ 处求值与由 $y\in\psi(A)$ 定义的点映射的纤维积。在测试对象 $B$ 上，元素由 $f:A\to B$ 和特征 $r$ 组成，且 $r(1)=\psi(f)(y)$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=295#L294)

### L299 RootSystemsAreLines

对每个 $A$ 和每个单位 $y\in\psi(A)$，取根系纤维积到可表函子 $\operatorname{Hom}(A,-)$ 沿第一坐标的投影。线形条件要求相应的上同调拉回在所有次数均双射。含根系的对象与系数位于积范畴一侧，系数由 $F$ 沿第一投影限制。 [线形条件的上同调定义](/proof/notes?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean#l276-isline) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=300#L299)
