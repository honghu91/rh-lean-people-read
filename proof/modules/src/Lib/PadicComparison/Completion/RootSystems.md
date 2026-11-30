# 导出完备性、周期环与根系

### L30 IsDerivedComplete

对 $W$ 模 $X$，$\pi$ 导出完备的定义是序列差分 $D_\pi(x)_j=x_j-\pi x_{j+1}$ 在 $\mathbb N\to X$ 上为双射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source#L30)

### L32 IsDerivedComplete.of_isAdicComplete

$(\pi)$ 进完备性包含分离性。分离性给出差分映射的单射性，完备性给出其满射性。这是 SuccessiveApprox.lean 中关于同一差分映射的两个实例。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=33#L32)

### L35 IsDerivedComplete.exists_eq_of_approx

把 $f$ 视为加法同态。它与 $\pi$ 的倍乘交换。源的差分满射，目标的差分单射，而假设说明每个 $g(x)$ 都能写成 $f(n)+\pi g(y)$。由 mem_range_of_approx，$g(x)$ 属于 $f$ 的像。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=37#L35)

### L39 IsDerivedComplete.pi

把 $\mathbb N\to(\iota\to X)$ 的两个参数交换，差分就变成逐个 $\iota$ 坐标施行 $D_\pi$。用 $D_\pi$ 在每个坐标的逆得到整个差分的逆，再交换回参数。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=40#L39)

### L45 IsDerivedComplete.of_retract

记 $D=D_\pi$，并设
$$g(y,u)_j=\sum_{i<m}\pi^i y_{j+i}+a(u_{j+m}).$$
由有限和的望远镜消去及 $ab=\pi^m$，有 $g(Dx,bx)=x$，其中 $bx$ 表示逐项作用。若 $Dx=Dx'$，则 $D(bx)=D(bx')$，由 $E$ 上的单射性得 $bx=bx'$，故 $x=x'$。给定 $y$，在 $E$ 中取 $u$ 满足 $Du=by$。将相邻两项相减得 $Dg(y,u)_j=y_j-\pi^m y_{j+m}+a((Du)_{j+m})=y_j$。当 $m=0$ 时有限和为空，同一恒等式成立。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=51#L45)

### L53 IsDerivedComplete.congr

在 IsDerivedComplete.of_retract 中取 $m=0$，并以线性等价及其逆为 $a,b$。其复合为恒等映射，即乘以 $\pi^0$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=54#L53)

### L59 IsDerivedComplete.baseChange

取 $X$ 中极大线性无关族。由秩有限，该族有限，其线性组合映射 $\tau:W^I\to X$ 是单射。先证明存在 $m,r$，使得每个 $y$ 都有某个 $z$ 满足 $\pi^m(r+\pi^m(y+\pi z))\in\operatorname{im}\tau$。否则对每个 $j,t$ 选出 $y_j(t)$，使该表达式对所有 $z$ 都落在像外。递推 $t_0=0$、$t_{j+1}=t_j+\pi^j y_j(t_j)$，以差分的满射性解 $u_j-\pi u_{j+1}=y_j(t_j)$，从而 $u_0=t_j+\pi^j u_j$。极大性给出非零标量 $o$ 使 $ou_0\in\operatorname{im}\tau$，$u_0=0$ 时取 $o=1$ 即可。离散赋值环中 $o$ 是单位乘以 $\pi^j$。消去单位后，取此 $j$、$t=t_j$ 和 $z=u_{j+1}$，与选出的反例矛盾。
 
对 $y$ 与 $0$ 的上述关系相减，得 $\pi^{2m}y=\tau(v)+\pi\cdot\pi^{2m}(z_0-z_y)$。由 IsDerivedComplete.exists_eq_of_approx，利用 $W^I$ 和 $X$ 的导出完备性，得 $\pi^{2m}X\subseteq\operatorname{im}\tau$。因 $\tau$ 单射，这唯一确定线性映射 $b:X\to W^I$ 使 $\tau b=\pi^{2m}$。张量到 $S$ 后，$S\otimes_W W^I\simeq S^I$ 导出完备，两映射的复合是乘以 $\pi^{2m}$ 在 $S$ 中的像。再用 IsDerivedComplete.of_retract。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=77#L59)

### L81 IsDerivedComplete.cohomology

在系数函子的可数乘积上逐对象作差分。借助 moduleEquiv，每个分量对应 $\Phi(A)$ 上的差分，故是双射，由 isoOfAppBijective 得到自然同构。上同调把该自然同构送到双射。上同调与乘积的比较双射把它对应到上同调模的差分，因为系数推送保持减法并与标量作用相容。沿比较方块即得所求。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=85#L81)

### L89 ModShortExact

$\operatorname{ModShortExact}(a,q)$ 要求存在证据表明 $q$ 与乘 $a$ 的复合为零，且这两个态射组成的短复形是短正合的。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=90#L89)

### L94 modShortExact_of_isReductionMod

逐对象把自然数倍转成标量 $(m:S)$ 作用。正则性给出第一箭头单射，模 $m$ 的条件给出第二箭头满射且其核等于第一箭头的像。用 shortExact_of_app 得短正合性，再沿保持正合性的宇宙提升函子传递。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=98#L94)

### L100 ModShortExact.exists_smul_eq_of_push_eq_zero

协变上同调长正合序列在 $q$ 的推送处正合，故 $q_*(x)=0$ 时 $x$ 属于前一箭头的像。该箭头是乘 $a$，取其原像 $y$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=101#L100)

### L109 Comparison.IsBijective.of_mod

由相容方块得到两条协变长正合序列间的态射。记完整系数上的比较为 $b_n$，约化系数上的比较为 $k_n$。若 $b_n(x)=0$，由 $k_n$ 单射，$x$ 的约化为零，故 $x=az$。于是 $ab_n(z)=0$。当 $n=0$，长正合列首项给出 $b_0(z)=0$。当 $n>0$，$b_n(z)$ 是前一约化次数的连接映射的像。用 $k_{n-1}$ 的满射性把这个原像提升到源，再从 $z$ 中减去它的连接像，得到仍满足 $x=az$ 且属于核的 $z$。这证明核上乘 $a$ 满射，也触发源的导出完备性假设。对核的包含映射用 IsDerivedComplete.exists_eq_of_approx，取目标为源上同调、线性映射为零，得核为零。
 
对目标上同调中的 $y$，先用 $k_n$ 提升其约化。该提升的连接像在 $b_{n+1}$ 下为零，故由刚证明的单射性已为零。正合性因此给出某个 $z$，使 $y-b_n(z)$ 约化为零，亦即 $y=b_n(z)+aw$。对全部 $y$ 使用这个近似关系，再以源和目标的导出完备性应用 IsDerivedComplete.exists_eq_of_approx，得到满射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=119#L109)

### L121 IsCompleteTorsionFree.isDerivedComplete

IsCompleteTorsionFree 的第二部分给出 $p$ 进完备性。通过 isAdicComplete_over_base 从 $B$ 的标量换到 $S$ 中的 $p$，再用 IsDerivedComplete.of_isAdicComplete。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=122#L121)

### L124 IsCompleteTorsionFree.isSMulRegular_natCast

等式 $(p:S)x=(p:S)y$ 在 $B$ 上等同于自然数倍 $p x=p y$。用 IsCompleteTorsionFree 的无 $p$ 扭条件消去 $p$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=125#L124)

### L131 IsBijOnCompletion

IsBijOnCompletion 表示 $j$ 在由 $W$ 中的 $(p)$ 定义的进完备化上诱导双射。诱导映射使用 AdicCompletion.map。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source#L131)

### L137 IsBijOnCompletion.of_dvd_sub_of_pow_dvd

在第 $n$ 层，$(p)^n$ 生成的子模等于 $p^n$ 的倍数。第二项假设给出约化后映射的核为零，故由完备化的逐层外延性得单射。第一项假设说明模 $p$ 商中，每个目标元素的代表元与某个 $\kappa(x)$ 相差 $p$ 的倍数。将此模 $p$ 满射条件交给 map_surjective_of_mkQ_comp_surjective，得到完备化映射满射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=143#L137)

### L145 isBijOnCompletion_completion

对 $B$ 到其 $p$ 进完备化的自然映射，exists_approx 在指数 $1$ 给出模 $p$ 的近似，pow_dvd_iff 给出各次 $p$ 幂的整除反射。应用 IsBijOnCompletion.of_dvd_sub_of_pow_dvd。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=147#L145)

### L152 IsBijOnCompletion.linearMap_comp_bijective

用帽号记 $(p)$ 进完备化。给 $g:X\to Y$，由 $Y\simeq\widehat Y$ 和 $\widehat j$ 的双射性构造延拓
$$E\longrightarrow\widehat E\xrightarrow{\widehat j^{-1}}\widehat X\xrightarrow{\widehat g}\widehat Y\xrightarrow{\sim}Y.$$
完备化自然映射与线性映射交换，故延拓与 $j$ 复合得到 $g$。反过来，若 $g=k\circ j$，则 $\widehat g=\widehat k\circ\widehat j$，上式化为 $k$。这给出预复合映射的两侧逆。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=156#L152)

### L160 IsReductionMod.comp_algebraMap

给定目标值，取完备环中一个 $q$ 原像，再用 exists_approx 把它模 $p$ 近似为来自 $B$ 的元素。两者差为 $p$ 的倍数，故 $q$ 值相同，得复合满射。复合杀掉 $b$ 当且仅当 $b$ 的像是 $p$ 的倍数，由 pow_dvd_iff 当且仅当 $p\mid b$，即复合的核恰为 $pB$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=163#L160)

### L173 FP.isBijective_of_isReductionMod

在每个对象上取 $q:X\to X/pX$。商映射满射且核为 $pX$，所以 $q$ 是模 $p$ 约化，假设使 $qj$ 也满足同一约化条件。$S$ 平坦，故 $\Theta$ 的无 $p$ 扭性在张量延拓后仍成立。L94 因此给出 $qj$ 与 $q$ 的两个短正合列，约化比较是同一商上的恒等比较。目标的导出完备性来自各 $X(A)$ 的完备性和 L81。若源比较的核可被 $p$ 除，假设给出原 $W$ 上同调的有限秩。先以 L81 得该上同调导出完备，再用 L59 延拓标量到 $S$，最后用 FP 给出的平坦换基双射传递完备性。这样满足 L109 的两侧完备性条件，得到各次数的双射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=189#L173)

### L195 algCompletion.of

取每个交换 $S$ 代数到其 $p$ 进完备化的标准代数映射。对任一代数态射，先作用该态射再进入完备化，等于先进入完备化再施行其诱导态射，因此这些标准映射组成自然变换。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=196#L195)

### L199 moduleCompletion

对象取 $p$ 进模完备化，态射取 AdicCompletion.map 后限制标量为 $S$。完备化映射保持恒等和复合，故给出所述模函子。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=200#L199)

### L202 类型类实例 L202

用完备化映射的外延性检查加法。对来自原模的元素，完备化自然映射把 $(f+g)(x)$ 送到 $f(x)$ 和 $g(x)$ 的两个自然像之和，所以诱导映射保持和。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source#L202)

### L206 moduleCompletionIso

将代数的标准完备化映射忘到模，再取模完备化。L145 使所得自然变换在每个对象上双射。同一个代数完备化本来就是 $p$ 进完备的 $S$ 模，故它的标准模完备化映射也是线性同构。与后一个自然同构的逆复合，得到所求。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=209#L206)

### L218 Function.Bijective.map_prod

$f,g$ 给出的映射 $X\to Y\times Z$ 是双射的模态射，因而是同构，所以以 $X$ 为点的锥是积锥。保持有限积的 $U$ 将它送到集合中的极限锥。与集合的标准二元积锥比较，所得同构的函数正是逐分量施行 $U(f),U(g)$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=222#L218)

### L226 bijective_prod_tilt

用 quotientMulEquiv 将各倾斜环的元素视为原环中满足 $x_{j+1}^p=x_j$ 的序列。给定 $c\to d\times d'$ 的双射，先逐项作用，再交换序列与二元积。由双射的单射性和两箭头保持幂，源的兼容条件等价于两列各自的兼容条件。因此该等价限制在兼容序列上，再用两目标的 quotientMulEquiv，得到倾斜后两箭头的配对双射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=231#L226)

### L239 IsPeriodRingPair

周期环对条件要求 $S$ 无 $p$ 扭且 $p$ 进完备，$\xi$ 在 $S$ 中的像被 $p$ 整除，并且 $\tau$ 沿 $A_{\inf}\to S\to K$ 的像为单位。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=241#L239)

### L245 isPeriodRingPair_OC

$\mathcal O_C$ 中的 $p$ 非零且无零因子，并且该环 $p$ 进完备。由 theta_xi，$\xi$ 的像为零，因而被 $p$ 整除。$\tau$ 经 Fontaine 映射的像非零，进而在域 $\mathbb C_p$ 中为单位。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=246#L245)

### L251 hasPartitions_periodAlg

幂等元商由 exists_isIdemQuotient 给出。若一对测试环态射组成底集双射，L226 先给出倾斜环上的双射。Witt 向量用系数序列表示，逐系数的同一双射和参数交换给出 Witt 向量上的双射。两次用 L218，将双射依次传到张量延拓、模完备化及张量到 $K$ 后的底集。用 L206 把模完备化同代数完备化认同，再通过 $\theta$ 的分量同构传给 $\Psi$。最后用 L218 传到宇宙提升后的系数函子，得到 HasPartitions 的积条件。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=261#L251)

### L267 IsPeriodRingPair.pFlat_smul_eq_zero

标量 $p^\flat$ 的作用等于乘以 $\xi$ 在张量积中的像，因为 $p^\flat$ 是它在 $\mathcal O^\flat$ 中的像。由 $p\mid\xi$ 在 $S$ 中的像，$\xi$ 的张量像也被 $p$ 整除。张量积中的 $p$ 从 $\mathcal O^\flat$ 一侧为零，故该标量杀掉每个 $x$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=269#L267)

### L277 epsNonneg

将 $\epsilon$ 的有理幂乘法特征 epsPow 与 $\mathbb Q_{\ge0}\hookrightarrow\mathbb Q$ 复合，得到非负有理数加法幺半群上的乘法特征。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source#L277)

### L280 underlyingSet

先忘掉交换 $\mathcal O_C$ 代数的结构，取其底集，再提升一个宇宙。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source#L280)

### L284 rootSystems

令 $e_A(a)$ 是 $(\epsilon^a)^\sharp$ 在 $A$ 中的像，它是非负有理数上的乘法特征。对象 $A$ 对应特征集合，箭头 $(f,k):A\to B$ 把 $r$ 送到 $e_B^k(f\circ r)$。恒等箭头的指数为零。对后续箭头 $(g,\ell)$，$g$ 保持结构映射，故 $g\circ e_B=e_{B'}$，两次作用等于 $e_{B'}^{k+\ell}(g\circ f\circ r)$。这就是复合箭头的作用。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=286#L284)

### L289 rootSystems.atOne

在每个对象取 $r\mapsto r(1)$。由 epsPow_one 和 untilt_epsTilt，特征 $e_B$ 在 $1$ 上取值 $1$，因此乘上 $e_B^k$ 不改变该坐标。箭头作用之后的取值恰为 $f(r(1))$，这证明自然性。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=290#L289)

### L294 rootSystemsAt

取根系的在 $1$ 处求值与由 $y\in\psi(A)$ 定义的点映射的纤维积。在测试对象 $B$ 上，元素由 $f:A\to B$ 和特征 $r$ 组成，且 $r(1)=\psi(f)(y)$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=295#L294)

### L299 RootSystemsAreLines

对每个 $A$ 和每个单位 $y\in\psi(A)$，要求根系纤维积向表示函子 $\operatorname{Hom}(A,-)$ 的投影满足 IsLine。按 IsLine 的定义，这是该投影的自由阿贝尔化在所有次数诱导比较双射，源、目标分别使用相应范畴上的 $F$ 系数，乘积范畴一侧的系数由投影拉回。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean&view=source&end=300#L299)
