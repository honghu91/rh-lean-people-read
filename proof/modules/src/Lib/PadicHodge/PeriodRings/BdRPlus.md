# Fontaine 周期环的核与离散赋值

### L19 injective_Amax_BPlus

由 Amax.p_mem_nonZeroDivisors，$p$ 在 $A_{\max}$ 中乘法单射，因此它的每个幂都是非零因子。对由这些幂构成的乘法集应用 IsLocalization.injective，得到 $A_{\max}\to B^+$ 单射。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=20#L19)

### L22 BPlus.exists_p_pow_mul_eq_amax

由 IsLocalization.Away.surj，$y\in B^+=A_{\max}[1/p]$ 可写成 $b/p^m$。将分母移到左侧，利用结构映射保持自然数及交换律，得到 $p^my=b$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=23#L22)

### L25 tau_dvd_xi_sub_p

对每个 $j$，Frobenius 固定 $p$，而 theta_iterate_frobEnd_xi 给出 $\theta(\varphi^{j+1}\xi)=p$，故 $\theta(\varphi^{j+1}(\xi-p))=0$。应用 tau_dvd_of_theta_frobEnd 即得整除。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=26#L25)

### L30 amaxImage.p_pow_mul_mem_of_dvd_mu

由 $\mu=\xi\tau$ 及 tau_dvd_xi_sub_p，取 $t$ 使 $\xi(\xi-p)=et$。记 $g=X(X-1)$，其中 $X=\xi/p$ 为 $A_{\max}$ 的元素，则 $p^2g=et$。取 $c\in A_{\max}$ 的像为 $e^ny$，并清去 $p^{2n}y$ 的分母，写 $p^m p^{2n}y=b$，$b\in A_{\max}$。在 $B^+$ 有 $g^nb=p^m t^nc$。由 injective_Amax_BPlus，此式亦在 $A_{\max}$ 成立。$g^n$ 是首一多项式 $(T(T-1))^n$ 在 $X$ 的值，故 Amax.p_pow_dvd_of_monic_mul 给出 $p^m\mid b$。写 $b=p^mb'$，在 $B^+$ 中消去单位 $p^m$，得到 $p^{2n}y$ 是 $b'$ 的像。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=37#L30)

### L41 BPlus.exists_Ainf_approx

写 $p^m y=b$，$b\in A_{\max}$。应用 Amax.exists_algebraMap_eq_p_pow_mul_sub，取 $d,c,w$ 使 $p^d b=c+p^{d+m+k+2n}w$，其中 $c\in A_{\inf}$。先用 $\tau\mid\xi-p$，再用 $\xi\mid\xi-p\cdot0$，两次应用 Amax.exists_p_pow_mul_eq_add，得 $p^n w=a+\tau^nz$ 与 $p^n z=e+\xi^nx$，其中 $a,e\in A_{\inf}$、$x,z\in A_{\max}$。相代给出 $p^{2n}w=p^na+\tau^ne+\mu^nx$。代回 $p^db$ 并映入 $B^+$，所求见证是指数 $d+m$、常数 $c+p^{d+m+k}(p^na+\tau^ne)$ 及 $x$ 的像。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=47#L41)

### L49 BPlus.iterate_frobEnd_algebraMap

对 $j$ 归纳。零次迭代为恒等映射。后继步中，Frobenius 与 $A_{\inf}\to B^+$ 交换，把新的一次 Frobenius 移到 $A_{\inf}$ 上，再应用归纳假设。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=50#L49)

### L54 BPlus.dvd_of_thetaBPlus_frobEnd_eq_zero

取 $k=0,n=1$ 应用 BPlus.exists_Ainf_approx，写 $p^m y=a+p^m\mu z$。每个 $\theta\varphi^{s(j)}$ 都杀掉 $\mu$（theta_iterate_frobEnd_mu），所以由假设 $\nu\mid\mu$。对近似式施加 $\theta_{B^+}\varphi^{s(j)}$，左侧由关于 $y$ 的假设为零，误差项亦为零。Frobenius 和 $\theta$ 与结构映射相容，故 $\theta(\varphi^{s(j)}a)=0$。再用假设得 $\nu\mid a$。于是 $\nu$ 的像整除等式右端，继而整除 $p^my$。$p^m$ 在 $B^+$ 为单位，可以消去。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=58#L54)

### L62 thetaBPlus_eq_zero_iff

在 BPlus.dvd_of_thetaBPlus_frobEnd_eq_zero 中取 $s(j)=0$ 和 $\nu=\xi$。其在 $A_{\inf}$ 的假设正是 theta_eq_zero_iff_xi_dvd 的一个方向。反过来，若 $y$ 为 $\xi$ 的倍数，则由 $\theta_{B^+}(\xi)=\theta(\xi)=0$ 及乘法性，$\theta_{B^+}(y)=0$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=63#L62)

### L66 BPlus.eq_zero_of_forall_pow_dvd

若 $y\ne0$，清去分母得 $p^m y=b\in A_{\max}$，且 $b\ne0$。$A_{\max}$ 的 $p$ 进分离性保证 $b$ 不被所有 $p$ 的幂整除。由 exists_eq_pow_mul_of_not_forall_dvd 写 $b=p^kc$，其中 $p\nmid c$。在 $B^+$ 中 $c$ 与 $y$ 只差一个 $p$ 的幂次单位，且 $\xi-pa=p(X-a)$。故每个 $n$ 都有 $c=(X-a)^nw$，$w\in B^+$。清去 $w$ 的分母，记 $p^\ell w=d\in A_{\max}$，由单射性在 $A_{\max}$ 得 $(X-a)^nd=p^\ell c$。因 $(T-a)^n$ 首一，Amax.p_pow_dvd_of_monic_mul 给出 $d=p^\ell d'$，在 $B^+$ 消去 $p^\ell$，再用单射，得 $(X-a)^n\mid c$ 在 $A_{\max}$ 成立。

由 Amax.exists_reduction_mod_p，模 $p$ 映射 $F$ 到 $(A_{\inf}/(p,\xi))[T]$ 将 $X-a$ 送到 $T-\bar a$，且 $F(c)\ne0$。于是所有 $(T-\bar a)^n$ 都整除 $F(c)$。取 $n$ 为 $\bar a$ 在 $F(c)$ 中的根重数加一，与 pow_rootMultiplicity_not_dvd 矛盾。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=75#L66)

### L77 类型类实例 L77

若 $a,a'\in A_{\inf}$ 在 $A_{\max}$ 中像相同，则 $a-a'$ 的像被每个 $p^n$ 整除。由 Amax.mem_span_pow_of_p_pow_dvd，$a-a'\in(p,\xi)^n$ 对所有 $n$ 成立，再用 $A_{\inf}$ 的 $(p,\xi)$ 进分离性得 $a=a'$。与 $A_{\max}\to B^+$ 的单射复合，得到结构映射单射，再由 FaithfulSMul.of_injective 得到忠实标量作用。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=79#L77)

### L81 BPlus.mu_ne_zero

$\mu$ 的 Witt 常数系数非零（constantCoeff_mu_ne_zero），故 $\mu\ne0$ 于 $A_{\inf}$。由结构映射 $A_{\inf}\to B^+$ 的单射性，其像仍非零。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source#L81)

### L85 thetaEquiv

thetaBPlus_eq_zero_iff 将 $\ker\theta_{B^+}$ 识别为主理想 $(\xi)$。先沿该理想等式识别两商环，再用 $\theta_{B^+}$ 的满射性应用代数同态第一同构定理，得到 $B^+/(\xi)\simeq_{\mathbb Q_p}\mathbb C_p$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=86#L85)

### L90 thetaBdR

取 $\xi$ 进完备化的一级投影 AdicCompletion.evalOneₐ，将 $B_{\mathrm{dR}}^+$ 映入 $B^+/(\xi)$。投影通过来自 $B^+$ 的结构映射保持 $\mathbb Q_p$ 标量，故是 $\mathbb Q_p$ 代数映射。再与 thetaEquiv 复合即为 $\theta_{\mathrm{dR}}$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source#L90)

### L94 thetaBdR_algebraMap_BPlus

对 $y\in B^+$，其完备化像在一级投影下就是它在 $B^+/(\xi)$ 的剩余类。thetaEquiv 将这一类送至 $\theta_{B^+}(y)$，故等式由定义成立。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source#L94)

### L96 thetaBdR_ainf

用 thetaBdR_algebraMap_BPlus 把 $a$ 的像在完备化中的求值化为 $\theta_{B^+}(a)$，再用 thetaBPlus_ainf，这就是 $\theta(a)$ 在 $\mathbb C_p$ 中的像。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source#L96)

### L100 BdRPlus.xi_pow_dvd_iff

对主理想 $(\xi)$ 的完备化应用 pow_dvd_iff，得到来自 $B^+$ 的元素在完备化中被 $\xi^n$ 整除，当且仅当它在 $B^+$ 已被 $\xi^n$ 整除。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=101#L100)

### L105 BdRPlus.exists_xi_pow_dvd_sub

对 $(\xi)$ 进完备化应用 exists_approx，取 $x$ 的第 $n$ 级剩余类在 $B^+$ 中的代表 $y$，则差 $x-y$ 被 $\xi^n$ 整除。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=106#L105)

### L110 BdRPlus.exists_Ainf_approx

取 $z\in B^+$ 使 $x-z$ 被 $\xi^n$ 整除。由 BPlus.exists_Ainf_approx 取 $m,a,v$ 使 $p^m z=a+p^m\mu^nv$。将此式映入完备化后，有 $p^m x-a=p^m(x-z)+p^m\mu^nv$。第一项由 $z$ 的选择被 $\xi^n$ 整除，第二项由 $\mu=\xi\tau$ 同样如此。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=114#L110)

### L117 thetaBdR_eq_zero_iff

取 $y\in B^+$ 使 $x-y=\xi c$。由 $\theta_{\mathrm{dR}}(\xi)=0$ 及 thetaBdR_algebraMap_BPlus，$\theta_{\mathrm{dR}}(x)=\theta_{B^+}(y)$。同时 $\xi\mid x$ 等价于 $\xi\mid y$ 在完备化中成立，再由 BdRPlus.xi_pow_dvd_iff（$n=1$）下拉到 $B^+$。最后应用 thetaBPlus_eq_zero_iff。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=119#L117)

### L121 BdRPlus.isUnit_iff

单位的像仍是单位，在 $\mathbb C_p$ 中因此非零。反过来若 $\theta_{\mathrm{dR}}(x)\ne0$，由 thetaBPlus_surjective 取 $b\in B^+$ 使 $\theta_{B^+}(b)=\theta_{\mathrm{dR}}(x)^{-1}$。于是 $xb-1$ 在 $\theta_{\mathrm{dR}}$ 的核中，由 thetaBdR_eq_zero_iff 被 $\xi$ 整除。$(\xi)$ 进完备性与 isUnit_of_dvd_sub 保证 $xb$ 是单位，故其因子 $x$ 也是单位。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=123#L121)

### L125 BdRPlus.exists_associated_xi_pow

若每个 $\xi^n$ 都整除 $x$，完备化的分离性推出 $x=0$。因此对非零 $x$ 应用 exists_eq_pow_mul_of_not_forall_dvd，写 $x=\xi^n u$ 且 $\xi\nmid u$。由 thetaBdR_eq_zero_iff 和 BdRPlus.isUnit_iff 得 $u$ 是单位，故 $x$ 与 $\xi^n$ 相伴。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=127#L125)

### L129 类型类实例 L129

若 $y\in B^+$ 映入 $B_{\mathrm{dR}}^+$ 后为零，则完备化中的每个 $\xi^n$ 都整除其像。由 BdRPlus.xi_pow_dvd_iff 将整除下拉，应用 BPlus.eq_zero_of_forall_pow_dvd（$a=0$）得 $y=0$。因此这个 $R$ 代数映射单射。与忠实 $R$ 作用给出的单射 $R\to B^+$ 复合，再用 FaithfulSMul.of_injective 得结论。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=130#L129)

### L133 BdRPlus.prime_xi

$\xi$ 在 $A_{\inf}$ 中非零，由已证的忠实性，其在 $B_{\mathrm{dR}}^+$ 中的像非零。其 $\theta_{\mathrm{dR}}$ 像为零，故它不是单位。若 $\xi\mid xy$，由 thetaBdR_eq_zero_iff 有 $\theta_{\mathrm{dR}}(x)\theta_{\mathrm{dR}}(y)=0$。目标域无零因子，至少一个像为零，再用该等价式得到 $\xi\mid x$ 或 $\xi\mid y$，符合 Prime 的三个条件。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source#L133)

### L135 类型类实例 L135

由 prime_xi，$\xi\ne0$，所以环非平凡。若 $x,y\ne0$，由 exists_associated_xi_pow 分别与 $\xi^m,\xi^n$ 相伴，乘积与 $\xi^{m+n}$ 相伴。$A_{\inf}$ 是整环且 $\xi\ne0$，所以该幂在 $A_{\inf}$ 非零。由到 $B_{\mathrm{dR}}^+$ 的单射，该幂的像非零，与之相伴的 $xy$ 也非零。由 NoZeroDivisors.to_isDomain 得结论。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=137#L135)

### L139 类型类实例 L139

prime_xi 给出不可约元 $\xi$。exists_associated_xi_pow 表明每个非零元素均与其某个非负幂相伴。将这两项代入 IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=140#L139)

### L142 类型类实例 L142

$B^+$ 在整环 $B_{\mathrm{dR}}^+$ 上的标量作用忠实，因此其结构映射单射。用 IsDomain.of_faithfulSMul 把整环性质传回 $B^+$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source#L142)

### L144 类型类实例 L144

$A_{\max}\to B^+$ 是单射环同态，且 $B^+$ 已是整环。用 Function.Injective.isDomain 把整环性质传回 $A_{\max}$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source#L144)

### L146 类型类实例 L146

$\theta_{A_{\max}}$ 是到 $\mathbb C_p$ 的整数环的保幺环同态。该整数环特征为零，因此用 RingHom.charZero 把特征零传回 $A_{\max}$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source#L146)

### L148 类型类实例 L148

$B_{\mathrm{cris}}=B^+[1/\mu]$，$B^+$ 是整环且 BPlus.mu_ne_zero 给出 $\mu\ne0$。应用在非零元处的局部化仍为整环的引理。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source#L148)

### L151 injective_BPlus_Bcris

$\mu$ 在整环 $B^+$ 中非零，故每个 $\mu^n$ 都是非零因子。对这些幂构成的乘法集应用 IsLocalization.injective。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=152#L151)

### L154 Amax.nonempty_adicBasis

把极大理想 $I=(p)$ 写为 $(0,p)$，并在 Lift.exists_adicBasis 中依次取生成元 $0,p$，初始向量集取空。关于第一个生成元的正则性条件由 $0=0$ 满足。若 $p$ 乘 $a$ 为零，由 Amax.p_mem_nonZeroDivisors 得 $a=0$，可写为 $0$ 的倍数，故第二个条件也满足。结合 $\Lambda$ 的 $I$ 进完备性得到所求拓扑基。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdRPlus.lean&view=source&end=156#L154)
