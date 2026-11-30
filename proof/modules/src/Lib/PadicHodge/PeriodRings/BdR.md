# de Rham 周期域与基本正合列

### L27 Lift.wittMaxIdeal

定义 $W(\mathfrak m^\flat)$ 为从 $A_{\inf}$ 到剩余域 Witt 向量环的约化映射的核。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source#L27)

### L29 Lift.mem_wittMaxIdeal

Witt 约化逐系数进行。由 WittVector.ext_iff，约化为零当且仅当各系数在剩余域的像为零，也就是原系数都属于极大理想。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=30#L29)

### L32 Lift.teichmuller_mem_wittMaxIdeal

$[x]$ 的第零坐标为 $x$，按假设不是单位。其余坐标都是零，因此可用 mem_wittMaxIdeal。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=33#L32)

### L37 Lift.WittCFlat.eventually_smul_sub_mem

先证每个 $x\in O^\flat$ 的轨道映射 $g\mapsto gx$ 连续。任取目标中的一个赋值球，其正半径可写为某个分式 $c/e$ 的赋值。取 $c$ 一个非零的倾斜坐标 $n$。由 $x$ 的第 $n$ 个 untilt 根在 $C_p$ 中的轨道连续，靠近给定 $g$ 的 $h$ 满足 $hx-gx$ 的第 $n$ 坐标为零，因为对应根之差被 $p$ 整除。若差落在球之外，赋值比较给出 $c$ 是 $(hx-gx)e$ 的一个 $O^\flat$ 倍数，迫使该坐标为零，矛盾。分式表示及分母的轨道处处非零，把连续性推广到 $C^\flat$。

把 $(ga-a)d$ 写为连续函数环上的 Witt 向量逐点求值所得，因此每个 Witt 坐标关于 $g$ 连续。在 $g=1$ 时这些坐标全为零。取有限个邻域的交，使前 $m$ 个坐标都位于开单位球 $\mathfrak m^\flat$。用这些坐标并在其余位置补零构造 $b\in W(\mathfrak m^\flat)$。由 pow_dvd_sub_iff_coeff_eq，前 $m$ 个坐标相等恰给出所求的模 $p^m$ 同余。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=58#L37)

### L64 Lift.iterate_frobEnd_teichmuller

对 $n$ 归纳。第零次迭代是恒等，归纳步用 $\varphi([x])=[x]^p$ 以及 $(a^{p^n})^p=a^{p^{n+1}}$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=65#L64)

### L69 Lift.pow_p_pow_sub_mem_of_xi_dvd

置 $I=(p,\xi)$。已知 $x-y\in I$。若两数模 $I^r$ 相等且 $r\ge1$，其 $p$ 次幂模 $I^{r+1}$ 相等，因为二项式展开中的中间项含 $p$，末项含差的 $p$ 次幂。这是 SModEq.pow_pow_add_one 所用的提升。迭代 $m$ 次得到差在 $I^{m+1}$，于是也在 $I^m$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=71#L69)

### L75 Lift.mu_sq_dvd_smul_mu_sub

用 dvd_of_approx，只须在每个模 $(p,\xi)^m$ 的近似中验证 $\mu^2$ 的整除，所需的素性见 prime_p、prime_xi，而 $p\nmid\mu^2$ 由 $\mu$ 的常数系数非零给出。取 $u=[\varepsilon^{1/p^m}]$，并令 $a$ 为分圆特征模 $p^m$ 的自然数代表。因 $\theta(u)$ 是 $p^m$ 次单位根，$\theta(gu)=\theta(u^a)$。用 $\ker\theta=(\xi)$ 及 pow_p_pow_sub_mem_of_xi_dvd，提高到 $p^m$ 次幂，得到 $g(1+\mu)\equiv(1+\mu)^a\bmod(p,\xi)^m$。二项式公式给 $(1+\mu)^a=1+a\mu+\mu^2v$。又 $a-\chi(g)$ 被 $p^m$ 整除，可将 $a\mu$ 替换成 $\chi(g)\mu$，故每个近似都满足要求。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=85#L75)

### L90 Amax.exists_sub_mul_frobEnd_eq

映射 $c\mapsto c-u\varphi(c)$ 是加性的且与乘 $p$ 交换。由 $p\mid u$，它模 $p$ 是恒等映射。用 mem_range_of_approx 在 $p$-进完备环中逐次修正，得到任意 $w$ 的原像。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=92#L90)

### L96 exists_tPeriod

取单位 $u$ 使 $\varphi(\xi)=pu$。对 $\tau\mid\xi-p$ 施 Frobenius，并用 $\varphi(\tau)=\mu$，写成 $pu-p=\mu w$。由 exists_sub_mul_frobEnd_eq 取 $c$ 满足 $c-pu^2\varphi(c)=w$，置 $t=\mu(p+\mu c)$。代入得 $t=\mu p(u+\mu u^2\varphi(c))$。因 $p\mid\xi\mid\mu$，括号中模 $p$ 为单位 $u$，故它是单位。又 $\varphi(\mu)=pu\mu$，代入 $t$ 的公式给 $\varphi(t)=pt$。

任取 $g$ 并令 $\delta=gt-\chi(g)t$。由 mu_sq_dvd_smul_mu_sub 写 $g\mu=\chi(g)\mu+\mu^2d$，展开得 $\mu^2\mid\delta$。$\varphi$ 与 $g$ 交换且固定 $\chi(g)$，所以 $\varphi(\delta)=p\delta$。若 $\delta=p^n\mu^2z$，应用 $\varphi$ 并消去 $p$，得 $\delta=p^{n+1}\mu^2u^2\varphi(z)$。归纳得任意 $p^n$ 均整除 $\delta$，再用 $p$-进分离性得 $\delta=0$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=107#L96)

### L111 tPeriod

从 exists_tPeriod 选取满足伴随、Frobenius 和伽罗瓦等式的 $t\in A_{\max}$，取它在 $B_{\mathrm{dR}}^+$ 中的像。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source#L111)

### L115 exists_Ainf_eq_of_contraction

对每个 $v\in V$ 选 $A_{\max}$ 中代表 $y_v$。对精度 $k$ 归纳构造 $a_k\in A_{\inf}$ 及 $z_k\in A_{\max}$，使 $p^{n+1}y_v-a_k=\tau^{n+1}p^kz_k$。$k=0$ 用 exists_p_pow_mul_eq_add 和 $\tau\mid\xi-p$。归纳时取 $w\in V$ 满足 $\xi^nv=u\varphi(w)$，并用 $w$ 的第 $k$ 级近似 $c,z$。施 Frobenius 再乘 $u$ 后，利用 $\varphi(\tau)=\xi\tau$ 和 $\xi=pX$，得
$$
u\varphi(c)=\xi^n\bigl(p^{n+1}y_v-\tau^{n+1}p^{k+1}uX\varphi(z)\bigr)
$$
于 $B^+$。两环中 $\xi$ 的整除都由 $\theta$ 的核判定，故以 pow_dvd_of_map 把 $\xi^n$ 的整除下推至 $A_{\inf}$。取所得商作 $a_{k+1}$，消去 $\xi^n$，并用 $A_{\max}\to B^+$ 单射得到归纳式。

若 $l\ge k$，则 $a_k-a_l$ 在 $A_{\max}$ 中被 $p^k$ 整除，进而由 mem_span_pow_of_p_pow_dvd 属于 $A_{\inf}$ 中的 $(p,\xi)^k$。由 $(p,\xi)$-进完备性取极限 $b\in A_{\inf}$。$(p,\xi)^k$ 映入 $(p^k)$，故 $p^{n+1}y_v-b$ 被每个 $p^k$ 整除，按 $p$-进分离性为零。映入 $B^+$ 得结论。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=134#L115)

### L143 类型类实例 L143

Frobenius 和伽罗瓦作用给出 $\mathbf Z_p$-代数映射。用 extendScalarsOfIsLocalization 将其延拓为 $\mathbf Q_p$-代数映射，map_smul 给出与 $\mathbf Q_p$ 标量作用交换。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=144#L143)

### L147 actBdRPlus

$\theta$ 在 $B^+$ 上与 $g$ 交换，所以 $g$ 保持 $\ker\theta=(\xi)$，从而诱导完备化上的 adicMap。在各阶模 $\xi^n$ 上验证恒等元及复合关系，由完备化的逐坐标外延性得到作用律。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=150#L147)

### L152 类型类实例 L152

用 smulDistribClass_of_tower。对来自 $B^+$ 的元素，作用与嵌入交换由 adicMap_algebraMap 给出。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=153#L152)

### L156 BdR

取整环 $B_{\mathrm{dR}}^+$ 的分式环，分式环构造同时提供域结构。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source#L156)

### L160 派生实例 L160

$B_{\mathrm{dR}}$ 是整环 $B_{\mathrm{dR}}^+$ 的分式域，包含该环，且每个元素是分子、非零分母都来自该环的分式，这给出 `IsFractionRing`。将 $R$ 和 $S$ 的原结构映射与分式域嵌入复合，原标量塔等式仍成立。$R$ 在 $B_{\mathrm{dR}}^+$ 上的作用忠实，故其代数映射单射。复合单射仍单射，因此 $R$ 在 $B_{\mathrm{dR}}$ 上的作用也忠实。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source#L160)

### L162 类型类实例 L162

通过 $\mathbf Q_p$ 的域嵌入，以 charZero_of_charZero 传递特征零。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source#L162)

### L165 actBdR

$G_p$ 在 $B_{\mathrm{dR}}^+$ 上按自同构作用，由分式环的泛性质将其延拓到 $B_{\mathrm{dR}}$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source#L165)

### L167 类型类实例 L167

局部化后的作用在 $B_{\mathrm{dR}}^+$ 的像上与其原作用一致，以 smulDistribClass_of_tower 得到与来自 $R$ 的标量相容。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source#L167)

### L169 类型类实例 L169

$B_{\mathrm{cris}}=B^+[1/\mu]$。$\mu$ 在 $B_{\mathrm{dR}}$ 中非零，故为单位。用 Away.lift 延拓 $B^+\to B_{\mathrm{dR}}$ 并取所得的代数结构。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=170#L169)

### L172 类型类实例 L172

Away.lift 在 $B^+$ 上等于原结构映射，所以沿 $R\to B_{\mathrm{cris}}\to B_{\mathrm{dR}}$ 与 $R$ 的直接作用一致，用 of_algebraMap_eq 建立标量塔。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source#L172)

### L174 类型类实例 L174

原映射 $B^+\to B_{\mathrm{dR}}$ 单射。用 lift_injective_iff，将从局部化 $B_{\mathrm{cris}}$ 的箭头的单射性化为分子上的单射性，得出其标量作用忠实。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=175#L174)

### L179 类型类实例 L179

将 $\overline{\mathbf Q}_p\to C_p$ 经 thetaEquiv 的逆写成到模 $\xi$ 的映射。由可分性取得形式 étale，用 exists_adicCompletionEvalOneₐ_comp_eq 沿完备化提升，选取提升作结构映射。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=180#L179)

### L182 类型类实例 L182

此提升是 $\mathbf Q_p$-代数映射，故经 $\mathbf Q_p$ 限制到 $\mathbf Z_p$，由标量塔的复合性质得到所求标量塔。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source#L182)

### L185 BdRPlus.associated_xi_tPeriod

由 $\mu=\xi\tau$，而 $\tau$ 与 $p$ 在 $B_{\mathrm{dR}}^+$ 中为单位，$\mu p$ 与 $\xi$ 相伴。exists_tPeriod 的第一条性质在映入后给出 $\mu p$ 与 tPeriod 相伴，复合即可。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=186#L185)

### L190 thetaBdR_algebraMap_qpBar

所选的代数提升模 $\xi$ 等于最初沿 thetaEquiv 的逆得到的映射。施 thetaEquiv 还原，$\theta$ 在 $\overline{\mathbf Q}_p$ 上就是到 $C_p$ 的嵌入。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=191#L190)

### L193 thetaBdR_smul

由 exists_Ainf_approx 取 $p^m x\equiv r\bmod\xi$，其中 $r\in A_{\inf}$。$g$ 保持 $(\xi)$，而 $\theta$ 在 $A_{\inf}$ 上与 $g$ 交换，故两边的 $\theta$ 值乘 $p^m$ 后相等。$C_p$ 中消去 $p^m$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=194#L193)

### L196 类型类实例 L196

比较 $B_{\mathrm{cris}}\to B_{\mathrm{dR}}$ 的两条伽罗瓦复合。按 IsLocalization.ext，只需在 $B^+$ 上验证。在那里两条路都沿完备化及分式嵌入给出同一作用，故标量相容。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=197#L196)

### L201 BdR.smul_algebraMap_qpBar

$g$ 在 $B_{\mathrm{dR}}$ 上给出 $\mathbf Q_p$-代数自同构，因正规性限制到嵌入的 $\overline{\mathbf Q}_p$。嵌入在 $B_{\mathrm{dR}}^+$ 中，故可对限制后所得的等式施 $\theta$。用 thetaBdR_algebraMap_qpBar 和 thetaBdR_smul，两端在 $C_p$ 中分别是限制作用与原作用的值。由 $\overline{\mathbf Q}_p\to C_p$ 的单射性，两作用一致。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=203#L201)

### L209 Bcris.fundamental_sequence_surjective

$\xi$、$\tau$ 都整除 $\mu$，所以它们在 $B_{\mathrm{cris}}$ 中为单位。把 $\beta$ 写为 $x/(\xi^ku)$，其中 $u$ 是 $B_{\mathrm{dR}}^+$ 的单位。用 exists_xi_pow_dvd_sub 写 $x/u=y_0+\xi^kx_0$，$y_0\in B^+$。则 $y_*=y_0/\xi^k\in B_{\mathrm{cris}}$ 且 $y_*-\beta=-x_0$ 已经在 $B_{\mathrm{dR}}^+$ 中。

令 $a'=a-(\varphi(y_*)-y_*)$。由局部化写 $a'=b/\mu^m$，再由 exists_Ainf_approx 写 $p^nb=e+p^n\mu^{m+1}w$，其中 $e\in A_{\inf}$、$w\in A_{\max}$。用 exists_frobEnd_sub_xi_pow_mul_eq 取 $c$ 使 $\varphi(c)-\xi^mc=e$。又 $p\mid\varphi(\xi)$，可取 $d$ 使 $d-\varphi(\xi)\varphi(d)=w$。于是
$$
y_1=\frac{c}{p^n\tau^m}-\mu d
$$
同时在 $B_{\mathrm{cris}}$ 和 $B_{\mathrm{dR}}^+$ 中有意义。由 $\varphi(\tau)=\xi\tau=\mu$ 和 $\varphi(\mu)=\varphi(\xi)\mu$，计算得 $(\varphi-1)y_1=e/(p^n\mu^m)+\mu w=a'$。取 $y=y_*+y_1$，则 $\varphi(y)-y=a$，且 $y-\beta$ 是 $B_{\mathrm{dR}}^+$ 中 $y_1-x_0$ 的像。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean&view=source&end=222#L209)
