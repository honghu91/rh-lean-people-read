# Kummer 图中的不动商、不同指数与 Galois 整除性

### L26 Lift.Chart.IsChartOf.dvd_extendToBPlus

令 $T$ 为图的双交换子。保持 $A_{\max}$ 像的 $S$-线性映射延拓到 $B^+$ 后自动为 $\mathbb Q_p$-线性，由 linearMap_compatibleSMul 用于 $\mathbb Z_p$ 的局部化即得。因此 $T$ 为 $\mathbb Q_p$-子代数。若 $g$ 固定所有落入 $\theta(T)$ 的 $\theta\varphi^{-n}(S)$ 元素，取 $n=0$ 知 $g$ 固定 $\theta(S)$，因为 $S$ 的像在双交换子中。于是 $g$ 固定 Witt 常数和 $\theta(z)$，由图的适配条件得 $g\in j(\Gamma)$，从而固定每个 $a_l$。不动元素引理于是给出 $a_l\in\theta(T)$。 [由不动性质判定像的成员关系](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean#l47-liftchartmem_of_fixed_thetaphiinvs)

取 $t\in T$ 使 $\xi\mid t-a_l$。设 $P$ 为 $a_l$ 的最小多项式，取 Bézout 系数 $g$ 使 $gP'\equiv1\bmod P$。则 $F=X-gP$ 满足 $F(a_l)=a_l$、$F'(a_l)=0$。二项展开给出 $F(t)-a_l$ 为 $(t-a_l)^2$ 的倍数。反复在 $T$ 内求值，得到模 $\xi^{2^r}$ 的近似，因此对每个自然数 $m$ 可取 $t_{m,l}\in T$，使 $\xi^m\mid t_{m,l}-a_l$。

在 $B_{\mathrm{dR}}^+$ 中，$\sum_l a_ly_l$ 与 $\sum_l t_{m,l}y_l$ 模 $\xi^m$ 同余。用 $E$ 与 $\xi$ 伴随以及 xi_pow_dvd_iff，第一和式被 $\xi^m$ 整除等价于第二和式在 $B^+$ 中被 $E^m$ 整除。对第二式施加延拓 $\widehat f$，因它在 $T$ 上线性且 $E,t_{m,l}\in T$，得到 $E^m\mid\sum_l t_{m,l}\widehat f(y_l)$。再换回 $\xi^m$ 及 $a_l$。对所有 $m$ 的蕴含即给出两个和式的离散赋值比较，赋值为无穷大的零元也包括在内，故得到整除结论。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source&end=49#L26)

### L54 exists_witt_coeff_of_isChartOf

因 $b'\ne0$，题设交叉相乘式说明 $B_{\mathrm{dR}}$ 中的商 $b/b'$ 固定。用 BdR.exists_sub_mem_of_smul_sub_mem，取零子模，得到 $b=ab'$，其中 $a$ 属于 $j(\Gamma)$ 在 $\overline{\mathbb Q}_p$ 中的不动域。用局部化的 surj₂ 取同一 $\mu$ 幂作分母，得到 $B,C\in B^+$ 且 $B=aC$。分母是单位，所以 $C\ne0$；若 $C$ 的所有延拓坐标为零，坐标逼近和 eq_zero_of_p_pow_amaxImage 会迫使 $C=0$。选一个坐标 $i$ 使 $C_i\ne0$。将 dvd_extendToBPlus 用于系数 $(1,-a)$ 及第 $i$ 个坐标映射，因 $B-aC=0$，得到 $B_i=aC_i$。

由 eq_zero_of_z_pow_dvd，$C_i$ 并非被 $z$ 的每个幂整除。因此取出坐标对的公共 $z$ 幂，写 $(B_i,C_i)=z^n(\gamma_0,\gamma_1)$，其中两项并非同时被 $z$ 整除。$C_i\ne0$ 允许约去 $z^n$，故 $\gamma_0=a\gamma_1$。坐标属于双交换子，mem_bicommutant_of_mul 也使约去 $z^n$ 后的两项属于双交换子。对两项共同取足够大的 $m$，由 eventually_exists_pow_mul_eq_add_z_mul 写 $p^m\gamma_l=w_l+zu_l$，其中 $w_l\in W(\mathbb F_{p^f})$，$u_l$ 属于双交换子。

相减得 $aw_1-w_0=z(u_0-au_1)$。左边代数于 $\mathbb Q_p$；若非零，其逆也代数于 $\mathbb Q_p$，因而在 $B^+$ 上整。因 $u_0-au_1$ 在 $B^+$ 上整，$z$ 的逆将在 $B^+$ 的整闭包中。整扩张反映单位，于是 $z$ 在 $B^+$ 中为单位，这与两项并非同时被 $z$ 整除矛盾。故 $aw_1=w_0$。若 $w_1=0$，则 $w_0=0$，约去 $B^+$ 的单位 $p^m$ 又会使两项同时被 $z$ 整除。于是 $w_1\ne0$，写成 $p^r t$，其中 $t$ 是 Witt 单位。由 $p^ra=t^{-1}w_0$ 与 $b=ab'$，并用到 $B_{\mathrm{dR}}$ 的嵌入的单射性，得到结论。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source&end=83#L54)

### L87 Bcris.exists_witt_ratio

交叉相乘式在单位元的某邻域成立。由非阿基米德群的性质，取一个包含在该邻域中的开子群 $U$，以 $U\hookrightarrow G_p$ 作群结构映射。取与之适配的 Kummer 图，再用 exists_witt_coeff_of_isChartOf。所求 $f$ 取该图的 Witt 常数域次数。 [适配开像的 Kummer 图存在](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean#l173-liftexists_kummer_chart) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source&end=91#L87)

### L102 Lift.KummerChart.galMonoid

取复合单子同态 $\Gamma'\hookrightarrow\Gamma\to\mathbb Z\times\Gamma$ 的像。第二箭头把 $g$ 送到 $(0,g)$，故像中的元正是这些形状的元素，并继承乘法和单位元。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source#L102)

### L105 Lift.KummerChart.zTau

取 $\tau$ 与图坐标 $z$ 在 $A_{\inf}$ 中的乘积，记为 $\delta$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source#L105)

### L107 Lift.KummerChart.frobE_eq

对图内 $\varphi^a$ 作用后的 $E$ 取值。由 coe_φ_pow，取值与 $A_{\inf}$ 上的 Frobenius 幂相容，因而得到 $\varphi^a(E)$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source#L107)

### L109 Lift.KummerChart.p_not_dvd_frobE

若 $p\mid\varphi^a(E)$，对分解式施加逆 Frobenius 幂。它固定 $p$，故 $p\mid E$。再由 $E$ 与 $\xi$ 伴随得 $p\mid\xi$，违反 not_p_dvd_xi。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source&end=110#L109)

### L114 Lift.KummerChart.frobEUnit

由 p_not_dvd_frobE，$p$ 不整除 $\varphi^a(E)$。用 isUnit_WittCFlat_of_not_p_dvd 将其像构造为 $W(C^\flat)$ 的单位。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source#L114)

### L118 Lift.KummerChart.zTauUnit

由 not_p_dvd_tau 和图的 not_p_dvd_z，$p$ 不整除 $\tau,z$ 中的任何一个。因 $p$ 在 $A_{\inf}$ 中为素元，也不整除 $\tau z$。用 isUnit_WittCFlat_of_not_p_dvd 取对应的 Witt 单位。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source&end=119#L118)

### L125 Lift.KummerChart.frobE_ne_zero

若 $\varphi^a(E)=0$，则 $p$ 整除它，因为 $0=p\cdot0$。这与 p_not_dvd_frobE 矛盾。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source#L125)

### L129 Lift.KummerChart.exists_derivative_dvd_p_pow

在 $E=\varphi^0(E)$ 处作 Weierstrass 除法，取 $z^e$ 的唯一次数小于 $e$ 的余式 $R$。令 $P=X^e-R$，则 $E\mid P(z)$。若 $e=1$，$R$ 为常数且 $P'=1$，对应指数 $0$。

若 $e\ne1$，设 $m=v_p(e)+1$。$\mathcal O_C$ 中整除可比较，只需排除 $p^m\mid\theta(P'(z))$。假设此式成立，用 exists_frobE_dvd_sub_of_dvd 和在 $S$ 上为恒等的坐标收缩，得 $x\in S$ 使 $P'(z)\equiv p^m x\bmod E$。$P'$ 与 $p^m$ 乘以 $x$ 的 Weierstrass 余式都次数小于 $e$，且都代表 $p^mx$，由余式唯一性二者相等。比较 $X^{e-1}$ 的系数得 $p^m\mid e$，先在 Witt 常数环成立，再经 $\theta$ 得到 $\mathcal O_C$ 中的整除。由 $\mathcal O_C$ 的范数整除判据及范数在 $\mathbb Q_p$ 上的限制，这要求 $v_p(e)\ge m$，与 $m$ 的取值矛盾。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source&end=143#L129)

### L146 Lift.KummerChart.类型类实例 L146

将 $\Gamma$ 到 $G_p$ 的同态限制到 $\Gamma'$。由 nhds_one_le_map_nearOne，$\Gamma'$ 的像含单位元的邻域。子群含单位元的邻域即开，因为其任一元素的邻域可由平移得到。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source&end=147#L146)

### L151 Lift.KummerChart.not_frobE_dvd_p

由 frobE_dvd_iff，$\varphi^a(E)\mid p$ 等价于 $\theta\varphi^{-a}(p)=0$。此值是特征零的 $\mathcal O_C$ 中非零的 $p$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source#L151)

### L153 Lift.KummerChart.frobE_dvd_phi_pow_tau

由 $a<b$ 写 $b=a+c+1$。将 $\theta\varphi^{-a}$ 作用于 $\varphi^b(\tau)$，得 $\theta(\varphi^c(\mu))$，因为 $\varphi(\tau)=\mu$。该值为零，因为 $\mu=[\epsilon]-1$ 且 $\epsilon$ 的去倾斜像为 $1$。由 frobE_dvd_iff 得结论。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source&end=155#L153)

### L159 Lift.KummerChart.not_frobE_dvd_frobE_of_ne

各 $\varphi^n(E)$ 都为素元，且由 frobE_dvd_iff，$\varphi^n(E)$ 不整除 $\varphi^n(\tau)$，因为 $\theta(\tau)\ne0$。假设 $\varphi^a(E)\mid\varphi^b(E)$。若 $a<b$，两素元伴随，故由 frobE_dvd_phi_pow_tau，$\varphi^b(E)\mid\varphi^b(\tau)$。若 $b<a$，由同一引理 $\varphi^b(E)\mid\varphi^a(\tau)$，合并假设得 $\varphi^a(E)\mid\varphi^a(\tau)$。两种情形都矛盾。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source&end=161#L159)

### L163 Lift.KummerChart.smul_phi_pow_comm

在 $\mathbb Z\times\Gamma$ 中，$\varphi$ 的第二分量为 $1$，第一分量在交换群 $\mathbb Z$ 中，所以 $g$ 与 $\varphi$ 及其所有幂交换。作用的乘法律将此转为任意 $x$ 上的等式。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source&end=164#L163)

### L166 Lift.KummerChart.phi_pow_smul_z

$z$ 是 Teichmüller 提升，Frobenius 在这种提升上取 $p$ 次幂。迭代 $a$ 次即取 $p^a$ 次幂。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source#L166)

### L168 Lift.KummerChart.zTau_dvd_phi_pow_smul

$\varphi^a(z)=z^{p^a}$，是 $z$ 的倍数。又 $\tau=[\epsilon^{1/p}]-1$，其 Frobenius 像有形状 $t^{p^a}-1$，其中 $t=[\epsilon^{1/p}]$。由 $t-1\mid t^{p^a}-1$，$\tau$ 整除自己的 Frobenius 像。两条整除相乘即得结论。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source&end=169#L168)

### L173 Lift.KummerChart.not_frobE_dvd_zTau

若 $\varphi^a(E)\mid\delta$，由 zTau_dvd_phi_pow_smul 它也整除 $\varphi^a(\delta)$。由 frobE_dvd_iff 这会使 $\theta(\delta)=\theta(z)\theta(\tau)=0$，但两因子均非零。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source&end=174#L173)

### L177 Lift.KummerChart.zTau_mul_E_dvd_smul_sub

从 $g$ 的像表示取出 $\gamma\in\Gamma'$。它固定 Witt 常数和 $\theta(z)$。因 $E\tau$ 与 $\mu$ 伴随，由 dvd_smul_sub_of_fixesLambda，只需证明 $z\mu\mid\gamma(z)-z$。写 $z=[\varpi]$、$\gamma(z)=[\varpi']$。两者在 $\theta$ 下相同，由 untilt_dvd_iff 得 $\varpi'=\varpi\eta$。两者的去倾斜像相等且 $\theta(z)\ne0$，所以 $\eta$ 的去倾斜像是 $1$。于是各 Frobenius 迭代在 $\theta$ 下都杀掉 $[\eta]-1$，由 mu_dvd_of_theta_frobEnd 得 $\mu\mid[\eta]-1$。由于 $\gamma(z)-z=z([\eta]-1)$，得到所需整除。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean&view=source&end=183#L177)
