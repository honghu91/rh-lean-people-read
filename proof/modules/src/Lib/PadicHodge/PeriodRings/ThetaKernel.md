# Fontaine 映射的核、Witt 向量方程与完备性

### L18 toWittResidue

对 Witt 向量的每个坐标施加 $\mathcal O^\flat$ 到其剩余域的商映射。Witt 向量的函子性给出环同态，wittVector_map_algebraMap 给出它与 $\mathbb Z_p$ 结构映射的相容性。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=19#L18)

### L23 Witt.p_dvd_iff

由 ker_constantCoeff，零号坐标映射的核为主理想 $(p)$。将属于该理想改写为被 $p$ 整除。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=24#L23)

### L27 Ainf.isUnit_iff_isUnit_constantCoeff

环同态保持单位，故正向应用 constantCoeff。反向对零号坐标为单位的向量应用 mkUnit，得到以该向量为底层元素的 Witt 单位。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=28#L27)

### L30 Witt.exists_map_sub_mul_map_eq

记 $\Phi(b)=W(F)b-sW(G)b$。它加性且与乘 $p$ 交换。对任意 $x$，用满射假设解 $F(t)-s_0G(t)=x_0$，并以 Teichmüller 向量提升 $t$。则 $x-\Phi([t])$ 的零号坐标为零，由 p_dvd_iff 被 $p$ 整除。Witt 向量环对 $(p)$ 完备且分离，故 mem_range_of_approx 把每次模 $p$ 的逼近合成精确解。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=33#L30)

### L40 Witt.artin_schreier_witt

在特征 $p$ 中，Witt 弗罗贝尼乌斯由底环的 $p$ 次幂映射逐坐标诱导。绝对整闭性给出首一方程 $T^p-s_0T-a_0=0$ 的根，故 $t\mapsto t^p-s_0t$ 满射。用 L30 提升到 Witt 向量。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=42#L40)

### L44 Witt.pow_dvd_sub_iff_coeff_eq

由 mem_span_p_pow_iff_le_coeff_eq_zero，$a-c$ 在 $(p^m)$ 中当且仅当前 $m$ 个坐标全为零。再用 le_coeff_eq_iff_le_sub_coeff_eq_zero 将此条件改写为 $a,c$ 的对应坐标相等。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=45#L44)

### L47 Witt.mem_span_pair_iff

零号坐标映射满射，核为 $(p)$。故 $(p,c)$ 是底环中主理想 $(c_0)$ 的全逆像。属于后者正是 $c_0\mid a_0$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=49#L47)

### L53 Witt.dvd_of_mem_of_constantCoeff_dvd

由 L47，对每个 $x\in I$ 写 $x=cb+py$。$c\in I$ 使 $py\in I$，而饱和性给出 $y\in I$。以乘 $c$ 为加性映射，反复对余项 $y$ 取同样的分解。mem_range_of_approx 用 Witt 向量的 $p$ 进完备性和分离性合成 $x=cb'$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=57#L53)

### L61 frobEnd_eq_frobenius

由 frobEnd_apply，作用定义的弗罗贝尼乌斯在第 $i$ 个 Witt 坐标上是 $p$ 次幂。Witt 弗罗贝尼乌斯在特征 $p$ 的底环上有同一坐标式，因此用坐标外延性得到等式。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source#L61)

### L63 smul_teichmuller

作用在 Witt 向量上由底环态射诱导。应用 map_teichmuller，将作用移到 Teichmüller 括号内。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source#L63)

### L65 frobEnd_teichmuller

由 L63，作用在括号内把 $t$ 变成 $t^p$。Teichmüller 映射保乘，故 $[t^p]=[t]^p$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=66#L65)

### L68 untilt_frobGal_smul

$(n,g)$ 在倾斜环上先施加 $g$，再取 $p^n$ 次幂。untilt 与 $g$ 相容且保乘，故取 untilt 后得到 $(g(t^\sharp))^{p^n}$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=69#L68)

### L71 theta_smul

应用 fontaineTheta_map_tiltMap，将 $g$ 在倾斜环上诱导的 Witt 向量作用与 $\theta$ 交换。这里弗罗贝尼乌斯指数为零，留下的作用就是 $g$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=72#L71)

### L74 constantCoeff_frobEnd

直接对 frobEnd 的逐坐标作用取零号坐标，得到 $a_0^p$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source#L74)

### L79 associated_smul_of_dvd

假设给出 $a\mid ga$，并对 $g^{-1}$ 给出 $a\mid g^{-1}a$。对后一式施加 $g$ 得 $ga\mid a$，由 associated_of_dvd_dvd 得伴随。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=80#L79)

### L86 类型类实例 L86

$\mathbb Z_p$ 结构映射是经 $W(\mathbb F_p)$ 的等价后由 $\mathbb F_p\to k$ 诱导的映射。castHom_injective 与 Witt 映射保持单射给出它的单射性，故标量作用忠实。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=87#L86)

### L91 theta_eq_zero_iff_dvd_of_untilt_dvd

取 $I=\ker\theta$。它对 $p$ 饱和，因为 $\theta(p)=p\ne0$ 且 $\mathcal O_{\mathbb C_p}$ 是整环。对 $x\in I$，mk_fontaineTheta 表明 $x_0^\sharp$ 在模 $p$ 时等于 $\theta(x)$ 的像，故 $p\mid x_0^\sharp$。由假设及 untilt_dvd_iff，得到 $c_0\mid x_0$。用 L53 得 $c\mid x$。反向由 $\theta(c)=0$ 及环同态的乘法性。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=94#L91)

### L96 类型类实例 L96

$\mathcal O^\flat$ 到其分式域 $C^\flat$ 的嵌入单射，故它诱导的 Witt 环映射也单射。用 faithfulSMul_iff_algebraMap_injective。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source#L96)

### L98 isUnit_WittCFlat_of_not_p_dvd

由 L23，$a_0\ne0$，所以 $a_0$ 在 $C^\flat$ 中的像可逆。用 L27 提升为 $W(C^\flat)$ 中的单位。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=99#L98)

### L103 exists_algebraMap_eq_of_frobenius_eq

逐坐标读取 $\varphi(a)=a$，得每个 $a_i$ 满足 $a_i^p=a_i$。$X^p-X$ 在 $\mathbb F_p$ 中分裂且非零，用 mem_range_of_isRoot 知在整环 $k$ 中的每个根都来自 $\mathbb F_p$。逐项选择原像并组为 $W(\mathbb F_p)$ 的向量，再用其与 $\mathbb Z_p$ 的等价给出所需 $c$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=106#L103)

### L108 frobEnd_bijective

由 L61 把 frobEnd 识别为 Witt 弗罗贝尼乌斯。底环 $\mathcal O^\flat$ 完美，故由 frobenius_bijective 得双射。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=109#L108)

### L111 theta_surjective

用 fontaineTheta_surjective_of_isAIC。这里 Fontaine 映射的目标是绝对整闭的 $\mathcal O_{\mathbb C_p}$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source#L111)

### L113 frobEnd_tau

由 L65 把 $\varphi([\varepsilon^{1/p}]-1)$ 写为 $[(\varepsilon^{1/p})^p]-1$，即 $\mu$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source#L113)

### L115 theta_tau_ne_zero

$\theta(\tau)=(\varepsilon^{1/p})^\sharp-1$。由 isPrimitiveRoot_untilt_epsPow，第一项为阶 $p>1$ 的单位根，因此差非零。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=116#L115)

### L118 theta_iterate_frobEnd_mu

用 L65 迭代得 $\varphi^j(\mu)=[\varepsilon^{p^j}]-1$。$\varepsilon^\sharp=1$，且 untilt 保乘，施加 $\theta$ 后为零。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=119#L118)

### L121 theta_iterate_frobEnd_xi

在 $\varphi^{j+1}(\xi)$ 的 $p$ 项几何和中，$\theta$ 将底数送到 $\theta(\varphi^j([\varepsilon]))=1$，这里用 L118。因此求和为 $p$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=122#L121)

### L124 theta_xi

将 $\xi\tau=\mu$ 送入 $\theta$，用 L118 得积为零。由 L115 和目标为整环，必有 $\theta(\xi)=0$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=125#L124)

### L127 toWittResidue_tau

由 L113 和 L118，$\theta(\varphi(\tau))=0$，故 $\tau$ 不能是单位。由 L27，$\tau_0=\varepsilon^{1/p}-1$ 也非单位，所以 $\varepsilon^{1/p}$ 的剩余类为 $1$。取 Witt 剩余映射并用 Teichmüller 的自然性，得 $\tau$ 的像为零。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=128#L127)

### L130 associated_p_xi_sub_teichmuller

差 $\xi-[\xi_0]$ 的零号坐标为零，由 L23 写成 $pu$。L127 使 $[\varepsilon^{1/p}]$ 在 Witt 剩余环中变成 $1$，故 $\xi$ 的像为 $p$。其零号坐标为零，故 $[\xi_0]$ 的像也为零。差的分解在 Witt 剩余环中给出 $p=p\bar u$。该环中可约去非零的 $p$，得到 $\bar u=1$。尤其 $u_0$ 的剩余类为 $1$，于是 $u_0$ 是单位，L27 给出 $u$ 也是单位。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=133#L130)

### L137 untilt_constantCoeff_xi_dvd_p

对 L130 的伴随关系施加 $\theta$。由 L124，差的像为 $-\xi_0^\sharp$，而 $p$ 的像为 $p$。取相应整除方向并去掉符号。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=138#L137)

### L142 toWittResidue_smul_of_isFrob

题设表明对 $\overline{\mathbb Q}_p$ 的整数 $y$，差 $g^{-1}y-y^{p^m}$ 的范数小于 $1$。这一性质延至 $\mathbb C_p$ 的整数，因为在超度量下，单位闭球是开集，范数小于 $1$ 的球是闭集，差映射连续，故该蕴含定义闭条件，可用完备化的稠密性。

逐 Witt 坐标取 $x=a_i$。若 $(m,g)x$ 和 $x$ 的剩余类不同，其差是 $\mathcal O^\flat$ 的单位，故 $[(m,g)x]-[x]$ 由 L27 也是单位。对该差作用 $\theta$，用 L68，像为 $y^{p^m}-g^{-1}y$，其中 $y=g(x^\sharp)$ 是整数。该差范数小于 $1$，与单位应有范数 $1$ 矛盾。因此每个剩余坐标都相等。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=148#L142)

### L150 not_p_dvd_tau

若 $p\mid\tau$，由 L23 得 $\varepsilon^{1/p}-1=\tau_0=0$，于是 $\tau=0$。这与 L115 矛盾。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source#L150)

### L154 constantCoeff_mu_ne_zero

由 L150，$\tau_0\ne0$。L113 与 L74 给出 $\mu_0=\tau_0^p$，倾斜环是整环，故此幂非零。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=155#L154)

### L159 theta_eq_zero_iff_xi_dvd

在 L91 中取 $c=\xi$，其两个假设分别由 L124 与 L137 得到。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=160#L159)

### L164 not_p_dvd_xi

由 $\xi\tau=\mu$，若 $p$ 整除 $\xi$，也整除 $\mu$，与 L23 和 L154 矛盾。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source#L164)

### L166 OFlat.exists_dvd_pow

由 untilt_dvd_iff，单位性及非零性可分别用整除 $1$ 和整除零在 untilt 后判定。在 $\mathcal O_{\mathbb C_p}$ 中，$t^\sharp\ne0$ 而 $u^\sharp$ 的范数小于 $1$。由 OC.exists_dvd_pow，有 $t^\sharp\mid (u^\sharp)^n$，用 untilt 保乘及整除判据拉回。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=167#L166)

### L171 OFlat.isHausdorff_and_shiftDiff_surjective

记 $\mu_0$ 为 $\mu$ 的零号 Witt 坐标。对每个 $k$，由 L166 和 L154，存在 $N_k$ 使 $\mu_0^{p^k}\mid t^{N_k}$。在逆极限的第 $k$ 个坐标上，$\mu_0^{p^k}$ 的像等于 $\mu_0$ 的零号倾斜坐标，即 $\theta(\mu)$ 模 $p$ 的像，故为零。于是每个 $t_k$ 都幂零。若 $t^n$ 对所有 $n$ 整除 $x$，在第 $k$ 个坐标取 $n=N_k$ 即得 $x_k=0$，故 $x=0$。

给定右端序列 $b$，在第 $k$ 个坐标解 $(1-t_k S)u_k=b_k$，其中 $S$ 是向后一项取值的移位。$t_k S$ 幂零，故 $1-t_kS$ 有逆，解唯一。将第 $k+1$ 层方程逐项取 $p$ 次幂，得到第 $k$ 层的方程，唯一性给出 $u_{k+1}^p=u_k$。因此对每个序列下标，这些解组成倾斜环元素，合在一起解原移位差分方程。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=182#L171)

### L185 mu_dvd_of_theta_frobEnd

取 $I=\bigcap_{j\ge0}\ker(\theta\varphi^j)$。L118 给出 $\mu\in I$，且 $I$ 对 $p$ 饱和，因为 $\varphi$ 固定 $p$，而 $\mathcal O_{\mathbb C_p}$ 中 $p\ne0$。依 L53，只须证明对 $x\in I$ 有 $\mu_0\mid x_0$。

若整除关系不成立，估值环的整除全序给出 $\mu_0=x_0 c$，且 $c$ 不是单位。证明对任意这类等式，$c^{p^n}\mid\mu_0$，对 $n$ 归纳。$n=0$ 即原式。由 $x\in I$ 和 L159 写 $x=\xi b$，再用 $\xi\tau=\mu$ 比较零号坐标，约去 $\xi_0\ne0$，得到 $\tau_0=b_0 c$。取 $p$ 次幂得到 $\mu_0=(\varphi b)_0 c^p$。对每个 $j\ge0$，从 $\theta(\varphi^{j+1}(x))=0$ 和 $\theta(\varphi^{j+1}(\xi))=p\ne0$ 得 $\theta(\varphi^j(\varphi b))=0$，故 $\varphi b\in I$。对 $\varphi b,c^p$ 用归纳假设即得下一步。于是 $c$ 的每个自然数次幂都整除 $\mu_0$，因为 $p^n$ 随 $n$ 无界。由 L171 的 $(c)$ 进分离性得到 $\mu_0=0$，与 L154 矛盾。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=196#L185)

### L200 tau_dvd_of_theta_frobEnd

对 $\varphi(a)$ 应用 L185，得 $\mu\mid\varphi(a)$。由 L113，$\mu=\varphi(\tau)$，再用 L108 的双射性把整除关系拉回。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=201#L200)

### L204 Ainf.prime_p

由 p_nonzero，$p$ 非零。其零号坐标为零，故由 L27 知它非单位。若 $p\mid xy$，则 $x_0y_0=0$，倾斜环是整环，故 $x_0$ 或 $y_0$ 为零，再用 L23。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source#L204)

### L206 Ainf.mem_radical_of_not_isUnit

由 L27 和 L23，$a_0$ 非单位而 $\delta_0\ne0$。由 L166，存在 $n$ 使 $\delta_0\mid a_0^n$。由 L47，$a^n\in(p,\delta)$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=207#L206)

### L209 Ainf.exists_frobEnd_sub_xi_pow_mul_eq

$\mathcal O^\flat$ 绝对整闭，故用 Witt.artin_schreier_witt 解 $\varphi(c)-\xi^n c=x$。L61 识别方程中的弗罗贝尼乌斯。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=210#L209)

### L214 dvd_of_approx

令 $I=\bigcap_m(p^m,\delta)$。它含有 $\delta$，并由 $m=1$ 一项及 L47 知 $\delta_0$ 整除每个成员的零号坐标。它对 $p$ 饱和：若 $pz\in I$，对每个 $m$ 可写 $\delta\mid p(z+bp^m)$，这是 $pz\in(p^{m+1},\delta)$ 的改写。由 L204 中 $p$ 为素元且 $p\nmid\delta$，若 $p(z+bp^m)=\delta v$ 则 $p\mid v$。约去 $p$ 得 $\delta\mid z+bp^m$。于是 $z\in I$。

由 L206，$a,c$ 都在 $(p,\delta)$ 的根式中，这也是 $(p^m,\delta)$ 的根式。$(a,c)$ 有限生成，因此对每个 $m$ 有某个 $N$ 使 $(a,c)^N\subseteq(p^m,\delta)$。用假设的第 $N$ 阶逼近，再加上 $\delta x$，得 $y\in(p^m,\delta)$。故 $y\in I$，由 L53 得整除。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=221#L214)

### L223 Ainf.shiftDiff_surjective

把序列 $b_n$ 的 Witt 坐标转置，视为底环为 $\mathbb N\to\mathcal O^\flat$ 的一个 Witt 向量。该底环逐点完美。以恒等映射和序列移位为 $F,G$，系数 $a$ 取常值序列，应用 L30。其模 $p$ 的满射性由 L171 给出，因 L27 说明 $a_0$ 非单位。把所得 Witt 解逐个序列下标求值即得所需 $x_n$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=227#L223)

### L230 Ainf.prime_xi

$\xi$ 非零，由 L164 可见。由 L124，其在 $\theta$ 下为零，故非单位。如果 $\xi\mid xy$，在整环 $\mathcal O_{\mathbb C_p}$ 中有 $\theta(x)\theta(y)=0$，因此至少一个因子为零，再由 L159。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source#L230)

### L232 associated_smul_tau

$\varphi$ 和 $\theta$ 都与 Galois 作用交换。由 L113 和 L118，每个 $g\tau$ 的任意正次弗罗贝尼乌斯迭代都被 $\theta$ 杀掉。L200 给出 $\tau\mid g\tau$，对全体 $g$ 用 L79 得伴随关系。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=233#L232)

### L235 smul_xi_mem_span

由 Galois 等变性和 L159，$\xi\mid g\xi$。取零号坐标，得 $\xi_0\mid(g\xi)_0$。$(n,g)$ 作用后零号坐标变为 $(g\xi)_0^{p^n}$，仍被 $\xi_0$ 整除，由 L47 得结论。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=236#L235)

### L240 Ainf.isAdicComplete_span_pair

由 L223，两个生成元各自的移位差分都满射，因此 isPrecomplete_of_shiftDiff_surjective 给出极限的存在。为证分离性，设 $x\ne0$ 属于 $(a,c)$ 的每个幂。用 exists_eq_pow_p_mul 写 $x=p^n y$，$p\nmid y$。L204 与 L164 给出 $p\nmid\xi y$。对 $\delta=\xi y$，零给出 L214 所需的每一阶逼近，因此 $\xi y\mid p^n y$。在整环中约去 $y\ne0$ 得 $\xi\mid p^n$，由 L159 得 $\theta(p^n)=0$，与目标特征零矛盾。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=246#L240)

### L248 Ainf.isAdicComplete_span_singleton

在 L240 中令两个生成元都为 $a$。所得理想就是 $(a)$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source&end=249#L248)

### L251 类型类实例 L251

$p$ 的零号坐标为零，故它非单位。$\xi$ 在 $\theta$ 下为零，也非单位。用 L240。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean&view=source#L251)
