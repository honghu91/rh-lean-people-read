# 晶体余循环的约化与 Hodge–Tate 投影

### L26 pPowMultiples

pPowMultiples $T$ $m$ 取 $\mathbb Z_p$ 线性映射 $x\mapsto p^m x$ 的像，再视为加法子群，即 $p^mT$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FLimit%2FHodgeTateProjectors.lean&view=source#L26)

### L30 index_pPowMultiples

指数是商 $T/p^mT$ 的基数。由 QuotSMulTop.equivQuotTensor，此商是沿 $\mathbb Z_p\to\mathbb Z_p/(p^m)$ 的标量扩张。将有限基一同扩标，所得商同构到 $\operatorname{finrank}_{\mathbb Z_p}T$ 份 $\mathbb Z_p/(p^m)$ 的乘积。toZModPow 是到 $\mathbb Z/(p^m)$ 的满射且核为 $(p^m)$，故每份有 $p^m$ 个元素。取乘积基数即得公式。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FLimit%2FHodgeTateProjectors.lean&view=source&end=33#L30)

### L37 zmodPowToUnits

toZModPow 的核为 $(p^m)$，故可降到 $\mathbb Z_p/(p^m)$。再复合 rootPowHom 给出的映射，把模 $p^m$ 的指数送到相应单位根，目标单位群使用加法记号。由商核同构及所选单位根的阶，该映射单射。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FLimit%2FHodgeTateProjectors.lean&view=source&end=38#L37)

### L40 map_cyclotomicGp_smul

由 $p^n f(x)=0$，$f(x)$ 对应 $p^n$ 次单位根。map_cycChar_smul 将左边写为约化 cyclotomic 特征的整数代表在 $f(x)$ 上的倍乘。cycCharMod_eq_iff_unitsRep 说明 Galois 对这类单位根正按该代表作幂，因此两边相等。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FLimit%2FHodgeTateProjectors.lean&view=source&end=42#L40)

### L46 nsmul_zmodPowToUnits

在 $\mathbb Z_p/(p^m)$ 中，$p^m x=0$。由 zmodPowToUnits 保持加法倍乘，$p^m$ 也杀掉其像。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FLimit%2FHodgeTateProjectors.lean&view=source&end=47#L46)

### L54 crysCocycles.continuous_comp

由 eventually_eq_pow_smul，在 nearOne 上最终有 $x(k)\in p^mT$。开嵌入 $j$ 使该滤子等于 $\Gamma$ 的单位元邻域滤子。余循环律给出 $x(gk)=x(g)+\rho(g)x(k)$，且 $\rho(g)$ 线性，所以第二项在 $p^mT$。由 $q$ 的值被 $p^m$ 杀掉，$q$ 在 $p^mT$ 上为零。故在 $1$ 的某个邻域中，对所有 $g$ 有 $q(x(gk))=q(x(g))$。由 isLocallyConstant_of_eventually_mul，$q\circ x$ 局部常值，从而连续。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FLimit%2FHodgeTateProjectors.lean&view=source&end=57#L54)

### L63 IsPotCrys.reducedCocycle

将晶体余循环 $x$ 送为 $q\circ x$。因 $\ker q=p^mT$，$q$ 的值被 $p^m$ 杀掉，由 crysCocycles.continuous_comp 得连续性。对 $gh$ 使用 $x$ 的余循环律、$q$ 的可加性及 $q$ 的等变性，得到 $q\circ x$ 满足 $V$ 的余循环律。映射随 $x$ 可加，因此可限值到 $Z^1(V)$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FLimit%2FHodgeTateProjectors.lean&view=source&end=65#L63)

### L70 IsPotCrys.ker_reducedCocycle

若约化余循环为零，则对每个 $g$，$c(g)\in\ker q=p^m T$。逐点选 $d(g)$ 使 $c(g)=p^m d(g)$。由于 $p^m$ 非零，crysCocycles.of_smul 从 $p^m d$ 为晶体余循环推出 $d$ 为晶体余循环，故 $c$ 属于 $p^mZ_f(T)$。反过来，该子群的元素逐点落在 $p^mT=\ker q$，其约化为零。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FLimit%2FHodgeTateProjectors.lean&view=source&end=72#L70)

### L77 IsPotCrys.holdsCorestrictions

每个 $V$ 中的上边界由某个 $T$ 元素的上边界经 $q$ 得到，因为 $q$ 满射且等变。上边界在 crysCocycles 中，所以属于约化的像。

对 $U$ 上的约化余循环 $y$，选晶体提升 $c$ 与周期见证 $Y$，使 $1\otimes c(u)=D(u)Y-Y$，其中 $D$ 为周期张量作用。由 exists_coset_section，在有限陪集集 $\Gamma/U$ 取连续截面 $s$，在单位陪集取 $1$。设 $a(x,g)=s(x)^{-1}g\,s(g^{-1}x)\in U$。诱导余循环取 $\widetilde y(g)(x)=\rho_V(s(x))y(a(x,g))$。它连续，且 $a(x,gh)=a(x,g)a(g^{-1}x,h)$ 与 $y$ 的余循环律给出诱导余循环律。在单位陪集对 $u\in U$ 求值回到 $y(u)$，故它给出 corestriction 所需的提升。

对 $\widetilde y$ 求陪集和。令 $Y'=\sum_x D(s(x))Y$。计算 $D(g)Y'$ 时按 $x\mapsto g^{-1}x$ 重编号，得到
$D(g)Y'-Y'=\sum_x D(s(x))(D(a(x,g))Y-Y)$。
代入 $Y$ 的见证式，右边等于 $1\otimes\sum_x \rho(s(x))c(a(x,g))$。因此这个 $T$ 值陪集和是晶体余循环，且由 $q$ 等变，其约化正是 $\widetilde y$ 的陪集和。这给出 HoldsCorestrictions 的第二项。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FLimit%2FHodgeTateProjectors.lean&view=source&end=89#L77)

### L99 exists_uniform_trace_sum_eq_jump

**统一分母。** 由 Lift.uniform_period_bound，对 $\Gamma,n$ 固定 $e\in A_{\max}$，其像在 $B_{\mathrm{cris}}$ 为单位。对每个合条件的格和基，存在矩阵 $U,U'$，$U$ 的各列在周期张量作用下不变，且 $UU'=e\,1$。$e$ 在 $B_{\mathrm{dR}}$ 非零，故在 $B_{\mathrm{dR}}^+$ 写成 $\xi^m\delta$，其中 $\delta$ 是单位。选择系数环 $R$ 包含 $\mathrm{localFieldOf}(\Gamma)$ 的整数（CoeffRing.exists_mem_of_mem_adjoin），记 $O\colon A_{\max}\otimes_{\mathbb Z_p}R\to B_{\mathrm{dR}}^+$ 为乘法映射。

设 $N=A_{\max}+\xi^{m+1}B_{\mathrm{dR}}^+$，其中第一项取像。BdRPlus.exists_Ainf_approx 表明对每个 $y$，$O(y)$ 乘某个 $p$ 的幂后在 $N$ 内。因为 $R$ 是有限 $\mathbb Z_p$ 模，$(A_{\max}\otimes R)/O^{-1}(N)$ 是有限生成 $A_{\max}$ 模。由 End.isNilpotent_iff_of_finite，存在一个共同指数 $c$，使 $p^c O(y)\in N$ 对所有 $y$ 成立。令 $\kappa=p^{2m}\delta p^c$，它是单位，因此 $\theta_{\mathrm{dR}}(\kappa)\ne0$。

若 $O(y)=e z$，写 $p^c e z=a+\xi^{m+1}v$，$a\in A_{\max}$。于是 $a=\xi^m(\delta p^cz-\xi v)$ 在 $B_{\mathrm{dR}}^+$ 中。用 BdRPlus.xi_pow_dvd_iff 把整除降至 $B^+$，写 $a=\xi^m a'$，$a'\in B^+$。因为 $\xi\mid\mu$，由 amaxImage.p_pow_mul_mem_of_dvd_mu，$p^{2m}a'$ 来自 $A_{\max}$。完备化中消去非零元 $\xi^m$，再用 $\theta_{\mathrm{dR}}(\xi)=0$，说明 $\theta_{\mathrm{dR}}(\kappa z)$ 是这个 $A_{\max}$ 元素经 $\theta_{A_{\max}}$ 的像，在 $\mathcal O_C$ 中，故范数至多一。

**投影向量。** 对给定格 $T$ 和基 $\varepsilon$ 使用上述 $U,U'$。因 $e$ 在 $B_{\mathrm{dR}}$ 中可逆，$U$ 在那里可逆。用 exists_hodge_frame 取行列式一的代数整矩阵 $Y$ 和 $W\in\mathrm{GL}(B_{\mathrm{dR}}^+)$，使 $UY=W\operatorname{diag}(t_{\mathrm{per}}^{k_i})$，该矩阵仍固定。滤子取 $\top$，故 $Y$ 的每项被所有 $j(g)$ 固定，且范数至多一。由 $R$ 的选择，$Y$ 提升为 $A_{\max}\otimes_{\mathbb Z_p}R$ 上的矩阵 $y$，满足 $O(y)=Y$。令 $D(k)$ 为对角矩阵，对角值为 $1_{k_i=w}$，并设 $Z=W D(k)W^{-1}[\!x\!]_\varepsilon$。

因 $D(k)$ 与 $\operatorname{diag}(t_{\mathrm{per}}^{k_i})$ 交换，$UY$ 共轭 $D(k)$ 的结果就是 $W D(k)W^{-1}$。又 $\det Y=1$，故 $O(\operatorname{adj}y)=Y^{-1}$。结合 $UU'=e\,1$，得到 $U y D(k)\operatorname{adj}(y)U'[\!x\!]_\varepsilon$ 的像为 $eZ$。这等式先在分式域计算，再由 $B_{\mathrm{dR}}^+$ 的单射性降回。于是可取 $z_s=\theta_{\mathrm{dR}}(\kappa Z_s)$，由上段的估计有 $\|z_s\|\le1$。

**读出重数。** 对目标表示 $r$，用 IsPotCrys.exists_isHodgeTateFrame 取框架 $P$、权 $k'_i$ 及半线性形式 $b_i$，为 $P^{-1}$ 的行。对源格，用 hasJumps_of_rows 取 $\theta_{\mathrm{dR}}(W)^{-1}$ 的行 $\beta_\ell$，它们分别有权 $k_\ell$。令 $F(y)=P^{-1}\gamma(u(y))$。第 $(i,j)$ 项是 $b_i$ 与等变映射 $y\mapsto u(y)e_j$ 的复合，故是源上的权 $k'_i$ 形式。由 hodgeTateMaps.mem_span_same_weight，它在权恰为 $k'_i$ 的 $\beta_\ell$ 的张成中。对其中每个 $\beta_\ell$，在 $W^{-1}Z=D(k)W^{-1}[\!x\!]_\varepsilon$ 的第 $\ell$ 坐标施加 $\theta_{\mathrm{dR}}$，得到
$\sum_s\theta_{\mathrm{dR}}(Z_s)\beta_\ell(\varepsilon_s)=1_{k_\ell=w}\beta_\ell(x)$。
线性延到同权张成，逐项给出 $\sum_s\theta_{\mathrm{dR}}(Z_s)F(\varepsilon_s)=D(k')F(x)$。

左乘 $P$ 后取迹。由 $u(x)=1$ 和迹的循环性，右边迹是 $\operatorname{tr}D(k')$，即 HasJumps 给出的权 $w$ 的重数。左边是未乘 $\theta_{\mathrm{dR}}(\kappa)$ 的迹和。取常量 $t=\theta_{\mathrm{dR}}(\kappa)^{-1}$ 抵消 $z_s$ 中的公共因子，得 $t\sum_s z_s\gamma(\operatorname{tr}u(\varepsilon_s))$ 正是该重数。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FLimit%2FHodgeTateProjectors.lean&view=source&end=153#L99)
