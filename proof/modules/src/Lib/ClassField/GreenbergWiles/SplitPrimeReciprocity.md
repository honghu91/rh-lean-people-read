# 辅助分裂素处的幂剩余互反律

### L17 eq_one_or_isComplexConj

用嵌入 $\iota:\Omega\hookrightarrow\mathbb C$ 表示无限处。由 `mem_stabilizer_mk_iff`，保持该处的 $g$ 满足 $\iota\circ g=\iota$ 或 $\iota\circ g=\overline\iota$。第一种情形由 $\iota$ 单射及 Galois 作用忠实得到 $g=1$。第二种情形正是以 $\iota$ 为见证的复共轭。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSplitPrimeReciprocity.lean&view=source&end=19#L17)

### L23 IsTameGeneratorFor.exists_apply_eq_nsmul

记 $\gamma$ 的见证为一致化元 $\pi$ 和根 $r$，满足 $r^m=\pi$，且 $\gamma r/r=\zeta_m$ 是原始 $m$ 次单位根。由 $f$ 在惯性上可加，它限制为从惯性群到 $V$ 加法群的同态。局部常值保证其核在惯性群中开，而 $\mathbb Z/m$ 模结构保证每个像都被 $m$ 消去。由 `decompGroup_spec` 将数据放到分解群固定域的局部 Galois 扩张上，原 $\pi$ 仍是一致化元，且 $m$ 在该处为单位。应用 `IsLocalGalois.tame_inertia` 的生成结论，$\gamma$ 对 $r$ 的乘数具有阶 $m$，故同态在任意惯性元素 $\tau$ 的值都是其在 $\gamma$ 的值的非负整数倍。 [温和惯性引理](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FTameInertia.lean#l79-islocalgaloistame_inertia) [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSplitPrimeReciprocity.lean&view=source&end=30#L23)

### L33 SplitPlaces.apply_inertia_eq_zero

取 $g$ 把 $A$ 搬到所选的 $A_i$，则 $\tau'=g\tau g^{-1}$ 在 $A_i$ 的惯性中。$v_i\nmid N$ 且 $m\mid N$，故 $v_i\nmid m$。$A_i$ 的惯性包含在 $U$，所以作用在 $V$ 上平凡，余循环 $z$ 限制于此群便可加。$V$ 离散又使连续的 $z$ 局部常值。由 L23，$z(\tau')$ 是 $z(\gamma)=0$ 的倍数。用余循环的共轭公式共轭回去，因 $\tau'$ 在 $V$ 上作用平凡，得到 $z(\tau)=\rho(g^{-1})z(\tau')=0$。 [温和惯性值的倍数公式](#l23-istamegeneratorforexists_apply_eq_nsmul) · [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSplitPrimeReciprocity.lean&view=source&end=41#L33)

### L47 SplitPlaces.power_residue_reciprocity

假设 $V$ 被 $m$ 消去，$U$ 在 $V$ 上作用平凡。令 $F=\Omega^U$，$\Delta=G/U$。对 $\delta\in\Delta$ 选代表 $\sigma_\delta$。由 `liftToSubgroup`，分裂族在 $F$ 上由 $\theta=(i,\delta)$ 编号，记其处、Frobenius 和温和惯性元素为 $w_\theta$、$\phi_\theta=\sigma_\delta^{-1}\phi_i\sigma_\delta$、$\gamma_\theta=\sigma_\delta^{-1}\gamma_i\sigma_\delta$。这些 $w_\theta$ 彼此不同且都在 $N$ 外。所选分解群包含于 $U$，因此 $\gamma_i,\gamma_\theta\in U$，而 $w_\theta$ 与 $v_i$ 的归一化阶在底域相容。

**构造幂剩余符号。** 由于 $U$ 固定 $\mu_m$，`exists_kummer_chars` 给加法 Kummer 映射 $x\mapsto\kappa_x$，定义在 $F^\times$ 上，取值于 $U$ 的连续 $\mathbb Z/m$ 值特征，且对 $r^m=x$ 有 $\zeta_m^{\kappa_x(q)}=q(r)/r$。取 $b(y)_i=\kappa_y(\phi_i)$，立即得到所需根式等式和 $b$ 的加法性。

以下用两个局部计算。若 $v\nmid m$ 且 $x$ 在 $v$ 为单位，`inertia_fixes_root_of_unit` 保证惯性固定 $x$ 的任一 $m$ 次根，故 $\kappa_x$ 在惯性上为零。记 $\chi_m$ 为模 $m$ 圆分特征，将 $x\in F^\times$ 写成 $\pi^{c}$ 乘以 $w_\theta$ 处的单位，其中 $\pi$ 是 $\gamma_i$ 对应的底域一致化元，$c=\operatorname{ord}_{w_\theta}(x)$。因分解群包含于 $U$，$\pi$ 在 $w_\theta$ 仍有阶 $1$。单位部分在 $\gamma_\theta$ 的 Kummer 值为零。若 $r_i^m=\pi$，对 $\pi^{c}$ 用根 $(\sigma_\delta^{-1}r_i)^c$，其被 $\gamma_\theta$ 乘以 $\sigma_\delta^{-1}(\zeta_m)^c$，所以
$$
\kappa_x(\gamma_\theta)=\chi_m(\sigma_\delta^{-1})\operatorname{ord}_{w_\theta}(x).
$$
此外，若 $y$ 是 $F$ 的 $N$ 单位，将 $y$ 的一个根 $r$ 搬为 $\sigma_\delta r$ 并比较 Frobenius 对根的乘数，得到
$$
\kappa_y(\phi_\theta)=\chi_m(\sigma_\delta^{-1}) b(\delta y)_i .
$$

**由惯性生成元判零。** 设 $(u,c)$ 是带平凡化的余循环，满足 $\rho(g)u(x)=u(gx)+c(g)$，且 $c|_I=0$。在 $U$ 上，$c$ 是连续同态，并在 $U$ 中稳定某个 $N$ 上方处或无限处的元素上为零。具体地，$N$ 上方的分解群稳定相应有限处，复共轭稳定由其嵌入定义的无限处。若各 $c(\gamma_i)=0$，则每个选处上方的惯性由 L33 判零，其余 $N$ 外处的惯性由 $I$ 的定义判零。由 `SplitPlaces.principal_sup_idelesUnitOff`，$F$ 的有限伊代尔由主伊代尔和 $N$ 外为单位的伊代尔生成。上述三类消失条件满足 `QZChar.eq_zero_of_unramified_off`，故 $c|_U=0$。 [特征判零引理](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean#l72-qzchareq_zero_of_unramified_off)

**关系式。** 任取加法同态 $\lambda:V\to\mathbb Z/m$。由 Hilbert 90，把 $\zeta_m^{\lambda(c(q))}$ 写成 $q(r)/r$。其 $m$ 次幂为 $1$，所以 $x=r^m$ 属于 $F^\times$，且 $\kappa_x=\lambda\circ c|_U$。凡 $c(q)=0$ 处，$q$ 固定 $r$。对给定 $N$ 单位 $y$，令 $\psi$ 为 $\kappa_y$ 经 $\mathbb Z/m\hookrightarrow\mathbb Q/\mathbb Z$ 得到的特征。它被 $m$ 消去，在 $N$ 外不分歧。$r$ 的稳定群开，包含所有在 $U$ 中的复共轭。由 `resH2_cyclicClass_eq_zero`，对 $(\psi,x)$ 的循环上同调类在此稳定群上为零，故 `artin_reciprocity` 说明 $\psi$ 在 $x$ 的主伊代尔的 Artin 像上为零。在 $N$ 上方，每个分解群固定 $r$，相同的循环类判据给局部 Artin 值为零。在 $N$ 外且不属于所选族的处，惯性在 $I$ 中，固定 $r$，并且 $x/r^m=1$ 是局部单位。于是 `sum_ord_smul_frob_eq_zero` 给
$$
\sum_\theta \operatorname{ord}_{w_\theta}(x)\,\psi(\phi_\theta)=0.
$$
把它沿上述嵌入的单射性读回 $\mathbb Z/m$。由余循环共轭公式，$\kappa_x(\gamma_\theta)=\lambda(\rho(\sigma_\delta^{-1})c(\gamma_i))$，因为 $\gamma_i$ 在 $V$ 上作用平凡。由第一个局部公式，$\operatorname{ord}_{w_\theta}(x)$ 模 $m$ 等于 $\chi_m(\sigma_\delta)\kappa_x(\gamma_\theta)$。第二个公式中 $\kappa_y(\phi_\theta)$ 的圆分因子正好是其逆，故相乘时抵消。于是上式恰是 $\lambda$ 作用在所求和式后得到的零等式。每个 $V\to\mathbb Q/\mathbb Z$ 的加法同态都因 $mV=0$ 分解经过 $\mathbb Z/m$，而它们分离 $V$ 的元素，故原来的 $V$ 值和式也为零。 [Artin 和式引理](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean#l83-sum_ord_smul_frob_eq_zero)

**由关系构造余循环。** 再设 $F$ 全虚，给定 $f:\iota\times\Delta\to\mathbb Z/m$，且对每个 $N$ 单位 $y$ 有 $\sum_\theta b(\delta y)_i f(\theta)=0$。在 $w_\theta$ 选归一化阶为 $1$、其局部 Artin 像在阿贝尔化中等于 $\phi_\theta^{-1}$ 的局部元素 $\xi_\theta$。令 $e_\theta$ 为 $\chi_m(\sigma_\delta) f(\theta)$ 的标准非负整数代表，取有限伊代尔
$$
\alpha=\prod_\theta \operatorname{locIdele}_{w_\theta}(\xi_\theta)^{e_\theta}.
$$
任一 $\kappa_y$ 在 $\alpha$ 的 Artin 像上的值，是 $-\sum_\theta e_\theta\kappa_y(\phi_\theta)$，用 Frobenius 公式和 $\chi_m(\sigma_\delta)\chi_m(\sigma_\delta^{-1})=1$，它因给定关系而为零。用 `exists_kummer_chars` 的伊代尔判据，取 $x\in F^\times$，使 $\alpha/x$ 在 $N$ 上方是局部 $m$ 次幂，在 $N$ 外为局部单位。这里用到 $F$ 全虚、$N$ 上方处有限、分裂族给出的伊代尔生成条件，以及 $m\mid N$。由于 $\alpha$ 在 $N$ 上方分量为 $1$，$x$ 在这些处也是局部 $m$ 次幂。在 $N$ 外未选处，$x$ 为单位。所选处互异，故 $\operatorname{ord}_{w_\theta}(x)=e_\theta$。

给 $a\in V$，令 $c_U(q)=\kappa_x(q)a$，于是 $c_U$ 是 $U$ 上的连续余循环。它在 $I$ 的逆像上为零，因为未选的 $N$ 外处的惯性固定局部单位 $x$ 的根。它也在 $N$ 上方处的稳定群上为零，由 `smul_root_eq_of_local_pow`，局部 $m$ 次幂及 $U$ 固定 $\mu_m$ 保证分解群固定 $x$ 的根。无限处的稳定群由 L17 只可能含单位元和复共轭，后者因 $F$ 全虚而不存在。因而可用 `trivialisedCocycles.exists_mem_of_orbit_reps`，在每个 $U$ 轨道的代表处取平凡化初值 $0$。用 `trivialisedCocycles.corestrict_mem` 把该对余限制到 $G$。$I\subseteq U$ 且对共轭稳定，故所得对仍满足原平凡化条件。因 $\gamma_i\in U$，其作用固定所有陪集，余限制在 $\gamma_i$ 的值为 $\sum_\delta\rho(\sigma_\delta)c_U(\gamma_\theta)$。按所选处的阶公式，$\kappa_x(\gamma_\theta)=\chi_m(\sigma_\delta^{-1})e_\theta=f(\theta)$，这便给出所需的 $\sum_\delta \rho(\sigma_\delta)(f(i,\delta)a)$。 [Kummer 判据](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean#l116-exists_kummer_chars) [轨道平凡化与余限制](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean#l187-discretemoduletrivialisedcocyclesexists_mem_of_orbit_reps) [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSplitPrimeReciprocity.lean&view=source&end=124#L47)
