# Kisin 模的函子性、投影和极阶

### L30 Lift.KummerChart.JumpLattice.Hom.wittMap_smul

在纯张量 $a\otimes t$ 上，$F$ 的扩张只作用于 $t$。它与 $\Gamma$ 的作用交错，而 Frobenius 作用在系数一侧，所以与任何 $m\in\mathbb Z\times\Gamma$ 的作用相容。两边保持加法，按 diagTensor_induction 推广。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=31#L30)

### L33 Lift.KummerChart.JumpLattice.wittMap_mem_ainfLattice

每个生成元 $1\otimes t$ 被送至 $1\otimes F(t)$，是目标格的生成元。扩张映射限制到 $A_{\inf}$ 后仍线性，故把整个张成送入目标格。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=34#L33)

### L36 Lift.KummerChart.JumpLattice.Hom.comp_wittMap_mem_forms

$F$ 将 $1\otimes t$ 送为 $1\otimes F(t)$，且与 $\Gamma'$ 交错。在这些生成元上用 $\mu$ 的等变性，就得到 $\mu\circ F$ 所需的等变式。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=37#L36)

### L39 Lift.KummerChart.JumpLattice.Hom.map_mem_kisinAinf

若一个 $\tau$ 幂将 $x$ 送入原格，线性性与 wittMap_mem_ainfLattice 说明同一幂将其像送入目标格。对每个 $n\ge1$ 和目标不变形式 $\mu$，由 Hom.wittMap_smul 把 Frobenius 幂移到 $F$ 内侧，再用 Hom.comp_wittMap_mem_forms 得 $\mu\circ F$ 是原不变形式。原 Kisin 条件于是保证评估落在 $\mathrm{Fil}^0B_{\mathrm{dR}}$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=41#L39)

### L43 Lift.KummerChart.JumpLattice.Hom.wittMap_mem_frobKisinAinf

将 $\varphi^{-l}$ 移过 $F$ 的扩张（Hom.wittMap_smul）。再用 Hom.map_mem_kisinAinf 将原来的 Kisin 条件传到目标。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=44#L43)

### L46 Lift.KummerChart.JumpLattice.letterOp_pow_mk

零次幂作用为恒等。后继步中，letterOp 对系数乘 $\omega(i^{-1})$、对格分量乘 $\zeta$。两作用交换，故归纳后得到系数上 $\omega(i^{-1})^n$、格分量上 $\zeta^n$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=48#L46)

### L50 Lift.KummerChart.JumpLattice.mem_letterPart_iff_mulZeta

letterPart 是 $\omega(i^{-1})\zeta-1$ 的核，故属于它等价于 $\omega(i^{-1})\zeta x=x$。乘单位 $\omega(i)$ 后即得等价式。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=51#L50)

### L53 Lift.KummerChart.JumpLattice.S_smul

$S$ 通过包含到 $A_{\inf}$ 作用，故 $s$ 的作用按定义就是其底层元素 $s.1$ 的作用。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source#L53)

### L55 Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj

$F$ 是 $O$-线性的，所以与格上的 $\zeta$ 乘法交换，且其扩张与系数 $\omega(i^{-1})$ 交换。于是与 letterOp 各次幂交换，也就与这些幂的归一化和交换。可在纯张量上验证并用 diagTensor_induction 推广。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=56#L55)

### L58 Lift.KummerChart.JumpLattice.smul_letterProj

$m$ 作用于纯张量时，格上的 $\zeta$ 乘法与表示作用交换，而系数 $\omega(i^{-1})$ 变成 $\omega(i'^{-1})$。因此迁移每一项 letterOp 的幂得到 $i'$ 的对应项。归一化系数来自 $\mathbb Z_p$，被固定。对张量加法推广即得。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=60#L58)

### L62 Lift.KummerChart.JumpLattice.gal_smul_letterProj

从 $g$ 的像表示得到 $\Gamma'$ 中的元素。由 fixes 它固定 Witt 常数，特别固定 $\omega(i^{-1})$。在 smul_letterProj 中取 $i'=i$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=63#L62)

### L65 Lift.KummerChart.JumpLattice.phi_pow_smul_letterTeich

Frobenius 的 $l$ 次幂将 Teichmüller 提升送到剩余域元素的 $p^l$ 次幂的提升。这个剩余域幂正是 letterFrob 迭代 $l$ 次的效果，且与求逆交换。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=67#L65)

### L69 Lift.KummerChart.JumpLattice.letterProj_mem_letterPart

记 $q=|\mathrm{Letter}|$，$D=\omega(i^{-1})\zeta$。因为两个因子的 $q$ 次幂均为 $1$，在纯张量上且从而处处有 $D^q=1$。由几何和式 $(D-1)\sum_{n<q}D^n=D^q-1=0$，投影的值落在 $D-1$ 的核。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=71#L69)

### L73 Lift.KummerChart.JumpLattice.mem_letterPart_iff_letterProj

若 $x$ 在 $D-1$ 的核，则 $D^n x=x$ 对所有 $n$ 成立，故 $q^{-1}\sum_{n<q}D^n x=x$。反向由 letterProj_mem_letterPart，投影固定的元素一定在该子模中。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=74#L73)

### L76 Lift.KummerChart.JumpLattice.gal_smul_mem_letterPart

由 gal_smul_letterProj，投影固定 $gx$ 等价于 $g$ 作用后两边相等。$g$ 的作用可逆，约去后即为投影固定 $x$，再用 mem_letterPart_iff_letterProj。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=78#L76)

### L80 Lift.KummerChart.JumpLattice.phi_pow_smul_mem_letterPart_iff

以 $i_0=(\mathrm{letterFrob}^a)^{-1}i$。由 phi_pow_smul_letterTeich 及 smul_letterProj，$\varphi^a$ 把 $i_0$ 的投影迁移为 $i$ 的投影。利用 Frobenius 作用可逆及投影不动点刻画得等价式。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=82#L80)

### L84 Lift.KummerChart.JumpLattice.frobKisinAinf_zero

在 $\varphi^0=1$ 时，定义中的逆作用是恒等映射。沿恒等映射取原像保留子模。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source#L84)

### L86 Lift.KummerChart.JumpLattice.frobEUnit_pow_smul

$frobEUnit$ 的底层值是 $\varphi^a(E)$ 在 $W(C^\flat)$ 中的像。取自然数幂再取底层值等于环中取幂，标量作用因而相同。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=87#L86)

### L89 Lift.KummerChart.JumpLattice.finrank_wittFq

设所求的秩为 $d$。模 $b$ 的倍数子群商，由自由 $\mathbb Z_b$ 模的指数公式，基数为 $b^d$。同一子群是主理想 $(b)$ 的加法群，由 quotientPEquiv，商是 Witt 常数环的剩余域，基数为 $b^f$。因 $b>1$，比较幂得 $d=f$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=91#L89)

### L93 Lift.KummerChart.JumpLattice.zTauUnit_smul

$zTauUnit$ 的底层值按定义就是 $z\tau$ 的像，故单位作用与该标量作用相同。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source#L93)

### L95 Lift.KummerChart.JumpLattice.frobEUnit_smul

$frobEUnit$ 的底层值按定义就是 $\varphi^a(E)$ 的像，故两作用相同。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source#L95)

### L99 Lift.KummerChart.JumpLattice.basisValues

在每个 $1\otimes e_l$ 上求值，是 $\mathrm{BdR}$-线性的，因为形式的加法与标量乘逐点定义。将这些分量组成乘积坐标映射。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=100#L99)

### L102 Lift.KummerChart.JumpLattice.ainfLattice_eq_span_basis

$\mathbb Z_p$ 基向量张成整个 $L$。用 $t\mapsto1\otimes t$ 的线性性，每个 $1\otimes t$ 都已在基向量之像的 $A_{\inf}$-张成中。反向因为基向量的像本身是生成元。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=103#L102)

### L105 Lift.KummerChart.JumpLattice.apply_eq_of_mem_fracSpan

若两形式的基值相等，由 ainfLattice_eq_span_basis 及线性性，它们在整个格上一致。若 $x$ 在分式张成中，取非零 $a\in A_{\inf}$ 使 $ax$ 在格内。于是 $af(x)=af'(x)$，在域 $B_{\mathrm{dR}}$ 中可约去 $a$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=108#L105)

### L110 Lift.KummerChart.JumpLattice.inr_smul

$\operatorname{inr}(g)$ 的 Frobenius 分量为零，故在 $A_{\inf}$ 上按定义只施加 $j(g)$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source#L110)

### L114 Lift.KummerChart.JumpLattice.conjForm

取 $x\mapsto j(g)^{-1}\mu(gx)$。两次作用和 $\mu$ 都保持加法，而 $g$ 对 $a x$ 把系数变为 $j(g)a$，用 $\mu$ 的线性性后再由 $j(g)^{-1}$ 把该系数还原为 $a$，故这是 $A_{\inf}$-线性形式。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=115#L114)

### L117 Lift.KummerChart.JumpLattice.form_gal_smul

将 $g$ 写成来自 $\Gamma'$ 的元素。按 $\mu$ 的不变性定义，conjForm $\mu$ 与 $\mu$ 在各 $1\otimes e_l$ 上相同。由 apply_eq_of_mem_fracSpan，在分式张成上也相同。对所得 $j(g)^{-1}\mu(gx)=\mu(x)$ 施加 $j(g)$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=120#L117)

### L122 Lift.KummerChart.JumpLattice.smul_mem_ainfLattice

$m$ 的半线性作用把 $1\otimes t$ 送到系数仍为 $1$ 的纯张量，格分量由表示作用得到。半线性映射因而将这些生成元的 $A_{\inf}$-张成送入自身。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=123#L122)

### L125 Lift.KummerChart.JumpLattice.smul_mem_fracSpan

取非零 $a$ 使 $ax$ 在格内。施加 $m$ 得 $(m a)(m x)$ 在格内（smul_mem_ainfLattice）。$m$ 对系数是自同构，所以 $m a\ne0$，可作为 $mx$ 的分式张成见证。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=126#L125)

### L128 Lift.KummerChart.JumpLattice.valueAt_frobEUnit_zpow_smul

非负幂用 frobEUnit_pow_smul 和 valueAt 沿 $\varphi^{-a}$ 的半线性性。若 $n<0$，令 $r=-n$，将 $x$ 写成 $(\mathrm{frobEUnit}_b)^r y$，因为该单位作用可逆。应用已证的正幂等式并在 $B_{\mathrm{dR}}$ 中约去 $\varphi^{-a}(\varphi^b E)^r$，即可得逆幂公式。该因子非零，因为 $\varphi^b(E)\ne0$ 且结构映射和 Frobenius 都保非零。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=130#L128)

### L132 Lift.KummerChart.JumpLattice.mk_one_mem_ainfLattice

$1\otimes t$ 本身属于定义该格的生成集合，故属于其张成。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source#L132)

### L134 Lift.KummerChart.JumpLattice.letterProj_mk_mem_ainfLattice

用 letterOp_pow_mk 展开每个投影项。各项是 $A_{\inf}$ 标量乘一个 $1\otimes t'$，归一化系数来自 $\mathbb Z_p$。格对这些标量和有限和封闭。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=135#L134)

### L137 Lift.KummerChart.JumpLattice.comp_letterProj_mem_forms

对 $t\in L$，投影后的 $1\otimes t$ 在格中，因而在分式张成中。由 form_gal_smul，$\mu$ 在该向量上与 $g$ 的作用相容；由 gal_smul_letterProj，投影也与 $g$ 交换。合并两式就是复合形式的等变性。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=139#L137)

### L141 Lift.KummerChart.JumpLattice.valueAt_comp_wittMap

valueAt 先在向量上作用 $\varphi^{-a}$ 再求值。$F$ 与这次作用交换（Hom.wittMap_smul），故可把 $F$ 移到求值前或作用前。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=142#L141)

### L144 Lift.KummerChart.JumpLattice.sum_letterProj

写 $q=|\mathrm{Letter}|$。展开投影的总和后交换求和顺序。对 $0<n<q$，$i\mapsto\omega(i^{-1})^n$ 是非平凡特征，因为循环群中存在 $i^n\ne1$，而 Teichmüller 提升可由剩余坐标区分。由 sum_hom_units_eq_zero，它在整个群上的和为零。$n=0$ 项的和是 $q$ 倍恒等，乘 $q^{-1}$ 后得到 $x$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=149#L144)

### L157 Lift.KummerChart.JumpLattice.exists_span_formsOfType_mod_pred

对形式 $\mu$ 和 $t\in L$，由极阶条件唯一地写
\[
 \mu\bigl(\operatorname{pr}_i(1\otimes t)\bigr)=t_{\mathrm{dR}}^{-u}\,a_{\mu,t},
 \qquad a_{\mu,t}\in B_{\mathrm{dR}}^+ .
\]
取 $f_\mu(t)=\theta(a_{\mu,t})$。约去非零周期幂并用 $\theta$ 的线性性可见 $f_\mu$ 是 $\mathbb Z_p$-半线性形式。由 comp_letterProj_mem_forms 及 $g(t_{\mathrm{dR}})=\chi(g)t_{\mathrm{dR}}$，对每个 $g\in\Gamma'$ 有 $f_\mu(\rho(g)t)=\chi(g)^{-u}j(g)f_\mu(t)$。由 mem_letterPart_iff_mulZeta，投影上的 $\zeta$ 乘法等同于 $\omega(i)$，故 $f_\mu(\zeta t)=\theta(\omega(i))f_\mu(t)$。

取 $\{f_\mu\}$ 的 $\mathbb C_p$-张成的一组基 $f_{\nu_m}$，从原集合中选取。由 IsPotCrys.sum_jump_eq_jump_overZp 的维数上界，基数 $r$ 不超过题设跳跃重数和。任意 $f_\mu=\sum_m c_m f_{\nu_m}$。对每个 $g\in\Gamma'$ 比较此式的等变关系，用 $\rho(g)$ 双射及基的线性无关性，得 $j(g)c_m=c_m$。由 forall_smul_eq_iff_mem_localFieldOf，每个系数来自代数不动域，因而可用作 $\overline{\mathbb Q}_p$ 系数。线性组合 $\mu-\sum_m c_m\nu_m$ 仍不变，它在投影后的每个 $1\otimes t$ 上除去 $t_{\mathrm{dR}}^{-u}$ 后的值被 $\theta$ 杀掉。由 algebraMap_mem_hodgeFil_one_iff 该值在 $\mathrm{Fil}^1$，乘回周期幂即在 $\mathrm{Fil}^{1-u}$。这正是低一阶的极阶条件。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=181#L157)

### L185 Lift.KummerChart.JumpLattice.formsOfType_subset_pred_of_notMem

若 $n\notin U_i$，则每个在字母 $i$ 上方的嵌入，其重数非零的权重都属于 $U_i$，所以各 $n$ 的重数为零。jumpMultiplicity 因而为零。exists_span_formsOfType_mod_pred 中的 $r$ 只能是零，和为空，故原形式本身已经属于低一阶。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean&view=source&end=187#L185)
