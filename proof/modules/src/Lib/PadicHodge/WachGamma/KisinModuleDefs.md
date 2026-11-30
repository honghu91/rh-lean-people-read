# 对角张量作用与 Kisin 模的定义

### L30 Lift.DiagTensor

对表示 $T$ 取 $W(C^\flat)\otimes_{\mathbf Z_p}T$。阿贝尔群运算由张量积给出。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L30)

### L34 Lift.DiagTensor.类型类实例 L34

把 $R$ 对第一因子的作用延到张量积，即 $r(a\otimes t)=(ra)\otimes t$。$R$ 作用与 $\mathbf Z_p$ 作用交换，因此该公式尊重平衡关系，适用 TensorProduct.leftModule。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L34)

### L36 Lift.DiagTensor.派生实例 L36

在 $W(C^\flat)\otimes_{\mathbb Z_p}T$ 上，$R$ 和 $R'$ 均经第一个因子作用。由于两种标量作用各自与 $\mathbb Z_p$ 的作用交换，它们均与张量的平衡关系相容。对纯张量，
$(r\cdot s)\cdot(w\otimes t)=((r\cdot s)\cdot w)\otimes t=(r\cdot(s\cdot w))\otimes t=r\cdot(s\cdot(w\otimes t))$。
中间等式是 Witt 向量环上给定的标量塔律，由加法性推广到整个张量积。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L36)

### L38 Lift.DiagTensor.类型类实例 L38

取 $W(C^\flat)$ 的 Frobenius–Galois 表示与 $T$ 沿第二投影拉回的表示的张量积。于是 $(n,g)$ 在两因子上分别作用为 $\varphi^n g$ 和 $\rho(g)$，而对角作用的乘法律由两个表示的乘法律给出。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=39#L38)

### L41 Lift.DiagTensor.类型类实例 L41

每个 Frobenius–Galois 元素的作用是两个 $\mathbf Z_p$-线性映射的张量积，故与 $\mathbf Z_p$ 的数乘交换。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L41)

### L44 Lift.DiagTensor.map

用 LinearMap.baseChange 延拓 $f$，在纯张量上取 $a\otimes t\mapsto a\otimes f(t)$。平衡关系来自 $f$ 的 $\mathbf Z_p$-线性。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L44)

### L48 Lift.DiagTensor.pair

由 baseChangePairing 延拓 $b$。两纯张量配对为 $aa'\otimes b(t,t')$，对底环的平衡关系来自 $b$ 的双线性。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=49#L48)

### L52 Lift.DiagTensor.mk

取张量积的规范配对 $(a,t)\mapsto a\otimes t$。它对左变量为 $W(C^\flat)$-线性，对右变量为 $\mathbf Z_p$-线性。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L52)

### L54 Lift.diagTensor_induction

用 TensorProduct.induction_on。零是 $0\otimes t$，故纯张量的假设也给出零情形。再用给定的加法闭合条件。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=56#L54)

### L58 Lift.DiagTensor.smul_mk

将对角作用定义展开，$m$ 在第二因子上经 $\mathrm{snd}(m)$ 作用，在第一因子上按原作用作用。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L58)

### L60 Lift.DiagTensor.类型类实例 L60

固定 $m,r$，等式两侧均对张量变量可加，故作纯张量归纳。第一因子上 $m(ra)=(mr)(ma)$，第二因子上两侧均取 $\rho(\mathrm{snd}(m))t$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=62#L60)

### L64 Lift.DiagTensor.map_mk

由标量延拓的纯张量公式，$\mathrm{map}(f)(a\otimes t)=a\otimes f(t)$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L64)

### L66 Lift.DiagTensor.pair_mk

展开 baseChangePairing 的纯张量公式，左边的两个 Witt 标量相乘，右因子的值为 $b(t,t')$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=67#L66)

### L82 Lift.smallPart

在 $M=W(C^\flat)\otimes_{\mathbf Z_p}\mathbf Z_p/(p^m)(1)$ 中，将 $W(\mathfrak m^\flat)$ 沿 $a\mapsto a(1\otimes 1)$ 取像。这个映射是 $A_{\mathrm{inf}}$-线性的，故其像是所需子模。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=83#L82)

### L85 Lift.FrobGroup.snd_inr

$\mathrm{inr}(g)=(0,g)$，第二投影取回 $g$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L85)

### L87 Lift.FrobGroup.snd_φ

$\varphi=(1,1_\Gamma)$，故其第二投影为群单位元。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L87)

### L89 Lift.FrobGroup.phi_mul_comm

在直积的第一因子 $\mathbf Z$ 中用交换律，在第二因子 $\Gamma$ 中用 $1_\Gamma g=g1_\Gamma$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L89)

### L91 Lift.smul_mem_smallPart

写 $x=a\otimes1$，其中 $a\in W(\mathfrak m^\flat)$。$g$ 在 Witt 坐标上由自同构作用，保持非单位，因此 $g(a)$ 仍在该理想内。对角作用给出 $g(a)\otimes\chi(g)=\chi(g)g(a)\otimes1$，系数仍在理想内。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=93#L91)

### L100 Lift.TateTwist.smallPart_spec

记 $W=W(C^\flat)$，$I=\ker(A_{\mathrm{inf}}\to W(k^\flat))$，其中 $k^\flat=\mathcal O^\flat/\mathfrak m^\flat$。记 $q(x)=x\otimes1\in M=W\otimes_{\mathbf Z_p}\mathbf Z_p/(p^m)(1)$。由 tensorQuotEquivQuotSMul，$q$ 满射，且 $q(x)\in S$ 当且仅当存在 $a\in I$ 使 $p^m\mid x-a$（在 $W$ 中）。这也给出 $p^m M=0$。$\varphi$ 在扭转因子上作用恒等，故 $\varphi q(x)=q(\varphi x)$。由 artin_schreier_witt，在 $W$ 中可解 $\varphi y-y=x$，从而 $q(x)=\varphi q(y)-q(y)$。

若 $\varphi q(x)-q(x)\in S$，写 $\varphi x-x=a+p^m w$，其中 $a\in I$。由 Ainf.exists_frobEnd_sub_xi_pow_mul_eq 在指数 $0$ 的情形取 $e\in A_{\mathrm{inf}}$ 满足 $\varphi e-e=a$，由 artin_schreier_witt 取 $y\in W$ 满足 $\varphi y-y=w$。$e$ 的剩余 Witt 向量被 Frobenius 固定，由 exists_algebraMap_eq_of_frobenius_eq 它来自某个 $c\in\mathbf Z_p$，所以 $e-c\in I$。于是 $x-(p^m y+(e-c))$ 被 Frobenius 固定，再用同一引理，得到它等于某个 $c'\in\mathbf Z_p$ 在 $W$ 中的像。因此取 $k$ 为 $c'$ 模 $p^m$ 的类，即有 $q(x)-1\otimes k\in S$。

若 $1\otimes k\in S$，取 $c\in\mathbf Z_p$ 提升 $k$，则存在 $a\in I$ 使 $p^m\mid c-a$。用 pow_dvd_sub_iff_coeff_eq，$c$ 与 $a$ 的前 $m$ 个 Witt 坐标相同。$a$ 的这些坐标约化为零，$c$ 的坐标来自 $\mathbf F_p$，由 $\mathbf F_p$ 到剩余域的单射，这些坐标本来就是零。于是 $p^m\mid c$，即 $k=0$。

最后对 $v$ 作 diagTensor_induction。若 $v=x\otimes t$，写 $L(1\otimes t)=q(d)$，从而 $L(a\otimes t)=q(ad)$。由假设，$g$ 在 $1$ 附近满足 $\rho(g)t-t=p^m w_g$。目标被 $p^m$ 杀掉，故这时 $L(gv-v)=q((g(x)-x)d)$。由 WittCFlat.eventually_smul_sub_mem，拉回至 $\Gamma$ 的单位邻域滤子后，$(g(x)-x)d$ 最终模 $p^m$ 同余于 $I$ 中的元素，故其像属于 $S$。加法步骤取两个最终条件的交，并用 $S$ 对加法封闭。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=127#L100)

### L135 Lift.类型类实例 L135

$\mathbf Z_p$ 与 $A_{\mathrm{inf}}$ 的作用均经交换环 $W(C^\flat)$ 的乘法给出，故交换，复用已有实例。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L135)

### L139 Lift.saturateBy

在 $X/P$ 中取被某个 $m\in M$ 杀掉的扭结子模，沿商映射拉回。由 Quotient.mk_smul，$m$ 杀掉 $x+P$ 等价于 $mx\in P$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=140#L139)

### L142 Lift.le_saturateBy

若 $x\in Q$，取饱和条件的乘子为 $1\in M$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L142)

### L144 Lift.mem_saturateBy_of_smul

设 $a\in M$ 且 $a(rx)\in Q$，并写 $s=rc$。则 $as\in M$，且 $(as)x=c(a(rx))\in Q$，所以 $x$ 属于饱和。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=145#L144)

### L147 Lift.saturateBy_induction

取 $r$ 属于由 $f(a)$ 生成的子幺半群且 $rx\in Q$。对 $r$ 作 Submonoid.closure_induction_right。$r=1$ 时直接用 $h_0$。若 $r=r'f(a)$，对 $f(a)x$ 用归纳假设得到 $C(f(a)x)$，再用 $h_1$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=150#L147)

### L156 Lift.KummerChart.Letter

取倾斜整数环中阶为 $p^f$ 的有限域的单位群。交换、有限与循环群结构继承自有限域的乘法群。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L156)

### L158 Lift.KummerChart.类型类实例 L158

由 Letter 的 Finite 实例用 Fintype.ofFinite 取有限枚举。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L158)

### L160 Lift.KummerChart.类型类实例 L160

由 Nat.card_units，字母数是 $p^f-1$。其模 $p$ 的像为单位，因为 $f>0$。由 PadicInt.toZMod 处的 IsUnit.of_map 将单位条件提回 $\mathbf Z_p$，再由 IsUnit.invertible 得可逆元结构。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=161#L160)

### L164 Lift.KummerChart.letterFrob

有限域上 Frobenius $x\mapsto x^p$ 是自同构。通过 Units.mapEquiv 将它限制到单位群，给出字母的置换。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L164)

### L168 Lift.KummerChart.letterTeich

先把字母作为有限域元素，再取 Teichmüller 提升，最后沿 Witt 环到 $k.S$ 的结构映射取像。各步保持乘法与单位。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L168)

### L171 Lift.KummerChart.LetterRoot

取底层幺半群中满足 $\zeta^{\#\mathrm{Letter}}=1$ 的元素，与这条等式的见证一起组成子类型。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L171)

### L175 Lift.KummerChart.Coeffs

系数数据由交换环 $O$、其 PadicIntegerRing 结构及 $\zeta\in O$ 与 $\zeta^{\#\mathrm{Letter}}=1$ 的见证组成。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=176#L175)

### L180 Lift.KummerChart.类型类实例 L180

取 Coeffs 的底层环 $O$ 作为其所表示的类型。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L180)

### L184 Lift.KummerChart.JumpLattice

在 $O$ 上的 Galois 格 $L$ 之外，给定各字母的集合 $U_i$ 和各嵌入的跳跃集合。inClass 要求限制于 $\Gamma'$ 后满足晶体表示及所列跳跃条件。每个满足 $g(\zeta)=\theta(\omega(i))$ 的嵌入 $g$，其跳跃集合须包含于 $U_i$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=189#L184)

### L195 Lift.KummerChart.Letter.stepBack

取 Frobenius 字母置换的 $a$ 次幂的逆，并把它作用在 $i$ 上。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L195)

### L198 Lift.KummerChart.stdExponent

当 $a<l$ 时取指数 $0$，否则取 $-u$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L198)

### L203 Lift.KummerChart.JumpLattice.Ambient

忘掉格的 $O$-标量至 $\mathbf Z_p$，再作对角张量 $W(C^\flat)\otimes_{\mathbf Z_p}L$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L203)

### L207 Lift.KummerChart.JumpLattice.wittMap

将 $F$ 视为 $\mathbf Z_p$-线性，再以 DiagTensor.map 延拓标量，得到 $1\otimes F$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=208#L207)

### L211 Lift.KummerChart.JumpLattice.ainfLattice

在 $L.\mathrm{Ambient}$ 内取所有 $1\otimes t$ 的 $A_{\mathrm{inf}}$-线性张成。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L211)

### L214 Lift.KummerChart.JumpLattice.Functional

取从 $W(C^\flat)\otimes_{\mathbf Z_p}L$ 到 $B_{\mathrm{dR}}$ 的 $A_{\mathrm{inf}}$-线性映射全体。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L214)

### L218 Lift.KummerChart.JumpLattice.forms

在上述线性映射中保留所有满足 $\mu(1\otimes\rho(g)t)=g\mu(1\otimes t)$ 的映射，其中量词遍历 $t\in L$ 及 $g\in\Gamma'$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L218)

### L220 Lift.KummerChart.JumpLattice.frobGroup_smul_smul

将 DiagTensor 上的 smul_distrib_smul 用于 $m,r,x$，得到 $m(rx)=(mr)(mx)$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=221#L220)

### L225 Lift.KummerChart.JumpLattice.semilinearAct

取 $x\mapsto mx$。smul_add 证明它可加，frobGroup_smul_smul 给出沿 $r\mapsto mr$ 的半线性关系。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=226#L225)

### L230 Lift.KummerChart.JumpLattice.kisinAinf

先对 $A_{\mathrm{inf}}$-格取关于 $\tau$ 的幂的饱和。另一个条件对所有 $n\ge1$ 及 $\mu\in\mathrm{forms}$ 要求 $\mu(\varphi^n x)\in\operatorname{Fil}^0 B_{\mathrm{dR}}$。该条件对零和加法封闭。将 $x$ 乘 $r\in A_{\mathrm{inf}}$ 时，$\varphi^n$ 把标量变为 $\varphi^n(r)\in A_{\mathrm{inf}}$，再利用 $\mu$ 的线性及过滤子模的标量稳定性。两子模的交就是 kisinAinf。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=231#L230)

### L235 Lift.KummerChart.JumpLattice.crysForms

在 forms 中取限制于 $1\otimes L$ 可写为 $\ell$ 后合 $B_{\mathrm{cris}}\to B_{\mathrm{dR}}$ 的映射，其中 $\ell:L\to B_{\mathrm{cris}}$ 为 $\mathbf Z_p$-线性。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L235)

### L239 Lift.KummerChart.JumpLattice.valueFieldPoints

取 $Q$ 中被每个 $\mu\in\mathrm{forms}$ 送入 $\mathcal K_0$ 的元素。零和加法由 $Q$ 及 $\mathcal K_0$ 的封闭性给出。对 $s\in k.S$，线性使 $\mu(sx)$ 等于结构映射下 $s$ 的像乘 $\mu(x)$。由 phiInvToBdR_mem_valueField 在指数 $0$ 的情形，该标量在 $\mathcal K_0$ 内，故仍满足条件。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=241#L239)

### L245 Lift.KummerChart.JumpLattice.kisinModule

以 $Q=L.\mathrm{kisinAinf}$ 代入 valueFieldPoints，得到同时满足 Kisin 过滤条件和 $\mathcal K_0$ 取值条件的 $k.S$-子模。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L245)

### L249 Lift.KummerChart.JumpLattice.frobKisinAinf

沿 $\varphi^{-l}$ 的半线性映射取 kisinAinf 的原像。因 $\varphi^{-l}$ 可逆，此原像恰为 $\varphi^l(L.\mathrm{kisinAinf})$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L249)

### L253 Lift.KummerChart.JumpLattice.kisinLocAinf

对 kisinAinf 按所有 $\varphi^a E$ 生成的乘法子幺半群取饱和。于是存在该族元素的有限乘积，将 $x$ 乘入 kisinAinf，等价于 $x$ 属于此子模。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L253)

### L257 Lift.KummerChart.JumpLattice.kisinLoc

对 kisinLocAinf 应用 valueFieldPoints，额外要求每个 $\mu\in\mathrm{forms}$ 在 $x$ 处取值于 $\mathcal K_0$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L257)

### L260 Lift.KummerChart.JumpLattice.Hom

取两表示间的线性交织映射，即满足 $F\rho(g)=\rho'(g)F$ 的 $O$-线性映射。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L260)

### L264 Lift.KummerChart.JumpLattice.Hom.wittMap

忘掉交织映射 $F$ 的等变性字段，沿 $L.\mathrm{wittMap}$ 延拓其底层线性映射。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L264)

### L268 Lift.KummerChart.JumpLattice.mulZeta

取 $t\mapsto\zeta t$。因为系数环交换，该映射是 $O$-线性的。每个 $\rho(g)$ 都是 $O$-线性的，故 $\rho(g)(\zeta t)=\zeta\rho(g)t$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L268)

### L272 Lift.KummerChart.JumpLattice.letterOp

对 $\zeta$ 在右因子上的乘法作 Witt 标量延拓，再把所得算子乘 $\omega(i^{-1})=\omega(i)^{-1}$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L272)

### L276 Lift.KummerChart.JumpLattice.letterPart

取 $\mathrm{letterOp}(i)-1$ 的核并将标量限制到 $A_{\mathrm{inf}}$。其中 $x$ 满足 $\mathrm{letterOp}(i)x=x$，等价于 $\zeta x=\omega(i)x$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L276)

### L280 Lift.KummerChart.JumpLattice.letterProj

记 $q=\#\mathrm{Letter}$。将 $\mathrm{letterOp}(i)$ 从零次到 $q-1$ 次的幂相加，并乘 $\mathbf Z_p$ 中 $q$ 的逆，得到该平均算子。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L280)

### L284 Lift.KummerChart.JumpLattice.formsOfType

从等变形式中选取满足 $\mu(\mathrm{letterProj}(i)(1\otimes t))\in\operatorname{Fil}^{-u}B_{\mathrm{dR}}$ 对所有 $t$ 成立的形式。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L284)

### L288 Lift.KummerChart.JumpLattice.jumpMultiplicity

在满足 $\gamma(\zeta)=\theta(\omega(i))$ 的嵌入上，对 $\mathrm{jump}(\rho,\gamma,u)$ 求和。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L288)

### L292 Lift.KummerChart.JumpLattice.fracSpan

对 $A_{\mathrm{inf}}$-格按 $A_{\mathrm{inf}}$ 的非零因子子幺半群取饱和。成员恰为可由某个非零因子乘入格的元素。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source#L292)

### L296 Lift.KummerChart.JumpLattice.jumpBound

先限制表示到 $\Gamma'$ 并沿 $\mathbf Z_p$ 看其跳跃。取所有满足「每个非零重数的跳跃 $u$ 均满足 $-a\le u\le a$」的自然数 $a$ 的下确界。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=297#L296)

### L301 Lift.KummerChart.JumpLattice.valueAt

取 $\mu\circ\varphi^{-a}$。它可加，且对 $r\in A_{\mathrm{inf}}$，由 $\varphi^{-a}$ 的半线性及 $\mu$ 的线性，乘 $r$ 的效果是在目标乘 $\mathrm{phiInvToBdR}(a)(r)$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean&view=source&end=302#L301)
