# 周期格的指数条件与差分

记 $E_a=\varphi^a(E)$，$\delta=z\tau$，$\mathcal N$ 为局部 Breuil–Kisin 格，$M_{\rm loc}$ 为它的 $A_{\inf}$ 延拓。$F^n=t^n B_{\rm dR}^+$ 表示 Hodge 滤过。用 $\theta_a=\theta\circ\varphi^{-a}$ 检验 $E_a$ 处的整除，并记 $V_a(\mu,x)=\mu(\varphi^{-a}x)$。

### L24 Lift.KummerChart.cost

在 $E_a$ 处将深度从 $n$ 提高一级的 $p$ 指数成本是 $v_p(n)+d+3a$。源码规定 $v_p(0)=0$。$d$ 控制图卡多项式的导数整除性，$e=1$ 时为 $0$，其余情况为 $v_p(e)+1$。 [Lean 源码 · 步进成本](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=24#L24) · [指数 $d$](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean#l162-liftkummerchartdifferentexp "从这组定义或引理的第一条中文小节开始")

[Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=26#L24)

### L32 Lift.KummerChart.exists_depth_step

设 $n\ne0$。取图卡群元素 $g$ 使 $gz=[\epsilon]^{p^a}z$。图卡的 Eisenstein 元素满足 $gE=\omega_0 E$，$\omega_0$ 为单位。$g$ 模 $E_a$ 固定 $\mathfrak S$ 的元素，因为它固定系数，且 $\theta_a(gz)=\theta_a(z)$。令 $\omega=\varphi^a(\omega_0)$，则 $gE_a=\omega E_a$。由 $\delta\mid\omega_0-1$、Frobenius 的整除关系及幂差公式得 $\omega^n-1=\delta X$。负指数的幂差只多一个单位因子。 [Lean 源码 · 选取 $g$ 和 $X$](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=49#L30)

选多项式 $P$ 使 $P(z)=E G$，且 $\theta(P'(z))\mid p^d$。展开 $P(gz)-P(z)$，除以 $E$ 后取 $\theta$。高次项消失，因为 $E\mid gz-z$，得到

$$
\theta(G)\bigl(\theta(\omega_0)-1\bigr)
=\theta(P'(z))\,\theta\bigl((gz-z)/E\bigr).
$$

在最后一项中，$E\tau$ 与 $[\epsilon]-1$ 相伴，而几何和 $\sum_{j<p^a}[\epsilon]^j$ 的 $\theta$ 像为 $p^a$。于是 $\theta(\omega_0)-1\mid p^{d+a}\theta(\delta)$。指数提升再加 $v_p(n)$。因为 $\delta X=\varphi^a(\omega_0^n-1)$，有 $\theta_a(\delta)\theta_a(X)\mid p^{v_p(n)+d+a}\theta(\delta)$。当 $a=0$ 时可直接消去 $\theta(\delta)$。当 $a>0$ 时，$\theta(z)$ 与 $\theta(\tau)$ 均整除 $p$，所以 $\theta(\delta)\mid p^{2a}\theta_a(\delta)$。两种情况都得 $\theta_a(X)\mid p^{v_p(n)+d+3a}$。用 $\theta_a$ 的满射性提升商，便有 $\upsilon X\equiv p^{v_p(n)+d+3a}\pmod{E_a}$。 [Lean 源码 · 赋值计算](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=64#L50) · [多项式导数界](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean#l129-liftkummerchartexists_derivative_dvd_p_pow) · [指数提升](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixBasis.lean#l21-liftlifting_the_exponent)

[Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=64#L32)

### L68 Lift.KummerChart.exists_depth_step_zero

令 $M=p^{d+3a}$，取 $g_l$ 使 $g_l z=[\epsilon]^l z$，$0\le l<M$。模 $E_a$ 可把任一 $\mathfrak S$ 元素写成固定系数乘 $z^m$ 的有限和。若 $p^a\mid m$，$z^m$ 模 $E_a$ 被图卡群固定。否则 $\theta_a([\epsilon])^m$ 是非平凡根，且其阶整除 $p^a$，故 $M$ 项几何和为零。逐单项式相加，$\sum_l g_l s$ 模 $E_a$ 都被图卡群固定。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=81#L66)

### L88 Lift.KummerChart.JumpLattice.withExponents

$M(i,c)$ 由 $M_{\rm loc}$ 中属于字母 $i$ 的向量 $x$ 组成。对每个 $a$、向后 $a$ 步的字母 $i_{-a}$ 上每个允许跳跃 $u$ 和该型等变形式 $\mu$，要求 $V_a(\mu,x)\in F^{c(a,u)}$。每个条件对加法和 $A_{\inf}$ 数乘稳定，因此得到子模。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=90#L85)

### L94 Lift.KummerChart.JumpLattice.locLetterPart

局部格在第 $l$ 层的字母 $i$ 部分是 $\mathcal N\cap M(i,c_l)$，其中 $c_l(a,u)=0$ 当 $a<l$，$c_l(a,u)=-u$ 当 $a\ge l$。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=94#L92)

### L99 Lift.KummerChart.JumpLattice.valueAt_zero

$V_0(\mu,x)=\mu(x)$，因为 Frobenius 的零次幂是恒等。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=99#L99)

### L101 Lift.KummerChart.JumpLattice.frobE_smul_mem_kisinLocAinf_iff

若 $x\in M_{\rm loc}$，则 $E_a x\in M_{\rm loc}$，因为它是一个 $A_{\inf}$-模。反过来，若某个 $E_b$ 的有限乘积把 $E_a x$ 送进原周期格，把 $E_a$ 加进该乘积，即见 $x\in M_{\rm loc}$。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=102#L101)

### L104 Lift.KummerChart.JumpLattice.frobEUnit_zpow_smul_mem_kisinLoc

对 $M_{\rm loc}$，可随时乘除 $E_a$。局部格另要求等变形式的值在域 $\mathcal K_0$ 中。$E_a$ 的像非零且在该域中，所以乘除它都保持此条件。故任意整数幂 $E_a^n$ 保持 $\mathcal N$。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=108#L104)

### L110 Lift.KummerChart.JumpLattice.Hom.wittMap_mem_kisinLocAinf

等变格同态 $F$ 诱导的 $F_W$ 把原周期格送到目标周期格。若一个 $E_b$ 的有限乘积将 $x$ 送进原周期格，同一乘积就把 $F_Wx$ 送进目标周期格，因此 $F_W$ 也保持局部化条件。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=111#L110)

### L113 Lift.KummerChart.JumpLattice.Hom.wittMap_mem_kisinLoc

对目标格的任一等变形式 $\mu'$，复合 $\mu'\circ F_W$ 是源格的等变形式。它在 $x\in\mathcal N$ 的取值属于 $\mathcal K_0$，由此得到 $F_W x$ 的值域条件。环境模条件由上一命题保证。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=114#L113)

### L116 Lift.KummerChart.JumpLattice.gal_smul_mem_kisinLocAinf

图卡群保持原周期格，并把各 $E_a$ 送到与之相伴的元素。对 $x\in M_{\rm loc}$ 的清分母等式施加 $g$，再除去这些单位因子，便得到 $gx$ 的清分母等式。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=120#L116)

### L122 Lift.KummerChart.JumpLattice.mem_withExponents_of_mem_hodgeFil

为把 $M(i,c)$ 中的 $x$ 放入 $M(i,c')$，只须验证 $c'(a,u)>c(a,u)$ 的分量，因为其余分量由滤过递减性自动成立。字母与环境模条件相同。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=125#L122)

### L127 Lift.KummerChart.JumpLattice.mem_withExponents_of_le

若各允许分量满足 $c'(a,u)\le c(a,u)$，则每个新滤过包含原滤过，因此 $M(i,c)\subseteq M(i,c')$。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=128#L127)

### L130 Lift.KummerChart.JumpLattice.valueAt_mem_hodgeFil_of_mem_ainfLattice

若 $x\in A_{\inf}\otimes L$ 位于字母 $i$，则 $\varphi^{-a}x$ 仍为整向量，且位于 $i_{-a}$。整格有生成元 $1\otimes y$，所以该字母分量由这些生成元的投影生成。型为 $u$ 的形式在投影生成元上取值于 $F^{-u}$，于是 $V_a(\mu,x)\in F^{-u}$。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=134#L130)

### L139 Lift.KummerChart.JumpLattice.Hom.map_mem_withExponents

设目标格的允许跳跃集逐字母包含于源格的允许集。等变同态延拓后与字母投影、Frobenius 都交换，且保持局部周期模。将目标格上每个待测的 $u$ 型形式与同态复合，就是源格上同一字母的 $u$ 型形式，因此每个目标指数由源指数保证。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=142#L136)

### L147 Lift.KummerChart.JumpLattice.mem_withExponents_of_smul

设无一个 $E_a$ 整除 $r$，且 $x\in M_{\rm loc}$、$rx\in M(i,c)$。先从字母投影等式约去非零标量 $r$，知 $x$ 属于字母 $i$。再看 $V_a(\mu,rx)=\varphi^{-a}(r)V_a(\mu,x)$。$\varphi^{-a}(r)$ 在 $B_{\rm dR}^+$ 中是单位，故消去它后滤过深度相同。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=150#L144)

### L155 Lift.KummerChart.JumpLattice.frobEUnit_zpow_mem_withExponents

乘 $E_b^m$ 保持局部化及字母分量。在第 $a$ 次取值处乘子变成 $\varphi^{-a}(E_b)^m$。当 $a=b$ 时其 $t$ 阶为 $m$，否则为 $0$，因为 $E_b$ 与 $E_a$ 在该取值处不相伴。故 $E_b^m x$ 满足把第 $b$ 层指数加 $m$ 的条件，也满足任何逐项较弱的指数条件。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=161#L152)

### L163 Lift.KummerChart.JumpLattice.kisinLocAinf_le_fracSpan

原周期格可用 $\tau$ 的幂清分母进入 $A_{\inf}\otimes L$。局部化又只需要有限个 $E_a$ 清分母。它们都是非零元，因而局部化后的每个点仍在 $\operatorname{Frac}(A_{\inf})$ 张成的空间内。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=164#L163)

### L166 Lift.KummerChart.JumpLattice.valueAt_smul_sub

在分式张成空间上，等变形式与图卡群的作用交换。又 $g\varphi^{-a}=\varphi^{-a}g$，所以
$V_a(\mu,gx-x)=gV_a(\mu,x)-V_a(\mu,x)$。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=168#L166)

### L170 Lift.KummerChart.JumpLattice.smul_sub_mem_withExponents

$g$ 保持局部化和字母投影，而且 $V_a(\mu,gx-x)$ 是 $V_a(\mu,x)$ 的 Galois 差。每阶 Hodge 滤过在 $g$ 下稳定并对减法封闭，因此 $gx-x$ 仍满足原来的全部指数。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=172#L170)

### L176 Lift.KummerChart.JumpLattice.smul_sub_mem_zTau_kisinLocAinf

先设 $x$ 在未局部化的 Breuil–Kisin 模中。框架定理把晶体形式的 $E^h\mu(x)$ 写成图卡双交换环的元素。此环的 Galois 差被 $\delta$ 整除。将 $E^h\mu(x)$ 的差展开，得到 $E^{2h}\mu(gx-x)$ 被 $\delta$ 整除。框架定理的整除判据再给 $gx-x\in\delta M$，其中 $M$ 是未局部化的周期模。 [形式上的差分](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachGamma%2FGaloisOnFrames.lean#l14-liftkummerchartjumplatticepow_smul_gal_sub_mem_span_of_dvd) · [Lean 源码 · 整除判据的应用](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=181#L174)

对一般 $x\in\mathcal N$，逐个还原清分母时所用的 $E_a$。有

$$
(g-1)(E_a x)=E_a(g-1)x+(gE_a-E_a)\,gx .
$$

末项带 $\delta$ 因子，$gx$ 属于局部周期模，而 $E_a$ 在该模上可消去。于是每还原一个分母，差仍可在局部模中除以 $\delta$。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=186#L182)

[Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=188#L176)

### L190 Lift.KummerChart.JumpLattice.phi_pow_mem_kisinLoc

在未局部化的 Kisin 模中，框架定理给 $E^h\varphi(x)\in N$，故局部化后 $\varphi(x)\in\mathcal N$。若先通过 $E_a$ 清分母，则施加 Frobenius 后可用 $E_{a+1}$ 清分母。逐个处理分母即知 $\varphi$ 保持局部格，再迭代 $l$ 次。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=195#L190)

### L197 Lift.KummerChart.JumpLattice.span_kisinLoc

框架定理给 $M=A_{\inf}N$。在局部化时，$E_a^{-1}$ 把 $N$ 的元素及已得到的局部点送进 $\mathcal N$。所以在未局部化的张成式上逐个除清分母因子，可把每个 $M_{\rm loc}$ 点写为 $\mathcal N$ 点的 $A_{\inf}$-线性组合。反向包含由 $\mathcal N\subseteq M_{\rm loc}$ 得到。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=201#L197)

### L203 Lift.KummerChart.JumpLattice.valueAt_mem_valueField

设 $x\in\mathcal N$，$\mu$ 等变。先取非零 $d\in A_{\inf}$ 使 $d\varphi^{-a}x$ 落入原周期模，再写 $d\varphi^{-a}x=\sum_j r_j v_j$，其中 $v_j\in\mathcal N$。在施加 $\varphi^a$ 后的关系上，框架定理允许对各标量使用同一个 $\mathfrak S$-线性坐标函数。取一个使 $\lambda(\varphi^a d)\ne0$ 的坐标，再施加 $\varphi^{-a}$ 和 $\mu$，得到

$$
\varphi^{-a}\bigl(\lambda(\varphi^a d)\bigr)V_a(\mu,x)
=\sum_j \varphi^{-a}\bigl(\lambda(\varphi^a r_j)\bigr)\mu(v_j).
$$

$\varphi^{-a}\mathfrak S$ 和 $\mathcal K_0$ 的像都在 $\mathcal K_a$，故右侧和非零乘子都在该域中。除以乘子即得结论。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=214#L203)

### L216 Lift.KummerChart.JumpLattice.exists_coordRetract

由张成式，每个 $y\in M_{\rm loc}$ 可写成 $\sum_j a_j v_j$，$v_j\in\mathcal N$。置 $r(y)=\sum_j\lambda_0(a_j)v_j$。若两种表示给出同一 $y$，相减得到零关系。框架定理说逐系数应用任何 $\mathfrak S$-线性坐标仍保留这个关系，故 $r(y)$ 与表示无关。该构造是 $\mathfrak S$-线性的，且 $r(av)=\lambda_0(a)v$。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=221#L216)

### L225 Lift.KummerChart.JumpLattice.coordRetract

固定上一个命题中的 $\mathfrak S$-线性回缩，以下记作 $r$。$\lambda_0$ 是 $A_{\inf}$ 作为图卡系数模时对应于 $1$ 的坐标。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=225#L223)

### L227 Lift.KummerChart.JumpLattice.coordRetract_sum

由 $r$ 的加性和纯乘积公式，$r(\sum_j a_jv_j)=\sum_j\lambda_0(a_j)v_j$。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=229#L227)

### L231 Lift.KummerChart.JumpLattice.coordRetract_of_mem_kisinLoc

若 $v\in\mathcal N$，将它写作 $1\cdot v$，由 $\lambda_0(1)=1$ 得 $r(v)=v$，所以 $r$ 确为回缩。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=232#L231)

### L234 Lift.KummerChart.JumpLattice.Hom.map_coordRetract

把 $y=\sum_j a_jv_j$ 代入。$F_W$ 把每个 $v_j$ 送到目标的局部格，故 $r(F_W y)=\sum_j\lambda_0(a_j)F_Wv_j=F_W(r(y))$。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=238#L234)

### L243 Lift.KummerChart.JumpLattice.valueAt_mem_of_hodgeFil_le

设 $x\in M(i,c)$，$\mu$ 的型为 $u$，且 $W$ 包含所有允许跳跃 $v\le u$ 对应的 $F^{c(a,v)}$。若 $V_a(\mu,x)\notin W$，$\mu$ 的型 $u$ 就不可能是允许跳跃，否则指数条件已给出包含关系。在没有跳跃的地方，型 $\le u$ 的形式都已有型 $\le u-1$。递降重复，$\mu$ 的型可以任意低。用一个固定的非零标量清掉 $x$ 的分母，得到同字母的整向量，其在 $\mu$ 下的取值落入任意深的 Hodge 滤过。滤过分离，所以该值为零。消去非零标量得 $V_a(\mu,x)=0\in W$，与假设矛盾。 [降低测试形式的型](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean#l185-liftkummerchartjumplatticeformsoftype_subset_pred_of_notmem) · [Lean 源码 · 滤过值域](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=252#L240)

### L256 Lift.KummerChart.JumpLattice.smul_sub_mem_zTauUnit_smul_of_deep

$x\in\mathcal N$ 保证 $(g-1)x/\delta\in M_{\rm loc}$。若 $(g-1)x$ 已满足指数条件，每个 $E_a$ 又都不整除 $\delta$，故局部化中的饱和性允许从这些条件中消去 $\delta$，得到相同的指数。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentLattices.lean&view=source&end=258#L254)
