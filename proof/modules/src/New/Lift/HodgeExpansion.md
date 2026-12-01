# 加深 Hodge 滤过与 Frobenius 层

继续记 $E_a=\varphi^aE$、$\delta=z\tau$ 和 $F^n=t^n B_{\rm dR}^+$。局部格 $\mathcal N$ 中所有等变形式的 $\varphi^{-a}$ 取值都落在图卡的值域 $\mathcal K_a$。这个值域条件允许对深度的首项使用 Galois 差分。 [周期格与差分公式](/proof/notes?file=src%2FNew%2FLift%2FExponentLattices.lean#l203-liftkummerchartjumplatticevalueat_mem_valuefield)

### L19 局部周期格的标量限制

局部格 $\mathcal N$ 原来是图卡系数环 $\mathfrak S$ 上的模。沿 $\mathbb Z_p\to\mathfrak S$ 限制标量，得到同一局部格的 $\mathbb Z_p$-模结构。 [Lean 源码](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=19#L19)

### L23 Lift.KummerChart.JumpLattice.locKisinPart

对环境模的 $A_{\inf}$-子模 $Q$，取 $\mathcal N$ 中落在 $Q$ 的点，视其为 $\mathbb Z_p$-子模。源码把 $Q$ 沿 $\mathcal N$ 的嵌入取原像。 [Lean 源码](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=23#L21)

### L27 Lift.KummerChart.JumpLattice.invariantsMod

$I(Q)=\{x:(g-1)x\in Q\text{ 对所有 }g\in\Gamma'\}$。这是每个差分算子 $g-1$ 下 $Q$ 的原像的交，因此为 $\mathbb Z_p$-子模。 [Lean 源码](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=28#L25)

### L30 Lift.KummerChart.JumpLattice.cost_le_of_isUnramified

无分歧图卡的 $d=0$。若 $n$ 只能在 $n=0$ 时被 $p$ 整除，则 $v_p(n)=0$，包括源码定义的 $n=0$ 情形。因此第 $a$ 层成本至多 $3a$。 [Lean 源码](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=31#L30)

### L35 Lift.KummerChart.JumpLattice.improvedExponent

给定原指数 $\ell(a,u)$ 和 Galois 差所满足的指数 $h(a,u)$。改进指数在 $\ell(a,u)>0$ 时为 $h(a,u)$，在 $\ell(a,u)\le0$ 时为 $\min(h(a,u),0)$。 [Lean 源码](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=36#L33)

### L41 Lift.KummerChart.JumpLattice.mem_withExponents_of_deep

固定一个取值 $y=V_a(\mu,x)$。原指数给 $y\in F^\ell$，差分指数给 $gy-y\in F^h$。由 de Rham 周期环的固定点引理，存在图卡固定域的常量 $c$ 使 $y-c\in F^h$。于是 $c\in F^{\min(\ell,h)}$。若 $\ell>0$ 且 $h>0$，非零代数常量的 $t$ 阶为零，故 $c=0$。若 $h\le0$，常量本身也在 $F^h$。剩余情形只能用 $c\in F^0$，得到 $y\in F^{\min(h,0)}$。逐个取值便得到改进指数。 [固定点引理](/proof/notes?file=src%2FLib%2FPadicHodge%2FTateSen%2FDeRhamFiltration.lean#l60-bdrexists_sub_mem_of_smul_sub_mem) · [Lean 源码 · 指数改进](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=46#L38)

### L48 Lift.KummerChart.JumpLattice.galMonoid_smul_localFieldOf

图卡局部域是图卡子群的固定域。嵌入 $B_{\rm dR}$ 与 Galois 作用交换，因此该局部域元素作为 de Rham 常量也被每个图卡群元素固定。 [Lean 源码](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=49#L48)

### L54 Lift.KummerChart.JumpLattice.exists_reaches_depth_succ

设局部点 $x$ 在第 $a$ 层的等变取值 $y=V_a(\mu,x)$ 满足 $y-c\in F^n$，其中 $c$ 在固定域。若 $n\ne0$，选深度步进引理的 $g,\omega,\upsilon,X$，记 $P=p^{v_p(n)+d+3a}$。在 $B_{\rm dR}$ 中写 $y-c=e_a^n u$，$e_a=\varphi^{-a}(E_a)$。由于 $u\in\mathcal K_a\cap F^0$ 且 $g$ 模 $E_a$ 固定 $\mathfrak S$，值域引理给 $gu-u\in F^1$。所以

$$
gy-y\equiv\varphi^{-a}(\omega^n-1)(y-c)\pmod{F^{n+1}}.
$$

因为 $\varphi^{-a}(\delta)$ 是滤过单位，代入 $\omega^n-1=\delta X$ 可得

$$
P(y-c)-\varphi^{-a}(\upsilon)\frac{gy-y}{\varphi^{-a}(\delta)}
\equiv \bigl(P-\varphi^{-a}(\upsilon X)\bigr)(y-c)
\equiv 0\pmod{F^{n+1}}.
$$

所以对 $x$ 用算子 $P-\upsilon(g-1)/\delta$，新取值便和固定域常量 $Pc$ 同余到 $F^{n+1}$。 [深度步进引理](/proof/notes?file=src%2FNew%2FLift%2FExponentLattices.lean#l32-liftkummerchartexists_depth_step) · [Lean 源码 · 非零深度](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=69#L54) · [值域上的差分](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FDeRhamValues.lean#l101-liftkummerchartsmul_sub_mem_hodgefil_of_valuefield)

若 $n=0$，$y$ 已在 $F^0$。取零深度引理给出的 $P=p^{d+3a}$ 个图卡群元素 $g_l$。算子 $P+\sum_l(g_l-1)$ 等于 $\sum_l g_l$。对应取值的 Galois 差都属于 $F^1$，由固定点引理可减去一个固定域常量而进入 $F^1$。 [零深度的群元求和引理](/proof/notes?file=src%2FNew%2FLift%2FExponentLattices.lean#l68-liftkummerchartexists_depth_step_zero) · [Lean 源码 · 零深度](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=74#L70)

[Lean 源码](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=74#L54)

### L82 Lift.KummerChart.JumpLattice.wittPairing

将 $O$-双线性配对 $b:A\times L\to C$ 限制为 $\mathbb Z_p$-双线性，再延拓到 Witt 环 $W=W(\mathbb C_p^\flat)$。在纯张量上取 $(r\otimes y,s\otimes x)\mapsto rs\otimes b(y,x)$。 [Lean 源码](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=83#L80)

### L87 Lift.KummerChart.JumpLattice.wittPairing_letterProj_left

字母投影由标量和乘 $\zeta$ 构造。$b$ 对第一输入 $O$-线性，所以把投影公式代入第一输入，所有因子都可移到配对的输出，成为目标格的同一字母投影。纯张量上等式成立后由双线性推广。 [Lean 源码](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=88#L87)

### L90 Lift.KummerChart.JumpLattice.wittPairing_mem_saturateBy

设 $ry\in S$、$sx\in T$，其中 $r,s$ 在用于饱和的同一个乘法集合内。若配对把 $S,T$ 送进 $Q$，则 $b_W(ry,sx)=rs\,b_W(y,x)\in Q$。$rs$ 仍在该乘法集合中，故结论在对 $Q$ 饱和后成立。 [Lean 源码](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=92#L90)

### L96 Lift.KummerChart.JumpLattice.frobExponent

将指数族 $c$ 向后移 $l$ 层。新族在 $a<l$ 时取 $n$，在 $a\ge l$ 时取 $c(a-l,u)$。 [Lean 源码](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=96#L94)

[Lean 源码](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=98#L96)

### L102 Lift.KummerChart.JumpLattice.mem_hodgeFil_of_hodge_basis

设 $x$ 在整格的分式张成空间内。取 Hodge 基矩阵 $A=P\operatorname{diag}(t^{\kappa_j})$，并将 $A^{-1}$ 的各行延拓为形式 $\nu_j$。矩阵的 Galois 等变关系保证 $\nu_j$ 等变，且其在字母投影后的整向量上属于型 $\kappa_j$。对任意待测形式 $\mu$，设 $D_j(\mu)$ 为其坐标行与 $A$ 相乘所得的第 $j$ 项，于是

$$
\mu(x)=\sum_j D_j(\mu)\nu_j(x).
$$

这是整格生成元上的对偶基恒等式，通过清分母推广到 $x$。$D_j$ 满足引理要求的等变性。若 $\mu$ 在整格上的取值都在 $F^m$，则由 $A$ 第 $j$ 列所带的因子 $t^{\kappa_j}$，知 $D_j(\mu)\in F^{m+\kappa_j}$。因此假设适用于每项 $D_j(\mu)\nu_j(x)$，相加后 $\mu(x)\in F^n$。 [Lean 源码 · Hodge 基判据](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=118#L99) · [Hodge 基的存在](/proof/notes?file=src%2FLib%2FPadicHodge%2FBlochKato%2FCocycleContinuity.lean#l19-ispotcrysexists_hodge_basis)

### L120 Lift.KummerChart.JumpLattice.valueAt_coordRetract_sub_mem_hodgeFil

写 $y=\sum_j a_j v_j$，$v_j\in\mathcal N$。每个 $V_l(\mu,v_j)$ 都在值域 $\mathcal K_l$。把 $V_l(\mu,y)-v$ 看成这些取值和 $-v$ 的有限线性组合，并给 $-v$ 配系数 $1$。值域的坐标引理允许逐个将 $a_j$ 换成 $\lambda_0(a_j)$ 而保持落入 $F^n$ 的关系。系数 $1$ 保持原值，所得就是回缩后的 $V_l(\mu,r(y))-v\in F^n$。 [Lean 源码 · 坐标回缩](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=125#L120) · [保留滤过关系](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FDeRhamValues.lean#l82-liftkummerchartsum_map_mem_of_valuefield)

### L127 Lift.KummerChart.JumpLattice.coordRetract_mem_withExponents

回缩与乘 $\zeta$ 交换，故保留字母条件 $\zeta x=\omega(i)x$。对每项 Hodge 指数，取上一命题中的 $v=0$，得到回缩后的取值仍满足同一深度。 [Lean 源码](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=132#L127)

### L134 Lift.KummerChart.JumpLattice.phi_pow_mem_withExponents

$\varphi^l$ 保持局部环境模，并把 $i_{-l}$ 的字母送到 $i$。当 $a\ge l$，$\varphi^{-a}\varphi^l=\varphi^{-(a-l)}$，故由原指数在第 $a-l$ 层的条件得到新指数。当 $a<l$，取值用了正次 $\varphi^{l-a}$，原周期格的定义保证等变形式在此处为整。在从原格到局部格的过程中，每个清分母因子 $E_b$ 在这一正次 Frobenius 处都是 Hodge 滤过单位，故整性也传到局部格。这给出低 $l$ 层的新指数 $0$。 [Lean 源码](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=143#L134)

### L148 Lift.KummerChart.JumpLattice.mem_withExponents_stdExponent_iff

若 $x=\varphi^l y$，$y$ 在原周期格中，则 $y$ 的某个 $\tau$ 倍幂属于整格。$\tau$ 在每个 $E_a$ 处为滤过单位，所以字母分量上的 $y$ 满足指数 $-u$。对这个指数族应用 Frobenius 移位，得到 $x$ 在 $a<l$ 的指数为 $0$，在 $a\ge l$ 的指数为 $-u$。 [Lean 源码 · 从 Frobenius 周期格到标准指数](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=155#L145)

反过来，设 $x$ 满足这些标准指数。先证明 $x$ 可用 $\varphi^l(\tau)$ 的幂清分母而进入整格。从局部化的清分母式开始，原周期格的 $\tau$ 分母可由 $\varphi^l(\tau)$ 吸收。若分母是 $E_a$ 且 $a<l$，它也整除 $\varphi^l(\tau)$。若 $a\ge l$，就用 Hodge 基判据检查整格的每个坐标形式。基型 $\kappa$ 的取值由允许跳跃 $u\le\kappa$ 控制，深度至少 $-\kappa$，系数矩阵又提供深度 $\kappa$，从而任一整坐标的取值深度至少为 $0$。在清分母向量上多乘一个 $E_a$ 会使坐标达到深度 $1$，等价于坐标被 $E_a$ 整除。可逐次取消此类分母。 [Lean 源码 · 清除分母](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=169#L156)

此时 $y=\varphi^{-l}x$ 属于整格的 $\tau$-饱和。要落在原周期格，还须检查 $y$ 的每个正次 Frobenius 的取值深度至少为 $0$。对 $m\ge1$，有 $\varphi^m y=\varphi^{-l}(\varphi^m x)$。由 Frobenius 移位，$\varphi^m x$ 在第 $l$ 层的指数在 $l<m$ 时为零，在 $l\ge m$ 时等于 $x$ 在第 $l-m<l$ 层的指数，也为零。用 Hodge 基判据将各型的取值整性合并为一般等变形式的整性。故 $y$ 属于原周期格，$x$ 属于其第 $l$ 次 Frobenius 像。 [Lean 源码 · 正次 Frobenius 的整性](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=174#L170)

[Lean 源码](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=174#L148)

### L176 Lift.KummerChart.JumpLattice.letterProj_mem_withExponents

字母投影是乘 $\zeta$ 和标量的有限线性组合，因而保持第 $l$ 次 Frobenius 周期格。投影值属于字母 $i$，于是用标准指数刻画得到结论。 [Lean 源码](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=179#L176)

### L181 Lift.KummerChart.JumpLattice.letterProj_mem_of_valueFieldPoints

若 Frobenius 周期格的点在等变形式下取值于 $\mathcal K_0$，则它在投影后仍满足这个值域条件，因为等变形式与字母投影的复合仍等变。结合投影后的标准指数，便在 $\mathcal N$ 的第 $l$ 层字母部分。 [Lean 源码](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=183#L181)

### L188 Lift.KummerChart.JumpLattice.wittPairing_mem_withExponents

设 $b$ 等变，$y,x$ 同在字母 $i$，各自有指数 $c',c$。目标形式在配对上的取值可用一侧的 Hodge 基展开成乘积。对目标型 $v$，若选第二侧的基型 $\kappa$，则与它配对的第一侧形式是型 $\le v-\kappa$。这来自目标形式在整格上的 $F^{-v}$ 条件以及 Hodge 基系数的 $F^\kappa$ 因子。因此两个因子的滤过可分别用允许跳跃 $u\le v-\kappa$ 和 $u'\le\kappa$ 来估计，且 $u+u'\le v$。假设 $c''(a,v)\le c'(a,u)+c(a,u')$，恰好保证乘积落在 $F^{c''(a,v)}$。每项满足后相加即可。 [Lean 源码 · 合并配对的指数](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=207#L185)

环境模的条件用同一 Hodge 基计算验证。先对两个未局部化的点清除 $\tau$ 的分母，配对把整格送进整格，并因等变形式的正次 Frobenius 取值为整而进入原周期格。再乘两侧用于清分母的 $E_a$ 因子，应用饱和结论。字母条件直接由左输入的字母投影传到目标。 [Lean 源码 · 周期格和字母条件](/?file=src%2FNew%2FLift%2FHodgeExpansion.lean&view=source&end=204#L192)
