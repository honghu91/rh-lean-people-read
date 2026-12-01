# 从周期配对的小量估计到杯积消失

在 Kummer 图卡上，将晶体上同调类写成平凡格的扩张。对两个扩张作周期配对，用一次 Frobenius 修正构造余链，再把杯积的消失从图卡子群传回原群。

### L17 Lift.KummerChart.PairingSide

一侧数据 $S$ 包含格 $Y$、允许跳跃集 $U_i$、格 $C$ 和 $O$-线性映射 $\alpha:C\to Z_f^1(Y)$。每个 $U_i$ 都含 $0$，以容纳在 $C$ 上加入平凡作用所带来的零跳跃。 [Lean 源码](/?file=src%2FNew%2FLift%2FCupProductBound.lean&view=source&end=18#L17)

### L24 Lift.KummerChart.PairingSide.extLattice

在 $\widetilde Y=Y\oplus C$ 上令 $g(y,c)=(gy+\alpha(c)(g),c)$。一余循环恒等式保证这是群作用。晶体余循环在周期环上是余边界，所以扩张仍可容许。扩张的非零跳跃由 $Y$ 的跳跃控制，零跳跃已由 $0\in U_i$ 收进去，因此可以沿用 $U_i$。 [Lean 源码 · 扩张格](/?file=src%2FNew%2FLift%2FCupProductBound.lean&view=source&end=27#L24) · [扩张表示与跳跃估计](/proof/notes?file=src%2FLib%2FPadicHodge%2FBlochKato%2FCocycleContinuity.lean#l45-extensionrep "从这组定义或引理的第一条中文小节开始")

### L31 Lift.KummerChart.PairingSide.trivLattice

在 $C$ 上取平凡作用，每个字母的跳跃集都取 $\{0\}$。这是圆分特征的零次幂。 [Lean 源码](/?file=src%2FNew%2FLift%2FCupProductBound.lean&view=source&end=32#L31)

### L36 Lift.KummerChart.PairingSide.projTriv

商映射 $\widetilde Y\to C$ 取第二坐标。扩张作用固定这个坐标，因此它与 Galois 作用相容。 [Lean 源码](/?file=src%2FNew%2FLift%2FCupProductBound.lean&view=source&end=36#L36)

### L40 Lift.KummerChart.PairingSide.wittFst

记 $W=W(\mathbb C_p^\flat)$。$\pi:W\otimes\widetilde Y\to W\otimes Y$ 是第一坐标投影在 $W$ 上的线性延拓。 [Lean 源码](/?file=src%2FNew%2FLift%2FCupProductBound.lean&view=source&end=40#L40)

### L44 Lift.KummerChart.PairingSide.tensorLattice

两侧的核格取张量积 $Y\otimes_O Y'$，作用为对角作用。跳跃由两侧跳跃相加得到，因此在字母 $i$ 取允许集 $\{u+u':u\in U_i,\ u'\in U_i'\}$。 [Lean 源码](/?file=src%2FNew%2FLift%2FCupProductBound.lean&view=source&end=45#L44)

### L51 Lift.Pairing.thirdSide

模 $p^m$ 配对来自整形式 $\psi$，其 Galois 变化为 $p^m$ 倍晶体余循环 $\gamma$。用 $(Y\otimes_O Y')^\vee(1)$ 作第三侧核格，用 $C=O$ 和 $c\mapsto c\gamma$ 作扩张数据。按项目的跳跃符号，对偶和 Tate 扭转把原跳跃 $u+u'$ 改成 $-u-u'-1$，再加入零跳跃。 [Lean 源码 · 第三侧](/?file=src%2FNew%2FLift%2FCupProductBound.lean&view=source&end=53#L51) · [整形式的 Galois 变化](/proof/notes?file=src%2FLib%2FPadicHodge%2FHerr%2FGaloisLattices.lean#l51-liftpairing "从这组定义或引理的第一条中文小节开始")

### L57 Lift.Pairing.wittPairing

把模 $p^m$ 配对 $b$ 延拓为 $W$-双线性配对，目标是 $M=W\otimes_{\mathbb Z_p}\mathbb Z/p^m(1)$。纯张量上的值是 $b_W(a\otimes y,a'\otimes y')=aa'\otimes b(y,y')$。 [Lean 源码](/?file=src%2FNew%2FLift%2FCupProductBound.lean&view=source&end=58#L57)

### L62 Lift.Pairing.IsSafe

记 $M_{\rm small}$ 为 $W(\mathfrak m^\flat)$ 在 $M$ 中生成的像。给定两侧扩张的周期向量 $w,y$，安全条件是 $p^e b_W(\pi w,\pi' y)\in M_{\rm small}$。 [Lean 源码](/?file=src%2FNew%2FLift%2FCupProductBound.lean&view=source&end=62#L62)

### L66 Lift.Pairing.ScaledCupBounds

对任一使 $\Gamma\to G_p$ 成为开嵌入的拓扑，要求 $\alpha(c)$ 和 $p^e\alpha'(c')$ 的模 $p^m$ 杯积在经单位根映射进入 $\overline{\mathbb Q}_p^\times$ 后，是连续余链的余边界。 [Lean 源码 · 缩放后的条件](/?file=src%2FNew%2FLift%2FCupProductBound.lean&view=source&end=67#L66) · [杯积的定义](/proof/notes?file=src%2FLib%2FPadicHodge%2FHerr%2FGaloisLattices.lean#l64-liftpairingcupbounds)

### L69 Lift.wittFst_smul

把 Frobenius–Galois 元素 $n$ 的 Galois 分量记为 $g$。在纯张量 $a\otimes(y,c)$ 上，$\pi(n x)$ 与 $n\pi(x)$ 的差是 $(na)\otimes \alpha(c)(g)$。这正是将 $n$ 作用后的商分量用 $\alpha(\cdot)(g)$ 送回核格的结果。两边对 $x$ 加性，故对任意张量成立。 [Lean 源码](/?file=src%2FNew%2FLift%2FCupProductBound.lean&view=source&end=71#L69)

### L73 Lift.Pairing.smul_wittPairing

原配对模 $p^m$ 后与 Galois 作用相容，因为整形式的变化含因子 $p^m$。又因 $n$ 在 $W$ 上通过环自同构作用，纯张量公式给出 $n b_W(x,y)=b_W(nx,ny)$。双线性把等式扩展到任意向量。 [Lean 源码](/?file=src%2FNew%2FLift%2FCupProductBound.lean&view=source&end=74#L73)

### L83 Lift.Pairing.ScaledCupBounds.of_isSafe

设 $x,w$ 都提升 $p^{e_1}(1\otimes c)$，$x'$ 提升 $p^{e_2}(1\otimes c')$，且 $e_1+e_2+e_3\le e$。记 $v=\pi x$、$w_1=\pi w$、$v'=\pi' x'$、$b_3=p^{e_3}b_W$。在图卡子群 $\Gamma'$ 上设 $a_g=1\otimes p^{e_1}\alpha(c)(g)$、$a'_g=1\otimes p^{e_2}\alpha'(c')(g)$。扩张作用公式给 $T_g=\pi'(gx'-x')=(g-1)v'+a'_g$。假定下文 Frobenius 差的三个配对项，以及余边界中除杯积外的配对项，都属于小量部分。 [Lean 源码 · 提升和小量假设](/?file=src%2FNew%2FLift%2FCupProductBound.lean&view=source&end=93#L83)

令 $d'=(\varphi-1)v'$。Artin–Schreier–Witt 引理断言 $\varphi-1$ 在 $M$ 上满射，因此可选 $y$ 满足 $(\varphi-1)y=b_3(w_1,d')$。对 $g\in\Gamma'$ 构造

$$
D_g=b_3(a_g,g v')-b_3(v,T_g)+(g-1)y .
$$

由于 $\varphi$ 与 $g$ 交换、固定 $a_g,a'_g$，有 $(\varphi-1)T_g=(g-1)d'$。展开配对得到

$$
(\varphi-1)D_g
=b_3(\pi(gw-w),g d')
-b_3(w_1-v,T_g)
-b_3(\varphi v-w_1,\varphi T_g).
$$

后三项对应三个给定的小量条件，因此左边属于 $M_{\rm small}$。Artin–Schreier–Witt 引理又给出唯一的 $\kappa(g)\in\mathbb Z/p^m(1)$，使 $D_g\equiv 1\otimes\kappa(g)\pmod{M_{\rm small}}$。唯一性使用 $M_{\rm small}\cap (1\otimes\mathbb Z/p^m(1))=0$。 [小量模下的 Frobenius 固定点](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachGamma%2FKisinModuleDefs.lean#l100-lifttatetwistsmallpart_spec) · [Lean 源码 · 构造修正余链](/?file=src%2FNew%2FLift%2FCupProductBound.lean&view=source&end=104#L89)

计算 $\delta D(g,h)=gD_h-D_{gh}+D_g$。因为 $a$ 和 $T$ 都满足一余循环恒等式，第一项的余边界是 $-b_3(a_g,g(h-1)v')$，第二项的余边界是 $-b_3((g-1)v,g T_h)$，而 $(g-1)y$ 的余边界为零。把 $(h-1)v'$ 写成 $T_h-a'_h$，于是

$$
\delta D(g,h)=b_3(a_g,g a'_h)-b_3(\pi(gx-x),g T_h).
$$

第四个小量条件使第二项模 $M_{\rm small}$ 为零。小量部分在 Galois 作用下稳定，故可先约化余链再取余边界。取 $r=p^{e-e_1-e_2-e_3}$。常量部分与小量部分之交为零，因而在常量部分中，$r\,\delta\kappa$ 恰是 $p^e$ 倍的原杯积。用单位根映射把等式送入 $\overline{\mathbb Q}_p^\times$。 [Lean 源码 · 杯积与余边界相等](/?file=src%2FNew%2FLift%2FCupProductBound.lean&view=source&end=109#L105)

晶体余循环在单位元附近的值被 $p^m$ 整除。小量连续性还给出 $b_3(v,(h-1)v')$ 和 $(h-1)y$ 在 $h$ 充分接近单位元时都属于 $M_{\rm small}$。代入 $D_h$，得 $\kappa(h)=0$。固定 $g$，杯积在第二变量接近单位元时为零，故余边界等式给 $r\kappa(gh)=r\kappa(g)$，从而单位根值余链局部常值。晶体余循环模 $p^m$ 的约化由余循环恒等式也局部常值，故杯积连续，且其上同调类被 $p^m$ 消去。该类限制到开子群 $\Gamma'$ 为零，限制再作余限制等于乘 $[\Gamma:\Gamma']$。此指数与 $p$ 互素，所以原群上的杯积类为零。 [二次上同调中的限制与余限制](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean#l96-discretemoduleindex_smul_eq_zero_of_resh2) · [晶体余循环在单位元附近的整除性](/proof/notes?file=src%2FLib%2FPadicHodge%2FBlochKato%2FCocycleContinuity.lean#l70-cryscocycleseventually_eq_pow_smul) · [Lean 源码 · 连续性与由子群返回原群](/?file=src%2FNew%2FLift%2FCupProductBound.lean&view=source&end=122#L110)

[Lean 源码](/?file=src%2FNew%2FLift%2FCupProductBound.lean&view=source&end=122#L83)
