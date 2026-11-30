# 晶体杯积的余长度界和温和惯性指数

把前面的局部格判据应用到所有晶体余循环，得到 Selmer 长度估计所用的两种结论。无分歧情形控制低跳跃造成的缺陷长度，温和惯性情形用统一的 $p$ 幂消去杯积。 [少低跳跃的提升](/proof/notes?file=src%2FNew%2FLift%2FFewLowJumps.lean) · [温和图卡上的余核界](/proof/notes?file=src%2FNew%2FLift%2FSparseThickLetters.lean#l81-lifttamechartkillscokernel_of_iskilledby)

### L39 Lift.IsTameType

令 $M=\operatorname{lcm}_{1\le j\le r}(p^j-1)$。谓词 $K$ 必须接受 $X^M-1$，并接受某个 $\mathbb Z_p$ 上首一、次数至多 $N$ 的多项式基变换到 $O$ 后的像。第一个条件控制惯性的阶，第二个条件控制余核证明中可能收费的根数。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=40#L37)

### L44 Lift.KummerChart.letterJumps

给定各系数嵌入 $\gamma:O\to\mathbb C_p$ 的跳跃集 $U(\gamma)$，对字母 $i$ 汇总所有满足 $\gamma(\zeta)=\theta(\omega(i))$ 的嵌入，再加入零跳跃。这里 $\omega(i)$ 是字母的 Teichmüller 标签。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=45#L42)

### L50 Lift.KummerChart.universalSide

假定类条件保证 $L$ 在图卡子群上晶体，且其跳跃位于给定的 $U(\gamma)$。取核格 $L$，允许集取上述按字母汇总的集合。取 $C=Z_f^1(L)$ 并赋予平凡作用，扩张参数映射 $\alpha$ 为恒等。晶体余循环模的有限生成性保证 $C$ 可作为格使用，于是每个晶体余循环都由这一侧的常量参数给出。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=52#L47)

### L56 Lift.KummerChart.mem_cupOrthogonal_of_scaledCupBounds

设要与之配对的格类 $Q$ 包含于具有跳跃界 $U$ 的晶体类。对任一 $Y\in Q$、配对 $P$、晶体余循环 $c$，把 $Y$ 与 $L$ 都写成通用侧。若这些配对满足缩放杯积界，则在给定的开嵌入拓扑上，$c$ 与 $p^ex$ 的杯积为连续余边界。这正是要求 $p^e x\in Q^\perp$ 的逐配对条件。 [Lean 源码 · 通用侧到正交模](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=59#L56) · [正交模的定义](/proof/notes?file=src%2FLib%2FPadicHodge%2FHerr%2FGaloisLattices.lean#l72-liftcuporthogonal)

### L69 Lift.KummerChart.few_low_jumps

设图卡无分歧、$p\ge5$，两类跳跃分别落在相反远窗和同一低窗中。假定 $b_i+W+\eta\le(p-3)a$、$6(a+\eta+W)<b_i$、$\eta\ge1$，且距 $0,\pm b_i$ 至多 $6(a+\eta+W)$ 的整数中没有非零 $p$ 倍数。以 $U'$ 约束待估格 $L$，以 $U$ 约束所有测试格，令 $Q^\perp$ 为与测试格的所有配对均给出余边界的正交模。 [Lean 源码 · 假设与两种结论](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=76#L61)

若两类均无 $[-a,0)$ 的跳跃，或 $L$ 的全部允许跳跃在 $[-\eta,0]$，对任意配对的两侧和第三侧应用无分歧余核估计。两侧允许跳跃至多 $(p-3)a$。第三侧跳跃由 $-u-v-1$ 给出，相反远窗保证该上界仍成立。于是三个余核都由 $E^a$ 消去。切点杯积判据取 $\kappa=0$ 和 $d=0$，得到无需缩放的正交性，即 $Z_f^1(L)\subseteq Q^\perp$。 [Lean 源码 · 零缺陷的证明](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=83#L77) · [由余核到杯积消失](/proof/notes?file=src%2FNew%2FLift%2FLongGap.lean#l331-liftkummerchartpairingsidesidepairingscaledcupbounds_of_killscokernel)

一般情形下，设每个嵌入在低窗中至多有 $m$ 个跳跃。若字母 $i$ 接收 $N_i$ 个嵌入，其低跳跃数乘 $f$ 至多 $fN_i m$，总跳跃数乘 $f$ 至多 $fN_i\operatorname{rank}_O L$。将这两个数代入少低跳跃的长度引理，得到一个 $\mathbb Z_p$-子模，它的所有晶体余循环都正交，且余长度至多

$$
11 f\sum_i N_i\big(m(a+1)+(W+1)\operatorname{rank}_O L\big).
$$

不同字母的标签不同，所以嵌入集合两两不交，$\sum_i N_i\le[O:\mathbb Z_p]$，这里右侧表示 $\mathbb Z_p$-秩。 [Lean 源码 · 逐字母应用长度引理](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=99#L88)

目标缺陷是 $D=Z_f^1(L)/(Z_f^1(L)\cap Q^\perp)$。记 $k_O$ 为剩余域。对限制标量，$\operatorname{length}_{\mathbb Z_p}D=[k_O:\mathbb F_p]\operatorname{length}_O D$。同理 $[O:\mathbb Z_p]=[k_O:\mathbb F_p]\operatorname{length}_O(O/pO)$。把这两个等式代入长度界并约去剩余次数，得到

$$
\operatorname{length}_O D
\le 11 f\big(m(a+1)+(W+1)\operatorname{rank}_O L\big)\operatorname{length}_O(O/pO).
$$

[Lean 源码 · 限制标量与换算长度](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=99#L84)

[Lean 源码](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=99#L69)

### L107 Lift.tame_types_exponent

设 $\Gamma\to G_p$ 是满的开嵌入。对惯性元素 $s$，测试格满足温和谓词 $K(s)$，待估格 $L$ 满足 $K(s^{-1})$。两类跳跃在固定符号相反的窗口中。记 $\kappa=r^2(N+1)^2$，并假定

$$
b+6(W+\eta)+\kappa+2<p .
$$

取分歧指标 $e=M=\operatorname{lcm}_{1\le j\le r}(p^j-1)$ 的温和图卡。每个 $j$ 整除 $r!$，故 $M\mid p^{r!}-1$。尺寸条件给 $r<p$，所以 $p\nmid r!$，可用图卡存在定理。又 $M\le\prod_{1\le j\le r}(p^j-1)\le p^{r^2}$。 [Lean 源码 · 图卡的选取](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=117#L101)

两类格的线性惯性作用都在单位元附近平凡，且被 $X^M-1$ 消去。温和惯性作用因此由阶整除 $M$ 的商控制。图卡子群固定 $\varpi$，其中 $\varpi^M=p$，故其惯性落在这个商的核里。潜在晶体格限制到图卡后，惯性作用平凡，因而成为晶体格。原跳跃条件仍可用于各系数嵌入。 [Lean 源码 · 图卡上的晶体性](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=130#L118) · [温和惯性计算](/proof/notes?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean#l254-isplaceovertame_inertia)

在图卡的惯性生成元及其逆元处，两侧各有次数至多 $N$ 的首一消去多项式。对第三侧 $(Y\otimes L)^\vee(1)$，张量后对偶的消去引理给次数至多 $N^2$ 的首一多项式。其来源是在两个多项式商代数的张量积中，对两个根的乘法算子取特征多项式，再通过对偶关系把惯性元素取逆。温和余核判据的成本是 $r^2$ 乘以各消去多项式的次数加一。因为 $r^2(N^2+1)\le\kappa$ 且 $r^2(N+1)\le\kappa$，三个余核均可由 $p^\kappa$ 消去。 [Lean 源码 · 三侧的消去指数](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=139#L131) · [对偶张量的消去多项式](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FPairingDefs.lean#l64-liftexists_iskilledby_tatedual_tensor)

所需的取值半径为 $6(W+\eta)$，其在 $0,\pm b$ 的窗口中，每个整数的绝对值都小于 $p$，所以没有非零 $p$ 倍数。取 $a=0$，小负跳跃条件为空。因图卡温和，$d\le1$。切点杯积判据需要的指数至多 $3(\kappa+48(W+\eta)+4)$，故可统一用 $3\kappa+150(\eta+W+1)$。通用侧将该结论传为所有晶体余循环的正交性。 [Lean 源码 · 最终统一指数](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=139#L132)

[Lean 源码](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=139#L107)
