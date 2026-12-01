# 晶体杯积的余长度界和温和惯性指数

把前面的局部格判据应用到所有晶体余循环，得到 Selmer 长度估计所用的两种结论。无分歧情形控制低跳跃造成的缺陷长度，温和惯性情形用统一的 $p$ 幂消去杯积。 [少低跳跃的提升](/proof/notes?file=src%2FNew%2FLift%2FFewLowJumps.lean) · [温和图卡上的余核界](/proof/notes?file=src%2FNew%2FLift%2FSparseThickLetters.lean#l81-lifttamechartkillscokernel_of_iskilledby)

### L39 Lift.IsTameType

令 $M=\operatorname{lcm}_{1\le j\le r}(p^j-1)$。谓词 $K$ 必须接受 $X^M-1$，并接受某个 $\mathbb Z_p$ 上首一、次数至多 $N$ 的多项式基变换到 $O$ 后的像。第一个条件控制惯性的阶，第二个条件控制余核证明中可能收费的根数。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=40#L37)

### L44 Lift.KummerChart.letterJumps

给定各系数嵌入 $\gamma:O\to\mathbb C_p$ 的跳跃集 $U(\gamma)$，对字母 $i$ 汇总所有满足 $\gamma(\zeta)=\theta(\omega(i))$ 的嵌入，再加入零跳跃。这里 $\omega(i)$ 是字母的 Teichmüller 标签。 [Lean 源码](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=45#L42)

### L50 Lift.KummerChart.universalSide

类条件使 $L$ 在图卡子群上的限制成为晶体，并将跳跃限制在给定的 $U(\gamma)$ 中。以 $L$ 为核格，允许跳跃取按字母汇总的集合。令 $C=Z_f^1(L)$ 并赋予平凡作用，参数映射 $\alpha$ 取恒等。晶体余循环模有限生成，且作为格值函数的子模无挠，因而可用作参数格。恒等映射使每个晶体余循环都由该参数格的元素给出。 [晶体余循环模](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean#l53-cryscocycles) · [Lean 源码](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=52#L47)

### L56 Lift.KummerChart.mem_cupOrthogonal_of_scaledCupBounds

设要与之配对的格类 $Q$ 包含于具有跳跃界 $U$ 的晶体类。对任一 $Y\in Q$、配对 $P$、晶体余循环 $c$，把 $Y$ 与 $L$ 都写成通用侧。若这些配对满足缩放杯积界，则在给定的开嵌入拓扑上，$c$ 与 $p^ex$ 的杯积为连续余边界。这正是要求 $p^e x\in Q^\perp$ 的逐配对条件。 [Lean 源码 · 通用侧到正交模](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=59#L56) · [正交模的定义](/proof/notes?file=src%2FLib%2FPadicHodge%2FHerr%2FGaloisLattices.lean#l72-liftcuporthogonal)

### L69 Lift.KummerChart.few_low_jumps

设图卡无分歧、$p\ge5$，两类跳跃分别落在相反远窗和同一低窗中。假定 $b_i+W+\eta\le(p-3)a$、$6(a+\eta+W)<b_i$、$\eta\ge1$，且距 $0,\pm b_i$ 至多 $6(a+\eta+W)$ 的整数中没有非零 $p$ 倍数。以 $U'$ 约束待估格 $L$，以 $U$ 约束所有测试格，令 $Q^\perp$ 为与测试格的所有配对均给出余边界的正交模。 [Lean 源码 · 假设与两种结论](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=76#L61)

若两类均无 $[-a,0)$ 的跳跃，或 $L$ 的全部允许跳跃都在 $[-\eta,0]$，便对每个配对的两侧和第三侧用无分歧余核判据。两侧允许的跳跃至多 $(p-3)a$。第三侧的跳跃由 $-u-v-1$ 给出，远窗相反使其仍满足同一上界。因此三个余核都由 $E^a$ 消去。因无分歧，不同指数 $d=0$。切点杯积判据还可取 $\kappa=0$，从而无需乘上额外的素数幂，得到 $Z_f^1(L)\subseteq Q^\perp$。 [无分歧图卡的余核判据](/proof/notes?file=src%2FNew%2FLift%2FCokernelKillers.lean#l192-liftkummerchartpairingsidekillscokernel_of_isunramified) · [Lean 源码 · 零缺陷的证明](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=83#L77) · [由余核到杯积消失](/proof/notes?file=src%2FNew%2FLift%2FLongGap.lean#l331-liftkummerchartpairingsidesidepairingscaledcupbounds_of_killscokernel)

一般情形下，设每个嵌入在低窗中至多有 $m$ 个跳跃。若字母 $i$ 接收 $N_i$ 个嵌入，其低跳跃数乘 $f$ 至多 $fN_i m$，总跳跃数乘 $f$ 至多 $fN_i\operatorname{rank}_O L$。将这两个数代入少低跳跃的长度引理，得到一个 $\mathbb Z_p$-子模，它的所有晶体余循环都正交，且余长度至多

$$
11 f\sum_i N_i\big(m(a+1)+(W+1)\operatorname{rank}_O L\big).
$$

不同字母的 Teichmüller 标签互异，对应的嵌入集合两两不交。因此 $\sum_i N_i\le[O:\mathbb Z_p]$，右侧为 $O$ 的 $\mathbb Z_p$-秩。 [少低跳跃的长度引理](/proof/notes?file=src%2FNew%2FLift%2FFewLowJumps.lean#l148-liftkummerchartpairingsideexists_scaledcupbounds_few_low_jumps) · [Lean 源码 · 逐字母应用长度引理](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=99#L88)

目标缺陷是 $D=Z_f^1(L)/(Z_f^1(L)\cap Q^\perp)$。记 $k_O$ 为剩余域。对限制标量，$\operatorname{length}_{\mathbb Z_p}D=[k_O:\mathbb F_p]\operatorname{length}_O D$。同理 $[O:\mathbb Z_p]=[k_O:\mathbb F_p]\operatorname{length}_O(O/pO)$。把这两个等式代入长度界并约去剩余次数，得到

$$
\operatorname{length}_O D
\le 11 f\big(m(a+1)+(W+1)\operatorname{rank}_O L\big)\operatorname{length}_O(O/pO).
$$

[Lean 源码 · 限制标量与换算长度](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=99#L84)

[Lean 源码](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=99#L69)

### L107 Lift.tame_types_exponent

设 $\Gamma\to G_p$ 为满的开嵌入，因而是拓扑群同构。对惯性元素 $s$，测试格的线性惯性作用由满足温和谓词 $K(s)$ 的多项式消去，待估格 $L$ 则用 $K(s^{-1})$。两类跳跃的远窗符号相反。记 $\kappa=r^2(N+1)^2$，并假定

$$
b+6(W+\eta)+\kappa+2<p .
$$

构造分歧指标 $e=M=\operatorname{lcm}_{1\le j\le r}(p^j-1)$ 的温和图卡。每个 $j$ 整除 $r!$，所以 $M\mid p^{r!}-1$。尺寸条件推出 $r<p$，故 $p\nmid r!$，从而满足图卡存在定理。乘积中至多有 $r$ 项，每项不超过 $p^r$，故 $M\le\prod_{1\le j\le r}(p^j-1)\le p^{r^2}$。 [温和图卡的存在定理](/proof/notes?file=src%2FNew%2FLift%2FSparseThickLetters.lean#l124-liftexists_tamechart) · [Lean 源码 · 图卡的选取](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=117#L101)

两类格在周期模上的线性惯性作用都在单位元附近平凡，且满足 $X^M-1$。因而惯性像有限，且阶与素数 $p$ 互素，所以经温和惯性分解。温和惯性为前循环群，于是该有限像为循环群且阶整除 $M$。图卡子群固定满足 $\varpi^M=p$ 的 $\varpi$。在惯性上固定该根的子群是温和惯性的指数 $M$ 子群的原像，故它在线性惯性作用的核中。限制到图卡子群后，潜在晶体格的线性惯性作用平凡，因而成为晶体格，原跳跃界仍可沿各系数嵌入使用。 [Lean 源码 · 图卡上的晶体性](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=130#L118) · [温和惯性计算](/proof/notes?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean#l254-isplaceovertame_inertia)

在图卡的惯性生成元及其逆元处，两侧各有次数至多 $N$ 的首一消去多项式。对第三侧 $(Y\otimes L)^\vee(1)$，张量后对偶的消去引理给次数至多 $N^2$ 的首一多项式。其来源是在两个多项式商代数的张量积中，对两个根的乘法算子取特征多项式，再通过对偶关系把惯性元素取逆。温和余核判据的成本是 $r^2$ 乘以各消去多项式的次数加一。因为 $r^2(N^2+1)\le\kappa$ 且 $r^2(N+1)\le\kappa$，三个余核均可由 $p^\kappa$ 消去。 [Lean 源码 · 三侧的消去指数](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=139#L131) · [对偶张量的消去多项式](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FPairingDefs.lean#l64-liftexists_iskilledby_tatedual_tensor)

所需窗口半径为 $6(W+\eta)$。以 $0,\pm b$ 为中心的窗口内，每个整数的绝对值都小于 $p$，所以没有非零 $p$ 倍数。取 $a=0$，小负跳跃条件自动成立。图卡温和，故其不同指数 $d\le1$。切点杯积判据所需指数至多 $3(\kappa+48(W+\eta)+4)$，可以统一取 $3\kappa+150(\eta+W+1)$。由通用侧的正交性判据，所有晶体余循环乘该指数的素数幂后都属于正交模。 [Lean 源码 · 最终统一指数](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=139#L132)

[Lean 源码](/?file=src%2FNew%2FLift%2FExponentTheorems.lean&view=source&end=139#L107)
