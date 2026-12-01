# 由周期格提升点推出杯积消失

记 $\sigma$ 为字母上的 Frobenius，$\delta=z\tau$，$E_a=\varphi^a(E)$。先把余核消去元转成可控制各 Hodge 深度的提升点，再沿 $\sigma$ 的轨道拼接两侧的提升。末节用跨越多层的系数提取构造所需的深提升点。 [余核消去元](/proof/notes?file=src%2FNew%2FLift%2FCokernelKillers.lean) · [从安全配对到杯积消失](/proof/notes?file=src%2FNew%2FLift%2FCupProductBound.lean#l83-liftpairingscaledcupboundsof_issafe)

### L25 Lift.KummerChart.tateLattice

取 $O(1)$，群通过圆分特征 $\chi$ 作用。按这里的跳跃符号，每个字母的允许集均为 $\{-1\}$。 [Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=27#L23)

### L37 Lift.KummerChart.PairingSide.stepBack_zero

沿 $\sigma^{-1}$ 退零步是恒等，故 $i_{-0}=i$。 [Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=37#L37)

### L40 Lift.KummerChart.PairingSide.inclKer

核格嵌入扩张格的映射为 $y\mapsto(y,0)$。因 $\alpha(0)=0$，扩张作用在这些向量上就是原作用，所以嵌入等变。 [Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=40#L39)

### L44 Lift.KummerChart.PairingSide.projTrivLoc

把环境模上的商映射 $q:W\otimes\widetilde Y\to W\otimes C$ 限制到扩张的局部 Kisin 格，视为 $\mathbb Z_p$-线性映射。 [Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=45#L42)

### L50 Lift.KummerChart.PairingSide.deepElements

给定字母 $i$ 和深度 $d$，取局部格中所有满足下列条件的 $x$：商像属于常量映射 $c\mapsto y_i(c)$ 的像，且每个 $gx-x$ 都满足字母 $i$ 的指数 $d$。两条件各是子模的原像。 [Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=51#L47)

### L55 Lift.KummerChart.PairingSide.kerWithExponents

在带字母 $i$、指数 $o$ 的周期格中取商映射的核，即所有保持这些指数且投到零的向量。 [Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=56#L53)

### L61 Lift.KummerChart.PairingSide.Reaches

称加性算子 $A$ 的成本为 $e$，若对任意字母、深度和相应深提升点 $x$，$Ax-p^e x$ 在局部格中、投到零，且满足该深度的指数。这样 $A$ 在商中只乘 $p^e$，其扰动不会降低已达到的深度。 [Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=62#L58)

### L65 Lift.KummerChart.PairingSide.SidePairing

两侧数据之间的配对以它们的核格 $Y,Y'$ 为输入，使用带整形式、第三侧晶体类和模 $p^m$ 配对的数据。 [Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=65#L64)

### L69 Lift.KummerChart.PairingSide.pointsOver

提升点集合由局部格中满足 $q(x)=p^e y_i(c)$ 的向量组成。它自身满足指数 $o$，而所有差 $gx-x$ 满足指数 $d$。这分别约束点和其 Galois 差。 [Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=70#L67)

### L75 Lift.KummerChart.PairingSide.HasDeepPoint

设 $o,o'$ 为两侧的点指数，$z$ 为第三侧的指数。要求存在深度 $d$ 的提升点和一个仍是切点的前驱 $i_{-r}$，且对每个 $a,u,v$ 有

$$
z_i(a,-u-v-1)+d(a,u)+\min(-v,o'_i(a,v))>0.
$$

若当前侧在此切点负责提供较深的点，还要求 $o_i\ge\operatorname{std}_l$，以及下式成立，其中 $\operatorname{sh}_r$ 表示补 $r$ 个零层的 Frobenius 移位。

$$
(\operatorname{sh}_r z_{i_{-r}})(a,-u-v-1)+d(a,u)
+\min\bigl(o'_i(a,v),(\operatorname{sh}_l o'_{i_{-l}})(a,v)\bigr)>0.
$$

这个最小值同时适用于另一侧在当前切点的点及从前一切点传来的点。 [Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=79#L72)

### L88 Lift.KummerChart.PairingSide.wittFst_inclKer

纯张量 $r\otimes y$ 嵌入后成为 $r\otimes(y,0)$，第一投影还原原向量，第二投影为零。两等式对加法封闭，因此对任意环境向量成立。 [Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=89#L88)

### L91 Lift.KummerChart.PairingSide.isSafe_sum

两侧的向量都按字母分解。若 $i\ne j$，$O$-双线性使作用在两输入上的 $\zeta$ 给出相同的配对值，而两个输入上该作用分别等于 $\omega(i)$ 和 $\omega(j)$。两标签之差是单位，故交叉配对为零。整和的缩放配对就等于同字母项的和，每一项都在小量子模内。 [Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=100#L91)

### L105 Lift.KummerChart.PairingSide.exists_extend_form

设 $\mu$ 是核格等变形式，且 $\mu(1\otimes Y)\subseteq W_0$。对 $C$ 的每个 $\mathbb Z_p$ 基向量 $c$，晶体余循环 $\alpha(c)$ 可在晶体周期环上写成 $gv_c-v_c$。将 $\mu$ 延拓为周期线性形式 $\Lambda$，于是 $g\Lambda(v_c)-\Lambda(v_c)=\mu(1\otimes\alpha(c)(g))\in W_0$。固定点引理给固定域常量 $a_c$，使 $\Lambda(v_c)-a_c\in W_0$。在扩张格的生成元 $(y,c)$ 上取值 $\mu(1\otimes y)+\Lambda(v_c)-a_c$，按 $C$ 的基线性延拓。第二项的 Galois 差补偿扩张作用中的余循环，因此该形式等变，同时整格取值都在 $W_0$。 [Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=120#L102)

### L122 Lift.KummerChart.PairingSide.Reaches.mem_of_stable

设子模 $Q$ 包含相应指数下的核，且 $x\in Q$ 是深提升点。则 $p^e x\in Q$，成本条件给 $Ax-p^e x\in Q$，相加得 $Ax\in Q$。 [Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=124#L122)

### L126 Lift.KummerChart.PairingSide.kerWithExponents_le_deepElements

指数核中的局部点在商里是零常量。Galois 差保持点的原指数，所以该点也属于对应的深提升子模。 [Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=127#L126)

### L132 Lift.KummerChart.PairingSide.exists_inclKer_eq_of_projTriv_eq_zero

设 $w$ 属于扩张格的指数核。张量后的核仍是第一分量，故 $w$ 唯一来自核格的向量 $y$。字母投影与嵌入交换，故 $y$ 也在字母 $i$。用同一分母将 $w$ 送进未局部化的周期格，再取第一投影，得到相应的整格条件。核格的每个等变形式都能延拓到扩张，因此正次 Frobenius 的取值整性也从 $w$ 传给 $y$。于是 $y$ 属于核格的局部周期模。 [Lean 源码 · 核与局部周期模](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=144#L129)

对字母 $i_{-a}$ 上的 $u$ 型形式，先与字母投影复合，再用值域 $F^{-u}$ 的延拓引理。这样延拓到扩张后仍为 $u$ 型，故其在 $w$ 上的指数约束就是原形式在 $y$ 上的约束。若 $w$ 还在局部 Kisin 格内，回缩与嵌入交换且固定 $w$。因嵌入单射，$y$ 等于自身的回缩，所以 $y$ 也在局部 Kisin 格。 [Lean 源码 · 指数和局部值域](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=148#L139)

[Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=148#L132)

### L153 Lift.KummerChart.PairingSide.pointsOver_nonempty_of_killsCokernel

由 $p^\kappa E^s\in J_{0,i}(0)$，可在局部 Kisin 格的零层标准指数中提升 $p^\kappa E^s y_i(c)$。除以 $E^s$ 保留局部格，商像变成 $p^\kappa y_i(c)$。只在 $E$ 处将指数从 $-u$ 降到 $-u-s$，而 Galois 差也满足这一指数族。 [Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=159#L150)

### L165 Lift.KummerChart.PairingSide.exists_reaches_deep

给定有限步集 $I$，其中 $(a,n)$ 表示把第 $a$ 层深度从 $n$ 提高到 $n+1$。单步算子先在环境模上取 $p^{\operatorname{cost}(a,n)}x+\upsilon\sum_j(g_j-1)x/\delta$，再用坐标回缩送回局部格。每个差在商中为零，并保持已有指数。回缩与商投影交换，因此这个单步算子有指定成本。 [Lean 源码 · 单步算子](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=176#L161) · [深度加一](/proof/notes?file=src%2FNew%2FLift%2FHodgeExpansion.lean#l54-liftkummerchartjumplatticeexists_reaches_depth_succ)

按深度 $n$ 递增处理有限步集。取一个最大深度的步 $(a,n)$，把目标中第 $a$ 层等于 $n+1$ 的项暂降到 $n$，先用余下的步得到这个较弱目标。对还须升一级的取值，差分条件和固定点引理给出模 $F^n$ 的固定域常量。单步算子使该取值与新固定域常量同余到 $F^{n+1}$，回缩保留此同余，所以所有 Galois 差都达到新深度。其余项由单步算子的成本条件保持。复合算子在商中的乘子相乘，故总成本为 $\sum_{(a,n)\in I}(v_p(n)+d+3a)$。 [Lean 源码 · 步集归纳和成本相加](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=191#L177)

[Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=191#L165)

### L197 Lift.KummerChart.PairingSide.pointsOver_nonempty_of_costs

设原点提升 $p^e y_i(c)$，现要提升 $p^{e'}y_i(c)$。先乘 $p^{e'-e-\operatorname{cost}(I)}$，再施加合成算子 $A$。成本条件给出所需商像并保持原点指数，步集条件给出新的差分深度。最后用改进指数引理，将点自身的指数提高到由原指数和新差分深度共同保证的值。 [Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=206#L193)

### L208 Lift.KummerChart.PairingSide.smul_sub_mem_kerWithExponents

提升点 $x$ 的商是固定常量，所以 $gx-x$ 投到零。因 $x$ 属于局部格，$gx-x$ 可除以 $\delta$ 而留在周期模。$\delta$ 在每个 $E_a$ 处为 Hodge 滤过单位，故已有的差分指数在除后仍成立。 [Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=211#L208)

### L213 Lift.KummerChart.PairingSide.sub_mem_kerWithExponents_of_pointsOver

两点提升同一 $p^e y_i(c)$，故其差投到零。两点均满足自身指数的逐项最小值，滤过对减法封闭，所以差带这个最小指数。 [Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=216#L213)

### L218 Lift.KummerChart.PairingSide.phi_pow_smul_mem_pointsOver

将字母 $i_{-l}$ 处的提升点乘 $\varphi^l$。商像变成字母 $i$ 的同一常量，点指数移位并在前 $l$ 层补 $0$。对于差分，先把 $(g-1)x$ 除以 $\delta$，再作用 $\varphi^l$，最后乘回 $\varphi^l(\delta)$。当 $a<l$ 时 $E_a\mid\varphi^l(\tau)$，所以补入的零层深度至少再升一级。在 $a\ge l$ 处保留移位后的原深度。因此差分指数在前 $l$ 层补 $1$。 [Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=227#L218)

### L229 Lift.KummerChart.PairingSide.wittPairing_constantAt_and_thirdPairing

将第三侧平凡商中的字母常量 $y_i(1)$ 与 $w$ 作标量乘法，结果是 $w$ 的字母 $i$ 投影。第三侧整配对在纯张量上取 $(\lambda,o)$ 与 $w\otimes y$ 的值 $(p^m\lambda+o\psi)(w\otimes y)$。施加 $O\to\mathbb Z_p$ 并模 $p^m$，第一项消失，第二项正是以商像 $o$ 缩放后的 $P$ 配对。两恒等式由纯张量延拓。 [Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=237#L229) · [第三侧的整配对](/proof/notes?file=src%2FLib%2FPadicHodge%2FHerr%2FGaloisLattices.lean#l81-liftpairingthirdpairing "从这组定义或引理的第一条中文小节开始")

### L244 Lift.KummerChart.PairingSide.SidePairing.isSafe_of_exponents

设 $w,y$ 处于两侧指数核，带指数 $o,o'$。取第三侧在 $i_{-l}$ 的提升点，商像为 $p^\kappa$ 倍常量，并经 $\varphi^l$ 平移到 $i$。记平移后的指数为 $Z_a(t)$，它对 $t$ 反单调。设对每个允许的 $u,u'$ 都有 $o(a,u)+o'(a,u')+Z_a(-u-u'-1)>0$。在张量格的型 $v$ 上取指数 $1-Z_a(-v-1)$。若 $u+u'\le v$，反单调性给

$$
1-Z_a(-v-1)\le 1-Z_a(-u-u'-1)\le o(a,u)+o'(a,u').
$$

指数相加引理给出张量点的该指数。再用第三侧整配对，目标是跳跃为 $-1$ 的 Tate 格。凡 $t+v\le-1$，都有 $Z_a(t)+1-Z_a(-v-1)\ge1$，所以整配对值满足零层标准指数 $1$。 [Lean 源码 · 两次指数相加](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=259#L239)

乘 $\tau$ 后该值属于 Tate 整周期格，再乘 $z$ 则进入小量子模，因为 $z$ 是正赋值倾斜元素的 Teichmüller 提升。用第三侧配对的模 $p^m$ 恒等式识别所得为 $p^\kappa\delta$ 倍的原配对值。由双线性，$\delta$ 放在任一输入上都得到安全配对。 [Lean 源码 · 整性和小量](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=256#L248)

### L265 Lift.KummerChart.PairingSide.SidePairing.isSafe_smul_sub

若 $x$ 是第一侧提升点，$(g-1)x/\delta$ 属于第一侧指数核。若 $y$ 属于第二侧指数核，$gy$ 也属于同一指数核，因为群作用保持指数及零商像。对这两个核向量应用上一命题，再把 $\delta$ 乘回第一侧，得到 $((g-1)x,gy)$ 安全。 [Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=267#L262)

### L273 Lift.KummerChart.PairingSide.SidePairing.scaledCupBounds_of_points_at_cuts

设 $\ell_i$ 是从 $i$ 退回前一切点的最小正步数。对谓词 $R$，令 $d_R(i)=0$ 当 $i$ 是切点且满足 $R$，否则取 $\ell_i$。从指定切点把局部点传到字母 $i$，再相加

$$
U_R(x)=\sum_i\varphi^{d_R(i)}x_{i_{-d_R(i)}}.
$$

记 $X=U_\top(x)$、$X'=U_\top(x')$、$W=U_Q(x)$，其中 $Q$ 指第一侧负责提供深点的切点。每项的商像是本字母的缩放常量，字母投影加起来为恒等，因此 $X,W,X'$ 分别提升全局的 $p^e(1\otimes c),p^e(1\otimes c),p^{e'}(1\otimes c')$。最近切点关系给 $d_\bot(i)=d_\top(\sigma^{-1}i)+1$，换索引后得 $\varphi U_\top=U_\bot$。 [Lean 源码 · 构造三个全局点](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=296#L269)

由字母正交，只需在每个字母验证四个安全条件。点差带两点指数的最小值，Galois 差可除以 $\delta$，再用指数和为正的判据。对移位新添的层，Galois 差指数为 $1$ 而点指数为 $0$。其余层沿用源切点的指数和条件。四项的依赖如下。 [Lean 源码 · 逐字母应用安全性](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=306#L297)

1. $((g-1)X,g(h-1)X')$ 使用两侧同一源切点的第一条指数不等式。
2. $(W-X,(g-1)X')$ 只在第二侧负责的切点可能非零。用第二侧的较强不等式，它专门控制第一侧当前点与传来点的指数最小值。
3. $((g-1)W,g(\varphi X'-X'))$ 只在切点可能非零。第一侧负责时，用它的较强不等式。第二侧负责时，它的当前点满足 $\operatorname{std}_{\ell_i}$，于是与传来点取最小值仍满足前一切点第一条不等式所需的下界。
4. $(\varphi X-W,(g-1)\varphi X')$ 只在第一侧负责的切点可能非零。此处第一侧当前点满足 $\operatorname{std}_{\ell_i}$，故在前一切点应用第二侧的第一条不等式即可。

各字母安全后，重新相加并应用修正余链引理，得到所有 $E\ge e+e'+\kappa$ 的缩放杯积均为余边界。 [Lean 源码 · 切点上的四种比较](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=309#L297) · [修正余链的证明](/proof/notes?file=src%2FNew%2FLift%2FCupProductBound.lean#l83-liftpairingscaledcupboundsof_issafe)

[Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=309#L273)

### L317 Lift.KummerChart.PairingSide.pointsOver_nonempty_of_noMultipleNear

若所有需增加的步均在 $E$ 处且深度属于距 $0,\pm b$ 至多 $n$ 的窗口，则可取这些窗口作为步集的上界。窗口中无非零 $p$ 倍数，使每一步成本为 $d$。源码用两个双窗口各至多 $4n+2$ 项，得到总成本至多 $(8n+4)d$。因此将商像从 $p^\kappa y_i(c)$ 缩放到 $p^{\kappa+(8n+4)d}y_i(c)$，便有目标差分深度和相应改进后的点指数。 [Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=323#L314)

### L331 Lift.KummerChart.PairingSide.SidePairing.scaledCupBounds_of_killsCokernel

设三侧的余核都被 $p^\kappa E^a$ 消去，两侧远窗符号相反，且半径 $6(a+\eta+W)$ 的窗口没有非零 $p$ 倍数。从余核判据的提升出发，记 $q=2a+\eta$。将两侧在 $E$ 的差分指数从 $-a-u$ 提高到 $q-u$，其余层保持 $-u$。因 $u$ 在指定跳跃窗口内，需增加的深度全落在上述整数窗口中。这样每侧成本至多 $\kappa+(48(a+\eta+W)+4)d$，第三侧用原提升，其在 $E$ 的指数为 $-a-u$，在高层为 $-u$。 [Lean 源码 · 选提升深度](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=348#L325)

若两侧均无 $[-a,0)$ 的跳跃，改进后的点指数在 $E$ 至少为 $-u$。当 $u<-a$，原指数已为正，可直接得到新深度 $q-u$。当 $u\ge0$，$\min(0,q-u)\ge-u$。取所有字母为切点，远窗为负的一侧提供深点。它在 $E$ 的点指数至少为 $0$，另一侧负跳跃只可能低至 $-\eta$。因此在 $E$，第一条指数和至少 $q-a+1$，涉及两点指数的最小值时至多再损失 $\eta$，仍为正。在高层，第三侧的指数 $u+v+1$ 与两侧的 $-u,-v$ 相加有余量 $1$。 [Lean 源码 · 无小负跳跃的情形](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=350#L337)

若图卡无分歧、$p\ge5$、$\eta\ge1$ 且第二侧跳跃全在 $[-\eta,0]$，先用该侧的零余核界构造前一字母的深点，再作一次 Frobenius 平移。在 $E$ 处补出的深度为 $1$，继续提高到 $q-v$。在 $E_1$ 处保留传来的深度 $q-v$。这些差分在无分歧窗口中的成本为零，第二侧始终可作深点一侧。若第一侧远窗为正，第一侧负跳跃至少为 $-\eta$，故用当前切点的第三侧点，指数和在低层仍至少有 $q-a-\eta+1$。若第一侧远窗为负，取前一切点的第三侧点并平移。它在 $E$ 的指数为零，第一侧在 $E$ 的点指数非负，所以这一层的和至少为 $q-v>0$。在 $E_1$ 使用第二侧保留的 $q-v$，其增量吸收第三侧从前一切点传来的 $a$ 和低窗的损失。更高层仍有余量 $1$。两种情形都满足切点判据，故当 $H\ge3(\kappa+(48(a+\eta+W)+4)d)$ 时，$p^H$ 倍杯积为余边界。 [Lean 源码 · 无分歧例外与结论](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=350#L341)

[Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=350#L331)

### L359 Lift.KummerChart.JumpLattice.raiseExponent

把指数族 $o$ 的单项 $(a,u)$ 加 $1$，保留所有其他项。 [Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=359#L358)

[Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=361#L359)

### L366 Lift.KummerChart.JumpLattice.exists_comb_of_jumpMultiplicity_le

设图卡无分歧，型 $u$ 的重数至多为 $n$，且所有更低允许型 $v<u$ 在第 $b$ 层的指数严格大于 $o(b,u)$。取 $fn+1$ 个同字母、同指数的局部点 $x_l$。型 $u$ 的等变形式模较低型，由至多 $n$ 个形式 $\nu_j$ 张成。把各 $V_b(\nu_j,x_l)$ 除以 $t^{o(b,u)}$ 后取剩余项，得到一个按 $l,j$ 排列的矩阵。低型对这一剩余项无贡献。 [Lean 源码 · 取首项矩阵](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=376#L362) · [型空间的重数界](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean#l157-liftkummerchartjumplatticeexists_span_formsoftype_mod_pred)

在矩阵列张成的空间选 Auerbach 坐标基，使每一行的首项是至多 $n$ 个选中行的整系数组合。把系数抬到 Witt 环，补上 $\varphi^b$ 以匹配第 $b$ 层取值，再用坐标回缩。这样可把每个 $x_l$ 写成余项（指定指数已加一）加上若干选中点的组合。对组合的每个图卡系数作无分歧的 $E$ 展开 $w_{lj}+Ey_{lj}$，其中 $w_{lj}\in W(\mathbb F_{p^f})$。含 $E$ 的项在 $E$ 处全体指数加一。 [Lean 源码 · 整系数插值与回缩](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=382#L375) · [Lean 源码 · 首项消除](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=404#L393)

剩余的系数行 $(w_{lj})_j$ 处于 $\mathbb Z_p$-秩至多 $fn$ 的模中。$fn+1$ 行有整线性关系，除以一个赋值最小的非零系数，可令其中一个系数为 $1$。用此关系组合 $x_l$，所有 Witt 常系数项抵消，结果落入两个提升指数子模的和。 [Lean 源码 · 归一化线性关系](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=396#L383)

[Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=404#L366)

### L417 Lift.KummerChart.JumpLattice.shiftedStd

在第 $l$ 层标准指数的基础上，仅在 $E$ 处加上依赖于跳跃 $u$ 的 $o(u)$。 [Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=417#L415)

### L421 Lift.KummerChart.JumpLattice.constantsModE

在字母 $i$ 的第 $l$ 层标准局部格中，取所有 Galois 差在 $E$ 处多满足 $A$ 层深度的点，高处仍用标准指数。局部格和差分条件的交是 $\mathbb Z_p$-子模。 [Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=422#L419)

### L430 Lift.KummerChart.JumpLattice.coeff_mem_constantsModE

设 $l>0$，图卡系数可分解为 $s=w(s)+Et(s)$，$w(s)\in W(\mathbb F_{p^f})$。设 $v_j,c$ 属于上述差分深度为 $A$ 的模，而

$$
\sum_j s_j v_j-f(E)c
$$

在 $E$ 处具有附加指数 $o(u)\le A$。将它拆为常项 $D_0=\sum_j w(s_j)v_j-f_0 c$ 加上 $E$ 倍的移位表达式。因 $l>0$，后者在 $E$ 处至少有深度 $1$，故 $D_0$ 至少有深度 $\min(1,o(u))$。Witt 常系数被图卡群固定，所以 $D_0$ 仍在标准局部格内，且差分深度为 $A$。若 $o(u)>0$，改进指数引理把常项的点深度提升到 $A$。其余情形由标准局部格条件保留深度 $0$。 [Lean 源码 · 提取常项](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=445#L426)

由于 $o(u)\le A$，可先减去 $D_0$，再除以 $E$，余式的附加指数为 $o(u)-1$。这把 $s_j$ 改为 $t(s_j)$，把 $f$ 变成去掉常项后除以 $X$ 的多项式。归纳 $n$ 次得到差分深度仍为 $A$ 的

$$
D_n=\sum_j w(t^{\,n}(s_j))v_j-f_n c.
$$

它在 $E$ 处的点指数，在 $o(u)>n$ 时至少为 $A$，其余至少为 $0$。 [Lean 源码 · 除以 $E$ 的归纳](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=448#L434)

[Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=448#L430)

### L453 Lift.KummerChart.JumpLattice.letterProj_mem_constantsModE

设 $l>0$，$x\in\varphi^l M$ 是值域中的点，且所有等变形式的 Galois 差在 $E$ 处具有深度 $A$。字母投影把它送入该字母的第 $l$ 层局部格。因为形式与投影的复合仍等变，投影后在 $E$ 处继承深度 $A$。其他层的差分由标准指数的稳定性提供。 [Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=458#L450)

### L463 Lift.KummerChart.PairingSide.pointsOver_nonempty_of_long_gap

设图卡无分歧，$l>0$，$E^s$ 消去当前字母的余核，$p^\kappa$ 消去前第 $l$ 个字母的余核。当前字母及两者之间各字母的允许跳跃至多为 $g$。先取提升 $y$，其在 $E$ 处带指数 $-u-s$，其他层指数为 $-u$。令

$$
f(T)=T^s\prod_{j=0}^{l-1}\big((T-p)^{p^j}+p\big)^g,\qquad
N=s+g\sum_{j=0}^{l-1}p^j.
$$

由于 $E=z+p$，有 $f(E)=E^s\prod_{j<l}E_j^g$。$f$ 是首一的 $N$ 次多项式。乘 $f(E)$ 后，$y$ 的前 $l$ 层指数变为 $g-u\ge0$，高层保留 $-u$，所以得到 $\varphi^l M$ 中的点。 [Lean 源码 · 构造跨层多项式](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=476#L460)

假设 $N<A$、$3e\le p^l$、$eA\le p^l\delta_0$。框架定理给出 $p^{4\delta_0}f(E)y=\sum_j s_j v_j$，其中 $v_j$ 的差分在 $E$ 处有深度 $A$。投影到当前字母后，对上式取第 $N$ 个 $E$ 系数。由系数引理，得到点 $d=\sum_j w(t^{\,N}(s_j))v_j$。当 $g-u>N$ 时，它在 $E$ 处的点指数至少为 $A$。否则指数至少为 $0$，而 $-u-N\le-g\le0$。两种情形都给出指数至少为 $\min(A,-u-N)$，并保留 $A$ 的差分深度。 [Lean 源码 · 框架定理与系数提取](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=482#L475)

同样对等式的商像取第 $N$ 个系数。$f$ 首一，故 $q(d)-p^{4\delta_0}y_i(c)$ 在 $E$ 处有深度 $A$。除以 $E^A$ 得平凡商的第 $l$ 层标准点。由前一端的余核消去元和 Frobenius 移位，找同层提升 $v$，使

$$
q(v)=p^\kappa E^{-A}\big(q(d)-p^{4\delta_0}y_i(c)\big).
$$

于是 $p^\kappa d-E^A v$ 的商像恰为 $p^{\kappa+4\delta_0}y_i(c)$。校正项 $E^A v$ 自身及其差分在 $E$ 至少深 $A$，所以保留所需的点指数、差分深度和高层标准指数。 [Lean 源码 · 修正提升的商像](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=496#L483)

[Lean 源码](/?file=src%2FNew%2FLift%2FLongGap.lean&view=source&end=496#L463)
