# 低跳跃少时的余长度界

固定无分歧的 Kummer 图卡。记 $n_i$、$r_i$ 分别为字母 $i$ 上低窗中的跳跃数和全部跳跃数乘以剩余度 $f$ 后的上界。长度估计逐层逐跳跃地加深周期点，并按实际跳跃重数计费。 [逐个加深的算子](/proof/notes?file=src%2FNew%2FLift%2FLongGap.lean#l165-liftkummerchartpairingsideexists_reaches_deep)

### L20 Lift.KummerChart.PairingSide.deepConstants

记 $C_i(t,c)$ 为可由局部点提升的字母常量像。这些点自身在 $E$ 处满足指数 $t-u$、其余层满足 $-u$，而 Galois 差满足指数族 $c$。对同时满足两项条件的局部子模取商映射的像，便得到 $C_i(t,c)$。 [Lean 源码](/?file=src%2FNew%2FLift%2FFewLowJumps.lean&view=source&end=21#L18)

### L35 Lift.KummerChart.PairingSide.relLength_deepConstants_le

设只需在第 $a$ 层提高深度，且新深度在这一层对跳跃反单调。原深度至少为 $-u$。设每个跳跃的总成本至多 $A$，低窗跳跃额外允许 $B$。把每项成本乘 $f$ 倍跳跃重数后求和，全部跳跃和低窗分别给 $A r_{i_{-a}}$ 和 $B n_{i_{-a}}$。所以只须证明单步 $(a,u,n)$ 的余长度至多

$$
\operatorname{cost}(a,n)\, f\operatorname{mult}_{i_{-a}}(u).
$$

按需加深的项归纳，每次取最小的仍须加深的 $u$。所有 $v<u$ 已满足反单调的目标，故它们的原深度严格大于此步的 $n=c(a,u)$。这使跳跃重数引理可以检测该步的首项。 [Lean 源码 · 分摊成本和决定步进顺序](/?file=src%2FNew%2FLift%2FFewLowJumps.lean&view=source&end=54#L31)

在标准指数的局部点里比较旧深度与新深度，并在分母中加入旧深度的核。单步算子保持标准指数，且把 $x$ 送到新深度，商上作用为 $p^{\operatorname{cost}(a,n)}$。这给余长度引理所要求的消去指数。它还有一个生成元数条件：对 $f\operatorname{mult}(u)+1$ 个旧点 $x_j$，若各 $p x_j$ 都等于新点加旧核向量，则须找到一个系数为 $1$ 的关系，使组合落入新点加旧核。 [Lean 源码 · 消去指数](/?file=src%2FNew%2FLift%2FFewLowJumps.lean&view=source&end=59#L52) · [相对长度引理](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean#l194-liftrellength_le_of_relations)

把 $p x_j$ 与对应新点之差拉回核格，应用跳跃重数引理。得到一组系数 $b_j$，其中一个为 $1$，其核向量组合是 $w$ 加一个满足新深度的向量，且 $w$ 在 $E$ 处整体多一层深度。令 $T=\sum_j b_j x_j$，则 $pT-w$ 已满足新深度。 [Lean 源码 · 由跳跃重数给出关系](/?file=src%2FNew%2FLift%2FFewLowJumps.lean&view=source&end=73#L60)

在 $E$ 处的开区间 $(c(0,v),c(0,v)+p^a)$ 没有 $p$ 的倍数，所以可以用零成本算子 $D$ 把 $w$ 加深到 $E^{p^a}w_0$，其中 $w_0$ 满足旧指数。点自身也获得这个深度：若区间跨过零，便会包含被排除的倍数 $0$。无分歧时 $E^{p^a}=E_a+p r$，故

$$
p\big(D(T)-r w_0\big)=D(pT-w)+E_a w_0 .
$$

右边满足新深度。$p$ 是每个 Hodge 层的滤过单位，因此可消去它。又 $D(T)-r w_0$ 和 $T$ 的差是旧核向量，故 $T$ 满足余长度引理的关系条件。于是单步的长度至多成本乘重数。全部步相加即得 $A r_{i_{-a}}+B n_{i_{-a}}$。 [Lean 源码 · 转移 $E$ 的深度到 $E_a$](/?file=src%2FNew%2FLift%2FFewLowJumps.lean&view=source&end=94#L74)

[Lean 源码](/?file=src%2FNew%2FLift%2FFewLowJumps.lean&view=source&end=94#L35)

### L101 Lift.KummerChart.PairingSide.exists_relLength_deepConstants_le

设 $p\ge5$，低窗为 $[-\eta,\eta]$、远窗为 $\epsilon_i[b_i,b_i+W]$。假定 $b_i+W+\eta\le(p-3)a$、$b_i>6(a+\eta+W)$，且后一个半径内距 $0,\pm b_i$ 最近的窗口没有非零 $p$ 倍数。先在 $E$ 处选差分深度 $2a+\eta-u$。无分歧的余核估计给 $p^sE^{a-s}$ 的提升，窗口内加深的成本为零，因此可构造有这个差分深度的点。令点本身在 $E$ 的指数从 $-\eta-u$ 逐步增到 $-u$。起点可取 $s=0$，每一步的商由 $p^a$ 消去。跃过阈值 $t\in[-\eta,0)$ 时，关系所需的重数至多是核格在 $t$ 的重数，因为扩张加入的平凡格只增加零跳跃。逐步用相对长度引理得到首段成本

$$
a\sum_{-\eta\le u<0} f\operatorname{mult}_i(u)\le a n_i .
$$

[Lean 源码 · 提高点本身的指数](/?file=src%2FNew%2FLift%2FFewLowJumps.lean&view=source&end=129#L98)

若 $\epsilon_i=1$，以上深度已足够。若 $\epsilon_i=-1$，取区间 $[b_i+W+2a,b_i+W+2a+p)$ 内的唯一倍数 $qp$，先把 $E$ 处的差分深度提高到 $qp$。对于远窗上的负跳跃，需增加的步若被 $p$ 整除，就处于 $b_i$ 附近的禁区，故费用为零。对于低窗的跳跃，累计赋值至多 $v_p((qp)!)\le a+1$，最后一个不等式由 $b_i+W+\eta\le(p-3)a$ 和 Legendre 公式给出。这一段至多损失 $(a+1)n_i$。 [Lean 源码 · 负远窗移到一个 $p$ 倍数](/?file=src%2FNew%2FLift%2FFewLowJumps.lean&view=source&end=143#L130)

现在 $E$ 处的起始深度是 $qp$，开区间 $(qp,qp+p)$ 没有 $p$ 的倍数，正好满足第 $1$ 层余长度引理的条件。将该层指数在所有跳跃上提高 $W+1$，并在低窗额外提高 $2a$。待加的步仍在前一个字母的禁倍数窗口内，每步成本至多 $3$，故追加损失至多 $3(W+1)r_{i_{-1}}+6a n_{i_{-1}}$。最后可把 $E$ 的要求放宽至 $b_i+W+2a$。合计得到

$$
(2a+1)n_i+3(W+1)r_{i_{-1}}+6a n_{i_{-1}}.
$$

[Lean 源码 · 第 $1$ 层成本与总界](/?file=src%2FNew%2FLift%2FFewLowJumps.lean&view=source&end=143#L133)

[Lean 源码](/?file=src%2FNew%2FLift%2FFewLowJumps.lean&view=source&end=143#L101)

### L148 Lift.KummerChart.PairingSide.exists_scaledCupBounds_few_low_jumps

对每个字母，在常量映射 $C\to W\otimes C$ 下取上一命题的深常量模之原像，再交出 $V\subseteq C$。$C/V$ 嵌入各原像商的直和，所以长度至多各字母长度和。$i\mapsto i_{-1}$ 是置换，前一字母的求和可换回当前字母，得到

$$
\operatorname{length}_{\mathbb Z_p}(C/V)
\le 11\sum_i\big(n_i(a+1)+r_i(W+1)\big).
$$

[Lean 源码 · 对字母求和](/?file=src%2FNew%2FLift%2FFewLowJumps.lean&view=source&end=153#L145)

若 $d\in V$，它在每个字母有上一步指定深度的提升。配对另一侧的窗符号相反，由 $E^a$ 消去余核并加深到 $2a+\eta-u$，无需乘 $p$。第三侧的跳跃来自 $0$ 或 $-u-v-1$，由相反远窗和低窗界也得到 $E^a$ 消去元。取每个字母都为切点。$\epsilon_i=1$ 时由另一侧的负远窗提供足够深的点。$\epsilon_i=-1$ 时由 $d$ 的提升提供深度，使用前一个切点的第三侧点，$E_1$ 处额外的 $W+1$ 和低窗中的 $2a$ 保证移位后的指数和严格为正。这样三个提升都未乘 $p$，切点判据给出杯积直接为余边界。 [Lean 源码 · 代入切点判据](/?file=src%2FNew%2FLift%2FFewLowJumps.lean&view=source&end=163#L154) · [切点判据的证明](/proof/notes?file=src%2FNew%2FLift%2FLongGap.lean#l273-liftkummerchartpairingsidesidepairingscaledcupbounds_of_points_at_cuts)

[Lean 源码](/?file=src%2FNew%2FLift%2FFewLowJumps.lean&view=source&end=163#L148)
