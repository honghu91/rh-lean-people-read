# 温和惯性、稀疏大跳跃与杯积指数

局部余核有两种控制。温和图卡上，只有惯性消去多项式命中的根才需要付出 $p$ 指数。沿 Frobenius 轨道的大跳跃稀疏时，则在合适的切点控制余核，并加深切点处的提升。 [余核消去元](/proof/notes?file=src%2FNew%2FLift%2FCokernelKillers.lean) · [切点判据](/proof/notes?file=src%2FNew%2FLift%2FLongGap.lean#l273-liftkummerchartpairingsidesidepairingscaledcupbounds_of_points_at_cuts)

### L27 Lift.TameChart

在 Kummer 图卡上增加以下资料。$\Gamma'$ 正规，$p\nmid e$，它固定满足 $\varpi^e=p$ 的 $\varpi$。有一个惯性元素 $s$ 和 Witt 单位 $\xi$，$\xi$ 的剩余像阶为 $e$。各 $s^k$ 固定图卡的 Witt 系数，且 $s^k z=\xi^k z$。 [Lean 源码](/?file=src%2FNew%2FLift%2FSparseThickLetters.lean&view=source&end=33#L25)

### L43 Lift.TameChart.exists_z_smul_eq_sum_tameGen

设 $q=\sum_k a_kX^k$，且 $q(\beta_{s,0})=0$，其中 $\beta_{s,0}$ 是潜在晶体周期上的线性惯性算子。要证 $\sum_k a_k s^k x\in zM$，$x$ 在 Kisin 模中。正规性保证各 $s^k$ 保持 $M$。对一个晶体形式 $\mu$，定义共轭形式 $\mu_k$，使 $\mu(s^k x)=s^k\mu_k(x)$。在近单位元固定的晶体周期上，因 $s$ 的 Weil 次数为零，$\mu_k$ 的周期延拓正对应于先作用 $\beta_{s,0}^k$ 再取 $\mu$。由 $q(\beta_{s,0})=0$ 和潜在晶体可容许性提供的周期张成，$\sum_k a_k\mu_k=0$，先在整格生成元上，再在分式张成空间上成立。 [Lean 源码 · 线性惯性在形式上的关系](/?file=src%2FNew%2FLift%2FSparseThickLetters.lean&view=source&end=58#L40)

因此所求形式值等于 $\sum_k a_k(s^k-1)\mu_k(x)$。各 $s^k$ 固定 Witt 系数，并把 $z$ 乘一个单位，故图卡双交换子环中的差分在正周期环中可被 $z$ 整除。框架定理允许先用 $E$ 的幂清除形式值的分母，再由各形式值的整除推出整个向量在 $M$ 内可被 $z$ 整除。用到的标量整除判据是 $z\mid E^h r$ 蕴含 $z\mid r$，前者在正周期环中检验，后者在 $A_{\inf}$ 中成立。 [图卡双交换子环的 Galois 差分被 z 整除](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean#l221-liftchartz_dvd_sub) · [周期格的框架定理](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FFrameTheorem.lean#l52-liftkummerchartjumplatticeframe_theorem) · [Lean 源码 · 应用框架的整除判据](/?file=src%2FNew%2FLift%2FSparseThickLetters.lean&view=source&end=61#L43)

### L67 Lift.TameChart.aeval_linearFrob_extLattice_eq_zero

扩张 $\widetilde Y$ 的商 $C$ 为平凡表示。线性惯性算子与商映射交换，且在商上为恒等，所以 $(\beta_{\widetilde Y}-1)x$ 来自核格。核嵌入也与线性惯性交换，而 $q(\beta_Y)=0$。故 $q(\beta_{\widetilde Y})(\beta_{\widetilde Y}-1)=0$，即 $q(X)(X-1)$ 消去扩张。 [Lean 源码](/?file=src%2FNew%2FLift%2FSparseThickLetters.lean&view=source&end=76#L65)

### L81 Lift.TameChart.killsCokernel_of_isKilledBy

设所有跳跃 $\le n$，首一多项式 $q$ 消去核格上的线性惯性，且 $e\le p^m$、$n+\kappa+2<p$、$m(\deg q+1)\le\kappa$。在 $J=J_{0,i}(p^{\kappa+1})$ 中先取 $z^\nu$。次数估计给 $(p-1)\nu\le e(n+\kappa+1)$，所以 $\nu<e$。令 $Q=q(X)(X-1)$，把将来要遇到的次数 $j=\nu+1,\ldots,e-1$ 中使 $Q(\xi^j)\equiv0\bmod p$ 的个数乘以 $m$，作为 $z^\nu$ 已可附带的 $p$ 指数。接下来从 $\nu$ 降到 $0$，每遇到一个根就把预算再增加 $m$。 [Lean 源码 · 初始次数和根计数](/?file=src%2FNew%2FLift%2FSparseThickLetters.lean&view=source&end=99#L78)

若 $Q(\xi^\nu)$ 的剩余像为零，先用 Frobenius 把 $z^\nu$ 变成 $z^{p\nu}$。将一级周期理想的次数降到 $p(\nu-1)$，额外消耗 $1+v_p(\nu)\le m$，因为 $\nu<e\le p^m$。拉回零层得到 $z^{\nu-1}$ 所需的乘子。 [Lean 源码 · 根处的赋值成本](/?file=src%2FNew%2FLift%2FSparseThickLetters.lean&view=source&end=100#L95)

若 $Q(\xi^\nu)$ 的剩余像非零，设局部提升投到 $(p^c z^\nu-p^{\kappa+1}u)y_i(c_0)$。写 $u=w+zt$，$w$ 为固定的 Witt 系数。应用 $Q(s)$，由上一整除引理，所得点是 $z$ 倍的周期点。商像里的 $w$ 项被 $Q(1)=0$ 消去，其余项分别为 $Q(\xi^\nu)p^c z^\nu$ 和一个带 $p^{\kappa+1}z$ 的修正。对所得周期点取字母投影，消去 $z$ 并除以单位 $Q(\xi^\nu)$，便得 $p^c z^{\nu-1}\in J$，不增加 $p$ 指数。 [Lean 源码 · 非根处的算子消去](/?file=src%2FNew%2FLift%2FSparseThickLetters.lean&view=source&end=116#L101)

$\bar\xi$ 阶为 $e$，所以各 $1\le j<e$ 给出不同的根候选。$\bar Q$ 仍首一，根数至多 $\deg q+1$。总支出至多 $m(\deg q+1)\le\kappa$，从而 $p^\kappa\in J$。Nakayama 步去掉模 $p^{\kappa+1}$，得到精确的余核消去元。 [Lean 源码 · 去掉近似模数](/?file=src%2FNew%2FLift%2FSparseThickLetters.lean&view=source&end=94#L88)

[Lean 源码](/?file=src%2FNew%2FLift%2FSparseThickLetters.lean&view=source&end=116#L81)

### L124 Lift.exists_tameChart

设 $\Gamma\to G_p$ 满射，$e\mid p^f-1$ 且 $p\nmid f$。选 $\varpi^e=p$，并以 $\varpi$ 的兼容倾斜坐标构造图卡。记 $N=p^f-1$。令 $U$ 同时固定 $\varpi$ 和 $N$ 次单位根。每个 $g\varpi/\varpi$ 属于 $\mu_N$，这使 $U$ 正规，且 $U$ 恰为固定图卡系数和 $\theta(z)$ 的开子群。$g^f$ 固定这些单位根，因其作用由 $p$ 的幂给出。再取 $N$ 次幂便固定 $\varpi$。所以商群被 $fN$ 消去，其有限指标与 $p$ 互素。对 $\Gamma\to G_p$ 取逆像得到 $\Gamma'$。 [Lean 源码 · 构造图卡与开子群](/?file=src%2FNew%2FLift%2FSparseThickLetters.lean&view=source&end=152#L122)

局部惯性对 $\varpi$ 的温和根作用给一个元素，在倾斜坐标上乘阶为 $e$ 的单位根。提升至 $\Gamma$ 得 $s$，以 Teichmüller 提升记该根为 $\xi$。惯性固定未分歧 Witt 系数，迭代即得 $s^kz=\xi^kz$。对 $\epsilon^l$ 乘以同一倾斜坐标应用根作用，又给出图卡子群内所需的 $z$ 平移。由此具备温和图卡的全部条件。 [Lean 源码 · 惯性作用和图卡字段](/?file=src%2FNew%2FLift%2FSparseThickLetters.lean&view=source&end=159#L146)

[Lean 源码](/?file=src%2FNew%2FLift%2FSparseThickLetters.lean&view=source&end=159#L124)

### L178 Lift.KummerChart.PairingSide.killsCokernel_at_cut

在切点 $i$，先考虑 $s_i=0$ 且接下来 $J$ 个字母都满足跳跃上界 $G$。由全局跳跃上界 $2b$，存在所有字母共用的乘子 $z^\nu$，模 $p^{\kappa+1}$ 成立，且 $(p-1)\nu\le e(2b+\kappa+1)$。归纳证明只要 $p\nu\le p^{J+1}x$，在 $i$ 的零层理想就有 $p^{JX}z^{x+n}$。$J=0$ 直接用共同乘子。归纳步先在后一个字母用参数 $px$，得到次数 $px+n$ 的乘子。因为该处跳跃至多 $G$，乘 $E^G$ 进入第 $1$ 层。逐个去掉这 $G$ 个 $E$ 因子，增加 $z$ 次数 $G$，成本为 $dG+v_p(G!)\le dG+n\le X$。由 $G\le(p-1)n$，可把次数补到 $p(x+n)$ 再经 Frobenius 拉回，得到归纳式。 [Lean 源码 · 沿后续小跳跃逐步降次数](/?file=src%2FNew%2FLift%2FSparseThickLetters.lean&view=source&end=189#L175)

取 $x=2X+\lfloor\kappa/4\rfloor+1$。$e(2b)\le p^{J+1}X$ 和 $8e\le p^{J+1}$ 保证 $p\nu\le p^{J+1}x$。把所得乘子经过第 $1$ 层把次数降到零，新增成本 $v_p((p(x+n))!)=x+n+v_p((x+n)!)$。与 $JX$ 合计仍不超过 $\kappa$，使用 $\kappa>12(J+1)X$。由 Nakayama 得 $p^\kappa$ 精确消去余核。另一种切点已假定无分歧且 $\beta_i+W\le(p-3)s_0\le(p-3)(\kappa+s_i)$，直接用无分歧判据得到 $p^\kappa E^{s_i}$。 [Lean 源码 · 得到切点消去元](/?file=src%2FNew%2FLift%2FSparseThickLetters.lean&view=source&end=194#L190)

[Lean 源码](/?file=src%2FNew%2FLift%2FSparseThickLetters.lean&view=source&end=194#L178)

### L199 Lift.KummerChart.PairingSide.SidePairing.scaledCupBounds_of_cut_windows

设每个字母向后至多 $2J+1$ 步可找到切点，记最近的正步数为 $l_i$。令 $A(a)=\eta$ 当 $a\le2J$，否则为 $0$。每段选择一个代表位置 $t_i$ 的符号，给该符号对应的一侧要求点指数至少为 $\max(\operatorname{std}_{l_i}(a,u),-u-A(a))$，另一侧要求 $-u-A(a)$。第三侧取在 $E$ 处带附加指数 $-s_i$ 的标准点。这个配置保证两个普通点在同一切点的指数下界可以一起使用。 [Lean 源码 · 选切点、符号和指数](/?file=src%2FNew%2FLift%2FSparseThickLetters.lean&view=source&end=217#L199)

通常从 $p^\kappa E^{s_i}$ 消去余核得到点，将差分深度加到 $s_i\mathbf 1_{a=0}-u+A(\lfloor a/2\rfloor)$。与第三侧指数及另一侧的 $-v-A(a)$ 相加，至少得到 $1+A(\lfloor a/2\rfloor)-A(a)>0$。若当前侧是代表符号对应的一侧，则在 $a<l_i$ 时另一侧的跳跃 $v\ge-\eta$，所以取与传来点的零指数的最小值仍至少是 $-v-\eta$。在 $a\ge l_i$ 时，用 $A(\lfloor a/2\rfloor)\ge A(a-l_i)$ 吸收传来点的低窗损失。 [Lean 源码 · 普通区间的深度选择](/?file=src%2FNew%2FLift%2FSparseThickLetters.lean&view=source&end=239#L218)

若符号在一段内变化并满足长间隔分支，令 $t=t_i$，$t+J+1=l_i$。先从前一切点用长间隔引理在特殊字母 $i_{-t}$ 得深度 $2b$ 的点，商像耗费 $\kappa+4X$，再经 $t$ 次 Frobenius 送到当前位置。特殊层保留深度 $2b$，其余层取标准指数加 $3A(\lfloor a/2\rfloor)$。在前 $l_i$ 层，除特殊层外，符号变化的假设使另一侧的正跳跃至多 $\eta$，所以 $3\eta$ 足以吸收至多 $2\eta$ 的最小点指数损失。特殊层用 $\beta_i+s_i+W\le2b$ 一类的窗宽界，$W\ge V+4\eta$ 留出正余量。对较强不等式采用从前一切点传来的第三侧点。它在前 $l_i$ 层填零，在第 $l_i$ 层没有 $s$ 损失，因为该前一切点的 $s$ 为零。 [Lean 源码 · 跨越符号变化](/?file=src%2FNew%2FLift%2FSparseThickLetters.lean&view=source&end=239#L219) · [跨层构造的证明](/proof/notes?file=src%2FNew%2FLift%2FLongGap.lean#l463-liftkummerchartpairingsidepointsover_nonempty_of_long_gap)

所有必要步在前 $4J+2$ 层，深度各落在以 $0$ 或相应带符号 $\beta$ 为中心、半径 $W+s_i\mathbf 1_{a=0}$ 的窗口内。双窗口的赋值和界给每层成本至多 $72X$。即使加入长间隔的 $4X$，增量也不超过 $288(J+1)X<24\kappa$。所以两侧都能用 $25\kappa$ 的缩放，第三侧用 $\kappa$。最后用切点判据，得到所有 $e\ge51\kappa$ 的杯积界。 [Lean 源码 · 窗口成本和最终指数](/?file=src%2FNew%2FLift%2FSparseThickLetters.lean&view=source&end=243#L227)

[Lean 源码](/?file=src%2FNew%2FLift%2FSparseThickLetters.lean&view=source&end=243#L199)

### L253 Lift.KummerChart.PairingSide.SidePairing.scaledCupBounds_sparse_thick

大跳跃字母取 $\beta_i=b$，其他取 $G$，且 $G+V\le\eta$。记 $i_{-a}$ 为从 $i$ 沿 Frobenius 逆向走 $a$ 步的字母。假定不存在沿正向出现的三次大跳跃，其相邻两次均相距 $1$ 至 $J$ 步。切点定义为正向接下来的 $J$ 步都没有大跳跃的字母。若 $i_{-(J+1)}$ 不是切点，就有大跳跃字母 $i_{-a}$，其中 $1\le a\le J$。若 $i_{-a}$ 也不是切点，则它正向一至 $J$ 步内还有一次大跳跃。此时 $i_{-(a+J+1)}$ 必是切点。否则它之后的 $J$ 步内会有一次大跳跃，位于 $i_{-a}$ 之前一至 $J$ 步，从而构成所排除的三连。故在逆向 $2J+1$ 步内总能找到一个切点。 [Lean 源码 · 切点的存在](/?file=src%2FNew%2FLift%2FSparseThickLetters.lean&view=source&end=264#L248)

令 $l_i$ 是最近切点的逆向距离。若距离 $0<a<l_i$ 处有大跳跃，则依切点定义有 $l_i-a\ge J+1$。该大跳跃字母处还不是切点，上一段的论证给出 $i_{-(a+J+1)}$ 是切点，故 $l_i\le a+J+1$。合起来恰为 $a=l_i-J-1$。因此区间中至多有它和当前字母两个大跳跃。两者符号一致时用普通区间。若符号相反，假设保证图卡无分歧且 $p\ge7$。以非当前位置为特殊层，特殊层到切点的间隔为 $J+1$，中间均为小跳跃。取 $s_i=0$、$n=2W$、中间跳跃界 $2W$、$s_0=\lfloor3b/5\rfloor$。由 $b\ge11(p^J+1)W$，有 $s_0+2W\sum_{a=0}^{J}p^a<b$，满足长间隔分支。余下的成本条件来自 $4(J+1+d+\lfloor\log_p(2b)\rfloor)W\le X$，代入切点界可用指数 $10^4X(J+1)$。 [Lean 源码 · 两种区间和常数](/?file=src%2FNew%2FLift%2FSparseThickLetters.lean&view=source&end=270#L261)

[Lean 源码](/?file=src%2FNew%2FLift%2FSparseThickLetters.lean&view=source&end=270#L253)

### L273 Lift.KummerChart.PairingSide.SidePairing.scaledCupBounds_two_sizes

设无分歧且 $p\ge7$，$5W\le G\le b$、$b<Kp^2$、$2G<Kp$、$W\le K$。若下一个字母为大跳跃，取 $s_i=\max(0,\lfloor b/p\rfloor-7K)$，否则为零。取 $s_i<\beta_i$ 的字母作切点。每个大跳跃字母都是切点，而每个非切点是小跳跃字母且后面紧接大跳跃字母，所以没有两个连续非切点。 [Lean 源码 · 选消去元和切点](/?file=src%2FNew%2FLift%2FSparseThickLetters.lean&view=source&end=284#L273)

应用一般切点界，取 $J=1$、$n=K$、中间跳跃界 $G+W$、$s_0=\lfloor b/p\rfloor+12K$。对跨过一个非切点的间隔，当前字母为大跳跃，前一切点的 $s=0$，且非切点条件给 $G+7K\le\lfloor b/p\rfloor$。因此

$$
s_0+(G+W)(1+p)
\le (p+2)\lfloor b/p\rfloor+(6-6p)K
< b,
$$

其中最后一步用 $\lfloor b/p\rfloor<Kp$。于是可在当前位置用长间隔分支。相邻切点可直接用普通分支。取 $X=K(2+\lfloor\log_p(2b)\rfloor)$，无分歧使 $d=0$，其余尺寸界保证一般判据的缩放指数可取 $10^4K(\lfloor\log_p(2b)\rfloor+1)$。 [Lean 源码 · 长间隔和成本](/?file=src%2FNew%2FLift%2FSparseThickLetters.lean&view=source&end=286#L280)

[Lean 源码](/?file=src%2FNew%2FLift%2FSparseThickLetters.lean&view=source&end=286#L273)
