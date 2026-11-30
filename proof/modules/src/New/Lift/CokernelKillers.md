# 晶体扩张的余核消去元

记 $A_{\inf}$ 为整周期环，$\mathfrak S$ 为图卡的系数环，$z$ 为图卡参数，$E$ 为 Eisenstein 元素。目标是在平凡商中乘一个明确的标量，使每个字母的常量都能提升到满足指定 Hodge 深度的扩张格。

### L17 Lift.IsInJumpWindow

有限跳跃集 $U$ 的每个元素须在低窗 $[-\eta,\eta]$ 内，或在远窗 $\epsilon[b,b+W]$ 内。$\epsilon$ 是整数环的单位，取 $1$ 或 $-1$。 [Lean 源码](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=18#L17)

### L23 Lift.raisedAtE

令 $E_a=\varphi^a(E)$。在 $E_0=E$ 处要求指数 $t-u$，在 $E_a$（$a>0$）处保留指数 $-u$。 [Lean 源码](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=23#L23)

### L27 Lift.twoWindows

$\operatorname{twoWindows}(n,c)$ 是两个整数闭区间 $[-n,n]$ 与 $[c-n,c+n]$ 的并集，重合的整数只出现一次。 [Lean 源码](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=27#L27)

### L30 Lift.NoMultipleNear

要求距 $0,b,-b$ 中任一点至多 $n$ 的整数里，唯一可能的 $p$ 的倍数为 $0$。源码里的整数赋值约定 $v_p(0)=0$，所以在这三个窗内赋值项均为零。 [Lean 源码](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=30#L30)

### L32 Lift.sum_twoWindows_le

设 $n\le pm$ 且 $|c|+n\le H$。并集最多有 $4n+2$ 个整数，故常数项 $d$ 总共贡献至多 $(4n+2)d$。赋值非零的项对应于非零倍数 $pk$。将 $c$ 写成 $pq+r$，$0\le r<p$。若 $pk\in[c-n,c+n]$，则 $k\in[q-m,q+m]$。若 $pk\in[-n,n]$，则 $k\in[-m,m]$。所以赋值非零的项至多有 $4m+2$ 个。每个又满足 $p^{v_p(pk)}\le |pk|\le H$，总和至多

$$
(4m+2)\lfloor\log_p H\rfloor+(4n+2)d .
$$

[Lean 源码](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=38#L32)

### L46 Lift.KummerChart.JumpLattice.tau_pow_smul_mem_ainfLattice_of_chi

设表示的作用为 $\chi^c$，且 $x$ 位于字母 $i$、标准零层指数的模中。标准指数刻画给出 $x\in N_{\inf}$，这里 $N_{\inf}$ 是 Breuil–Kisin 模的 $A_{\inf}$ 延拓。该表示的跳跃绝对值至多 $c$。框架定理说 $\tau^h N_{\inf}\subseteq A_{\inf}\otimes L$，其中 $h$ 是最小的跳跃绝对值上界。用 $h\le c$ 再乘 $\tau^{c-h}$，得到 $\tau^c x$ 在整格内。 [Lean 源码 · 回到整格](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=51#L46) · [框架定理](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FFrameTheorem.lean#l52-liftkummerchartjumplatticeframe_theorem)

### L57 Lift.KummerChart.PairingSide.constantAt

对 $c\in C$，先取 $1\otimes c$，再投到字母 $i$。所得常量记为 $y_i(c)$。 [Lean 源码](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=58#L57)

### L62 Lift.KummerChart.PairingSide.liftIdeal

令 $M_{l,i}$ 是扩张格在字母 $i$ 处带第 $l$ 层标准指数的模，$q$ 是到平凡商的投影，$C_{\inf,i}$ 是 $A_{\inf}\otimes C$ 的字母分量。定义

$$
J_{l,i}(r)=(r)+\{s\in A_{\inf}:s C_{\inf,i}\subseteq q(M_{l,i})\}.
$$

右边第二个理想是整字母格进入提升像的乘子理想。 [Lean 源码](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=64#L62)

### L68 Lift.KummerChart.PairingSide.KillsCokernel

对字母 $i$，条件是 $p^\kappa E^s\in J_{0,i}(0)$，即用该标量乘整个平凡商的字母格后，每个结果都在零层标准指数的提升像里。 [Lean 源码](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=68#L68)

### L73 Lift.KummerChart.PairingSide.mem_liftIdeal_iff

$s\in J_{l,i}(r)$ 等价于存在一个统一的 $t\in A_{\inf}$，使所有 $c\in C$ 的 $(s-rt)y_i(c)$ 都有 $M_{l,i}$ 中的提升。展开理想和可取出 $rt$。剩余项满足乘子条件，当且仅当它把全部生成元 $y_i(c)$ 送进像中。 [Lean 源码](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=76#L73)

### L78 Lift.KummerChart.PairingSide.p_pow_mem_liftIdeal_self

$p^\kappa$ 属于理想和的第一项 $(p^\kappa)$，所以在所有层和字母上都属于模 $p^\kappa$ 的提升理想。 [Lean 源码](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=79#L78)

### L84 Lift.KummerChart.PairingSide.phi_pow_smul_constantAt

Frobenius 固定 $1\otimes c$，并把定义字母投影的 Teichmüller 标签送到下一字母。因此 $\varphi^l y_i(c)=y_{\operatorname{Frob}^l i}(c)$。 [Lean 源码](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=85#L84)

### L87 Lift.KummerChart.PairingSide.mul_E_pow_mem_liftIdeal_one

设 $s\in J_{0,i}(r)$，且字母 $i$ 的所有跳跃 $u\le n$。取一个把 $(s-rt)y_i(c)$ 提起来的向量 $x$。乘 $E^n$ 只在 $E$ 处加深 $n$，所以该处指数从 $-u$ 变成 $n-u\ge0$，高处指数保持原要求。这就得到第 $1$ 层的提升。平凡商等式变为 $(sE^n-r tE^n)y_i(c)$，于是 $sE^n\in J_{1,i}(r)$。 [Lean 源码](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=90#L87)

### L95 Lift.KummerChart.PairingSide.liftIdeal_le_of_p_pow_mem

设 $J=J_{l,i}(0)$。若 $p^c\in J+(p^{c+1})$，则 $(p^c)$ 在 $A_{\inf}/J$ 中的像等于此像的 $p$ 倍。它是循环模，而 $p$ 在 $A_{\inf}$ 的 Jacobson 根中。由 Nakayama 引理，像为零，即 $(p^c)\subseteq J$。从而 $J_{l,i}(p^{c+1})\subseteq J$，模 $p^{c+1}$ 得到的乘子实际都能精确提升。 [Lean 源码](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=99#L95)

### L101 Lift.KummerChart.PairingSide.constantAt_mem_locLetterPart

平凡表示中的 $1\otimes c$ 属于整周期格，且其等变形式取值被图卡子群固定，因而属于相应值域。按字母投影定理，投到字母 $i$ 后仍是各层局部 Breuil–Kisin 格的标准指数点。 [Lean 源码](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=104#L101)

### L106 Lift.KummerChart.PairingSide.phi_pow_mem_liftIdeal_iff

$\varphi^l$ 是大周期环和环境模上的可逆作用。它把零层标准指数模送到字母 $\operatorname{Frob}^l i$ 的第 $l$ 层标准指数模，与商投影交换，并把 $y_i(c)$ 送到 $y_{\operatorname{Frob}^l i}(c)$。对提升等式同时作 $\varphi^l$ 或 $\varphi^{-l}$，且 $r$ 固定，得到

$$
s\in J_{0,i}(r)\quad\Longleftrightarrow\quad
\varphi^l(s)\in J_{l,\operatorname{Frob}^l i}(r).
$$

[Lean 源码](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=111#L106)

### L113 Lift.KummerChart.PairingSide.p_pow_mul_z_pow_mem_liftIdeal_iff

取上一命题的 $l=1$。因 $\varphi(p)=p$ 且 $\varphi(z)=z^p$，乘子 $p^cz^a$ 正好对应 $p^cz^{pa}$，字母从 $i$ 改成 $\operatorname{Frob}i$。 [Lean 源码](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=115#L113)

### L120 Lift.KummerChart.PairingSide.exists_lift_of_mem_liftIdeal

设 $f\in\mathfrak S$ 且 $f\in J_{l,i}(r)$。先取 $t_0\in A_{\inf}$ 使 $f-rt_0$ 是乘子。平凡商的局部字母点 $y$ 属于整字母格：跳跃全为零，整格比较中的 $\tau^h$ 可取 $\tau^0$。所以 $(f-rt_0)y$ 有带标准指数的周期提升 $x$。用 $\mathfrak S$-线性的坐标回缩把 $x$ 送回局部格，它保留字母和指数，并与投影 $q$ 交换。回缩对 $a y$ 取值 $\lambda_0(a)y$，且 $\lambda_0$ 在 $\mathfrak S$ 上是恒等，故回缩后的提升投到 $(f-r\lambda_0(t_0))y$。 [Lean 源码](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=127#L120)

### L132 Lift.KummerChart.PairingSide.mem_liftIdeal_of_derivation

假定 $f\in\mathfrak S\cap J_{1,i}(r)$，且有 $z\tau E(s+\beta f)=\alpha(gf-f)$。先用坐标回缩取 $t\in\mathfrak S$，对常量 $y_i(c)$ 取得局部提升 $x$，其像为 $(f-rt)y_i(c)$。写 $gt-t=z\tau E v$。$y_i(c)$ 被图卡子群固定，所以在商上取 $g-1$ 只改变系数。

在 $E$ 处，$x$ 的标准指数为 $0$，其等变形式的值属于图卡局部值域。该值域上 $g-1$ 提高一层 Hodge 深度，使用的是 $E\mid ga-a$ 对图卡系数成立的整除。高处的标准指数由作用保持。局部差分又有 $z\tau$ 因子，故 $(gx-x)/(z\tau E)$ 仍带第 $1$ 层标准指数。于是同一指数模中的

$$
\alpha\,\frac{gx-x}{z\tau E}-\beta x
$$

投到 $(s-r(\alpha v-\beta t))y_i(c)$。这对每个 $c$ 成立，提升理想判据给出 $s\in J_{1,i}(r)$。 [Lean 源码 · 差分与投影的计算](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=144#L132)

### L149 Lift.KummerChart.PairingSide.mem_liftIdeal_zero_of_mem_one

从 $p^c z^n\in J_{1,\operatorname{Frob}i}(r)$ 出发，若 $n>pa$，选图卡元素使 $gz/z=[\epsilon]$。于是对 $f=p^c z^n$ 有 $gf-f=f([\epsilon]^n-1)$。指数提升引理把 $\alpha([\epsilon]^n-1)$ 写成 $\tau E(p^{v_p(n)}+\beta z)$。乘上 $p^c z^{n-1}$，恰能用差分判据得到 $p^{c+v_p(n)}z^{n-1}$ 属于同一提升理想。递归到 $pa$，所需新增 $p$ 指数为 $v_p(n!)-v_p((pa)!)$。通过 Frobenius 拉回得到零层的 $z^a$ 乘子，条件 $c+v_p(n!)\le\kappa+v_p((pa)!)$ 允许把其 $p$ 指数提高到 $\kappa$。 [Lean 源码 · 降低 $z$ 次数](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=157#L149) · [指数提升引理](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixBasis.lean#l34-liftchartassociated_e_mul_tau_mu "从这组定义或引理的第一条中文小节开始")

### L162 Lift.KummerChart.PairingSide.mem_liftIdeal_of_mul_E_pow

设 $f=p^cz^a E^n\in J_{1,i}(r)$，$n>0$。深度步进引理给出 $gE=\omega E$、$\omega^n-1=z\tau X$，以及 $\upsilon X=p^{v_p(n)+d}+Eb_0$，其中 $d$ 是图卡的导数整除界。另有 $gz/z=1+\tau Ev$，写 $(gz/z)^a-1=\tau Ev\,t$。代入 $gf-f$ 可得

$$
\frac{z\upsilon(gf-f)}{z\tau E}
=p^{c+v_p(n)+d}z^{a+1}E^{n-1}
+(zb_0+\upsilon vt\,\omega^n)f.
$$

差分判据把第一项送进提升理想。重复 $n$ 次，$z$ 指数增加 $n$，$p$ 指数增加 $dn+\sum_{j=1}^n v_p(j)=dn+v_p(n!)$。最后乘额外的 $p,z$ 幂即可得到任意满足 $b\ge c+dn+v_p(n!)$ 和 $\kappa\ge a+n$ 的 $p^bz^\kappa$。 [Lean 源码 · 逐步去掉 $E$](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=174#L162) · [深度步进引理](/proof/notes?file=src%2FNew%2FLift%2FExponentLattices.lean#l32-liftkummerchartexists_depth_step)

### L178 Lift.KummerChart.PairingSide.exists_z_pow_mem_liftIdeal

设所有允许跳跃均 $\le n$。固定 $\kappa$，取 $J=\bigcap_i J_{0,i}(p^\kappa)$。框架定理让 $\tau^h(1\otimes(0,c))$ 落进零层周期格，其中 $h$ 只依赖扩张格的跳跃界，因此按字母投影后 $\tau^h\in J$。又 $p^\kappa\in J$。图卡参数 $z$ 非单位且 $p\nmid\tau$，故 $z$ 在 $(p,\tau)$ 的根理想里，也在 $J$ 的根理想里。于是可以取最小 $a\ge0$ 使 $z^a\in J$。 [Lean 源码 · 最小次数的存在](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=183#L176)

每个字母上，$z^aE^n\in J_{1,i}(p^\kappa)$。由 $z^e\in(E,p)$ 和 $(E,p)^{n+\kappa}\subseteq(E^n,p^\kappa)$，得 $z^{a+e(n+\kappa)}$ 属于所有第 $1$ 层理想。令 $q=\lfloor(a+e(n+\kappa))/p\rfloor$。从 $pq$ 到 $a+e(n+\kappa)$ 新增的正整数里没有 $p$ 的倍数，因此降低 $z$ 次数到 $pq$ 时无需额外乘 $p$。用 Frobenius 拉回后有 $z^q\in J$。最小性给出 $a\le q$，即 $(p-1)a\le e(n+\kappa)$。 [Lean 源码 · 最小性给出的次数界](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=188#L184)

[Lean 源码](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=188#L178)

### L192 Lift.KummerChart.PairingSide.killsCokernel_of_isUnramified

无分歧时 $E=z+p$、$e=1$。令 $A=s+t$，假定 $p\ge5$ 且所有跳跃 $\le(p-3)A$。在上一命题中取模数 $p^{A+1}$，得到 $z^b\in J_{0,i}(p^{A+1})$ 以及

$$
(p-1)b\le (p-2)A+1.
$$

Legendre 公式给出 $(p-1)v_p(b!)\le b$，从而 $(p-2)(b+v_p(b!))<(p-2)(A+1)$，所以 $b+v_p(b!)\le A$。对任意 $0\le j\le t$，把 $z^{\max(b,j)}$ 经 Frobenius 送到第 $1$ 层，再将指数降到 $pj$。这一过程的 $p$ 成本在 $j\ge b$ 时为零，在 $j<b$ 时由

$$
v_p((pb)!)-v_p((pj)!)=b+v_p(b!)-j-v_p(j!)\le A-j
$$

控制。拉回后得到 $p^{A-j}z^j\in J_{0,i}(p^{A+1})$。取 $j=0$ 便可用 Nakayama 去掉模数。把 $p^sE^t=p^s(z+p)^t$ 展开，每项都是上述某个乘子的整数倍，故 $p^sE^t\in J_{0,i}(0)$。 [Lean 源码 · 无分歧图卡的余核界](/?file=src%2FNew%2FLift%2FCokernelKillers.lean&view=source&end=202#L190)
