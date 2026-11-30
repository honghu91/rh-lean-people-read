# 用标记位点控制提升链的局部整除

一条提升的 jet 由不同位点的导数因子组成。若惰性素数的 Frobenius 将两个顶位点配在一起，直接估计会多扣一个耦合项。本章先找出可以用 Hecke 算子处理的位点，再把逐阶耦合界与局部整除要求相比较。

## 惰性素数的轨道与标记

### L15 Data.instUbCastRealRrLogLx₁

设 $p$ 为素数，$\mathfrak r=\lceil\log_p m\rceil$。因为 $p\ge2$，而 $m$ 是不超过 $2^s$ 的二次幂，所以 $p^s\ge m$，从而 $\mathfrak r\le s\le\log x_1$。在对数尺度上，这给出 $\mathfrak r$ 的上界 $\log\log x_1$。 [Lean 源码 · 比较幂并传递数据尺度界](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=17#L15)

### L21 Data.IsServed.m_dvd_orderOf

令 $q=-p$，$o=\operatorname{ord}(\operatorname{place}(q))$。已服务素数是惰性的，因此 $p\nmid N_1d$，且 $q^o\equiv1\bmod N_1$。数据给出 $m=2^u$、$s=22u$，而 $2^{s+1}\mid N_1$。二进阶数引理说明 $2^s$ 整除 $(q-1)o$ 或 $(q+1)o$。由于 $p$ 非短，$m$ 既不整除 $p-1$，也不整除 $p+1$，故被选中的因子 $q\pm1$ 的二进阶数小于 $u$。由乘积的阶数相加，$v_2(o)\ge s-(u-1)\ge u$，即 $m\mid o$。 [引用引理 · 二进同余对阶数的限制](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l77-two_pow_dvd_or_of_pow_eq_one) · [Lean 源码 · 从非短假设分离 $m$ 的因子](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=28#L19)

### L30 Data.le_loss

$fa(\log b)^2/p$ 是损失公式不含短素数修正的部分。修正因子为 $1$ 或 $m$，且 $m\ge1$，故该部分不超过 $\operatorname{loss}(p)$。 [Lean 源码 · 对定义中的因子作比较](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source#L30)

### L34 Data.placeOfInt_mul_mem_tops_iff

设 $e$ 为奇数且 $\tau$ 为顶位点。因为 $-p^e=(-p)^e$，$\operatorname{place}(-p^e)$ 模 $N_0$ 的类就是 $\operatorname{place}(-p)$ 的类的 $e$ 次幂。$\tau$ 的类为 $1$，因此乘积仍为顶位点，当且仅当该幂为 $1$，也即 $o_0\mid e$。 [Lean 源码 · 奇次幂和单位群元素的阶数](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=36#L32)

### L40 Data.p_mem_inducedPlace

给定 $p$ 进嵌入 $\iota$，$\tau$ 诱导的位点是通过 $\iota\circ\Phi_\tau$ 将 $p$ 进极大理想拉回得到的。每个嵌入都固定整数 $p$，而 $|p|_p<1$，所以诱导位点含 $p$。 [Lean 源码 · 嵌入诱导素理想的成员性质](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source#L40)

### L42 Data.inducedPlace_mul

在无穷位点群中乘以 $\tau$，对应把嵌入 $\Phi_\sigma$ 与 $\tau$ 所代表的域自同构复合。对 $p$ 进极大理想取逆像时，这就把原诱导素位点按该自同构作用移动，得到 $l(\sigma\tau)=\tau\cdot l(\sigma)$。 [Lean 源码 · 展开素位点的逆像及嵌入乘法](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=43#L42)

### L51 Data.inducedPlace_neg_pow_mul_of_odd

设 $p$ 惰性，$e$ 为奇数。$\operatorname{place}(-p^e)$ 是 Frobenius 代表 $\operatorname{place}(-p)$ 的奇次幂。惰性情形的局部分解群公式说，该幂将 $p$ 上位点送到其复共轭。乘法与诱导位点的相容性遂给出 $l(\operatorname{place}(-p^e)\sigma)=\overline{l(\sigma)}$。 [引用引理 · 惰性 Frobenius 的奇次幂](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l124-parameterssmul_eq_star_iff_inert) · [Lean 源码 · 将公式应用到嵌入诱导的位点](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=53#L49)

### L57 Data.exists_isMarked

设 $p<x_1$ 且已服务。对任一顶位点 $\tau$ 取 $e=o_0$。该数为奇数且 $o_0\mid e$，所以 $\operatorname{place}(-p^e)\tau$ 仍是顶位点，并诱导 $\overline{l(\tau)}$。这两个有限位点不同。否则 Frobenius 代表的这个奇次幂会固定 $l(\tau)$，因而等于该代表的某个偶次幂。其阶被偶数 $m$ 整除，奇、偶指数之差不能被该阶整除。 [固定有限位点的元素是偶次幂](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l119-parameterssmul_eq_iff_inert) · [Lean 源码 · 用奇次幂保持顶位点并交换两个有限位点](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=62#L55)

因此所有顶位点所诱导的有限位点组成互异的共轭对。给有限位点取一个线序，每对选较小的一方。所得 $\Lambda$ 与其共轭不交，每个标记来自某个顶位点，每个顶位点又被一对中的标记覆盖，所以是完整标记。 [Lean 源码 · 从顶位点的像中筛选每对的一方](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=62#L57)

### L66 Data.inducedPlace_eq_or_star_iff

写 $\sigma=v\tau$。若 $l(\sigma)=l(\tau)$，则 $v$ 固定 $l(\tau)$，所以 $v$ 是 $\operatorname{place}(-p)$ 的偶次幂。若 $l(\sigma)=\overline{l(\tau)}$，同一局部轨道公式给出奇次幂。反之，幂的奇偶分别给出这两种关系，故两种位点等式的析取等价于 $\sigma$ 在 $\tau$ 的整个 Frobenius 轨道内。 [引用引理 · 固定及共轭位点的幂](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l119-parameterssmul_eq_iff_inert "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 对 $\sigma/\tau$ 应用轨道公式](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=68#L64)

### L70 Data.IsMarked.card_le

每个标记位点是某个顶位点的像。顶位点至多有 $f$ 个，故 $|\Lambda|\le f$。 [Lean 源码 · 从顶位点到标记族的覆盖](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=71#L70)

### L73 Data.IsMarked.not_dvd_gProd_mul_N

标记条件要求 $p<x_1$，而两个 $g_i$ 及 $N$ 都是至少为 $x_1$ 的素数。故 $p$ 与三个素数都不同，特别有 $p\ne N$，且 $p$ 不整除 $g_0g_1$ 或 $g_0g_1N$。 [Lean 源码 · 用尺度分开各素数，再用素数整除乘积](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=75#L73)

### L79 Data.IsMarked.notMem_thick

若 $l(\sigma)$ 或其共轭在 $\Lambda$，则它与某个顶位点 $l(\tau)$ 属于同一个共轭对。上一轨道公式给出 $\operatorname{place}(-p)^i\sigma=\tau$。若 $\sigma$ 是厚位点，则它模 $N_0$ 的类为 $-1$，而 $\tau$ 的类为 $1$，因此 $\operatorname{place}(-p)^i$ 模 $N_0$ 的类为 $-1$。但该生成元模 $N_0$ 的阶 $o_0$ 为奇数，取 $o_0$ 次幂便得到 $1=-1$，与模 $N_0$ 下的两类不同矛盾。 [Lean 源码 · 标记轨道、厚位点的类及奇数阶](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=84#L77)

### L88 Data.IsMarked.sum_inducedPlace_sub_star_eq_zero

将按 $l(\sigma)$ 取值、只保留标记位点的和用 $\sigma\mapsto\operatorname{place}(-p)\sigma$ 重排。新位点诱导的有限位点为 $\overline{l(\sigma)}$。若它有标记，则原、新两个无穷位点都非厚，所以两者的整数权 $w_j$ 相等。若它无标记，则两边对应的筛选项均为零。重排后的和正是按 $\overline{l(\sigma)}$ 取值的和，两和相减即为零。 [Lean 源码 · 用乘法双射重排，并比较有标记项的权](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=92#L86)

### L94 Data.IsMarked.p_mem

标记位点来自某个顶位点的 $p$ 进诱导位点，所以由诱导位点含 $p$ 的结论，$p\in l$。 [Lean 源码 · 从标记条件取诱导位点](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source#L94)

### L96 Data.IsMarked.valuation_p

因 $l$ 有标记，$p$ 已服务，故 $p$ 惰性且 $p\nmid N_1d$。它在 $l$ 的分歧指数为 $1$，所以 $p$ 的归一化加法赋值为 $1$。Lean 将相应的乘法赋值记作 $\operatorname{exp}(-1)$。 [素数的归一化赋值](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l100-parametersintvaluation_p) · [Lean 源码 · 排除导子因子后应用局部赋值公式](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=97#L96)

### L99 Data.IsMarked.star_ne

标记集与其共轭不交。若 $l=\bar l$ 而 $l$ 有标记，便会同时属于标记集及其共轭。所以 $l\ne\bar l$，这正是这里的分裂位点条件。 [Lean 源码 · 从标记集的不交性得到分裂](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source#L99)

### L101 Data.IsMarked.maxCompactAt_le_columnLevel

$l,\bar l$ 同在 $p$ 上，而 $p\nmid g_0g_1N$。由 $\pi_G\bar\pi_G=g_0g_1$ 和 $\pi\bar\pi=N$，两位点都避开 $\bar\pi_G\pi$ 的支集。因此支撑在该分裂对的局部最大紧子群在主层的全部约束位点取恒等值，包含于模 $\bar\pi_G\pi$ 的主层。该主层又包含于第零级列层。 [Lean 源码 · 排除支集并比较主层与列层](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=104#L101)

### L108 Data.IsMarked.markOperator

为每个 $l\in\Lambda$ 令 $A_l=a\,|\{\tau\in\mathcal T:l(\tau)=l\}|$。标记算子为 $Y_l=p^{A_l}T_{l,\mathfrak r}$。由于列层包含 $l$ 的局部最大紧子群，列形式在该处球形。分裂 Hecke 算子保持该层空间，故其限制是列空间的线性自映射。再将标量限制到嵌入赋值环 $\mathcal O_\iota$。 [标记指数的定义](/proof/notes?file=src%2FNew%2FExchange%2FCrudeModularData.lean#l98-datamarkexponent) · [Lean 源码 · 选 Hecke 参数、限制层并缩放](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=111#L106)

## jet 的逐级下界

### L115 Data.jetExponent

令 $n=n_{j+1}$，$L$ 为高度小于 $n$ 的列所含总盒数，$\omega_p=(1-\chi_K(p))/2$，$H=\lfloor\log_p L\rfloor$。给定从高度一部分排除的无穷位点集 $S$，以 $C_\sigma(e)$ 记 $\sigma$ 与 $\operatorname{place}(-p^e)\sigma$ 的耦合计数。定义

$$
J_j(p,S)=\left(\frac{1}{p-1}-\rho_p\right)L
-\omega_p\sum_{\substack{0\le e\le H\\e\ {\rm odd}\ \text{or}\ p=d}}\sum_\sigma C_\sigma(e)
-fn^3(H+1).
$$

首项为未扣除耦合的贡献，第二项按位点和导数阶计入耦合，最后一项是格子计数余项。这里 $\rho_p$ 是该 jet 范数界中的非分裂修正。 [耦合计数的公式](/proof/notes?file=src%2FNew%2FCurve%2FLiveSum.lean#l69-couplingcount) · [Lean 源码 · 三项指数组合](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=118#L113) · [Schur jet 的范数界](/proof/notes?file=src%2FNew%2FCurve%2FJetDivisibility.lean#l65-norm_schurjet_le)

### L121 Data.IsCollision.ne_and_odd_and_dvd

碰撞要求 $\tau$ 与 $\operatorname{place}(-p^e)\tau$ 都是顶位点。它们模 $N_0$ 的类都为 $1$；若 $p=d$，这会给出 $d^e=-1$，与数据的同余性质矛盾。故 $p\ne d$，按碰撞定义 $e$ 必为奇数。再用顶位点保持条件得 $o_0\mid e$。 [引用引理 · $d$ 的幂不等于 $-1$](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l212-parameterspow_d_ne_neg_one) · [Lean 源码 · 从两个顶位点推出三项限制](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=122#L120)

### L128 Data.collisionSum_le

假定所有碰撞都满足 $e\ge o$。固定 $\tau$ 后，将至多出现一次的第 $e$ 阶项 $a/p^e$ 放宽到所有 $e\ge o$ 的几何和。此和等于 $a p^{-o}/(1-p^{-1})\le2a/p^o$。在 $f$ 个位点上相加，得到 $\mathrm{coll}\le2fa/p^o$。 [Lean 源码 · 平移指数下界并控制几何尾项](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=133#L126)

### L138 Data.mul_collisionSum_le_loss

设 $p<x_1$ 非分裂且未服务。若 $p$ 短，每个碰撞的 $e\ge1$，于是 $m\,\mathrm{coll}\le2mfa/p\le\operatorname{loss}(p)$。若 $p$ 非短而存在碰撞，$p\ne d$ 故 $p$ 惰性；由于 $o_0\mid e$ 且 $e$ 奇，$o_0$ 也奇。未服务现只可能是 $o_0>\mathfrak r$，所以每个碰撞的 $e\ge\mathfrak r+1$。代入几何尾界及 $p^{\mathfrak r}\ge m$，得 $m\,\mathrm{coll}\le2fa/p\le\operatorname{loss}(p)$。两次比较都用 $(\log b)^2\ge2$。 [Lean 源码 · 区分短素数和较迟才出现的碰撞](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=144#L135)

### L148 Data.IsFullMark.collisionSum_evenPlaces_eq_zero

若标记完整，每个顶位点所诱导的共轭对中恰有一方在 $\Lambda$。任一碰撞的指数为奇数，且该素数非分裂又不等于 $d$，故为惰性。于是碰撞两端诱导的有限位点互为共轭，其中一端属于排除集 $S=\{\sigma:l(\sigma)\in\Lambda\}$。因此 $S$ 外没有碰撞，其和为零。 [Lean 源码 · 从完整标记与奇次共轭推出所有被加数为零](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=151#L146)

### L155 Data.lowColumns_lowBoxes_bounds

固定 $j<m$。令 $r_\sigma$ 与 $B_\sigma$ 分别为高度在 $2$ 到 $n_{j+1}-1$ 之间的列数和盒数。因为 $n_{j+1}>k$，高度 $k$ 的列纳入两和，其列数 $w_1(\sigma)-\lfloor(k+t+1)/2\rfloor\ge w(\sigma)$，其中 $w$ 是名义权。因此 $B_\sigma\ge kw(\sigma)$。反过来，高度 $k$ 的列数至多为 $w(\sigma)$ 加整数权的舍入和间隙余量。其他每一高度的列数至多为统一间隙 $h_{\rm gap}$。高度数至多 $n_m$，盒数还多一个高度因子。用尺度界将各和的余量吸收到 $x^{60}$，得 $r_\sigma\le w(\sigma)+x^{60}$、$B_\sigma\le kw(\sigma)+x^{60}$。 [名义权给出的下界](/proof/notes?file=src%2FNew%2FData%2FWeights.lean#l29-datanominalweight_le_w_sub) · [整数权相对名义权的上界](/proof/notes?file=src%2FNew%2FData%2FWeights.lean#l36-dataw_le_nominalweight_add) · [Lean 源码 · 用高度 $k$ 的一项取下界，按高度求和取上界](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=163#L153)

### L168 Data.le_jetExponent

**拆开未耦合的盒数。** 固定 $j<m$、$p<x_1$ 非分裂以及排除集 $S$，令 $u=a/(pm)$。在位点 $\sigma$ 记 $A_\sigma=\kappa_\sigma(1)$，$B_\sigma,r_\sigma$ 如上，$t_\sigma=A_\sigma\mathbf1_{\sigma\notin S}$。总盒数 $L=\sum_\sigma(A_\sigma+B_\sigma)$。对正整数 $e$ 中奇数或 $p=d$ 的项求几何和，权 $\omega_p$ 乘上 $L/p^e$ 的和正好是定义中未耦合的主项。第 $e$ 阶局部要求来自

$$
(A_\sigma/p^e-w(\sigma'))_++k(w(\sigma)/p^e-w(\sigma'))_+,
\qquad \sigma'=\operatorname{place}(-p^e)\sigma.
$$

当 $p^e>L$ 时，这两项均为零，因为 $A_\sigma,kw(\sigma)\le L$ 且 $w(\sigma')\ge a/x_1\ge1$。 [引用引理 · 按可用指数求几何和](/proof/notes?file=src%2FNew%2FCurve%2FLiveSum.lean#l96-hassum_live_inv_pow) · [Lean 源码 · 分解盒数、局部要求与截断范围](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=191#L165)

**比较耦合与局部要求。** 先看 $1\le e\le H$ 的可用指数。第一项耦合为 $\min(t_\sigma/p^e,r_{\sigma'}+t_{\sigma'})$。若 $t_\sigma,t_{\sigma'}$ 同时非零，这是一个碰撞，用 $a/p^e$ 控制这项耦合，高度一的正部至多为 $A_\sigma/p^e$。若 $t_\sigma>0$ 而 $t_{\sigma'}=0$，由 $r_{\sigma'}\le w(\sigma')+x^{60}$，耦合与高度一的正部之和至多为 $A_\sigma/p^e+x^{60}$。若 $\sigma\in S\cap\mathcal T$，耦合为零，且 $L\ge a>p$，故 $e=1$ 在截断范围内。此时高度一的正部以外至少留有 $\min(a/p,w(\sigma'))\ge a/x_1$。若该处没有高度一的列，高度一的耦合及正部均为零。 [Lean 源码 · 比较高度一的四种情形](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=204#L192)

另一项耦合 $\min(B_\sigma/p^e,B_{\sigma'})$ 与 $k(w(\sigma)/p^e-w(\sigma'))_+$ 相加至多为 $B_\sigma/p^e+x^{60}$。若正部为零，直接用 $\min\le B_\sigma/p^e$。若为正，则用 $B_{\sigma'}\le kw(\sigma')+x^{60}$ 消去 $kw(\sigma')$，再用 $kw(\sigma)\le B_\sigma$。中间项 $r_\sigma/p^e\le u$，且 $x^{60}\le u$。$e=0,p=d$ 时也有耦合项。此时 $\sigma'=\operatorname{place}(-1)\sigma$，两端不会同为顶位点，也不会同为厚位点。在 $p=d$ 下，任意位点的非一列数满足 $r_\sigma\le u$，故前两个耦合项各至多 $u$。一端非厚，故 $\min(B_\sigma,B_{\sigma'})\le u$。所以零阶耦合总量至多 $3u\le4u$。 [Lean 源码 · 两端的列界、盒数界及零阶特例](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=204#L192)

**求和。** 在所有位点和指数上应用上面的比较。碰撞损失至多为 $\mathrm{coll}(p,S)$，排除的每个顶位点在一阶保留 $\omega_pa/x_1$。每个截断指数的余项至多 $4fu$，再加定义中的 $fn^3(H+1)$。尺度给出 $n^3\le u$ 和 $5(H+1)\le(\log b)^2$，故总余项至多 $fu(\log b)^2$。主项与局部要求的差即满足

$$
J_j(p,S)\ge\operatorname{gain}(p)/m-\mathrm{coll}(p,S)
+\omega_p|\mathcal T\cap S|a/x_1-fa(\log b)^2/(pm).
$$

[Lean 源码 · 逐项不等式求和并吸收统一余项](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=191#L171)

[Lean 源码](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=204#L168)

### L208 Data.IsMarked.sum_lowColumns_le

设 $j<m$，记 $S=\{\sigma:l(\sigma)\in\Lambda\}$。这些位点均非厚，所以 $r_\sigma\le a/x_1+x^{60}$。若 $p\le m$，尺度比较给出 $\mathfrak r\,r_\sigma\le a/(pm)$。若 $p>m$，则 $\mathfrak r=1$，而 $S$ 中有位点便有 $o_0\le1$。这时 $\operatorname{place}(-p)$ 模 $N_0$ 的类为 $1$，且任意 $\sigma\in S$ 都在某顶位点的 Frobenius 轨道上。因此它本身为顶位点，可用 $\mathfrak r\,r_\sigma\le a/(pm)+\mathbf1_{\sigma\in\mathcal T}a/x_1$。 [Lean 源码 · 区分 $p$ 与 $m$ 的大小并估计每个位点](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=221#L215)

在 $S$ 上求和，再加 $|\Lambda|\delta_p$。由 $|S|,|\Lambda|\le f$、$\delta_p=\mathfrak r f(n_m+\mathfrak r)$ 及数据尺度，$fa/(pm)+f\delta_p\le fa(\log b)^2/(pm)\le\operatorname{loss}(p)/m$。余下的是 $|\mathcal T\cap S|a/x_1$，这正是 jet 下界可用于抵销的贡献。 [Lean 源码 · 求和、比较标记个数并吸收费用](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=214#L206)

[Lean 源码](/?file=src%2FNew%2FColumns%2FJetExponentBound.lean&view=source&end=221#L208)
