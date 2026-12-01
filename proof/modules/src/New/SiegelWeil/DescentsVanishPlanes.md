# 添加双曲平面时下降仍然为零

### L17 eq_zero_of_heckePolyOp_eq_zero

设 $F$ 有界，在分裂位点 $w$ 球形，且 $H_w(X)F=0$。记 $q=q_w$、$m$ 为表示所在的秩。将 Hecke 算子展开成由剩余空间的子空间编号的平移和。零子空间的系数为 $1$。将这个平移挪到等式一侧，对其余项取绝对值并以 $\|F\|_\infty$ 控制。每个点都满足

$$
|F(g)|\le \|F\|_\infty
\left(\prod_{i=0}^{m-1}(1+q^i|X|)-1\right),
$$

其中乘积来自有限域上的 $q$ 二项式公式。 [Lean 源码 · 球形展开与同一有界上确界](/?file=src%2FNew%2FSiegelWeil%2FDescentsVanishPlanes.lean&view=source&end=28#L14) · [球形 Hecke 的子空间展开](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean#l32-heckepolyop_eq_sum)

由 $q^{m+1}|X|\le1$，

$$
|X|\sum_{i<m}q^i\le \frac{1}{q(q-1)}\le \frac12<\log2.
$$

对非负 $t$ 用 $1+t\le e^t$，知乘积小于 $2$，括号严格小于 $1$。取上确界，得 $\|F\|_\infty=0$。 [Lean 源码 · 几何级数把平移总权压到 $1$ 以下](/?file=src%2FNew%2FSiegelWeil%2FDescentsVanishPlanes.lean&view=source&end=28#L24)

### L35 DescentsVanish.integral_sourceTerm_eq_zero

设在较小空间 $W$ 上的全部允许下降为零。对较大空间上的点 $g$ 作适配抛物群的 Iwasawa 分解，依次有幺幂根基、Levi 块和紧群元。对数据取来源零项时，选定坐标的零值使幺幂根基的作用消失。Levi 公式留下较小群上的 Weil 作用与一个标量，紧群元则只改变参与计算的测试数据。 [Lean 源码 · Iwasawa 分解及零项变换](/?file=src%2FNew%2FSiegelWeil%2FDescentsVanishPlanes.lean&view=source&end=44#L35) · [Levi 与幺幂根基的零项公式](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l325-spacesplittingsourceterm_levi "从这组定义或引理的第一条中文小节开始")

紧作用保住指定的真空投影，且将混合模型在零坐标取值也保持所需的投影条件。因此这一积分是允许的较小空间下降乘标量，由原假设为零。 [Lean 源码 · 保持投影并应用较小空间的消失](/?file=src%2FNew%2FSiegelWeil%2FDescentsVanishPlanes.lean&view=source&end=44#L42)

### L49 descentsVanish_add_planes

设 $V$ 定号、秩 $n$，原来源 $W$ 秩 $r$。在适配分解中将 $p$ 个双曲平面加入来源，得 $W'$，秩 $m=r+2p$。假设 $n>2r+2p+3$，在分裂处 $w$ 的共轭处 $\bar w$ 有真空条件，且 $a$ 的基变换在该处不分歧。设 $Y$ 为在 $w$ 球形的自守函数，满足 $H_w(X)Y=0$，其中 $|X|=q^{(r+2-2n)/2}$。假设较小来源配角色 $a$ 的允许下降均为零，欲证较大来源配 $a\upsilon^p$ 时的对应结论。对 $p$ 归纳。$p=0$ 时来源零项就是原来源的数据，上条给出结论。对 $p>0$，由连续性及允许数据的张成性质，只需考虑由一个实多项式向量与一个有限真空平移构成的测试数据，记下降函数为 $F$。 [约定允许的下降数据](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FDescentsVanishDef.lean#l11-descentsvanish) · [Lean 源码 · 归纳和测试数据的约化](/?file=src%2FNew%2FSiegelWeil%2FDescentsVanishPlanes.lean&view=source&end=63#L46)

**把 Hecke 消去关系从 $Y$ 传到 $F$。** 球形 Hecke 转移用于 $\bar w$ 的真空位点，配对的伴随公式把 $Y$ 上的 $H_w(X)$ 移到核上。设 $k=n-m$。转移把核侧算子写成 $k$ 个 Tate 因子的乘积，乘来源侧在某个 $X'$ 的 Hecke 算子，其中 $|X'|=q^{k/2}|X|$。第 $i$ 个 Tate 因子为 $1-\alpha_i$，且 $|\alpha_i|=q^{i+m/2}|X|$，$0\le i<k$，因为不分歧自守角色的局部值范数为 $1$。由

$$
q^{i+m/2}|X|\le q^{k-1+m/2+(r+2-2n)/2}=q^{-p}<1
$$

知各因子都可约去。因此 $F$ 球形且 $H_w(X')F=0$。另有 $q^{m+1}|X'|=q^{r+p+2-n/2}\le1$，只需证明 $F$ 有界，即可由上一最大值估计得 $F=0$。 [Lean 源码 · Hecke 转移、伴随及指数比较](/?file=src%2FNew%2FSiegelWeil%2FDescentsVanishPlanes.lean&view=source&end=79#L64) · [真空数据上的 Hecke 转移](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean#l86-hecke_transfer_of_equivariant) · [有界函数的消去](#l17-eq_zero_of_heckepolyop_eq_zero)

**用去零项后的核控制增长。** 每次从适配分解中取一个双曲平面。零项算子等于沿该平面的一族幺幂平移在有理向量商上取平均。因此对测试向量 $\Phi$，泛函

$$
\ell(\Phi)=\theta(\Phi)-\theta(\operatorname{zeroTerm}(\Phi))
$$

可用 $\theta(\Phi)-\theta(\rho(b)\Phi)$ 对各平移 $b$ 的共同上界来控制。取来源点的高度为 $H$。若 $H>2$，选择一个短的非零有理各向同性向量，并用 Witt 延拓把适配平面的各向同性方向移到这个向量。对定号目标使用有统一长度界的短基。由有理群不变性，移过来源点后下降值相同。经过这个移动，短向量与短基给出核估计要求的长度乘积界。去零项后的泛函具有中等增长，且上述平均差条件适用，因此对固定测试数据，核估计在衰减指数取 $0$ 时给出与来源点无关的上界。 [Lean 源码 · 平均差、短各向同性向量和核估计](/?file=src%2FNew%2FSiegelWeil%2FDescentsVanishPlanes.lean&view=source&end=104#L80) · [核估计的条件与推导](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean#l80-exists_norm_name_le)

**恢复整条下降。** 这个零项的积分，经适配分解，正落在只加 $p-1$ 个平面的来源上。归纳假设和上一条零项积分消失给出该项为零。因此 $F$ 的取值就是去零项的核与 $Y$ 的积分。目标定号使 $Y$ 有有界见证和有限体积积分所需的条件，刚得到的统一界在积分后仍给 $F$ 的共同上界。由前面的 Hecke 消去和 $X'$ 条件，$F$ 处处为零，完成归纳。 [Lean 源码 · 归纳消去零项与有界性](/?file=src%2FNew%2FSiegelWeil%2FDescentsVanishPlanes.lean&view=source&end=109#L105)

[Lean 源码](/?file=src%2FNew%2FSiegelWeil%2FDescentsVanishPlanes.lean&view=source&end=109#L49)
