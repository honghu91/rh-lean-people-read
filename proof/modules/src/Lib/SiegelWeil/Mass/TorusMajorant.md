# 有限 Gauss 和的理想分层估计

记 $\mathcal O=\widehat{\mathcal O}_E$、$V=\operatorname{vol}(\mathcal O)$。本节以字符的导子理想控制单点 Gauss 和，再按导子指数对整个自共轭有限阿代尔空间积分。 [Gauss 和积分界的陈述](#l73-lintegral_gauss_sum_le_idealzeta)

## 字符的对偶整群与理想 ζ 和

### L19 codifferent

令 $\mathfrak C_M$ 为自共轭的有限阿代尔 $b$ 中满足 $\psi_f(Mbr)=1$ 对所有 $r\in\mathcal O$ 成立的元素。加性字符把和变成积、把负号变成逆，故这组元素包含零且对加法和取负封闭。这也是条件 $Mb$ 属于标准字符的余不同理想。 [Lean 源码 · 对偶整群的定义和加法封闭性](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=20#L17)

### L24 isOpen_codifferent

因为乘 $M$ 连续，$b$ 满足 $Mb\in\mathcal O$ 构成自共轭空间中零的开邻域。对于这些 $b$，$Mbr$ 对每个 $r\in\mathcal O$ 都整，标准有限字符取值为 $1$。因此 $\mathfrak C_M$ 包含零的开邻域，作为加法子群必开。 [Lean 源码 · 用整环的原像构造开邻域](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=25#L22)

### L29 isCompact_codifferent

设 $M$ 可逆。取不同理想的非零绝对范数 $d$，该整数属于不同理想。若 $b\in\mathfrak C_M$，由标准有限字符的对偶公式有 $dMb\in\mathcal O$。因为 $dM$ 可逆，该条件将 $b$ 限制在一个紧集内。$\mathfrak C_M$ 又是开子群，因而闭，所以在该紧集内为闭子集并且紧。 [引用引理 · 对偶性用不同理想判别](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean#l25-forall_%CF%88f_mul_eq_one) · [Lean 源码 · 以可逆元的缩放控制紧支撑](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=32#L27)

### L35 自共轭有限阿代尔上的测度

$\mathfrak C_1$ 是含零的紧开加法子群。取以 $\mathfrak C_1$ 作为归一化紧开集的加法 Haar 测度，作为自共轭有限阿代尔的体积测度。 [Lean 源码 · 选取 Haar 测度的归一化集合](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=36#L34)

### L38 体积是加法 Haar 测度

归一化构造直接给出加法 Haar 性质，可用于平移不变性和紧集测度有限性。 [Lean 源码 · 继承归一化 Haar 测度的实例](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source#L38)

### L40 volume_codifferent

所选 Haar 测度以 $\mathfrak C_1$ 归一化，故 $\mathfrak C_1$ 的体积等于 $1$。 [Lean 源码 · 归一化集合的体积](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source#L40)

### L48 idealZeta

对有限指数理想 $I$，用商 $\lvert R/I\rvert$ 给出其指数 $d_I$。理想 ζ 和为所有此类理想的 $d_I^{-s}$ 之和，取值允许为无穷，使所有非负项的求和在得到收敛界之前已有定义。 [Lean 源码 · 以有限商指数定义理想 ζ 和](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=48#L46)

### L50 le_two_of_pow_le_ofReal

若 $x\le1$，则已知 $x\le2$。若 $x>1$，则 $x\le x^{\mu+1}\le1+2^{-e}\le2$，同样得到所需结论。 [Lean 源码 · 正幂单调及右端常数界](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=51#L50)

### L55 lintegral_le_idealZeta_mul

对有限指数理想 $I$ 写 $d_I=[R:I]$，$\zeta_R(\mu)=\sum_I d_I^{-\mu}$。假设 $\zeta_R(\mu)\le2$，且对几乎每个 $x\in X$，存在一个 $I$ 使 $x\in S(I)$ 且 $d_I^\mu f(x)\rho(S(I))\le V_0$。在 $S(I)$ 中取满足这条不等式的子集 $S'(I)$。有限 $\zeta_R(\mu)$ 使这些有正权的理想至多可数，而 $S'(I)$ 几乎处处覆盖 $X$。若 $0<\rho(S(I))<\infty$，则

$$
\int_{S'(I)} f\,d\rho\le
\frac{V_0 d_I^{-\mu}}{\rho(S(I))}\rho(S'(I))
\le V_0 d_I^{-\mu}.
$$

当 $\rho(S(I))=0$ 时左边为零。当 $\rho(S(I))=\infty$ 且 $V_0$ 有限时，$S'(I)$ 上 $f=0$。$V_0=\infty$ 时总界直接成立。对可数覆盖使用非负积分的次可加性，就得到 $\int_X f\,d\rho\le V_0\zeta_R(\mu)$。 [Lean 源码 · 按满足点界的理想分割覆盖并积分](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=64#L53)

### L66 coe_stdLattice

标准整格的向量条件是每个坐标属于 $\mathcal O$，故其底集正是各坐标均取 $\mathcal O$ 的直积。 [Lean 源码 · 标准整格与笛卡儿积的等式](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source#L66)

[Lean 源码](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=68#L66)

## 导子界与积分

### L73 lintegral_gauss_sum_le_idealZeta

设 $\zeta_{\mathcal O}(\mu)\le2$。对自共轭 $b$，取加性字符 $\xi_b(r)=\psi_f(br)$ 在整环 $\mathcal O$ 上的导子理想

$$
I_b=\{r\in\mathcal O:\xi_b(rt)=1\ \text{对一切 }t\in\mathcal O\}.
$$

它是开理想，因为 $br\in\mathcal O$ 时条件成立，而乘 $b$ 连续。在紧加法群中开子群有有限指数。固定有限指数理想 $I$，使 $\xi_b$ 可经 $\mathcal O/I$ 因子化的这些 $b$，至多落在 $[\mathcal O:I]$ 个 $\mathfrak C_1$ 的陪集中。同一个商群字符的两个 $b$ 相差一个 $\mathfrak C_1$ 元素，而有限加法群的字符数等于群阶。故相应集合的测度至多 $d_I=[\mathcal O:I]$。 [Lean 源码 · 构造导子并按商群字符覆盖](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=92#L77)

令 $G(b)=\int_{\mathcal O}\psi_f(bw\bar w/2)\,dw$。展开 $|G(b)|^2$，用平移把两个变量写成 $w+x$ 和 $w$。相位差含常数项 $bx\bar x/2$，另一部分经半迹公式化为线性字符 $w\mapsto\psi_f(b\bar x w)$。在 $\mathcal O$ 上积分，非平凡字符的积分为零。因此只保留 $\bar x\in I_b$ 的 $x$。$\psi_f$ 在共轭下不变，加上 $\bar b=b$ 可知 $I_b$ 在共轭下稳定。于是

$$
|G(b)|^2\le V\operatorname{vol}(I_b)=V^2/d_{I_b}.
$$

秩 $n$ 的积分是 $G(b)^n$ 乘一个模为 $1$ 的相位，其模至多 $V^n d_{I_b}^{-n/2}$。由 $n\ge2(\mu+1)$，此界与 $d_{I_b}^\mu$ 及该类的测度上界 $d_{I_b}$ 相乘至多 $V^n$。将此点界代入理想分层积分公式，即得总积分至多 $\zeta_{\mathcal O}(\mu)V^n$。 [引用引理 · 整子群上非平凡字符的积分为零](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean#l60-setintegral_char) · [Lean 源码 · 展开模平方并用导子指数上界](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=107#L93)

[Lean 源码](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=107#L73)

### L111 idealZeta_intAdeles_pow_le

对 $\mathcal O$ 的有限指数理想 $I$，其缩回整数环 $\mathcal O_E$ 的理想含有整数 $d_I=[\mathcal O:I]$，因为有限加法商群由其阶消去。紧整阿代尔与整数环的约化商同构给出 $\mathrm N(I\cap\mathcal O_E)=d_I$，而缩回在这些理想上单射。因此 $\zeta_{\mathcal O}(\sigma)\le\zeta_E(\sigma)$。 [引用引理 · 整阿代尔与整数环的约化商](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l381-bijective_quot_%C3%B4) · [Lean 源码 · 将理想和重编为全局理想和的子和](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=126#L113)

设 $n[E:\mathbb Q]\le2^v$，取 $\sigma=u+v+4$。在实数 $\sigma\ge2$，全局 ζ 和等于所有系数取 $1$ 的 Euler 乘积。由该乘积的对数界，

$$
n\log\zeta_E(\sigma)\le 2n[E:\mathbb Q]\,2^{2-\sigma}
\le 2^{-(u+1)}
\le \log(1+2^{-u}).
$$

末式由 $\int_0^a(1+t)^{-1}dt\ge a/2$ 对 $a=2^{-u}\in[0,1]$ 得到。取指数并用前面的大小比较，得到 $\zeta_{\mathcal O}(u+v+4)^n\le 1+2^{-u}$。 [引用引理 · Euler 乘积的对数估计与理想和](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean#l225-abs_log_norm_eulerprod_le "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 整理对数界的指数](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=125#L118)

[Lean 源码](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=125#L111)

## 主 idèle 与无穷位的可积控制

### L130 principalAdeleUnits

把 $E^\times$ 对角嵌入阿代尔单位群，所取的子群是该群同态的像，即主 idèle 子群。 [Lean 源码 · 主 idèle 子群的定义](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=130#L129)

### L132 主 idèle 子群离散

主 idèle 的底层阿代尔属于有理阿代尔的对角离散子群。忘去单位结构的映射连续且单射。对每个主 idèle，取隔开其底层有理点与其余有理点的开邻域，再取原像，便得到在主 idèle 子群中隔开该点的开邻域。 [Lean 源码 · 将有理阿代尔的离散性拉回单位群](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=134#L132)

### L136 piUnits_val_apply_ne_zero

$a$ 是函数环 $\mathbb C^\iota$ 的单位，故 $a a^{-1}=1$。取第 $x$ 个坐标，得到 $a_x(a^{-1})_x=1$，特别地 $a_x\ne0$。 [Lean 源码 · 逐坐标读取单位条件](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source#L136)

### L140 integrable_prod_inv_one_add_log_sq

映射 $a\mapsto (\log|a_x|)_x$ 将 $(\mathbb C^\times)^\iota$ 乘法送到 $\mathbb R^\iota$ 加法，且覆盖所有实向量，因为可取 $a_x=e^{t_x}$。因此 Haar 测度的推前对平移不变。它在紧集上有限，因为紧集 $K$ 的原像由 $(t,\theta)\mapsto(e^{t_x}\theta_x)_x$ 将 $K\times(S^1)^\iota$ 映出，仍为紧集。故推前是 Lebesgue 测度的有限常数倍。各坐标上的 $(1+t_x^2)^{-1}$ 可积，由有限乘积积分可知它们的乘积可积。由推前换元，得到原函数 $\prod_x(1+(\log|a_x|)^2)^{-1}$ 可积。 [Lean 源码 · 以紧相位参数验证局部有限，再推前 Haar 测度](/?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean&view=source&end=150#L138)
