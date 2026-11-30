# 虚二次域的构造、整数环与不同理想

记 $K=\mathbb Q(\omega)\subset\mathbb C$，其中 $\omega=i\sqrt d$。以下关于次数与整数环的结论使用 $d\equiv3\bmod4$，Gauss 和的结论另外使用 $d$ 为素数。 [虚二次域和生成元](#l52-quadfield "从这组定义或引理的第一条中文小节开始")

整数环的生成性来自对最小多项式导数、导子与不同理想的比较。 [数学证明 · 导数生成不同理想的判据](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean#l15-differentideal_eq_span_of_dvd)

## 二次特征标与圆分次数

### L14 素数类型的素性

素数类型中的元素带有其自然数值和素性证明。取后一个字段，便给出自然数值的素性实例。 [Lean 源码 · 从素数类型取素性字段](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L14)

### L20 chiK

对素数 $d$，取模 $d$ 的整数值二次 Dirichlet 特征标 `quadraticChar`。它在模 $d$ 单位上由平方类判定正负，非单位上取零。其取值和 Legendre 符号的等式在下一条 `chiK_eq_legendreSym` 中给出。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L20)

### L22 chiK_eq_legendreSym

特征标 $\chi_K$ 由 $\mathbb Z/d\mathbb Z$ 上的二次特征标定义。将自然数 $n$ 映入这个剩余域后，该定义的取值就是 Legendre 符号 $(n/d)$。 [Lean 源码 · 展开两种记法下的同一定义](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=22#L18)

### L26 quadTwist

将模 $N$ 的 $\chi$ 沿模数整除关系提升到模 $Nd$。把模 $d$ 的二次特征标经 $\mathbb Z\to\mathbb C$ 改成复值，同样提升到模 $Nd$。定义二次扭转为这两个提升的逐点乘积。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=27#L26)

### L31 entireL

按 $\chi$ 是否为主特征标分支。主特征标分支取 `DirichletCharacter.LFunctionTrivChar₁`，即 $(s-1)L(s,\chi)$ 的延拓。其余分支取 $L(s,\chi)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L31)

### L35 chowlaSelbergConst

用模 $1$ 的主特征标做二次扭转，得到模 $d$ 的复值二次特征标。取上一条定义的对应函数在 $1$ 处的对数导数，取其实部，再从 Euler–Mascheroni 常数中减去它。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L35)

### L40 PrimeSevenModEight

这是一个关于自然数 $d$ 的类型类。它继承 $d$ 为素数的证明，并保存 $d\bmod 8=7$ 的证明。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L40)

### L47 totient_mul_totient_le_finrank

设数域 $M$ 中有阶分别为 $n,d$ 的本原单位根，且 $(n,d)=1$。两根相乘所得单位根的阶为 $\operatorname{lcm}(n,d)=nd$。其圆分多项式在 $\mathbb Q$ 上不可约，所以它生成的子域次数为 $\varphi(nd)=\varphi(n)\varphi(d)$。由次数公式，这不超过 $[M:\mathbb Q]$。 [Lean 源码 · 本原根的最小公倍数、圆分不可约性和欧拉函数乘法性](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=49#L45)

## 虚二次域及其嵌入

### L52 QuadField

在 $\mathbb C$ 中取包含 $\mathbb Q$ 及 $i\sqrt d$ 的最小中间域，作为 `QuadField d`。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L52)

### L57 QuadField.sqrtNegD

在上述单生成中间域取指定的生成元。它在 $\mathbb C$ 中的像是 $i\sqrt d$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L57)

### L59 QuadField.sqrtNegD_sq

在 $\mathbb C$ 中有 $(i\sqrt d)^2=i^2(\sqrt d)^2=-d$。子域到 $\mathbb C$ 的包含单射，所以同一个平方关系在 $K$ 中成立。 [Lean 源码 · 在复数坐标中检查平方](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L59)

### L61 QuadField.isIntegral_sqrtNegD

元素 $i\sqrt d$ 是首一多项式 $X^2+d$ 的根，因此在 $\mathbb Q$ 上整。Lean 用等价的事实表达这一步，即它的正整数次幂已在 $\mathbb Q$ 中。 [Lean 源码 · 二次幂在基域内](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L61)

### L63 二次域是数域

$K$ 由一个在 $\mathbb Q$ 上整的元生成，所以是有限次扩张。因此 $K$ 具有数域结构。 [Lean 源码 · 从整元生成得到有限维](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=64#L63)

### L66 从模八降到模四

$d\equiv7\bmod8$ 蕴含 $d\equiv7\bmod4$，即 $d\equiv3\bmod4$。 [Lean 源码 · 模八同余蕴含模四同余](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L66)

### L70 d 非零

自然数 $0$ 模 $4$ 为 $0$。给定 $d$ 模 $4$ 为 $3$，所以 $d$ 非零。 [Lean 源码 · 用模四同余排除零](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L70)

### L72 QuadField.minpoly_sqrtNegD

首一多项式 $f=X^2+d$ 有根 $i\sqrt d$。因 $d>0$，它没有有理根，而二次多项式在域上可约就有根。所以 $f$ 不可约，恰为该生成元的最小多项式。 [Lean 源码 · 首一且不可约的消去多项式](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=74#L72)

### L76 QuadField.finrank_K

单生成代数扩张的次数等于生成元的最小多项式次数。代入上一条的二次最小多项式，得 $[K:\mathbb Q]=2$。 [Lean 源码 · 用最小多项式次数计算扩张次数](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=77#L76)

### L79 二次域全虚

若 $K$ 有实嵌入，则 $\omega$ 在其中的像是实数且平方为 $-d<0$，矛盾。因此所有无穷位均为复位。 [Lean 源码 · 用负的平方排除实嵌入](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=80#L79)

### L82 唯一的无穷位

总次数是各无穷位重数的和。全虚数域的每个无穷位重数为 $2$，而 $K$ 的次数为 $2$，所以恰有一个无穷位。$K\subset\mathbb C$ 的给定包含给出这个位点。 [引用引理 · 全虚数域的次数与无穷位数](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean#l35-finrank_eq_two_mul_card_infiniteplace) · [Lean 源码 · 构造唯一无穷位的实例](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=83#L82)

### L87 QuadField.embOfSqrt

给定特征零域 $M$ 中满足 $y^2=-d$ 的元素 $y$。最小多项式 $X^2+d$ 在 $y$ 处为零，于是从 $\mathbb Q[X]/(X^2+d)\simeq K$ 可定义把 $\omega$ 送到 $y$ 的 $\mathbb Q$-代数同态。因为源、目标都是域，该同态单射。 [Lean 源码 · 用最小多项式的根提升幂基映射](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=88#L85)

### L94 QuadField.nonempty_algHom_of_isPrimitiveRoot

若 $M$ 含本原 $d$ 次单位根 $\zeta$，便有本原加性特征 $a\mapsto\zeta^a$。取它与二次乘法特征标 $\chi_K$ 的 Gauss 和 $G=\sum_{a\bmod d}\chi_K(a)\zeta^a$。因为 $d\equiv3\bmod4$，$\chi_K(-1)=-1$，特征标非主。Gauss 和平方公式给出 $G^2=\chi_K(-1)d=-d$。所以可用上一条取 $y=G$，得到 $K\hookrightarrow M$。 [Mathlib 源码 · 二次 Gauss 和的平方](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/GaussSum.lean#L222-L225) · [Lean 源码 · 构造本原加性特征并调用 Gauss 和公式](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=97#L92)

### L99 QuadField.four_dvd_d_add_one

由 $d\equiv3\bmod4$ 得 $d+1\equiv0\bmod4$，即 $4\mid d+1$。 [Lean 源码 · 模四同余](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L99)

### L101 二次扩张实例

二次扩张的次数条件就是 $[K:\mathbb Q]=2$，直接代入前面的次数公式。 [Lean 源码 · 二次扩张的次数条件](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L101)

### L103 CM 域实例

$\mathbb Q$ 全实，而 $K/\mathbb Q$ 是全虚二次扩张。按 CM 扩张的定义，$K$ 是 CM 域。 [Lean 源码 · 从全实底域的全虚二次扩张取得 CM 结构](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L103)

## 共轭、范数与整数环

### L105 QuadField.coe_star_eq_conj

CM 域的共轭在任一复嵌入下变成复共轭。将此性质用于给定的包含 $K\hookrightarrow\mathbb C$，得到所陈述的相容性。 [Lean 源码 · 复嵌入与 CM 共轭相容](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=106#L105)

### L108 QuadField.star_sqrtNegD

$i\sqrt d$ 是纯虚数，所以其复共轭为 $-i\sqrt d$。由复嵌入的单射性，$\bar\omega=-\omega$ 在 $K$ 中成立。 [Lean 源码 · 生成元的共轭](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L108)

### L110 QuadField.abs_norm_eq_norm_sq

$K$ 有唯一复位。范数绝对值是各复嵌入成对乘积的绝对值，在这里便是 $|x\bar x|=|x|^2$。 [Lean 源码 · 在唯一复位化简范数乘积](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=111#L110)

### L113 QuadField.absNorm_span_eq_mul_star

对代数整数 $y$，主理想 $(y)$ 的绝对范数等于元素范数的绝对值。由上一步，它在复嵌入下等于 $|y|^2=y\bar y$。比较两边在复嵌入中的像，得到源码所用的等式。 [Lean 源码 · 主理想范数与元素范数](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=114#L113)

### L117 QuadField.c₀

取 $c_0=(1+\omega)/2$。由 $\omega^2=-d$，

$$
c_0^2-c_0+\frac{d+1}{4}=0 .
$$

因为 $4\mid d+1$，这是首一整数多项式，所以 $c_0$ 是代数整数。 [Lean 源码 · 用首一二次多项式构造整元](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=118#L116)

### L120 QuadField.coe_c₀

把构造出的整数 $c_0$ 映回数域，按定义就是 $(1+\omega)/2$。 [Lean 源码 · 取代数整数的底层元素](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L120)

### L122 QuadField.star_c₀

对 $c_0=(1+\omega)/2$ 作共轭，得到 $(1-\omega)/2=1-c_0$。 [Lean 源码 · 用生成元的共轭](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L122)

### L124 QuadField.c₀_mul_one_sub

乘积 $c_0(1-c_0)=(1-\omega^2)/4=(d+1)/4$，也就是定义 $c_0$ 时的首一多项式的常数项。 [Lean 源码 · 两个互补整元的乘积](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L124)

### L128 QuadField.sqrtNegDInt

在 $\operatorname{QuadField}(d)$ 的整数环中定义 $2c_0-1$。代入 $c_0=(1+\sqrt{-d})/2$，可见该元素在数域中的像为 $\sqrt{-d}$。运算在整数环内给出其整性。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L128)

### L130 QuadField.sqrtNegDInt_sq

整数环中的 $\omega_{\rm int}=2c_0-1$ 在数域中的像是 $\omega$，其平方为 $-d$。整数环的包含单射，故平方关系在整数环中成立。 [Lean 源码 · 将平方关系拉回整数环](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=130#L126)

### L134 QuadField.different_eq_span_and_adjoin_c₀

设 $d$ 为素数且 $d\equiv7\bmod8$。$c_0$ 的虚部非零，因此 $c_0\notin\mathbb Q$。因为 $K/\mathbb Q$ 是二次扩张，$c_0$ 生成整个数域。取首一整数多项式 $f(X)=X^2-X+(d+1)/4$，有 $f(c_0)=0$、$f'(c_0)=2c_0-1=\omega_{\rm int}$。

令 $I=(\omega_{\rm int})$。由于 $\omega_{\rm int}^2=-d$，有 $d\in I^2$。$d$ 为有理素数，故整除判据给出 $I\mid\mathfrak D_{\mathcal O_K/\mathbb Z}$。此时可用整生成元的导数判据。它说若元素生成数域、首一消去多项式在该元素处的导数生成的理想已整除不同理想，那么该理想恰是不同理想，且这个元素生成整数环。于是

$$
\mathfrak D_{\mathcal O_K/\mathbb Z}=(2c_0-1),\qquad
\mathcal O_K=\mathbb Z[c_0].
$$

[引用引理 · 素数属于理想平方时的不同理想整除](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean#l47-dvd_differentideal_of_mem_sq) · [引用引理 · 首一多项式导数的生成判据](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean#l15-differentideal_eq_span_of_dvd) · [Lean 源码 · 检验不同理想和整数环的条件](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=139#L132)
