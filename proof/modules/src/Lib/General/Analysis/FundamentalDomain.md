# 紧商的 Fourier 反演与阿代尔乘积基本域

设 $B_0$ 为拓扑交换加法群 $B$ 的子群，$B/B_0$ 紧，记 $\langle F\rangle$ 为连续周期函数在该商 Haar 概率测度下的平均。 [数学证明 · 紧商上的 Haar 平均与平移](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPeriodicMean.lean)

## 字符与 Fourier 系数

### L19 IsDualFamily

给定加法群 $I$，一族 $\chi_i$ 是对偶字符族，若它们连续且 $B_0$ 周期，每个 $\chi_i$ 是取值在单位圆的加法字符，$i\mapsto\chi_i$ 也将加法变为逐点乘法。另有两个分离条件。若所有 $\chi_i(x)$ 都是一，则 $x\in B_0$。若 $\chi_i$ 在全群恒等于一，则 $i=0$。 [Lean 源码 · 规定字符的乘法性、周期性和两个分离条件](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=25#L17)

### L29 stone_weierstrass_span

设 $M\subset C(K,\mathbb C)$ 是含单位函数的乘法子幺半群，且在共轭下封闭。其复线性跨度含常数并对乘法、共轭封闭，因而是自伴子代数。若 $M$ 分离紧空间 $K$ 的点，该代数也分离点。复 Stone–Weierstrass 定理给出它在一致范数下稠密。 [Lean 源码 · 由含共轭的乘法族生成自伴子代数并应用稠密性定理](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=34#L27)

### L36 IsDualFamily.zero_apply

指标的乘法性给出 $\chi_0(x)=\chi_0(x)^2$，而其模为一，故消去非零因子得 $\chi_0(x)=1$。 [Lean 源码 · 用模为一消去幂等式中的因子](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=37#L36)

### L39 IsDualFamily.conj_apply

由 $\chi_i(x)\chi_{-i}(x)=\chi_0(x)=1$，得 $\chi_{-i}(x)=\chi_i(x)^{-1}$。单位圆上取逆就是取复共轭，故 $\overline{\chi_i(x)}=\chi_{-i}(x)$。 [Lean 源码 · 从负指标得到逆字符，再换成共轭](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=40#L39)

### L44 IsDualFamily.quotMean_eq_ite

当 $i=0$，字符恒为一，故平均为一。若 $i\ne0$，可取 $a$ 使 $\chi_i(a)\ne1$。Haar 平移不变性和字符乘法性给出 $\langle\chi_i\rangle=\chi_i(a)\langle\chi_i\rangle$，于是 $\langle\chi_i\rangle=0$。 [数学证明 · 周期函数的平均对平移不变](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPeriodicMean.lean#l54-quotmean_translate) · [Lean 源码 · 用非平凡的平移因子消去平均](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=46#L44)

### L50 IsDualFamily.tsum_coeff_eq_quotMean

设 $c_i$ 绝对可和，可数指标族的频率为 $\xi(i)$。因为 $|\chi_{\xi(i)}|=1$，级数 $\sum_i c_i\chi_{\xi(i)}$ 一致绝对收敛，且各项的绝对积分和小于无穷。可以逐项取平均。上一条使每个 $\xi(i)\ne0$ 的项消失，只留下 $\sum_{\xi(i)=0} c_i$。 [Lean 源码 · 交换求和与积分，再应用字符正交](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=53#L48)

### L56 IsDualFamily.isContPeriodic_mul

字符和 $F$ 均连续且 $B_0$ 周期，其积也连续，平移任意 $\gamma\in B_0$ 时两个因子都保持。 [Lean 源码 · 检查积函数的连续和周期性](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=57#L55)

### L59 IsDualFamily.mul_quotMean_translate

对 $x\mapsto\chi_i(x)F(x)$ 的平均作平移 $a$。展开 $\chi_i(x+a)=\chi_i(a)\chi_i(x)$，再将常因子提出积分，得到

$$
\chi_i(a)\big\langle\chi_i(x)F(x+a)\big\rangle
=\langle\chi_i F\rangle.
$$

[Lean 源码 · 平移整个积函数后提出字符值](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=61#L59)

### L66 IsDualFamily.fourier_inversion

设 $F$ 连续周期，$a_i=\langle\chi_i F\rangle$ 绝对可和。令 $e_i=\chi_{-i}$，视为商上的函数。由字符正交，$\int\overline{e_i}e_j$ 是 $i=j$ 时的一，否则为零，所以这些字符是正交归一族。它们含常数一、乘法及共轭封闭。对不同商类，取代表差 $x$，它不在 $B_0$，所以某字符在该差上不等于一。这说明字符分离商类。由 Stone–Weierstrass，字符的线性跨度在连续函数中一致稠密，进而在 Haar 的 $L^2$ 空间中稠密。故 $e_i$ 是完备正交归一族。 [Lean 源码 · 用字符分离点和一致稠密性构造 Hilbert 基](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=80#L72)

按定义 $\int\overline{e_i}F=a_i$，所以 Hilbert 基展开在 $L^2$ 中给出 $F$。又 $|e_i|=1$，$\sum_i |a_i|<\infty$，故级数也一致绝对收敛到一个连续函数。两极限在 $L^2$ 中相等。Haar 测度在每个非空开集上正，所以两个连续函数若给出同一个 $L^2$ 元，就在每一点相同。由此得到

$$
F(x)=\sum_i a_i\chi_{-i}(x)
$$

对所有 $x$ 成立。 [Lean 源码 · 以绝对范数可和性把 Hilbert 展开提升为点态级数](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=72#L63)

[Lean 源码](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=80#L66)

### L85 IsDualFamily.eq_zero_of_coeff

设 $m_i=\langle\chi_iF\rangle\ne0$。若某对 $(a,c)$ 满足 $c F(x+a)=F(x)$ 对所有 $x$ 成立，则 $c\langle\chi_i(x)F(x+a)\rangle=m_i$。另一方面，平移公式给出同一个积分乘 $\chi_i(a)$ 也等于 $m_i$。积分非零，故 $\chi_i(a)=c$。所以任何可能非零的系数都对应字符满足题设的所有平移相容条件。但题设使这些系数为零，矛盾。于是所有 $m_i=0$。零系数族绝对可和，用上一条反演，得到 $F=0$。 [Lean 源码 · 消去非零系数推出相容条件，再对零系数反演](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=90#L82)

## 商平均与格基本域

### L98 average_quotMeasure_eq_quotMean

设 $B_0$ 是离散子群，$\mu$ 是 $B$ 的加法 Haar 测度，所得商积分测度有限。把加权测度 $B_0.\mathrm{qms}(\mu)$ 沿商投影送到 $B/B_0$。由商测度的平移公式，该推前仍平移不变。它非零且有限，所以除以总质量就等于商群的 Haar 概率测度。周期函数下降到商后，两边的积分都计算其同一个归一化平均。 [数学证明 · 轨道测度的平移公式](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l153-identdistrib_orbitmeasure_comp) · [Lean 源码 · 推前到商群并用 Haar 唯一性归一化](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=106#L95)

### L111 quotMean_tsum_eq_integral

设 $F$ 在 $B$ 上可积，周期和 $G(x)=\sum_{\gamma\in B_0}F(\gamma+x)$ 处处收敛且连续周期。Weil 展开把 $\int_B F$ 写成沿 $B_0$ 的计数积分再对商积分。由原函数的可积性和保测展开，可用 Fubini，所以内层计数积分就是 $G$，商积分为 $\int_B F$。除以商测度总质量并用上一条，得到

$$
\langle G\rangle=\frac{1}{\operatorname{vol}(B_0\backslash B)}
\int_B F\,d\mu .
$$

[Lean 源码 · 展开积分再将商测度归一为 Haar 概率](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=114#L108)

### L119 exists_fundDomain_prod

设 $j=(j_1,j_2):E\to V\times W$ 为加法映射，$j_1$ 是保测实线性坐标下的 Minkowski 嵌入，$O\subset W$ 为子群，$j_2^{-1}(O)=J$ 是可逆分式理想，且 $W=j_2(E)+O$。用 $J$ 的 Minkowski 格基构造半开平行多面体，再经该保测变换送到 $V$，记所得为 $F$。它有界可测，体积为 $\operatorname{Nm}(J)2^{-r_2}\sqrt{|\operatorname{disc}E|}$。 [Lean 源码 · 用分式理想的 Minkowski 格基得到基本域和体积](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=128#L116)

对给定 $(v,w)$，先取 $a$ 使 $w-j_2(a)\in O$。这个有限坐标的条件允许再平移的数域元素恰为 $J$。对 $v-j_1(a)$ 取唯一的 $j_1(J)$ 平移落入 $F$，便得到对 $(v,w)$ 使两坐标同时进入 $F\times O$ 的平移。若另有一个这样的平移，两数域参数之差在 $J$，而它们的无穷分量处于同一 $J$ 轨道的基本域，故由基本域唯一性知两者相同。 [Lean 源码 · 先选择有限部分的代表，再用无穷格基本域取得唯一平移](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=132#L129)

[Lean 源码](/?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean&view=source&end=132#L119)
