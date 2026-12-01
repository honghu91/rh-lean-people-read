# 用有限域元素命名字符与环面平均

在有限域乘法群上，根命名把字符乘法与域元素乘法对应起来。对尖型函数，乘以 Hall 的 Möbius 函数后，可把一般线性群的平均化成扩域乘法群的平均。

### L29 thetaChar_spec

若 $Q\ge2$ 且 $x^{Q-1}=1$，由 $T$ 保乘法，$T(x)$ 是 $(Q-1)$ 次单位根。$\zeta=\exp(2\pi i/(Q-1))$ 生成这组复单位根，所以存在 $e$ 使 $T(x)=\zeta^e$。$\theta_x$ 按定义用满足该等式的指数 $e$ 取 $T^e$。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean&view=source&end=31#L26)

### L36 thetaChar_apply_pow

设 $Q\ge2$、$x^{Q-1}=1$，且 $N=(Q-1)m>0$、$T(z)=\exp(2\pi ia/N)$。则 $T(z^m)=\zeta^a$。由上条的 $T(x)=\zeta^e$ 和 $\theta_x=T^e$ 得 [命名字符的指数](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean#l29-thetachar_spec)

$$
\theta_x(z^m)=(\zeta^a)^e=(\zeta^e)^a=T(x)^a.
$$

[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean&view=source&end=40#L33)

### L43 thetaChar_mul

设 $x,y,z$ 都是 $(Q-1)$ 次单位根，且 $Q\ge2$。写 $T(z)=\zeta^a$。用幂公式中 $m=1$ 的情形得 $\theta_{xy}(z)=T(xy)^a=T(x)^aT(y)^a$，再把两因子分别写回 $\theta_x(z),\theta_y(z)$。 [命名字符的幂公式](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean#l36-thetachar_apply_pow) · [Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean&view=source&end=45#L42)

### L48 thetaChar_eq_apply_norm_pow

设 $Q\ge2$、$x^{Q-1}=1$、$m=Q^r\ge2$、$y=x^a$，令 $D=\sum_{j=0}^{r-1}Q^j$。于是 $m-1=(Q-1)D$，且 $y^{m-1}=1$。若 $z^{m-1}=1$，可写 $T(z)=\exp(2\pi ib/(m-1))$。用规模 $m$ 的幂公式得 $\theta_{y,m}(z)=T(y)^b$，用规模 $Q$ 的幂公式得 $\theta_{x,Q}(z^D)=T(x)^b$。因 $T(y)=T(x)^a$，前者是后者的 $a$ 次幂。$D$ 是相应有限域范数的指数。 [命名字符的幂公式](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean#l36-thetachar_apply_pow) · [Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean&view=source&end=51#L47)

### L55 charName

设 $T$ 忠实。对 $a\in k^\times$，用 $Q=|k|$ 形成 $\theta_a$ 并限制到 $k$，由 L43 得到乘法映射。若该限制平凡，取 $k^\times$ 的生成元计算。$T$ 将它送到原始 $(Q-1)$ 次单位根，所以命名指数必为 $Q-1$ 的倍数，继而 $T(a)=1$、$a=1$。映射因此单射。底域单位群和复乘法字符群均有 $Q-1$ 个元素，故映射为双射，定义 $\mathrm{charName}$ 为其逆。[Lean 源码 · 构造](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean&view=source&end=62#L53)

### L68 thetaChar_charName

以 $\mathrm{charName}(\chi)$ 命名字符后再限制到底域，是应用 L55 的双射及其逆，因此恰恢复 $\chi$。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean&view=source&end=69#L66)

### L71 charName_pow_eq_one

$\mathrm{charName}$ 为乘法同构，故 $\chi^M=1$ 推出 $\mathrm{charName}(\chi)^M=\mathrm{charName}(1)=1$。取其在底域中的值即得结论。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean&view=source&end=72#L71)

### L81 rankInner_greenCuspidal_mulMu

设 $L/k$ 是有限域扩张，$d=[L:k]$，$\phi:L\hookrightarrow K$，记 $m_z$ 为 $L$ 上乘以 $z$ 的 $k$ 线性映射。令 $\mu$ 为 Hall 的 Möbius 函数，$C_\eta$ 为 Green 尖型函数。要证明

$$
\langle C_\eta,B\mu\rangle_d
=\frac1{|L^\times|}\sum_{z\in L^\times}
\overline{\eta(\phi z)}\,B(m_z).
$$

**确定可能有贡献的共轭类。** 若 $C_\eta(g)\mu(g)\ne0$，尖型支撑使特征多项式为 $P^j$，而 $\mu(g)\ne0$ 使 $g$ 半单。于是 $P(g)=0$，$g$ 可视为由域 $k[X]/(P)$ 中的根标量作用。其次数 $\deg P$ 整除 $d$，故此域嵌入 $L$。把两个 $k[X]/(P)$ 向量空间按相等维数识别，得到 $g$ 与某个 $m_y$ 共轭。[尖型支撑](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalSupport.lean#l26-halliscuspidalexists_charpoly_eq_pow) · [Lean 源码 · 支撑与标量描述](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean&view=source&end=99#L84)

**比较共轭计数。** 若 $g$ 与 $m_y$ 共轭，则 $g$ 在 $L$ 中的其他标量代表正是 $y$ 的底域共轭。对每个这样的 $z$，把 $m_z$ 共轭到 $g$ 的换基矩阵有 $|\operatorname{Cent}(g)|$ 个。用 Green 函数在域标量上的公式，$C_\eta(g)\mu(g)$ 等于这些共轭计数乘 $\eta(\phi z)$ 后求和，再除以 $|L^\times|$。此分母来自 $|L|-1$，且非零。[域标量取值](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalAtScalars.lean#l55-mulmu_greencuspidal_lsmul) · [Lean 源码 · 共轭计数](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean&view=source&end=109#L100)

在一般线性群的字符内积中插入该公式，并交换对 $g$、$z$、换基矩阵的有限求和。$B$ 对共轭不变，所以每个换基矩阵都给同一个 $B(m_z)$，换基矩阵的总数与群平均的分母相消。$\mu$ 为实值，留给 $\eta$ 的是复共轭，故所得为所写的环面平均。[Lean 源码 · 交换有限和](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean&view=source&end=114#L110)

[Lean 源码](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean&view=source&end=114#L81)

### L116 有限域特征为素数

域的特征为零或素数。有限域的特征不能为零，因为特征为零将使整数环单射到有限集合。故有限域的特征为素数，得到所需实例。[Lean 源码 · 实例](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean&view=source#L116)
