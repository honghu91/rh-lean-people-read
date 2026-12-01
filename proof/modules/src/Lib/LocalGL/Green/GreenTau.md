# 不可约多项式的 Green 尖型函数

### L16 labelChar_eq_greenTau

首一不可约 $P$ 的规范因子多重集仅含 $P$ 本身一次。代入标签函数的 Hall 乘积定义，唯一因子为 $\tau_P$。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FGreenTau.lean&view=source&end=18#L16)

### L26 isCuspidal_greenTau

块平均保持总维数。总维数不等于 $\deg P$ 时，$\tau_P$ 由秩分量的定义为零。总维数相等时，$\tau_P$ 是 $C_{\theta_x}$ 的常数倍，而 Green 尖型性使两个正维对角块上的平均为零。故 $\tau_P$ 尖型。 [Green 函数的尖型性](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean#l107-halliscuspidal_greencuspidal) · [Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FGreenTau.lean&view=source&end=27#L23)

### L29 greenTau_eq_zero_of_dim_ne

$\tau_P$ 的定义只保留 Green 尖型函数的秩 $\deg P$ 部分。在其他维数的共轭类上因此为零。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FGreenTau.lean&view=source#L29)

### L35 aroots_map_frobenius_pow

在代数闭域 $K$ 中把多项式分解为首项系数与所有线性因子的积。逐系数施以 $q^i$ 次幂与域嵌入交换，且该 Frobenius 迭代单射。因此每个线性因子 $X-a$ 被送为 $X-a^{q^i}$，其重数保持。由此得到根多重集的公式，零多项式按根的约定也满足等式。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FGreenTau.lean&view=source&end=38#L33)

### L42 root_pow_card_pow_pred_eq_one

设 $P$ 不可约且常数项非零，记 $d=\deg P$、$q=|k|$。$d>0$ 且 $q\ge2$，所以 $q^d\ge2$。根 $x$ 非零，其第 $d$ 个 Frobenius 迭代返回 $x$。在 $x^{q^d}=x$ 中约去 $x$，得到 $x^{q^d-1}=1$。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FGreenTau.lean&view=source&end=44#L42)

### L47 rankPart_greenCuspidal_pow

令 $Q=q^d$，$a>0$。在秩 $d$ 的尖型函数比较中，只需检查满足 $z^Q=z$ 的特征根。若 $z\ne0$，有 $z^{Q-1}=1$，根命名的指数公式给出 $\theta_{x^a,Q}(z)=\theta_{x,Q}(z^a)$。若 $z=0$，因 $a>0$，两边均为零。用 Green 尖型函数的比较引理，即得两个秩 $d$ 分量相等。[根命名的范数公式](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean#l48-thetachar_eq_apply_norm_pow) · [尖型函数比较](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalSupport.lean#l47-greencuspidal_congr) · [Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FGreenTau.lean&view=source&end=53#L46)

### L58 greenTau_eq

设 $K$ 代数闭且 $T$ 单射，$P$ 不可约且常数项非零。定义所选的根是任意给定根 $x$ 的某个 Frobenius 幂 $x^{q^i}$。由命名字符的幂公式，可把根上的该幂移到字符的输入。Brauer 提升使用的特征多项式系数在 $k$ 中，故其特征根多重集在 Frobenius 下不变。对特征根求和时，输入的 $q^i$ 次幂仅置换求和项。相应 Green 函数的秩分量相同，乘回 $(-1)^d$ 后就得到使用任意根 $x$ 的公式。 [不可约多项式的根在同一 Frobenius 轨道](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean#l95-exists_pow_card_pow_eq_of_root) · [将命名根的幂移到字符输入](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FGreenTau.lean#l47-rankpart_greencuspidal_pow) · [Frobenius 保持根的重数](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FGreenTau.lean#l35-aroots_map_frobenius_pow) · [Lean 源码 · 根的独立性](/?file=src%2FLib%2FLocalGL%2FGreen%2FGreenTau.lean&view=source&end=63#L55)

### L71 rankInner_greenTau

设 $P,S$ 为首一不可约多项式且常数项非零。若次数不同，由秩支撑，内积为零。设共同次数为 $d$，在 $L=\mathbb F_{q^d}$ 中取两多项式的根 $\alpha,\beta$。令 $\chi,\psi$ 是相应的命名字符。L58 允许使用这些根计算两尖型函数。

设 $B_\psi$ 为把 $\psi$ 对特征根求和所得的 Brauer 类函数。Green 函数 $C_\psi$ 是逐点积 $B_\psi\mu$ 与常数函数 $1$ 的 Hall 乘积。由于 $B_\psi$ 的秩零部分为零，而 $C_\chi$ 尖型，内积中只保留 $B_\psi\mu$ 占据全秩的项。对它使用环面平均公式。在环面元 $z\in L^\times$ 上，$B_\psi(m_z)=\sum_{i=0}^{d-1}\psi(z^{q^i})$，因为乘法算子 $m_z$ 的特征根是 Frobenius 轨道按重数列到长度 $d$。两个 $(-1)^d$ 因子相消后得到 [尖型性约化 Hall 乘积的内积](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean#l33-hallrankinner_mul_of_iscuspidal)

$$
\langle\tau_P,\tau_S\rangle_d
=\sum_{i=0}^{d-1}\frac1{|L^\times|}
\sum_{z\in L^\times}\overline{\chi(z)}\,\psi(z^{q^i}).
$$

第 $i$ 个内和的平均为 $1$ 当且仅当 $\alpha=\beta^{q^i}$，因为对复乘法字符的平均给出正交性，且 $\psi(z^{q^i})$ 由 $\beta^{q^i}$ 命名。由不可约根的轨道，若 $P=S$ 恰有一个这样的 $i$，否则一个也没有。得到所需正交式。[环面平均](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean#l81-rankinner_greencuspidal_mulmu) · [Lean 源码 · 内积计算](/?file=src%2FLib%2FLocalGL%2FGreen%2FGreenTau.lean&view=source&end=98#L68)

若 $P(1)\ne0$，则 $\alpha\ne1$，故 $\chi$ 非平凡。对常数函数应用环面平均得 $\langle C_\chi,\mu\rangle_d=0$。又 $\mu*1$ 是 Hall 单位元，在正秩的内积为零。尖型性把 $\langle C_\chi,\mu*1\rangle_d$ 拆为 $\langle C_\chi,\mu\rangle_d+\langle C_\chi,1\rangle_d$，从而后者也为零。常数函数的块平均为常数 $1$，所以用 $\tau_P$ 作 Hall 伴随运算得到的每个值都是这一零内积乘 $(-1)^d$，即 $\operatorname{skew}_d(\tau_P,1)=0$。[Lean 源码 · 消去常数函数](/?file=src%2FLib%2FLocalGL%2FGreen%2FGreenTau.lean&view=source&end=100#L98)

[Lean 源码](/?file=src%2FLib%2FLocalGL%2FGreen%2FGreenTau.lean&view=source&end=100#L71)
