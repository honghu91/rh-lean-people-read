# 定号酉群的整代表元与 Weyl 范数

设 $E$ 为带 CM 型的数域，$G_f$ 为标准定号酉群的有限阿代尔点群，$\Gamma$ 为其有理点在 $G_f$ 中的像。固定权 $(\kappa,e)$，以 $\rho$ 表示对有理点的权表示。设 $K_0$ 是各有限位点都整可逆的子群，$K_p$ 是仅要求在 $p$ 上方各位点整可逆的子群。记 $\iota:\mathbb C\to\mathbb C_p$ 为选定的嵌入。以 $M_p(g)$ 表示由相应有限位点的分量诱导的 $p$ 进权矩阵，记 $N_g(\xi)=\|M_p(g^{-1})\iota(\xi)\|_\infty$。 [Weyl 赋值范数与 $K_p$ 的定义](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean#l81-weylgauge)

### L15 adeleExtension_mem_intGL

取嵌入 $\sigma:E\to\mathbb C_p$。它诱导的有限位点 $w$ 在 $p$ 上方，而其在 $E_w$ 上的连续延拓保持赋值相对于 $1$ 的比较。若 $k\in K_p$，则 $k_w$ 及其逆的各矩阵元都在 $\mathcal O_w$ 中。延拓后，矩阵及其逆的各项仍在 $\mathbb C_p$ 的赋值环中，所以得到整可逆矩阵。 [嵌入诱导的位点与其局部延拓](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean#l53-natcast_mem_placeofemb "从这组定义或引理的第一条中文小节开始")

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source&end=17#L15)

### L21 exists_mul_mem_integralAbove

任取 $g,d\in G_f$。考虑全阿代尔群中满足 $ag\in K_0$ 且 $d(ag)d^{-1}\in K_0$ 的点，其中 $a$ 是该点的有限部分。这是开集，且包含有限部分为 $g^{-1}$、无穷部分为单位元的点。对 $p$ 上方的有限位点集合用弱逼近，得到一个在此开集内的点，其有限部分为 $\gamma_f u$，其中 $\gamma$ 是有理酉群元素，$u_w=1$ 对所有 $w\mid p$ 成立。把 $a$ 换成 $\gamma_f$ 时，两条条件在 $w\mid p$ 的分量保持成立，故 $\gamma_fg$ 和 $d(\gamma_fg)d^{-1}$ 都属于 $K_p$。 [酉群弱逼近](/proof/notes?file=src%2FLib%2FAdelic%2FLandherr%2FWeakApprox.lean#l47-spaceweak_approximation)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source&end=25#L21)

### L29 weylGauge_embFin

局部延拓在对角嵌入的有理元素上与相应的权嵌入一致。由权表示的乘法性，

$$
M_p((\gamma_f g)^{-1})\iota(\rho(\gamma)\xi)
=M_p(g^{-1})M_p(\gamma_f^{-1})M_p(\gamma_f)\iota(\xi)
=M_p(g^{-1})\iota(\xi).
$$

取最大坐标范数即得 $N_{\gamma_fg}(\rho(\gamma)\xi)=N_g(\xi)$。 [有理权表示换系数](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean#l117-map_weightrep)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source&end=31#L29)

### L35 weylGauge_mul

若 $k\in K_p$，映到各权嵌入下后，$k$ 和 $k^{-1}$ 都是整可逆矩阵。由 Weyl 表示的整性引理，$M_p(k)$、$M_p(k^{-1})$ 的矩阵元范数至多为 $1$。非阿基米德三角不等式表明两者都不增大最大坐标范数。它们互逆，因而都保持范数。将此用于 $M_p((gk)^{-1})=M_p(k^{-1})M_p(g^{-1})$，得到 $N_{gk}(\xi)=N_g(\xi)$。 [整矩阵在 Weyl 表示下的整性](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean#l99-weylrep_entry_mem)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source&end=39#L35)

### L41 weylGauge_smul

系数嵌入把 $c\xi$ 送到 $\iota(c)\iota(\xi)$。权矩阵作用线性，最大坐标范数具有标量齐次性，故 $N_g(c\xi)=|\iota(c)|_pN_g(\xi)$。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source&end=42#L41)

### L44 weylGauge_le_one_iff

若 $k\in K_p$，上一右平移不变性给 $N_k(\xi)=N_1(\xi)$。在 $1$ 处权矩阵是恒等矩阵，所以 $N_k(\xi)\le1$ 当且仅当每个坐标都满足 $|\iota(\xi_i)|_p\le1$。 [右平移不变性](#l35-weylgauge_mul)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source&end=46#L44)

### L48 weylGauge_sum_le

设 $C\ge0$，有限和的每一项都满足 $N_g(\xi_a)\le C$。在应用系数嵌入和权矩阵后，和仍是各变换项之和。逐坐标用非阿基米德三角不等式，所得每个坐标的范数至多为 $C$，故 $N_g(\sum_a\xi_a)\le C$。空和由 $C\ge0$ 同样成立。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source&end=50#L48)

### L54 GaugeLe

给定平移 $d$ 和界 $C$，形式 $\phi$ 满足这里的条件，当且仅当对每个 $g\in G_f$，都有 $N_{gd}(\phi(g))\le C$。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source#L54)

### L58 embValRing

沿 $\iota$ 拉回 $\mathbb C_p$ 的赋值环，得到 $\mathcal O_\iota=\{c\in\mathbb C:|\iota(c)|_p\le1\}$。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source#L58)

### L62 integralFormsAt

把复形式子空间 $S$ 限制标量到 $\mathcal O_\iota$，取其中对每个 $g$ 都满足 $N_{gd}(\phi(g))\le1$ 的形式。零形式满足此条件。逐点使用非阿基米德三角不等式得加法封闭，使用 $|\iota(c)|_p\le1$ 和标量齐次性得数乘封闭。故这些形式确实组成 $\mathcal O_\iota$ 子模。 [标量齐次性](#l41-weylgauge_smul) · [有限和估计](#l48-weylgauge_sum_le)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source&end=64#L62)

### L66 Kf_le_localLevel

$K_0$ 在每个有限位点的分量都属于当地的整可逆矩阵群。把要求限制到任意位点集合 $S$，结论仍成立，所以 $K_0$ 包含在该集合所定义的局部层中。 [标准层的逐位点判据](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean#l57-mem_kf_iff)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source#L66)

### L68 weylGauge_le_one_of_integralAbove

设对所有 $g'\in K_p$，$\phi(g')$ 的每个坐标在 $\iota$ 下整。对任意 $g$，由弱逼近选择 $\gamma$ 使 $g'=\gamma_fg\in K_p$。形式的左变换律为 $\phi(g')=\rho(\gamma)\phi(g)$。因此

$$
N_g(\phi(g))=N_{g'}(\phi(g'))\le1,
$$

其中等式是有理左平移不变性，不等式是整点处的判据。 [整化代表元](#l21-exists_mul_mem_integralabove) · [有理左平移不变性](#l29-weylgauge_embfin) · [整点处的判据](#l44-weylgauge_le_one_iff)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source&end=71#L68)

### L77 sqrt_weylNormSq_le_of_dual

以 $H$ 表示正定 Weyl Gram 矩阵，写 $\|v\|_H=\sqrt{v^*Hv}$。给定 $\sigma\in\operatorname{Aut}(\mathbb C)$，假设每个满足 $|\sigma(c\cdot w)|\le\|\sigma w\|_H$ 对所有 $w$ 成立的行向量 $c$，都满足 $|\sigma(c\cdot v)|\le C$。若 $v=0$，取 $c=0$ 得 $C\ge0$。否则选 $c$ 使 $\sigma(c)=(\sigma v)^*H/\|\sigma v\|_H$，这里用到 $\sigma$ 满射。Gram 内积的 Cauchy–Schwarz 不等式说明这个 $c$ 满足假设，而且取 $w=v$ 时有 $|\sigma(c\cdot v)|=\|\sigma v\|_H$。故 $\|\sigma v\|_H\le C$。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source&end=82#L77)

### L84 sqrt_weylNormSq_sum_le

对任意满足上一引理单位界的行向量 $c$，有

$$
\left|\sigma\!\left(c\cdot\sum_{a\in S}v_a\right)\right|
\le\sum_{a\in S}|\sigma(c\cdot v_a)|
\le\sum_{a\in S}\|\sigma v_a\|_H .
$$

将此界代入对偶引理，得到 $\|\sigma(\sum_{a\in S}v_a)\|_H\le\sum_{a\in S}\|\sigma v_a\|_H$。 [对偶判据](#l77-sqrt_weylnormsq_le_of_dual)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source&end=86#L84)

### L93 StdClasses

对任意子群 $K\le G_f$，令标准酉群在 $K$ 层的类集为双陪集 $\Gamma\backslash G_f/K$。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source#L93)

### L95 exists_reps_integralAbove

对每个双陪集 $c$ 先选任意代表 $g_c$，再取有理元 $\gamma_c$ 使 $\gamma_{c,f}g_c\in K_p$。左乘 $\Gamma$ 的元素保持双陪集，故这些 $r_c=\gamma_{c,f}g_c$ 同时满足 $[r_c]=c$ 和 $r_c\in K_p$。 [有理左乘得到整代表元](#l21-exists_mul_mem_integralabove)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source&end=98#L95)

### L102 类型类实例 L102

有限型假设给出双陪集集合 $\Gamma\backslash G_f/K$ 的有限性，因此可选取其有限枚举。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source#L102)

### L107 weylGauge_deltaForm_le

设 $K$ 是标准层的开子群，且 $\chi(k)$ 对每个 $k\in K$ 都有有限阶。固定 $x,v$。在 $g$ 处，$\delta_x(v)$ 的每个非零求和项形如 $\chi(k)\rho(\gamma^{-1})v$，其中 $k=x^{-1}\gamma_fg\in K$，所以 $g=\gamma_f^{-1}xk$。因 $K\subseteq K_0\subseteq K_p$，可从 $g$ 的右侧移去 $k$ 来计算范数。再用有理左平移不变性，并注意 $\iota(\chi(k))$ 是范数为 $1$ 的单位根，得到该项在 $g$ 处的范数为 $N_x(v)$。零项也满足此界。最后对有限和用非阿基米德估计，得 $N_g(\delta_x(v)(g))\le N_x(v)$。 [单类形式的定义](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean#l99-deltaform) · [右平移不变性](#l35-weylgauge_mul) · [有理左平移不变性](#l29-weylgauge_embfin)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source&end=114#L107)

### L119 weylNormSq_deltaForm_le

固定 $\sigma\in\operatorname{Aut}(\mathbb C)$。对形如 $\chi(k)\rho(\gamma^{-1})v$ 的项，$\sigma(\chi(k))$ 仍是单位根，且对向量取 $\sigma$ 后，有理群作用保持 Gram 配对。因此每个非零项的 Gram 范数等于 $\|\sigma v\|_H$。若 $g$ 和 $x$ 属于同一双陪集，满足 $x^{-1}\gamma_fg\in K$ 的有理元 $\gamma$ 构成类稳定子的主齐性空间，数目为 $|\operatorname{Aut}(x)|$。若它们属于不同双陪集，则不存在这样的元素。三角不等式给出 $\|\sigma\delta_x(v)(g)\|_H\le|\operatorname{Aut}(x)|\|\sigma v\|_H$。两边皆非负，平方得到所需上界。 [传送元的数目](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l64-exists_transporter) · [共轭后的权表示保持 Gram 配对](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean#l121-gramform_map_weightrep) · [Gram 范数的三角不等式](#l84-sqrt_weylnormsq_sum_le)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean&view=source&end=126#L119)
