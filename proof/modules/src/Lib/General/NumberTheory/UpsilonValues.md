# Weil 数据中的整结构与分裂特征标值

设 $\upsilon$ 为 CM 域 $E$ 的分裂特征标。它在主 idèle 上平凡，且 $\upsilon(\bar x)=\upsilon(x)^{-1}$。对有限部分为整单位的全 idèle $x$，其值为无穷相位乘积 $\prod_v x_v/|x_v|$。 [分裂特征标条件](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean#l22-splittingchar) · [分裂特征标的存在证明](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharExists.lean#l19-nonempty_splittingchar)

## 整元素与有限阿代尔约化

### L22 SplittingChar

分裂特征标的数据是一条 Hecke 特征标 $\upsilon$。当有限部分属于整有限阿代尔的单位群时，要求其值为无穷坐标的单位复相位之积。另要求 $\upsilon(\bar x)=\upsilon(x)^{-1}$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean&view=source&end=25#L22)

### L30 WeilData

Weil 数据包含稳定无分歧条件 `StablyUnram` 和上述分裂特征标，另给 $j\in E$ 和有限 idèle $\alpha\in\mathbb A_{E,f}^{\times}$。要求 $\bar j=-j$、在指定复嵌入下 $\operatorname{Im}\Phi_w(j)>0$，且 $(1-j^{-1})/2$ 在 $\mathbb Z$ 上整。若 $e_w$ 为位点 $w$ 在不同理想中的重数，则要求 $v_w((j\alpha\bar\alpha)_w)=\exp(e_w)$。对共轭固定的位点，分裂特征标在所选均匀化元处取值 $-1$。 [稳定无分歧条件](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l231-stablyunram) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean&view=source&end=37#L30)

### L49 WeilData.scaleIdele

在每个无穷位设坐标为 $(2\pi\operatorname{Im}\Phi_w(j))^{-1/2}$。由于 $\operatorname{Im}\Phi_w(j)>0$，平方根及其倒数都非零，故每个坐标给出一个复数单位。用 `MulEquiv.piUnits` 组合无穷坐标，再用 `MulEquiv.prodUnits` 和已有的有限伊代尔 $\alpha$ 组合，得到所定义的阿代尔单位。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean&view=source&end=50#L49)

### L56 WeilData.traceOne

置 $c_0=(1-j^{-1})/2$。Weil 数据的整性条件直接给出 $c_0\in\mathcal O_E$。由 $\bar j=-j$ 得 $\overline{j^{-1}}=-j^{-1}$，所以 $\bar c_0=(1+j^{-1})/2$，于是 $c_0+\bar c_0=1$。 [Lean 源码 · Weil 数据的假设及 $c_0$ 的定义](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean&view=source&end=58#L30)

### L58 WeilData.j_ne_zero

Weil 数据要求每个 CM 型嵌入 $\Phi_v$ 下 $\operatorname{Im}(\Phi_v(j))>0$。无穷位点至少有一个。若 $j=0$，任何嵌入的虚部都为 $0$，与正性矛盾。 [Lean 源码 · 从无穷位的正虚部得到非零性](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean&view=source&end=58#L47)

### L67 exists_reduction_and_idele_generator

设 $I\subseteq\mathcal O_E$ 是非零理想，$e_w=\operatorname{ord}_w(I)$。其各素理想指数非负，且只有有限多个非零。取有限 idèle $t$，在 $e_w>0$ 的位点取分量 $\varpi_w^{e_w}$，其余分量为 $1$。那么 $t$ 处处整，且在每个 $w$ 的乘法赋值为 $\exp(-e_w)$，这里 $\exp$ 表示将加法赋值群 $\mathbb Z$ 写成乘法群的映射。因为扩张到 $\mathcal O_w$ 的理想是 $\varpi_w^{e_w}\mathcal O_w$，故

$$
I\widehat{\mathcal O}_E
=\prod_w\varpi_w^{e_w}\mathcal O_w
=t\widehat{\mathcal O}_E .
$$

由于指数有有限支撑，在 $I$ 的素因子之外，右侧只要求整。为证明第一个等号，固定 $I$ 的有限生成元。在每个 $\mathcal O_w$ 上把坐标写成这些生成元的线性组合。对每个生成元，将各位点的整系数拼成一个整有限阿代尔。所得组合给出全局的理想元素。 [用均匀化元构造有限 idèle](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean#l46-exists_idele_eq_uniformizer_zpow) · [Lean 源码 · 选取均匀化元各次幂并识别其生成理想](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean&view=source&end=78#L64)

中国剩余定理把 $\mathcal O_E/I$ 识别为 $\prod_{w:e_w>0}\mathcal O_E/\mathfrak p_w^{e_w}$。每个因子等于 $\mathcal O_w/\varpi_w^{e_w}\mathcal O_w$，因为取有限位点完备化不改变这个有限商。因此可逐位点约化并用中国剩余定理的逆映射，得到延拓原约化的环同态

$$
\rho:\widehat{\mathcal O}_E\longrightarrow\mathcal O_E/I,\qquad
\ker\rho=I\widehat{\mathcal O}_E .
$$

因核为 $t\widehat{\mathcal O}_E$，$\rho(x)=0$ 当且仅当 $t^{-1}x$ 整。对任意有限阿代尔 $y$，若所有 $c\in I$ 都使 $cy$ 整，由于 $t$ 是这些理想元素的有限整阿代尔线性组合，$ty$ 也整。反之，若 $ty$ 整，则对每个 $c\in I$ 有 $t^{-1}c$ 整，从而 $cy=(t^{-1}c)(ty)$ 整。 [整有限阿代尔的理想商](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l381-bijective_quot_%C3%B4) · [Lean 源码 · 延拓约化并用生成元描述核与整性](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean&view=source&end=84#L78)

[Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean&view=source&end=84#L67)

## 由赋值确定有限部分

### L89 upsilon_toAdele

任意 $y\in E^\times$ 的对角 idèle 都在主 idèle 子群中。$\upsilon$ 是 Hecke 特征标，故在该 idèle 上取值 $1$。 [Lean 源码 · 应用主 idèle 上平凡的条件](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean&view=source#L89)

### L91 upsilon_eq_prod_mul_of_v_eq

设全 idèle $x$ 的有限部分与有限 idèle $y$ 在每个 $w$ 有相同赋值。令 $\tilde y$ 为 $y$ 加上无穷分量 $1$。则 $x/\tilde y$ 的有限部分处处为单位，无穷部分仍是 $(x_v)_v$。分裂特征标的相位条件给出

$$
\upsilon(x/\tilde y)=\prod_v\frac{x_v}{|x_v|}.
$$

将等式乘以 $\upsilon(\tilde y)$，便得到 $\upsilon(x)=(\prod_v x_v/|x_v|)\upsilon(\tilde y)$。 [Lean 源码 · 用有限赋值相等归约到有限整单位](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean&view=source&end=94#L91)

### L96 upsilon_eq_atUnif_zpow

设 $x$ 的有限部分在 $w$ 外处处为单位。令 $e=-\log v_w(x_w)$，即以局部均匀化元为基的加法阶数。取 $y$ 为只在 $w$ 取 $\varpi_w^e$ 的有限 idèle。两者有限部分的赋值一致。套用相位分解，再用乘法性得到

$$
\upsilon(x)=\left(\prod_v x_v/|x_v|\right)\upsilon_w(\varpi_w)^e .
$$

[Lean 源码 · 用集中在一个位点的均匀化元次幂匹配赋值](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean&view=source&end=99#L96)

### L101 upsilon_atUnif_mul_star

令 $x$ 为只在 $w$ 取 $\varpi_w$ 的全 idèle，其无穷分量为 $1$。共轭后的 $\bar x$ 只在 $\bar w$ 有非零阶数，且该阶数是 $1$，因此 $\upsilon(\bar x)=\upsilon_{\bar w}(\varpi_{\bar w})$。另一方面分裂条件给出 $\upsilon(\bar x)=\upsilon(x)^{-1}$，故 $\upsilon_w(\varpi_w)\upsilon_{\bar w}(\varpi_{\bar w})=1$。 [Lean 源码 · 共轭互换位点并对特征标值取逆](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean&view=source&end=103#L101)
