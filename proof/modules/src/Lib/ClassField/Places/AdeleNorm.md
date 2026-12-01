# 有限 idèle 的理想类、单位秩与范数

写 $J_K=\mathbb A_{K,f}^\times$，$P_K$ 是有限主 idèle 子群，$U_S$ 是在 $S$ 外各处为单位的有限 idèle 子群。$S=\varnothing$ 时写 $U=U_\varnothing=\widehat{\mathcal O}_K^\times$。局部乘法赋值 $v_w$ 以 $v_w(\varpi_w)=\exp(-1)$ 归一，$\exp$ 在此表示从 $\mathbb Z$ 到乘法赋值群的映射。加法阶数为 $\operatorname{ord}_w(a)=-\log v_w(a)$。 [理想指数与局部赋值的关系](#l27-fractionalideal_count_ext "从这组定义或引理的第一条中文小节开始")

## 从有限 idèle 到理想类

### L27 fractionalIdeal_count_ext

非零分式理想可唯一写成素理想整数次幂的有限支撑乘积。若两个分式理想在每个有限位点有相同指数，它们的分解完全相同，所以两者相等。 [Lean 源码 · 应用分式理想的素因子分解](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=28#L27)

### L30 exists_idele_divisor_hom

对 $a\in J_K$ 定义 $d(a)=\prod_w\mathfrak p_w^{\operatorname{ord}_w(a_w)}$。只有有限多个分量不是单位，所以这是一个非零分式理想。因为 $\operatorname{ord}_w(a_w b_w)=\operatorname{ord}_w(a_w)+\operatorname{ord}_w(b_w)$，由分解的唯一性得到 $d(ab)=d(a)d(b)$。局部条件 $v_w(a_w)\le1$ 等价于 $\operatorname{ord}_w(a_w)\ge0$，而 $d(a)=1$ 等价于各局部阶数全零，即 $a\in U$。若 $a$ 只在 $w$ 取均匀化元，则 $d(a)=\mathfrak p_w$。 [Lean 源码 · 定义分式理想并核对乘法、整性及核](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=38#L30)

对 $x\in K^\times$，写 $x=b/c$，其中 $b,c\in\mathcal O_K$ 且非零。主分式理想 $(x)=(b)(c)^{-1}$ 的 $w$ 指数为 $\operatorname{ord}_w(b)-\operatorname{ord}_w(c)=\operatorname{ord}_w(x)$。因此有限主 idèle $x_f$ 被 $d$ 送到 $(x)$。 [Lean 源码 · 用整元分子和分母检查主理想公式](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=45#L39)

[Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=45#L30)

### L47 exists_idele_classGroup_hom

把 $d$ 与到理想类群的商映射复合，得到 $c:J_K\to\operatorname{Cl}(K)$。若 $c(a)=1$，有 $x\in K^\times$ 使 $d(a)=(x)$，于是 $d(a/x_f)=1$，故 $a/x_f\in U$。反之，主 idèle 映到主理想，而 $U$ 映到单位理想，所以 $P_K U\subseteq\ker c$。两边合起来得到 $\ker c=P_K U$。 [Lean 源码 · 通过分式理想到理想类群并计算核](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=49#L47)

### L53 pow_classNumber_mem_principal_sup

若 $h=|\operatorname{Cl}(K)|$，则对每个 $a\in J_K$ 有 $c(a^h)=c(a)^h=1$。利用核公式，得到 $a^h\in P_K U$。 [Lean 源码 · 用理想类群的阶消去任一类](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=54#L51)

### L56 exists_valuation_eq_of_mem_sup

若 $a\in P_K U_S$，写 $a=x_f u$，其中 $x\in K^\times$、$u\in U_S$。对每个 $w\notin S$ 有 $v_w(u_w)=1$，所以 $v_w(a_w)=v_w(x)$。 [Lean 源码 · 分解为主 idèle 与层外单位](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=57#L56)

### L61 exists_sup_idelesUnitOff_eq_top

给定两个有限位点集 $R,R'$。对 $c(J_K)$ 中每个理想类 $\gamma$，选代表 $a_\gamma\in J_K$。非零局部元素的赋值局部常值，所以在有限集 $R'$ 上同时要求与 $a_\gamma$ 赋值相同，并避开零，得到一个包含 $a_\gamma$ 的开邻域。由对角像的稠密性，取落在该邻域内的 $x_\gamma\in K^\times$。则 $b_\gamma=a_\gamma/(x_\gamma)_f$ 在 $R'$ 的各处都是单位。 [数域在有限阿代尔中稠密](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l134-denserange_algebramap_finadele) · [Lean 源码 · 用有限阿代尔稠密性调整有限多个赋值](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=66#L59)

取 $S$ 为 $R$ 和所有 $b_\gamma$ 的非单位位点集的并。各非单位集有限，且理想类群有限，所以 $S$ 有限。又 $S\cap R'\subseteq R$。对任意 $a\in J_K$，取 $\gamma=c(a)$，则 $c(a/b_\gamma)=1$，所以 $a/b_\gamma\in P_K U$。而 $b_\gamma\in U_S$、$U\subseteq U_S$，故 $a\in P_K U_S$，即 $P_K U_S=J_K$。 [Lean 源码 · 对有限多个理想类取支撑之并并验证生成](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=70#L67)

[Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=70#L61)

### L74 finiteIndex_idele_subgroup_of_isOpen

设 $H$ 是 $J_K$ 的开子群，包含所有全正元的有限主 idèle。沿子群链 $H\subseteq H P_K\subseteq H P_K U\subseteq J_K$ 分三步计算指数。

1. $(H P_K)/H$ 是 $P_K$ 的商。有限主 idèle 中全正元的像已在 $H$ 中，而全正元是各实嵌入符号映射的核。符号群有限，所以这一步指数有限。
2. $(H P_K U)/(H P_K)$ 是紧群 $U$ 对开子群 $U\cap H P_K$ 的商。它既紧又离散，因而有限。
3. $J_K/(H P_K U)$ 是 $J_K/(P_K U)$ 的商，后者由核公式同构于有限理想类群的一个子群。

指数沿子群链相乘，故 $H$ 在 $J_K$ 中的指数有限。 [Lean 源码 · 分解指数并分别使用符号、紧性与类群](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=81#L72)

### L83 有限 idèle 群的开子群邻域基

有限 idèle 群的连通子集在每个局部域的投影是连通的，因而是单点。坐标决定有限 idèle，所以该群完全不连通。$U$ 是紧开子群，作为紧的完全不连通群，它的开子群构成单位元的邻域基。又 $U$ 在 $J_K$ 中开，这些开子群也给出 $J_K$ 的单位元邻域基。 [Lean 源码 · 用紧开单位群得到非阿基米德群结构](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=87#L83)

## $S$ 单位定理

### L91 exists_valuation_eq_exp_mul

设 $S$ 有限，给定 $d:S\to\mathbb Z$。取 $a\in J_K$，在 $w\in S$ 令 $a_w=\varpi_w^{-d(w)}$，其余坐标取 $1$。于是 $v_w(a_w)=\exp(d(w))$ 对 $w\in S$ 成立。令 $h$ 为正类数，由类数次幂公式将 $a^h$ 写成 $x_f u$，其中 $u\in U$。所以对 $w\in S$ 有 $v_w(x)=\exp(hd(w))$，而在 $S$ 外有 $v_w(x)=1$。后者说明 $x$ 是 $S$ 单位。 [Lean 源码 · 选取给定赋值的有限 idèle，再用类数次幂取得 $S$ 单位](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=95#L89)

### L99 SUnit.dirichlet_unit_theorem

记 $\mathcal O_{K,S}^\times$ 为 $S$ 单位群。映射

$$
\lambda:\mathcal O_{K,S}^\times\longrightarrow\mathbb Z^S,\qquad
\lambda(x)=(\log v_w(x))_{w\in S}
$$

将乘法变为加法。核由所有有限位点的赋值均为 $1$ 的元素组成，恰为 $\mathcal O_K^\times$。上一条给出 $h\mathbb Z^S\subseteq\operatorname{im}\lambda\subseteq\mathbb Z^S$，所以像是有限生成阿贝尔群且秩为 $|S|$。 [Lean 源码 · 构造赋值映射、识别其核并控制像的秩](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=112#L99)

普通 Dirichlet 单位定理给出 $\mathcal O_K^\times$ 有限生成，秩为 $|\Phi_K|-1$，其中 $\Phi_K$ 为无穷位点集。将像的有限生成元任取原像并与核的生成元合并，就生成整个 $S$ 单位群。再取张量 $\mathbb Q$ 计算短正合列的维数，得到

$$
\operatorname{rank}_{\mathbb Z}\mathcal O_{K,S}^\times=|S|+|\Phi_K|-1 .
$$

[Mathlib 源码 · 普通单位群的有限生成性和秩](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/NumberField/Units/DirichletTheorem.lean#L405-L426) · [Lean 源码 · 将核与像的有限生成性及秩相加](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=112#L104)

## 范数映射及其局部性质

### L114 有限阿代尔代数是自由模

取 $L/K$ 的一个域基 $(b_i)_i$。阿代尔基引理表明这组基在有限阿代尔上诱导同一指标集的基，所以 $\mathbb A_{L,f}$ 是 $\mathbb A_{K,f}$ 上的自由模。 [数学证明 · 从域基取得阿代尔基](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean#l145-adelebasis) · [Lean 源码 · 由基取得自由模结构](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source#L114)

### L116 有限阿代尔代数是有限模

域扩张 $L/K$ 为有限次，所以域基的指标集有限。由它得到的阿代尔基也有限，故 $\mathbb A_{L,f}$ 在 $\mathbb A_{K,f}$ 上有限生成。 [Lean 源码 · 用有限指标的阿代尔基得到有限模结构](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source#L116)

### L122 continuous_adeleNorm

有限阿代尔范数 $\mathcal N(z)$ 是乘法算子 $y\mapsto zy$ 的行列式。阿代尔基的坐标映射是同胚，所以乘法算子的矩阵系数连续依赖 $z$，每个矩阵列都是固定基元素与 $z$ 相乘后取坐标。行列式是这些系数的有限多项式，故 $\mathcal N$ 连续。 [数学证明 · 阿代尔基的坐标同胚](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean#l127-ishomeomorph_adelecombination) · [Lean 源码 · 写成乘法矩阵的行列式以证明连续性](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=124#L118)

### L126 adeleNorm_algebraMap

对 $x\in L$，域中乘法算子乘以 $x$ 在域基下有一个 $K$ 系数矩阵。有限阿代尔中乘以对角的 $x$ 在相应阿代尔基下的矩阵，是把这些系数逐个送入 $\mathbb A_{K,f}$。行列式与此嵌入交换，所以 $\mathcal N(x)$ 等于域范数 $N_{L/K}(x)$ 的对角像。 [Lean 源码 · 比较两种基下的乘法矩阵和行列式](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=129#L126)

### L131 adeleNorm_finAdeleIncl

在 $a\in K$ 的对角像上，乘法算子是标量矩阵 $aI$，故 $\mathcal N(a)=a^{[L:K]}$。等式两侧是从 $\mathbb A_{K,f}$ 到自身的连续函数，而 $K$ 的对角像稠密。由值域 Hausdorff，等式对所有 $a\in\mathbb A_{K,f}$ 成立。 [Lean 源码 · 将域上的标量范数公式由稠密性延拓](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=132#L131)

### L134 finAdeleIncl_adeleNorm

设 $L/K$ 有限 Galois。在域 $L$ 上，域范数的像是 $\prod_{\sigma\in\operatorname{Gal}(L/K)}\sigma(y)$。把两侧视为有限阿代尔上的连续映射，一边是阿代尔范数再包含回去，另一边是 Galois 自同构在阿代尔上的延拓之有限乘积。两者在稠密的对角 $L$ 上相等，所以连续性给出整个 $\mathbb A_{L,f}$ 上的等式。 [Lean 源码 · 将 Galois 范数乘积公式延拓到有限阿代尔](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=136#L134)

### L145 adeleNorm_mem_Ohat

域范数把 $\mathcal O_L$ 送到 $\mathcal O_K$。$\mathcal O_L$ 的对角像在 $\widehat{\mathcal O}_L$ 稠密，而 $\widehat{\mathcal O}_K$ 紧且在 Hausdorff 的有限阿代尔环中闭。由阿代尔范数连续，得到 $\mathcal N(\widehat{\mathcal O}_L)\subseteq\widehat{\mathcal O}_K$。 [整元在整有限阿代尔中的稠密性](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l129-dense_%C3%B4) · [Lean 源码 · 用整元的稠密性和整阿代尔的闭性传递整性](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=147#L145)

### L151 adeleNorm_locIdele

设 $z$ 是 $L$ 的局部 idèle，仅在 $w$ 取给定值，在其余位点为 $1$。记 $v_0$ 为 $w$ 下方的位点。$\mathcal N(z)$ 在 $v_0$ 的坐标按定义是该值的局部范数。对 $v\ne v_0$，在 $\mathbb A_{K,f}$ 取幂等元 $e_v$，使它在 $v$ 处为 $1$，其余为 $0$。其在 $\mathbb A_{L,f}$ 的像 $e'_v$ 支撑在 $v$ 上方，因此 $e'_v z=e'_v$。由标量范数公式，$\mathcal N(e'_v)=e_v^{[L:K]}=e_v$，乘法性给出 $e_v\mathcal N(z)=e_v$。取 $v$ 坐标就得到 $\mathcal N(z)_v=1$。于是范数仍是局部 idèle，集中在 $v_0$。 [Lean 源码 · 用位点幂等元检验其余分量都是 $1$](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=155#L140)

### L157 v_adeleNorm_eq_one

若 $y$ 的有限分量处处为单位，$y$ 和 $y^{-1}$ 均为整阿代尔。范数的整性结论将它们送到整阿代尔。由范数的乘法性，两个像互逆，所以 $\mathcal N(y)$ 是整单位，每个局部赋值均为 $1$。 [Lean 源码 · 对 $y$ 和逆元都使用整性](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=159#L157)

### L163 adeleNorm_star

设 $L,K$ 都是 CM 域。共轭和 $K$ 到 $L$ 的包含交换，从而在有限阿代尔上也交换。若 $z$ 的乘法矩阵在基 $(b_i)_i$ 中为 $M$，则 $\bar z$ 的乘法矩阵在共轭基 $(\bar b_i)_i$ 中为 $\bar M$，因为共轭逐项作用在 $z b_j=\sum_i M_{ij}b_i$ 上。取行列式得到 $\mathcal N(\bar z)=\overline{\mathcal N(z)}$。 [Lean 源码 · 在两侧阿代尔代数中使用共轭等价](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=164#L161)

### L166 units_map_adeleNorm_star

范数作为乘法同态将单位送到单位。对给定单位，将 $\mathcal N(\bar z)=\overline{\mathcal N(z)}$ 应用于其底层阿代尔。单位由底层元素决定，所以等式也成立于单位群中。 [Lean 源码 · 将范数与共轭的等式提升到单位群](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=167#L166)

## 阿代尔范数与局部范数的构造

### L120 adeleNorm

用有限阿代尔代数 $\mathbb A_{L,f}$ 在 $\mathbb A_{K',f}$ 上的有限自由结构取代数范数，也就是乘法算子的行列式。因乘法算子对乘积复合，行列式保乘法。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source#L120)

### L142 localNorm

将 $L_w^\times$ 的元素嵌入只在 $w$ 可能非平凡的有限伊代尔，施加阿代尔范数，再取 $w$ 下方处的分量。三步均为乘法同态。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=143#L142)
