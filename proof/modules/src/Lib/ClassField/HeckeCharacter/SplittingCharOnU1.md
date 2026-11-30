# 分裂特征标在范数一环面上的权及局部值

设 $E$ 配有 Weil 数据，$\upsilon$ 是其分裂 Hecke 特征标，$\upsilon_{U(1)}$ 是它在范数一群上的限制。任意自守特征标 $\mu$ 的基变换由 $\operatorname{BC}(\mu)(x)=\mu(x/\bar x)$ 定义。 [分裂特征标限制的定义](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l278-weildataupsilonu1) · [数学证明 · 基变换的构造](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean#l50-autcharbasechange)

## 基变换在局部 idèle 上的值

### L16 AutChar.HasWeight.of_weight_eq

若 $\mu$ 的权数据是 $(e,\psi)$，且 $e=e'$，把定义里的每个指数 $e_v$ 换成相等的 $e'_v$ 即得权数据 $(e',\psi)$。驯部分的支撑条件也仍成立。 [Lean 源码 · 以权函数的等式替换](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean&view=source&end=17#L16)

### L21 AutChar.HasWeight.exists_baseChange_finPart_locIdele

设 $\mu$ 的驯部分为 $\psi$，且 $\psi_{\bar w}=1$。令 $y$ 为仅在 $w$ 的分量是 $x\in E_w^\times$、其余分量和无穷分量全为 $1$ 的 idèle。若 $w\ne\bar w$，假设 $x$ 是局部单位，则 $u=y/\bar y$ 在 $w$ 和 $\bar w$ 的分量都是整单位。若 $w=\bar w$，共轭在 $E_w$ 上保持赋值，故 $x/\bar x$ 也为整单位。于是两种情况下 $u$ 的有限部分均为整，可以应用权与驯部分的取值公式。 [Lean 源码 · 逐位点计算赋值并检查整性](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean&view=source&end=29#L19)

$u$ 的无穷分量全为 $1$。在 $\{w,\bar w\}$ 外，其有限分量也是 $1$，且 $\psi_{\bar w}=1$，所以驯乘积化为 $\psi_w(u_w\bmod w)$。因此基变换的有限部分在 $y$ 上等于这个局部约化值。 [Lean 源码 · 由支撑和共轭位置上的平凡性只留下 $w$ 的因子](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean&view=source&end=29#L24)

### L34 AutChar.HasWeight.baseChange_finPart_locIdele

进一步设 $w\ne\bar w$，且 $x\in\mathcal O_w^\times$。这时 $\bar y$ 在 $w$ 的坐标为 $1$，所以 $u_w=y_w/\bar y_w=x$。代入上一条，基变换在该局部单位处等于 $\psi_w(x\bmod w)$。 [Lean 源码 · 在分裂位点将比值的第 $w$ 坐标化为 $x$](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean&view=source&end=37#L31)

## 常权、乘方和秩扭转

### L43 WeilData.upsilonU1_hasWeight

若范数一 idèle $u$ 的有限部分整，则有限部分与其逆都整，故是有限整单位。分裂特征标在这样的 idèle 上为无穷相位的乘积 $\prod_v u_v/|u_v|$。每个 $|u_v|=1$，所以该值等于 $\prod_v u_v$。这正是常权 $1$、驯部分平凡的公式。 [分裂特征标的相位条件](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean#l22-splittingchar) · [Lean 源码 · 限制到范数一元后得到权公式](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean&view=source&end=44#L43)

### L46 WeilData.hasWeight_upsilonU1_zpow

应用整数次幂的权公式，$\upsilon_{U(1)}^z$ 的权为常数 $z$，而平凡驯部分取任意整数次幂仍平凡。 [数学证明 · 一般整数次幂的权公式](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean#l61-autcharhasweightzpow) · [Lean 源码 · 将常权 $1$ 乘以 $z$](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean&view=source&end=47#L46)

### L49 WeilData.hasWeight_upsilonU1_pow

自然数 $n$ 次幂等于同一指数的整数次幂，故 $\upsilon_{U(1)}^n$ 有常权 $n$，驯部分平凡。 [Lean 源码 · 复用整数次幂的公式](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean&view=source&end=50#L49)

### L52 AutChar.HasWeight.mul_upsilonU1_pow

若 $\mu$ 的权数据为 $(e,\psi)$，则乘以 $\upsilon_{U(1)}^n$ 时，无穷权逐点加 $n$，驯部分乘以平凡特征标。因此新数据是 $(n+e,\psi)$。 [数学证明 · 权数据的乘法](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean#l54-autcharhasweightmul) · [Lean 源码 · 应用乘法公式](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean&view=source&end=53#L52)

### L57 AutChar.HasWeight.hasWeight_rankTwist

设指标集有 $n$ 个元素。秩扭转的定义是 $\mu$ 乘以 $\upsilon_{U(1)}^{\lfloor n/2\rfloor}$，所以权变为 $e+\lfloor n/2\rfloor$，驯部分仍为 $\psi$。 [秩扭转的定义](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l287-ranktwist) · [Lean 源码 · 代入指数为 $\lfloor n/2\rfloor$](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean&view=source&end=58#L55)

### L62 WeilData.baseChange_upsilonU1

因为 $\upsilon(\bar x)=\upsilon(x)^{-1}$，对任意全 idèle $x$，有

$$
\operatorname{BC}(\upsilon_{U(1)})(x)
=\upsilon(x/\bar x)
=\upsilon(x)\upsilon(\bar x)^{-1}
=\upsilon(x)^2 .
$$

所以基变换等于 Hecke 特征标 $\upsilon^2$。 [Lean 源码 · 对任意 $x$ 使用分裂特征标的共轭恒等式](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean&view=source&end=63#L60)

## 归一化有限特征标与 $p$ 进绝对值

### L70 WeilData.exists_chiFin_pow_eq_prod

写 $\chi_{\mathbb A}(y)=\upsilon(y)|y|_{\mathbb A}^{-1/2}$，$\chi_f$ 是其在有限 idèle 群上的限制。令 $n=h_E>0$ 是 $E$ 的类数。给定有限 idèle $x$，$x^n$ 的分式理想是主理想，所以可选 $y\in E^\times$，使 $x^n$ 与有限主 idèle $y_f$ 处处有相同赋值。因为 $\chi_f$ 只依赖这些赋值，$\chi_f(x)^n=\chi_f(y_f)$。 [引用引理 · 类数次幂的主理想分解](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean#l53-pow_classnumber_mem_principal_sup "从这组定义或引理的第一条中文小节开始") · [数学证明 · 有限特征标只依赖赋值](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean#l78-chifin_congr) · [Lean 源码 · 选取匹配赋值的主 idèle](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean&view=source&end=73#L67)

全主 idèle $y$ 满足 $\upsilon(y)=1$、$|y|_{\mathbb A}=1$，第二个等式是乘积公式。故 $\chi_{\mathbb A}(y)=1$。在无穷部分，$\upsilon$ 给出 $\prod_v\Phi_v(y)/|\Phi_v(y)|$，阿代尔模的 $-1/2$ 次幂再乘入 $\prod_v|\Phi_v(y)|^{-1}$。两者相乘为 $\prod_v\Phi_v(\bar y)^{-1}$。将全主 idèle 分成有限和无穷两部分，便有

$$
\chi_f(x)^n=\chi_f(y_f)=\prod_v\Phi_v(\bar y) .
$$

[数学证明 · 分裂特征标的相位与有限部分分解](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean#l91-upsilon_eq_prod_mul_of_v_eq) · [Lean 源码 · 乘积公式及无穷相位归一化](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean&view=source&end=77#L70)

### L79 WeilData.norm_map_chiFin

给定 $\iota:\mathbb C\hookrightarrow\mathbb C_p$，令 $\rho_v(y)=\iota(\Phi_v(\bar y))$。记 $\widetilde\rho_v$ 为在对应有限位点的完备化上延拓后，由有限阿代尔取该坐标的映射。取上一条的 $n,y$。因 $x^n$ 和 $y_f$ 的各赋值相等，局部延拓绝对值也相等，所以

$$
|\rho_v(y)|=|\widetilde\rho_v(x^n)|=|\widetilde\rho_v(x)|^n .
$$

用上一条对 $\chi_f(x)^n$ 的公式，应用 $\iota$ 并取绝对值，得到 $|\iota(\chi_f(x))|^n=(\prod_v|\widetilde\rho_v(x)|)^n$。两侧底数为正且 $n>0$，取根即得 $|\iota(\chi_f(x))|=\prod_v|\widetilde\rho_v(x)|$。 [共轭后的权嵌入](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean#l109-weightembedding) · [比较有限阿代尔的赋值及局部延拓的绝对值](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean#l81-adeleextension_algebramap "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 比较两侧的 $n$ 次幂并取根](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean&view=source&end=82#L79)
