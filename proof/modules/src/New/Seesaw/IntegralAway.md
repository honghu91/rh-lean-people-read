# 层外整性与行列式特征标的局部绝对值

说 $c\in\mathbb C$ 在 $q$ 外整，是指对每个与 $q$ 互素的素数 $\ell$ 和每个域嵌入 $\iota:\mathbb C\hookrightarrow\mathbb C_\ell$，都有 $|\iota(c)|_\ell\le1$。对有限阿代尔酉矩阵，$\operatorname{integralAbove}(n,\ell)$ 要求 $\ell$ 上方每个局部分量都为整可逆矩阵。 [层外整性的定义](/proof/notes?file=src%2FNew%2FSeesaw%2FLatticeAndTorsionDefs.lean#l30-integralaway) · [指定素数上方的整层](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean#l88-integralabove)

## 层外条件如何传给系数

### L21 div_mem_integralAway

设自然数 $c$ 整除 $d q^k$。若 $c=0$，Lean 中 $d/c=0$，所以层外整性成立。若 $c\ne0$，写 $d q^k=c a$，其中 $a$ 为自然数。固定与 $q$ 互素的素数 $\ell$ 及嵌入 $\iota$，则 $q$ 是 $\ell$ 进单位，故

$$
|\iota(d/c)|_\ell=|a/q^k|_\ell=|a|_\ell\le1.
$$

这对所有相关的 $\ell$ 和 $\iota$ 都成立，因而 $d/c$ 在 $q$ 外整。 [Lean 源码 · 代入整除等式并用 $q$ 的局部模为 $1$](/?file=src%2FNew%2FSeesaw%2FIntegralAway.lean&view=source&end=23#L21)

### L26 localLevel_le_integralAbove_of_coprime

假设 $\gcd(\ell,q)=1$，且 $w$ 是 $E$ 中位于 $\ell$ 上方的素理想。若 $q$ 也在 $w$ 中，Bézout 等式会使 $1$ 在 $w$ 中，矛盾。因此 $w$ 属于 $q$ 外的位点集合。于是每个在 $q$ 外整可逆的酉矩阵，也在 $\ell$ 上方逐处整可逆。 [Lean 源码 · 用互素性比较两类整层条件](/?file=src%2FNew%2FSeesaw%2FIntegralAway.lean&view=source&end=27#L25)

### L29 Parameters.norm_finMultiplier_eq_one

设 $g$ 在 $\ell$ 上方各处整可逆，$u$ 是其饱和矩阵。对 $w\mid\ell$，因为 $g_w$ 整，可用单位矩阵作为局部饱和矩阵，所以所选的 $u_w$ 的行列式赋值也是 $1$。另一方面，$\Delta_f(g)=\chi_f(\det u)$，而 $|\iota(\chi_f(\det u))|_\ell$ 的逐位点乘积公式只使用由 $\iota\circ\Phi_v\circ\mathrm{conj}$ 诱导的位点。这些位点均在 $\ell$ 上方，故每个范数因子都是 $1$。得到 $|\iota(\Delta_f(g))|_\ell=1$。 [数学证明 · 饱和基的局部行列式比较](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean#l89-satv_det_saturatingelem) · [数学证明 · 归一化特征标的逐位点范数](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean#l79-weildatanorm_map_chifin) · [Lean 源码 · 对 $\ell$ 上方每个因子验证范数为 $1$](/?file=src%2FNew%2FSeesaw%2FIntegralAway.lean&view=source&end=32#L29)

### L34 AutChar.HasWeight.norm_padic_det

对带权自守特征标 $a$，将有限矩阵 $g$ 的行列式视为无穷分量恒为 $1$ 的范数一 idèle。$a$ 在其上的 $\ell$ 进模是逐位点模的幂的乘积，每个位点由 $\iota\circ\Phi_v$ 诱导，故在 $\ell$ 上方。由于 $g_w$ 整可逆，$\det g_w$ 是整单位，局部模为 $1$，取任意权幂仍为 $1$。因此 $|\iota(a(\det g))|_\ell=1$。 [数学证明 · 带权自守特征标的局部范数公式](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean#l127-autcharhasweightnorm_padic_eq_prod) · [Lean 源码 · 将行列式的局部单位性代入公式](/?file=src%2FNew%2FSeesaw%2FIntegralAway.lean&view=source&end=36#L34)
