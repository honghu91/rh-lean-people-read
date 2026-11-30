# 幂级数的系数界与最低项

### L16 HasLargeSplit.mono

沿用给定的 $k$ 项分解。其乘积下界原本至少是 $r$，由 $r'\le r$ 也至少是 $r'$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FDepthBounds.lean&view=source&end=17#L16)

### L19 HasLargeSplit.mul

拼接 $D$ 与 $D'$ 的两组指数见证，得到 $k+k'$ 项，其和为 $D+D'$，其 $N$ 值之积是原来两个乘积的积。由原下界、$r'\ge0$ 及每个 $N$ 值非负，新积至少为 $rr'$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FDepthBounds.lean&view=source&end=22#L19)

### L26 IsCarriedBy

要求每个指数 $\alpha$ 都有一个 $k$ 项分解，分解项的 $N$ 值之积至少为 $H$ 的 $\alpha$ 次系数的范数。分解可随 $\alpha$ 选择。 [指数分解及乘积下界](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean#l78-haslargesplit) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FDepthBounds.lean&view=source#L26)

### L28 IsCarriedBy.mul

给定 $\alpha$，乘积系数是所有 $a+b=\alpha$ 的系数乘积之和，该有限和至少有分解 $(0,\alpha)$。由超度量不等式，存在一项，其范数至少为和的范数。用 $H$、$H'$ 的假设分别分解该项的 $a,b$，再由 L19 拼接。由乘法范数公式和 L16，可把所得下界降到乘积系数的范数。 [拼接两个指数分解](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FDepthBounds.lean#l19-haslargesplitmul) · [放宽乘积的下界](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FDepthBounds.lean#l16-haslargesplitmono) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FDepthBounds.lean&view=source&end=31#L28)

### L37 exists_monomial_max_norm_coeff

总次数至多 $|\alpha|$ 的指数集有限，且含零指数。在该集合中选一个 $e$，使 $[z^\alpha](f^e s)$ 的范数最大。任一 $g\in S$ 来自系数都在赋值环的级数 $H$。因每个 $f_i$ 的常数项为零，$H$ 中总次数大于 $|\alpha|$ 的项对 $[z^\alpha](gs)$ 无贡献。具体而言，`truncTotal_subst_eq_truncTotal_truncTotal_subst` 允许在代入前截断到总次数 $|\alpha|$，而 `coeff_truncTotal_mul_truncTotal_eq_coeff_mul` 保持乘上 $s$ 后的目标系数。展开有限截断，目标系数为各 $[z^\alpha](f^d s)$ 乘上 $H$ 的 $d$ 次系数之和。这些标量范数至多 $1$，故超度量不等式把总和的范数控制在选定的最大值内。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FDepthBounds.lean&view=source&end=46#L37)

### L50 IsLowestTerm

对每个权重不超过 $w(m)$ 的指数 $d$，要求级数的系数等于单项式 $cz^m$ 的相同系数。于是此范围内除 $m$ 外的系数为零，$m$ 处系数为 $c$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FDepthBounds.lean&view=source#L50)

### L52 IsLowestTerm.mul

对 $w(E)\le w(D)+w(D')$ 的指数 $E$，逐项比较卷积求和中 $a+b=E$ 的分解。若 $w(a)\le w(D)$ 且 $w(b)\le w(D')$，两个系数都可替换为相应单项式的系数。若第一条不成立，则 $w(b)<w(D')$，第二因子的级数系数及相应单项式系数都为零。若第二条不成立，则第一因子的两个系数同样为零。故整个卷积等于两个单项式的乘积系数，后者的单项式是 $cdz^{D+D'}$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FDepthBounds.lean&view=source&end=55#L52)

### L64 coeff_subst_linearSeries

在 `jet_subst_linearSeries` 中取一行矩阵 $(c_x)$ 和微分单项式 $D$。左侧的 jet 是 $[z^D]g(\sum_xc_xz_x)$ 乘 $\prod_xD_x!$。右侧的转置代换把微分单项式化为 $(\prod_xc_x^{D_x})X^{|D|}$，其 jet 是 $(\prod_x c_x^{D_x})|D|!\,[t^{|D|}]g$。阶乘在特征零域中非零，两边除以 $\prod_xD_x!$ 即得公式。 [线性代换的 jet 公式](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FJetChainRule.lean#l40-jet_subst_linearseries) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FDepthBounds.lean&view=source&end=68#L64)

### L70 rescale_subst_linearSeries

逐个指数 $D$ 比较系数。左边重标度附加因子 $\prod_x a^{D_x}=a^{|D|}$。右边的一元级数第 $|D|$ 项也附加同一因子。用 L64 得到各系数相等。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FDepthBounds.lean&view=source&end=71#L70)
