# 所有坐标系中都深的形式必须含高权单项式

### L13 TwistingData.sum_deepIndicator

固定坐标 $b$。平移字母 $s\mapsto s+1$ 交换奇偶，因此该平移把 $(b,s)$ 的深指标换成其补数。两份总和相同，相加又等于字母总数 $L$，故深指标之和为 $L/2$。 [Lean 源码 · 对字母作循环平移并取补](/?file=src%2FNew%2FTwistedHecke%2FDeepFormCost.lean&view=source&end=16#L11)

### L21 TwistingData.exists_le_weight_of_mem_deepForms

设系数域的特征为 $p$，且 $2r\le k$、$2r<L$。给深变量 $(b,s)$ 赋代价 $P_0^{-1}$（$b<2r$）或 $P_0^{-2r}$（$b\ge2r$），其他变量代价为零。若 $F\ne0$，且所有平移 $\rho(g)F$ 只含深度至少 $\tau$ 的单项式，要证 $F$ 中有一个非零系数的单项式，按上述代价计权至少为 $\tau$。 [Lean 源码 · 深度假设与所求的单项式权](/?file=src%2FNew%2FTwistedHecke%2FDeepFormCost.lean&view=source&end=23#L18)

**构造插值点。** 取各字母的变量 $X_v$ 为代数独立元，在它们生成的有理函数域上另设变量 $Z_v$。对深变量保留 $Z_v$，对其余变量以常数 $X_v$ 代入。所得多项式非零，因为再将 $Z_v$ 换成 $X_v$ 会恢复原多项式。给深变量取 $\kappa_v=P_0$ 或 $P_0^{2r}$，给其余变量取 $\kappa_v=1$。取一批参数 $y_t$，各自遍历 $W$ 的剩余域。指标 $t$ 对应矩阵 $A$ 的行 $i<r$，列取 $i+r$ 或任一 $b\ge2r$。将 $y_t$ 提升到 $W$ 放在对应位置。这样 $A^2=0$。 [Lean 源码 · 构造有理函数域、变量代价与矩阵参数](/?file=src%2FNew%2FTwistedHecke%2FDeepFormCost.lean&view=source&end=41#L24) · [Lean 源码 · 将非深变量取作系数](/?file=src%2FNew%2FTwistedHecke%2FDeepFormCost.lean&view=source&end=73#L60)

偶字母在深的列坐标上取点值为 $\iota_s(A)$ 的相应线性形式，作为非深行变量的函数。奇字母取逆转置作用对应的负线性形式，交换深、浅坐标的方向。记所得点为 $z(y)$，非深的 $Z$ 坐标设为零。每个 $g=I+A$ 可逆且逆为 $I-A$。把 $F$ 写成 $g^{-1}$ 作用于 $\rho(g)F$，深变量的像在新坐标中正是 $Z_v-z_v(y)$，非深变量仍为系数。于是每个平移后的高深度单项式都贡献至少 $\tau$ 个消失因子，整个多项式在 $z(y)$ 的消失理想的 $\tau$ 次幂中。 [Lean 源码 · 点的分量与 Frobenius 传递](/?file=src%2FNew%2FTwistedHecke%2FDeepFormCost.lean&view=source&end=41#L31) · [Lean 源码 · 用逆平移证明各点的重数](/?file=src%2FNew%2FTwistedHecke%2FDeepFormCost.lean&view=source&end=92#L79)

**用低代价多项式恢复参数。** 固定字母 $s$。对参数 $t$ 的第一类列 $i+r$，取该字母本身对应的深变量，代价为 $P_0^{-1}$。对第二类列 $b\ge2r$，从 $2i,2i+1$ 中选步长 $j_t$，使 $s-j_t$ 为偶字母。取那一字母的深列变量的 $P_0^{j_t}$ 次幂，代价为 $P_0^{j_t-2r}<1$。在点 $z(y)$ 的取值用 Frobenius 同余前移到 $s$，均成为未知量 $\iota_s(y_u)$ 的线性组合。在有理函数域上这组线性关系可逆。具体地，把字母 $v.2$ 的基变量 $X_v$ 专化为 $0$ 或 $1$，在坐标 $v.1<\lfloor[s-v.2]_L/2\rfloor$ 时取零。在第二类列中，这会消掉参数行号小于当前行号的项；在第一类列中，同列的参数唯一，奇字母时同一行的其他参数在它之后。按行、列类编号排序，矩阵成为对角元非零的上三角矩阵，故原行列式非零。 [Lean 源码 · 选择字母幂并专化为上三角矩阵](/?file=src%2FNew%2FTwistedHecke%2FDeepFormCost.lean&view=source&end=59#L42)

因此所有 $\iota_s(y_t)$，以及每个 $z_v(y)^{\kappa_v}$，都能由代价小于 $1$ 的单项式线性表示。后一点对深变量用 Frobenius 同余转到相应字母后再恢复线性形式，对非深坐标直接用零。取任一字母恢复全部参数可知点互异，因为不同剩余类的提升之差是单位，在系数域中的像非零。参数数目为 $r(k-2r+1)$，剩余域基数为 $q=P_0^L$；而每个 $b$ 恰有一半字母是深变量，故 $\prod_v\kappa_v=P_0^{Lr(k-2r+1)}$，与点数相同。 [Lean 源码 · 由恢复公式推出互异并核对点数](/?file=src%2FNew%2FTwistedHecke%2FDeepFormCost.lean&view=source&end=78#L60)

对该非零多项式应用带重数的多项式插值引理。它在所有点的消失阶数至少为 $\tau$，所以必含代价至少为 $\tau$ 的单项式。将非深变量吸收到系数后，每个非零系数都来自至少一个原单项式，且代价只计深变量。因此原 $F$ 也含满足同一代价界的非零项。 [引用引理 · 插值点的重数与单项式代价](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean#l271-exists_le_cost_of_vanishing) · [Lean 源码 · 应用插值并回到原系数](/?file=src%2FNew%2FTwistedHecke%2FDeepFormCost.lean&view=source&end=73#L60)

[Lean 源码](/?file=src%2FNew%2FTwistedHecke%2FDeepFormCost.lean&view=source&end=92#L21)
