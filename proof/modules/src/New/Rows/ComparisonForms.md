# 比较形式、伴随与单一扭转标量

比较形式把小空间上的表格变成大空间上的代数形式。它保留整性，并在与良型提升取伴随后，使扭转只表现为一个 Hecke $L$ 值积所控制的标量。[直线系数的整性和共轭界](/proof/notes?file=src%2FNew%2FRows%2FLineArithmetic.lean#l30-datalinemultiplier_integral_and_small) · [Cartan 乘积的分母](/proof/notes?file=src%2FNew%2FRows%2FCartanIntegrality.lean#l56-dividedsplittingweylgauge_cartanproduct_le)

[扭转核如何落在同一条直线上](/proof/notes?file=src%2FNew%2FRows%2FSeparation.lean#l107-datacosetkernelsum_eq_fnatural) · [检测积分为什么能判定良型形式为零](/proof/notes?file=src%2FNew%2FRows%2FSeparation.lean#l199-dataeq_zero_of_integral_fnatural_tabletheta)

### L17 smallHookNumber

取小空间 $V^\circ$ 的秩、无扭转辅助对的负列权 $k^-$，以这两项数据计算钩长数，记作 $H^\circ$。[Lean 源码 · 定义](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=17#L15)

### L21 SmallFormValues

小空间的一个形式值是按权 $k^-$ 的 Weyl 基编号的复向量。[Lean 源码 · 定义](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=22#L19)

### L24 小空间值的范数实例

用权 $k^-$ 的正定 Gram 矩阵在坐标空间上定义范数。[Lean 源码 · 正定 Gram 范数](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=24#L24)

### L26 小空间值的内积实例

同一 Gram 矩阵给 Hermitian 内积，可使用正交和伴随。[Lean 源码 · 内积实例](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=26#L26)

### L28 小空间值有限维的实例

Weyl 基的指标集有限，因此复坐标空间有限维。[Lean 源码 · 有限维实例](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=28#L28)

### L32 Data.Tables

表的每项 $\zeta(i,c)$ 是小空间 Weyl 向量，$i$ 取共同载体构造中的选择，$c$ 取小空间主层的双陪集。用各项 Hermitian 配对之和作为表空间的内积。[Lean 源码 · 有限直积内积空间](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=32#L30)

### L38 splittingV

将辅助对的大空间按 $V''\oplus V^\circ$ 分块，总秩是 $r+t$。把 $W_j$ 的标准嵌入放在小块，把另一份固定行嵌入放在大块，并从大块选 $3m$ 个用于划分的坐标。正、负权的列高分别低于大、小块的秩，故得到合法的划分数据。[Lean 源码 · 秩、嵌入与列高条件](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=42#L36)

### L46 classAut_rowFixingLevel_eq_bot

将矩阵 $s$ 叠在 $\bar\varpi I$ 上得到行固定层。下方矩阵的稳定条件推出层元素模所选位点全为单位，所以该层含于已保证自由作用的所选层。秩也落在自由作用界内，故每一有理双陪集稳定子均平凡。[行固定层的包含](/proof/notes?file=src%2FNew%2FRows%2FGluedFormTheta.lean#l219-rowfixinglevel_le_levelof) · [Lean 源码 · 自由性](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=49#L44)

### L53 glueLattice

先对无扭转的划分及 $i$ 的剩余矩阵选一个粘合格。粘合条件只使用共同的基本位点及模 $M^2$。将同一个格及这些条件作为任意扭转的划分数据，所以 $\gamma_{L_i}$ 与扭转无关。[Lean 源码 · 先选平凡扭转的粘合格](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=54#L51)

### L59 lineScale

固定 L30 的一个非零缩放 $\beta_1$，使共轭直线系数在扭转导子外规范至多一，而在平凡扭转中所有共轭的平方范数至多 $e^{rB_0}$。[Lean 源码 · 选缩放及其条件](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=59#L56)

### L70 comparisonForm

对每项 $\zeta(i,c)$，取该小侧类代表 $c$ 与大块类 $h$，将缩放后共轭的直线向量 $\overline{\beta_1 L_{\vartheta,i}(h)}$ 同 $\zeta(i,c)$ 作 Cartan 乘积。在粘合后的分块点构造相应点形式，按 $h$ 的行固定层取类和，再对所有 $(i,c)$ 求和。统一乘 $g_{\rm prod}^{\mathrm{loss}}$。Cartan 乘积对表向量线性，点形式和类和也线性，故所得为线性映射 $\mathrm{gl}_\vartheta$。[Lean 源码 · 点形式、双层求和及线性性](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=75#L64)

### L81 inner_adjoint_comparisonForm

记 $u_\vartheta=\mathrm{goodLift}(\vartheta,j)$。假定 $F_i^\natural=\kappa$ 乘对应的直线向量在行固定层的核类和。为计算 $\bar\kappa\langle F,u_\vartheta^*\mathrm{gl}_\vartheta\zeta\rangle$，先移去伴随，把提升配对写成 $W_j$ 上的辅助下降积分。将 L70 的类和代入，粘合分块公式把下降拆成大块直线类和及小块核，另乘格的 Weil 系数 $\beta_{L_i}$。按假设，大块部分乘 $\kappa$ 就是 $F_i^\natural$；取共轭后正好出现左边的 $\bar\kappa$。小块把固定行条件写成对基本模数下全等于 $1$ 的有限矩阵群 $\Gamma$ 求和。[Lean 源码 · 移动伴随及展开粘合公式](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=107#L77) · [粘合类和](/proof/notes?file=src%2FNew%2FRows%2FGluedFormTheta.lean#l372-dividedsplittingtheta_stdclasssum_productform)

$F$ 的层使它被每个 $\Gamma$ 元素的整提升固定。逐项作商积分换元，把这些平移从其余两个因子移去。$F F_i^\natural$ 及其乘小块核的快速衰减保证积分与有限和可交换。于是每个群元素贡献相同，$c$ 的类和合成小侧表的 theta 函数 $\theta^\circ(\zeta_i)$。得到

$$
\bar\kappa\langle F,u_\vartheta^*\mathrm{gl}_\vartheta\zeta\rangle
=|\Gamma|g_{\rm prod}^{\mathrm{loss}}\,\bar\beta_1
\sum_i \bar\beta_{L_i}\int_{[U(W_j)]}
\overline{F(g)F_i^\natural(g)}\,\theta^\circ(\zeta_i)(g)\,dg .
$$

右边各数据与扭转无关。[Lean 源码 · 快速衰减、平移换元及小块求和](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=111#L87)

[Lean 源码](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=111#L81)

### L116 comparisonForm_mem_integralForms

设 $p\nmid q_\vartheta$，且表值的共轭在共轭 $p$ 进嵌入下规范至多一。L59 给直线向量规范至多一。因为 $g_{\rm prod}$ 属于基本模数，Cartan 乘积的分母界在粘合点至多为 $|g_{\rm prod}|_p^{-\mathrm{loss}}$，恰由 L70 的幂因子清除。点形式在其支撑类内保持该规范界，因为层角色值为单位。行固定层自由，所以类和的权为一，整点向量的有限和仍整。故比较形式在此嵌入下整。[Cartan 规范界](/proof/notes?file=src%2FNew%2FRows%2FCartanIntegrality.lean#l56-dividedsplittingweylgauge_cartanproduct_le) · [Lean 源码 · 清分母后逐项求和](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=126#L113)

### L131 normSqAt_comparisonForm_le

取平凡扭转。在任一自同构 $\sigma$ 下，直线向量的平方范数至多 $e^{rB_0}$。Cartan 乘积的平方范数至多两输入平方范数之积。点形式在输出处至多再乘类自同构数，其平方由 $M_k^2$ 控制。因此每个点形式项的平方范数至多 $M_k^2 e^{rB_0}\sum_a\|\sigma\zeta(a)\|^2$。[Lean 源码 · 对单个点形式用 Cartan 乘积界](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=163#L159)

先在每个输出点对表项与行固定层的类项用范数三角不等式，再把逐点平方界按输出层求类和。类数可由各层包含的主同余层控制，选择矩阵数由剩余环阶控制，$g_{\rm prod}^{2\mathrm{loss}}$ 的指数由正列数及负权列数界控制。连同 $H^\circ$ 的盒数界和 $M_k^2$，这些因子的对数和至多 $rB_0$。因此

$$
H^\circ\|\mathrm{gl}_1\zeta\|_\sigma^2
\le e^{2rB_0}\sum_a\|\sigma\zeta(a)\|_{\rm Weyl}^2 .
$$

[Lean 源码 · 三角不等式、计数、钩长数及尺度界](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=158#L128)

[Lean 源码](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=163#L131)

### L170 tableTheta_adjoint_eq_zero

假设 $\Xi$ 在良型中心投影的像中，被某个合适分裂位点的指定 Hecke 多项式消去，并且正交于良型提升的像。反射和乘良型幂等元为零，所以反射和也消去 $\Xi$。由 theta 下降与提升的配对式、良型投影的自伴随性及其与提升的相容性，将下降结果的平方范数写成 $\Xi$ 与一个良型提升的配对，故 $\Xi$ 的下降为零。三种消失条件于是可用于分块周期引理。[Lean 源码 · 检查反射和、下降及 Hecke 条件](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=183#L165)

固定 $i,g$。构造一张只在 $i$ 行有值的表，其值为小侧核坐标的共轭。与 $\mathrm{gl}_\vartheta^*\Xi$ 配对，按表内积的定义即求出这一行的 $\theta^\circ$ 值。移去伴随后，配对变成该表的比较形式与 $\Xi$ 的配对。按 L70 展开，对每个固定的大块类，剩下的是小块类和，恰由分块周期引理消去。小侧类稳定子平凡，故该主层求和就是所用表求和。于是每个 $i$ 行的 $\theta^\circ$ 恒为零。[分块类和消失](/proof/notes?file=src%2FNew%2FRows%2FMemberOrthogonality.lean#l126-dividedsplittingstdclasssum_inner_productform_eq_zero) · [Lean 源码 · 构造单行测试并移去伴随](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=192#L184)

[Lean 源码](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=192#L170)

### L200 exists_comparison_forms

**选标量与公共算子。** 直线恒等式给 $F_i^\natural=\kappa_\vartheta$ 乘扭转直线的核类和，且 $|\kappa_\vartheta|^2=C/\Gamma(\vartheta)$，$\Gamma$ 为 $\mathrm{heckeValueProd}$。若某 $\kappa_\vartheta=0$，则所有 $F_i^\natural$ 都为零；检测引理将迫使良型空间为零，与已知维数非零矛盾。因此均可除。取 $A=u_1^*\mathrm{gl}_1$、$\gamma_\vartheta=\overline{\kappa_1/\kappa_\vartheta}$。L81 的右侧独立于扭转，对任意输入表与良型测试 $F$ 比较，即有

$$
u_\vartheta^*\mathrm{gl}_\vartheta=\gamma_\vartheta A,
\qquad
|\gamma_\vartheta/\gamma_1|^2=\Gamma(\vartheta)/\Gamma(1).
$$

[直线恒等式](/proof/notes?file=src%2FNew%2FRows%2FSeparation.lean#l107-datacosetkernelsum_eq_fnatural) · [Lean 源码 · 比较伴随和 $L$ 值比](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=221#L194)

**满射与测试性质。** 若 $F$ 正交于 $A$ 的像，在 L81 取只在任意一个 $i$ 有输入的表，得到该 $i$ 的检测积分为零。格的 Weil 系数、公共缩放和其余前因子非零，所以可逐一消去。检测引理给 $F=0$，有限维性即给 $A$ 满射。另一方面，若 $\Xi$ 属于 L170 的三个空间之交，$\mathrm{gl}_\vartheta^*\Xi$ 的所有行 theta 值为零。将它作为 L81 在平凡扭转时的表输入，得 $A\,\mathrm{gl}_\vartheta^*\Xi=0$。再移动伴随，可见 $\mathrm{gl}_\vartheta(A^*F)$ 与这样的 $\Xi$ 正交，正是所需测试性质。最后引用 L116 和 L131 给出整性及共轭范数界。[检测引理](/proof/notes?file=src%2FNew%2FRows%2FSeparation.lean#l199-dataeq_zero_of_integral_fnatural_tabletheta) · [Lean 源码 · 单行检测及测试向量的正交性](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=227#L217)

[Lean 源码](/?file=src%2FNew%2FRows%2FComparisonForms.lean&view=source&end=227#L200)
