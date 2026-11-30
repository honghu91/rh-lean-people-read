# 标准映射的次数、稳定性与移位

目标串长为 $s'=s-1$，用自然数截断减法。标准映射 $T$ 在目标位置存在时保留串基编号，故降低一级。它的厄米伴随将目标串基送回源中编号加一的位置。下面计算两种复合，并说明 Bessel 子群怎样稳定 $T$ 的负次数部分。 [标准映射与移位的定义](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean#l23-gradingstringmap)

### L11 ideleLogVal

对有限 idèle $z$，记录 $w$ 处分量的乘法赋值的对数。由于均匀化元的乘法赋值为 $\exp(-1)$，此整数是 $-\operatorname{ord}_w(z_w)$。 [Lean 源码 · 取局部乘法赋值的对数](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeOfT.lean&view=source&end=12#L9)

### L23 Grading.hasDegreeGe_neg_one_stringMap

$T$ 的非零条目只从 $e_a$ 到同编号的 $e'_a$。源级数为 $s-1-2a$，目标级数为 $s-2-2a$，相差 $-1$，故 $T$ 的次数至少为 $-1$。 [Lean 源码 · 对唯一可能的非零条目比较两个串基的级数](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeOfT.lean&view=source&end=24#L23)

### L28 Grading.hasDegreeGe_zero_mul_stringMap_mul_sub

在有理坐标中设 $g,\delta$ 分别属于源和目标的 Bessel 群。写

$$
\delta T g-T=\delta T(g-I)+(\delta-I)T.
$$

第一项中，$T$ 在源正定块上为零，所以 $g-I$ 只须考虑其串基行。Bessel 的完整条目判据说明，串基行上的非零差项严格提升级数，抵消随后 $T$ 降低的一级。再乘不降低级数的 $\delta$，所得次数仍至少为零。第二项中，$T$ 的像在目标串基块，故 $\delta-I$ 只须考虑其串基列，其中的非零差项同样严格提升级数。两项都具有所需次数。 [Lean 源码 · 用 Bessel 条目公式计算双侧乘法](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeOfT.lean&view=source&end=33#L26) · [Bessel 的完整条目判据](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean#l96-gradingmem_besselgroup_iff)

### L37 Grading.formAdjoint_stringMap_mul_stringMap

设 $Te_a=t_ae'_a$，超出目标串长时取零。对串基记 $d_a=J_{a^\vee,a}$、$d'_b=J'_{b^\vee,b}$，它们通常为 $1$，在各自的零级串基位置为 $-N$。目标位置 $b$ 的反转指标是 $s-2-b$，再按源串长反转，得到 $b+1$。由伴随条目的公式，

$$
T^\sharp e'_b=\frac{\overline{t_{s-2-b}}\,d'_b}{d_{b+1}}\,e_{b+1}.
$$

因此 $T^\sharp T$ 把每个可移位的串基向量送到下一个的系数为 $t_b\overline{t_{s-2-b}}d'_b/d_{b+1}$。代入 $t_b$ 的奇偶公式。源串长为奇数时，源零级给 $-Nc$，其余未到末端的位置给 $c$，其中遇到分母 $-N$ 的项与分子中的 $-N$ 抵消。源串长为偶数时，源一级位置两个 $t$ 因子都是 $c$，这个位置的 $d'_b=-N$，故给 $-Nc^2$，其余位置给 $c$。最后一个源串基和正定块被杀掉，所以 $T^\sharp T=S_Y$。

同理，$TT^\sharp$ 的系数为 $t_{b+1}\overline{t_{s-2-b}}d'_b/d_{b+1}$，在目标串末端为零。目标串长为偶数时其一级系数为 $-Nc^2$，目标串长为奇数时其零级系数为 $-Nc$，其余非末端位置给 $c$。若目标结构采用相同的 $c$，这正是 $S_{Y'}$。当没有可移位的串基位置时，两边按定义在这些位置为零。 [Lean 源码 · 展开两种乘积并检查奇偶与中间位置](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeOfT.lean&view=source&end=43#L35) · [厄米伴随的反转条目公式](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean#l91-gradingformadjoint_apply)
