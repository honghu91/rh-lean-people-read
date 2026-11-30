# 用分层子式构造联合调和多项式

行列双对偶的多项式变量记为 $X_{r,c}$，其签名为 $\eta_{r,c}=\sigma\varepsilon_r\varepsilon'_c$。每一层提供等长的行列表 $\rho_t$ 和列列表 $\kappa_t$，配成一个子式。下面先证明这些子式的积满足最高权条件，再从匹配参数构造所需层。 [数学证明 · 行列振子算子与匹配参数的定义](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean)

分层所用的相对权重由匹配参数的符号和次序控制。 [数学证明 · 配对两侧的相对权重互为相反数](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean#l80-ismatchlowestktype_sub_vacuumweight_eq_neg) · [数学证明 · 构造后用匹配点的值确定比例](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean#l107-ismatchunique)

### L18 derivation_prod_det

设导子 $D$ 作用于每个矩阵 $M_t$ 的第 $i$ 列时，给出其各列以系数 $N_{t,ij}$ 形成的线性组合。由行列式的乘积定义与导子的 Leibniz 法则，$D(\det M_t)$ 是逐一微分一列的行列式之和。把该列的线性组合展开，来自其他列的项有两列相同，故为零。仅留下 $N_{t,ii}\det M_t$，对 $i$ 求和得 $\operatorname{tr}N_t\,\det M_t$。再对各层的行列式乘积用 Leibniz 法则，得到

$$
D\!\left(\prod_t\det M_t\right)
=\left(\sum_t\operatorname{tr}N_t\right)\prod_t\det M_t.
$$

[Lean 源码 · 逐列展开行列式导数，再应用有限乘积法则](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicExists.lean&view=source&end=26#L17)

### L30 IsLayering

分层条件要求每层行列表无重复。若两层共享一行，则这两层的全部列使用同一个列签名。设某层含行 $r$，变量签名为 $\eta$，若另一行 $a$ 与 $r$ 行签名相同且 $\eta(l_a-l_r)>0$，该层还须包含 $a$。最后，指定权重 $\nu_r$ 等于行真空权重加上所有包含该行的层的变量签名之和。 [Lean 源码 · 定义无重复、符号一致、闭合与权重计数四个条件](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicExists.lean&view=source&end=34#L28)

### L42 IsLayering.isKHighest_and_isHarmonic

取 $P=\prod_t\det(X_{\rho_t(i),\kappa_t(j)})$。对任意同号行 $a,b$，紧行算子 $E_{ab}$ 的多项式部分为正变量上的 $X_{a,c}\partial_{b,c}$ 和负变量上的 $-X_{b,c}\partial_{a,c}$，另在 $a=b$ 时加真空权重。若 $l_b<l_a$，正变量项在某层将行 $b$ 换为 $a$，负变量项将行 $a$ 换为 $b$。只要被替换的行在该层，分层闭合条件就保证另一行也在。替换后有重复行，故该层的导数为零。由行列式的导子法则，整个乘积被这些紧升算子消去。 [引用引理 · 紧行算子的两种符号极化](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean#l39-fischeroscrows_e_eq_polarisation_sub) · [Lean 源码 · 用分层闭合使替换行的行列式消失](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicExists.lean&view=source&end=50#L42)

当 $a=b$，导子在每个含该行的子式上按该行的变量签名计一次，因为子式对该行齐次一次。加上真空权重得到 $\nu_a$，故 $P$ 为指定权重的行最高向量。对列调和性，固定任一行，所有使用它的层有相同列签名。因此 $P$ 同一行中的异号变量对至少有一个变量未出现，相应二阶偏导为零。 [Lean 源码 · 计算对角权重并验证交换后的调和性](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicExists.lean&view=source&end=54#L44)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicExists.lean&view=source&end=54#L42)

### L60 IsLayering.joint_highest_prod_det

设行列表与列列表交换后也满足分层条件。于是每个子式的行、列选取都无重复，所选变量皆不同。通用方阵行列式含对角单项式且系数为 $1$，沿这些变量的单射重命名后仍非零。复多项式环为整环，故有限个非零子式的积非零。分别对原分层与交换分层用 L42，得到两侧的最高权性质以及对侧的调和性。这四项连同非零性给出联合最高权结论。 [Lean 源码 · 对每个子式证明非零，并交换行列使用分层结论](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicExists.lean&view=source&end=64#L56)

### L72 IsMatch.isLayering

设两侧参数匹配，记第 $r$ 行的相对权重为 $a_r=\Lambda_r-v_r$，中心参数为 $\xi_r$。两边中心参数各自单射，所以每行、每列至多有一个配对。若行 $r$ 未配对，匹配条件给出 $|\xi_r|<|R|-|C|$。对符号 $s=1,-1$，都满足 $|C|-|R|<s\xi_r$，故相对权重符号引理在两侧都适用，给出 $a_r=0$。若配对存在，其变量签名 $\eta$ 满足 $\eta\xi_r>\big||R|-|C|\big|$，同一引理给出 $\eta a_r\ge0$。于是当 $a_r\ne0$，配对签名必须等于 $\operatorname{sgn}(a_r)$。 [引用引理 · 中心参数的方向控制相对权重符号](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean#l88-ismatchsign_mul_lowestktype_sub_nonneg) · [Lean 源码 · 给每个非零相对权重确定匹配位置与符号](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicExists.lean&view=source&end=79#L69)

对每个整数层号 $0\le k<\max_r|a_r|$ 和一对行列签名，取该签名对中满足 $k<|a_r|$ 的全部匹配位置。签名对可按给定置换重编号。因匹配唯一，每层行不重复，同一行跨层也一直使用同一列签名。

若层中含行 $r$，并且同签名行 $r'$ 满足 $\eta(l_{r'}-l_r)>0$，最低紧型权重的同符号占优性给出 $\eta(a_{r'}-a_r)\ge0$，因为两行真空权重相同。于是 $\eta a_{r'}\ge|a_r|>k$，所以 $r'$ 有配对、变量符号亦为 $\eta$，并在同一签名对的这一层出现。最后行 $r$ 恰出现 $|a_r|$ 次，每次贡献 $\operatorname{sgn}(a_r)$，加回 $v_r$ 即为 $\Lambda_r$。这验证全部分层条件。 [Lean 源码 · 以相对权重的绝对值分层，并由占优性证明闭合](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicExists.lean&view=source&end=84#L72)

### L91 IsMatch.exists_isJointHarmonic

用 L72 构造行分层。交换数据后参数仍匹配。对匹配位置 $(r,c)$，两侧相对权重互为相反数，故交换以后出现的层号完全相同。只需将签名对 $(\varepsilon_r,\varepsilon'_c)$ 交换次序作为新编号，即得同一批位置的列分层。用 L60 对这些配对行列子式的积，得到非零、两侧调和且分别具有两侧最低紧型权重的多项式。连同原参数匹配，这是所求联合调和数据。 [引用引理 · 配对的相对权重互为相反数](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean#l80-ismatchlowestktype_sub_vacuumweight_eq_neg) · [Lean 源码 · 将交换数据的分层对齐，再应用子式积定理](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicExists.lean&view=source&end=93#L86)
