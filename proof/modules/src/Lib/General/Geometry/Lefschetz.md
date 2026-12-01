# 约化闭包、有限群覆盖与 Hecke 局部项

### L23 ReducedClosure

数据包括 $S$ 上各 $Z_j$ 的纤维积中的闭子概形 $W$，以及给定复点族到 $W$ 的提升。要求提升复合闭嵌入后等于原坐标点组，并要求提升组成分离点族，因而在约化概形意义下稠密。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLefschetz.lean&view=source&end=29#L23)

### L35 类型类实例 L35

分离点族的条件包含目标概形约化，投影这个条件即给所需实例。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLefschetz.lean&view=source#L35)

### L39 ReducedClosure.proj

从 $W$ 先沿闭嵌入映入纤维积，再投影到第 $j$ 个因子。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLefschetz.lean&view=source#L39)

### L41 ReducedClosure.point_comp_proj

由 point_incl 将 $\operatorname{point}(a)$ 与嵌入的复合换成各 $F_j(a)$ 的乘积态射，再用乘积投影律。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLefschetz.lean&view=source&end=42#L41)

### L44 类型类实例 L44

对乘积上的复点组应用 exists_reduced_closure，得闭嵌入、各点提升和分离性。用嵌入与乘积结构态射的复合作为到 $S$ 的结构，提升等式使这些数据成为 $S$ 上的 ReducedClosure。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLefschetz.lean&view=source&end=45#L44)

### L47 ReducedClosure.hom_ext

各投影分量相等由 Pi.hom_ext 推出复合到乘积的两个态射相等。闭嵌入单态，消去它即得 $f=g$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLefschetz.lean&view=source&end=48#L47)

### L50 ReducedClosure.exists_lift

先用 $f_j$ 构造从 $C'.W$ 到乘积的态射。每个稠密复点的像由假设落在 $C.W$ 的闭嵌入像中，故由 exists_lift_of_dense_preimage 提升到 $C.W$。结构态射与各投影相容由提升等式得到。在每个复点比较各投影，以 L47 得点的提升也相容。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLefschetz.lean&view=source&end=55#L50)

### L66 etale_of_simply_transitive

令 $t:B\to A$ 为群作用求和的迹。和在 $G$ 下固定，故落在 $A$ 中，由 $A\to B$ 的单射性取原像给出线性映射。对每个 $g$ 取 $B\otimes_A B\to B$ 的映射 $b\otimes c\mapsto g(b)c$ 的核。这些核两两互素。否则，包含两核的极大理想的剩余域给出两条 $B\to k$ 映射，由两个不同群元素将第一条送到第二条，违反唯一性。用中国剩余定理取 $u=\sum_i y_i\otimes x_i$，令它在单位元素的映射下为 $1$、其余为零。于是 $\sum_i t(zy_i)x_i=z$，给出到有限自由模的分裂，故 $B$ 有限射影且平坦。对 $sy_i$ 用这条恒等式，得到 $\sum_i x_i\otimes sy_i=\sum_{i,j}t(sy_i y_j)x_i\otimes x_j$。右侧在交换两因子下对称，取 $s=1$ 时还表明 $u$ 本身对称，因而 $(s\otimes1)u=(1\otimes s)u$。乘法将 $u$ 送到 $1$，故由张量积判据得到形式非分歧性。结合有限射影和平坦性，即得 étale。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLefschetz.lean&view=source&end=84#L66)

### L90 isGaloisCovering_of_complex_points

同纤维的一对特征零域点通过 $W\times_Z W$。取承载此点对的可数剩余域点，再将其域嵌入 $\mathbb C$，使该嵌入延拓给定的 $R\to\mathbb C$。这里用到 $R$ 到两域的映射单射。复点上存在唯一将第一点送到第二点的群元素。域嵌入诱导满态射，故等式及唯一性可降回可数域，再传给原域。覆盖的另两个条件为给定的不变性和满射性。 [可数剩余域点](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean#l21-exists_countable_residue_point) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLefschetz.lean&view=source&end=102#L90)

### L107 IsGaloisCovering.smoothOfRelativeDimension_baseChange

由 $R\hookrightarrow k$，所求基变换经 $R$ 的分式域进行。先在泛纤维工作，之后用固定相对维数的光滑性在基变换下稳定。覆盖条件借两点的纤维积及其剩余域推出同纤维的任意两概形点在一个群轨道，故纤维有限；真性因此给有限态射。泛纤维的局部环是原局部环的平坦局部化，故 $W$ 的约化性传给泛纤维。$Z$ 的光滑图表给局部坐标环 $A$，它在一个整闭底环 $P$ 上 étale；原像仿射环 $B$ 有限、约化。群作用限制到这个原像，且对特征零域值点仍简单传递。

为应用 L66，取 $F=\operatorname{Frac}(P)$，令有限 étale $F$ 代数 $A\otimes_P F$ 分解成剩余域之积。由覆盖满射，在各域的代数闭包上取一个 $B$ 的点，得到映射 $\chi$ 到这些代数闭包之积。它在 $A$ 上单射，因为 $A$ 平坦，嵌入泛纤维及域积。若 $b\in B$ 群不变，域值点的简单传递性使 $\chi(b)$ 的每个分量在相应 Galois 群下固定，故来自 $A\otimes_P F$。它在 $A$ 上整，而光滑图的整闭判据使它来自某个 $a\in A$。对 $B$ 的任一素理想，整扩张的上升引理给出一个包含 $\ker\chi$ 且在 $A$ 上有相同收缩的素理想。纤维轨道性质与 $b$ 的不变性使 $b-a$ 属于原素理想。因此 $b-a$ 幂零，约化性给 $b=a$。按 L66，$B/A$ 为 étale。将相对维数零的图表与 $Z$ 的相对维数 $d$ 的图表复合，即得 $W$ 泛纤维相对维数 $d$ 的光滑性。 [由简单传递性推出 étale](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FLefschetz.lean#l66-etale_of_simply_transitive) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLefschetz.lean&view=source&end=166#L107)

### L174 IsNullHecke

在 $b$ 满足正则性时，要求对每组 $\alpha$，标记轨道对计数项的支撑有限，且系数取自 $\operatorname{localTerm}(2\alpha)$ 的 $h$ 次项时，带 Hecke 权的所有局部项之和为零。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLefschetz.lean&view=source&end=175#L174)

### L179 OccursInWeight

对任意有限组词的线性组合，若在 $\theta$ 上的取值为 $1$，则用同一词组的 Hecke 算子构造乘子。要求存在 Hecke 元素 $b$，使 $b$ 乘此乘子的结果违反指定权重的 IsNullHecke。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLefschetz.lean&view=source&end=181#L179)

### L190 Model.isNullHecke_of_isNullFamily

固定正则的 $b$ 及 $\alpha$，记陪集函数为 $f$。选足够深的层级 $i$，使给出的零关系和 $f$ 支撑上所有平移的条件同时成立。对 $f(\gamma(z,x))\ne0$，令 $B_j=1-2\alpha_j z$，并取标架格沿 $B_j$ 的逆像 $L_j$。Hecke 支撑的整性使 $B_j$ 保标架格。其在整格上的矩阵为恒等矩阵加二倍整矩阵，行列式为奇数，故非零。由格指数的行列式公式，$Q_j=L_j/\Lambda_x$ 的阶是各复嵌入下 $\det B_j$ 的乘积。

在给定层的一致点中，级同构条件等价于对应的 Hecke 陪集、反射被共轭固定以及各标记落在 $L_j$。用正则性把反射写成选定根对应的 eigenReflection，并用净级条件使同构唯一，从而每个一致点给一个有标记的轨道。这个归类与更换级代表相容：Hecke 函数在级共轭下不变，反射随之共轭，格条件由级元素的整性传递。固定一个轨道，等级覆盖的点等价关系把它的纤维与 $\prod_j Q_j$ 及甲板群的乘积对应。存在性由选格类代表并取覆盖的甲板变换得到，唯一性用净级条件及甲板作用在覆盖纤维上简单传递。切空间多项式由模型的 tangent 公式给出，局部项在 $1$ 的值等于 $\prod_j|Q_j|$，因为局部项的根因子乘积给出上述各行列式。于是 IsNullFamily 的切空间假设成立，一致点集合有限，归一化的切空间系数加权和为零。

每个能贡献的标记轨道都出现在上述有限集合的像中，可在其标准纤维取零格类和单位甲板变换。沿轨道把有限和分组。纤维大小中的格指数消去局部多项式在 $1$ 的分母，甲板群的共同因子也与覆盖的归一化相抵，剩下 countTerm_mk 给出的 Hecke 加权系数。由零和得到 IsNullHecke 的等式与有限支撑。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FLefschetz.lean&view=source&end=274#L190)
