# 定号酉群层形式的内积、整性与共体积

记 $K_H=\mathrm{levelOf}(S.\mathrm{placeAt},H)$，$K_1$ 为取平凡子群 $H=\{1\}$ 得到的层。设 $G_\kappa$ 是权空间的正定整 Gram 矩阵，写 $B_\kappa(u,v)=u^*G_\kappa v$。层 $K_H$ 的类和在双陪集代表 $g$ 上以 $1/\#\mathrm{classAut}(g)$ 为权重。

### L23 LevelPlaces

用两个有限指标集分别列出选定的有限处与扭转所用的有限处。合并后的处族要求单射，且一个处的共轭不等于族中的任意处。  [处族的互异与不共轭条件](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l107-isconjapart) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=27#L23)

### L29 maxCompactAt_le_levelOf

若 $w$ 不在处族 $u$ 的共轭闭包内，则支撑在 $\{w,\bar w\}$ 的元素在每个 $u_i$ 都为 $1$。$w$ 的局部最大紧子群还包含于 $K_f$，所以其元素在约化族中都映为单位，因而属于 $\mathrm{levelOf}(u,H)$。  [分量为一推出约化层成员关系](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l130-inf_trivialon_le_levelof) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=31#L29)

### L35 fockLetters

对每个多项式变量 $X_{\tau,i,h}$，指定其像为 $\sum_{\{a:s(a)=c,\ \mathrm{ord}(a)=h\}} X_{\tau,i,a}$。多元多项式环的泛性质把此赋值唯一延拓为固定复系数的代数同态。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=36#L35)

### L40 letterPoly

先用 $\mathrm{toPoly}$ 把权向量变成多项式，再施 L35 的变量替换。两步对复系数都线性，所以复合为复线性映射。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source#L40)

### L48 stdClassSum

把一般类和的有理左子群取为标准定号空间的有限阿代尔有理像 $\Gamma_f$，以层和求和函数为剩余参数。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source#L48)

### L58 LevelPlaces.isConjApart_chosenPlace

把合并处族的单射性与不共轭性限制到左侧指标。左侧到不交和的嵌入单射，所以限制仍单射，且每对左侧指标仍满足不共轭条件。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=59#L58)

### L62 LevelPlaces.placeAt

按不交和指标读取两类处。左指标读取选定处，右指标读取扭转处。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source#L62)

### L65 LevelPlaces.places

取 L62 处族映射的像，得到所列有限处组成的集合。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source#L65)

### L74 LevelPlaces.LevelForm

将 $\chi$ 沿约化同态 $K_H\to H$ 拉回。取权 $(\kappa,e)$ 代数形式空间中 $K_H$ 依此特征作用的子空间，它继承加法、复数乘法及限制到有理数的数乘。  [约化到指定子群的同态](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l127-levelofreduction) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=75#L74)

### L77 LevelPlaces.类型类实例 L77

从层形式的两层子空间结构取出其底层函数。它在有限阿代尔群元素 $g$ 上取值于权空间，权空间的坐标以 Weyl 指标编号。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source#L77)

### L83 LevelPlaces.LevelForm.algFormRep_eq_self_of_mem

$k\in K_1$ 意味约化为单位。因此它属于 $K_H$，且拉回特征的值为 $\chi(1)=1$。层特征条件给出 $k$ 固定该形式。  [层子群元素的作用公式](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l182-levelspace_levelof_apply) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=84#L83)

### L86 LevelPlaces.LevelForm.mem_sphericalAt

在 $w$ 及其共轭均不属于层处族时，L29 取 $H=\{1\}$ 表明局部最大紧子群包含于 $K_1$。由 L83，形式受这个局部子群固定，所以在 $w$ 球形。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=87#L86)

### L90 evalForm

固定 $g$，把层形式映到其权向量值 $\phi(g)$。点态加法和数乘直接给出复线性。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source#L90)

### L92 apply_eq_evalForm

L90 的取值映射就是底层函数在 $g$ 的值，二者由定义相等。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source#L92)

### L96 LevelPlaces.LevelForm.toSmoothForm

层形式是平滑代数形式空间的子空间。遗忘特征层条件的映射就是子空间包含，故是复线性的。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=97#L96)

### L101 LevelPlaces.LevelForm.innerAt

给定复域自同构 $\sigma$，对权向量用配对
$$
B_\sigma(u,v)=\sigma^{-1}\!\bigl(B_\kappa(\sigma u,\sigma v)\bigr).
$$
它在第一变量相对于 $\sigma^{-1}\circ\mathrm{conj}\circ\sigma$ 半线性，在第二变量复线性。共轭系数下的 Gram 不变性给出对有理群的共同作用不变。从而可用 L96 将两层形式视为平滑形式，以此权配对取平滑积分，再乘以层指数 $[K_f:K_H]$。  [改变系数后的 Gram 不变性](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean#l121-gramform_map_weightrep) ·  [平滑配对的构造](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FSmoothFormPairing.lean#l54-smoothpairing) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=104#L101)

### L108 LevelPlaces.LevelForm.innerAt_eq_stdClassSum

对 $k\in K_H$，两个形式右移时都乘以同一个 $\chi(\bar k)$。$H$ 有限，$\chi(\bar k)$ 以及它的 $\sigma$ 像均为单位根，因此将两个权向量同乘 $\sigma(\chi(\bar k))$ 不改变 $B_\kappa$。所以 L101 的被积函数受 $K_H$ 固定。类积分等于类和除以 $[K_f:K_H]$，该因子与定义里的层指数抵消。由于类和的权重是有理数，$\sigma^{-1}$ 可移到整个类和外，得到
$$
\mathrm{innerAt}_\sigma(\phi,\phi')
=\sigma^{-1}\!\left(\sum_{[g]} \frac{B_\kappa(\sigma\phi(g),\sigma\phi'(g))}
{\#\mathrm{classAut}(g)}\right).
$$
 [在子层取类和的积分公式](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l158-classintegral_eq_of_le) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=114#L108)

### L116 LevelPlaces.LevelForm.conj_innerAt

对交换两形式后的 L108 类和取复共轭。权重为实数，且 $B_\kappa$ 的 Hermitian 对称性把每项变回原顺序。再施 $\sigma^{-1}$，即得所述 $\sigma^{-1}\circ\mathrm{conj}\circ\sigma$ 对称性。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=117#L116)

### L122 LevelPlaces.LevelForm.eq_zero_of_innerAt_self

若 $\mathrm{innerAt}_\sigma(\phi,\phi)=0$，施 $\sigma$ 后，L108 成为非负实数的有限加权和，且每个权重正。若某代表处 $\phi(g)\ne0$，则 $\sigma\phi(g)\ne0$，由 Gram 正定性该处贡献严格正，故整个和严格正，矛盾。所以每个代表处值为零。左有理协变性与右层特征把零值传到整个双陪集，故 $\phi=0$。 [Gram 矩阵的正定性](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l177-weylgram_posdef) · [含正项的非负类和严格为正](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l138-classsum_pos) · [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=125#L122)

### L127 LevelPlaces.类型类实例 L127

取 $\sigma=\mathrm{id}$。L101 的配对具备内积所需的半线性和线性，L116 给 Hermitian 对称性，L108 给对角值非负，L122 保证对角值消失时向量为零。用这个内积构造范数 $\|\phi\|=\sqrt{\langle\phi,\phi\rangle}$，由内积空间的标准构造得到赋范加法群。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=130#L127)

### L132 LevelPlaces.类型类实例 L132

沿用 L127 的同一配对和由它诱导的范数，得到复内积空间结构。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source#L132)

### L134 LevelPlaces.类型类实例 L134

处族有限，所以 $K_H$ 开。对这个开层及拉回的特征应用平滑代数形式的层空间有限维引理。  [层子群的开性](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l138-isopen_levelof "从这组定义或引理的第一条中文小节开始") ·  [平滑层形式的有限维性](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FFormRepresentation.lean#l29-spacefinite_formtranslation_levelspace) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source#L134)

### L138 LevelPlaces.isOfFinOrder_level_char

约化元素在有限群 $H$ 内，故有某个正次幂等于单位。对这个等式施 $\chi$，得到拉回特征值的同一次幂为 $1$，所以它有有限乘法阶。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=139#L138)

### L143 LevelPlaces.类型类实例 L143

$K_1$ 是开子群并包含于 $K_H$。在 $K_H$ 的子空间拓扑中，$K_1$ 提供单位元的一个邻域。其元素约化为 $1$，拉回特征在该邻域恒等于 $1$。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=145#L143)

### L150 LevelPlaces.map_inner_self_eq

记 $\sigma'=\mathrm{conj}\circ\sigma\circ\mathrm{conj}$。对 $\phi$ 的通常内积自配对应用 $\sigma$。由于 Gram 矩阵元素是整数、类和权重是有理数，所得类和每项为 $B_\kappa(\sigma'\phi(g),\sigma\phi(g))$。题设把第二个向量写为 $c\,a(g)$ 乘重编号后的 $B(g)$，把第一个写为 $c'\,a'(g)$ 乘同一个重编号向量。按 $p$ 重编号时 Gram 矩阵也按同一个双射换行换列，所以该项是
$$
\overline{c'}c\,\overline{a'(g)}a(g)\,B_{\mathrm{transported}\ \kappa}(B(g),B(g)).
$$
中间两个因子相乘为 $1$。取类和后得 $\sigma(\langle\phi,\phi\rangle)=\overline{c'}c\langle B,B\rangle$。  [随无穷处重编号的 Gram 矩阵公式](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l101-polyrepweylgram_eq_submatrix) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=156#L150)

### L164 LevelPlaces.LevelForm.normSqAt

对每个双陪集代表，取 $\sigma$ 逐坐标作用后的权向量的 Gram 范数平方，再按 $K_H$ 的类和权重求和。由权重为正及每项非负，所得实数非负。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source#L164)

### L168 LevelPlaces.LevelForm.norm_map_inner_le

写 $\sigma'=\mathrm{conj}\circ\sigma\circ\mathrm{conj}$。把 $\sigma$ 移入通常内积的类和，借助 Gram 矩阵的整系数性得到各处的交叉配对 $B_\kappa(\sigma'\phi'(g),\sigma\phi(g))$。先用三角不等式，再用每个权空间的 Cauchy–Schwarz 不等式，得到绝对值至多为
$$
\sum_{[g]} w_g\,\|\sigma'\phi'(g)\|_{G_\kappa}\,\|\sigma\phi(g)\|_{G_\kappa}.
$$
对两个序列各自乘上 $\sqrt{w_g}$ 后用有限和的 Cauchy–Schwarz，得到 $\sqrt{\mathrm{normSqAt}_\sigma(\phi)}\sqrt{\mathrm{normSqAt}_{\sigma'}(\phi')}$。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=173#L168)

### L177 gramForm_mem_embValRing

取有理 $\gamma$ 把 $g$ 左移到在所有 $\ell$ 上方处整的 $g'=\operatorname{embFin}(\gamma)g$。同时以权表示将 $u,v$ 变为 $u',v'$。协变公式保持两种 gauge，通常 Gram 不变性也给 $B_\kappa(u',v')=B_\kappa(u,v)$。在 $g'$，gauge 至多 $1$ 等价于逐坐标 $\ell$-进范数至多 $1$。对第一向量用 $j\circ\mathrm{conj}$，对第二向量用 $j$，所以每个 $\overline{u'_i}$ 和 $v'_i$ 都在 $O_j$ 中。$G_\kappa$ 各元素为整数，也在 $O_j$ 中，因此 $\sum_{i,k}\overline{u'_i}(G_\kappa)_{ik}v'_k\in O_j$。  [在指定素数上方变为整群点](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean#l21-exists_mul_mem_integralabove) ·  [左移协变的 gauge 公式](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean#l29-weylgauge_embfin) ·  [整群点上的逐坐标判据](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean#l44-weylgauge_le_one_iff) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=182#L177)

### L186 LevelPlaces.LevelForm.integralForms

对全平滑形式空间取在偏移 $1$ 处 gauge 至多 $1$ 的 $O_j$-子模。沿 L96 的包含映射拉回，恰好得到每个 $g$ 都满足 $\mathrm{weylGauge}(g,\phi(g))\le1$ 的层形式。  [平滑形式的整子模](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean#l54-gaugele "从这组定义或引理的第一条中文小节开始") [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=188#L186)

### L192 LevelPlaces.LevelForm.norm_inner_le_one

设 $\phi$ 在 $j\circ\mathrm{conj}$ 下整、$\phi'$ 在 $j$ 下整。L177 表明每个双陪集代表处的 Gram 配对值都属于 $O_j$。将 L108 在 $\sigma=\mathrm{id}$ 时的类和乘以 $A$，则每项系数变成整数 $A/\#\mathrm{classAut}(g)$，因为题设给出可除性。赋值环对整数乘法及有限求和封闭，所以 $A\langle\phi,\phi'\rangle\in O_j$，等价于其 $j$ 像范数至多 $1$。 [整倍数消去类和分母](/proof/notes?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean#l108-smul_classsum_mem) · [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=195#L192)

### L201 LevelPlaces.LevelForm.pairingMatrix

令矩阵的 $(i,l)$ 项为 $B_\kappa(\sigma_i y_i(g),\sigma_l y_l(g))$ 的标准类和。第一变量取共轭，第二变量保持线性。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=202#L201)

### L206 LevelPlaces.LevelForm.covolumeSq

把 L201 的所有 $\sigma_i$ 同取为 $\sigma$，再取配对矩阵行列式的绝对值，得到该族在 $\sigma$ 下的共体积平方。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source#L206)

### L211 LevelPlaces.LevelForm.posSemidef_pairingMatrix

固定代表 $g$，令 $T_g$ 的第 $i$ 列为 $\sigma_i y_i(g)$。其逐点配对矩阵为 $T_g^*G_\kappa T_g$。由 $G_\kappa$ 正定，对任一列向量 $v$，$v^*T_g^*G_\kappa T_gv$ 非负，所以该矩阵半正定。类和的权重均非负，正半定矩阵的非负加权有限和仍正半定。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=215#L211)

### L219 LevelPlaces.LevelForm.norm_map_det_gram_le

假设 $y$ 在每个复域自同构下的共体积平方至多为 $e^V$。固定 $\sigma$，令 $\sigma'=\mathrm{conj}\circ\sigma\circ\mathrm{conj}$。对两份 $y$ 作 L201 矩阵，第一份逐项用 $\sigma'$，第二份用 $\sigma$。由 L211，这个两块矩阵半正定。其右上块 $A$ 是原 Gram 矩阵逐项施 $\sigma$ 后的矩阵，因为 $\sigma(\bar v)=\overline{\sigma'v}$，而权重和 $G_\kappa$ 的系数被 $\sigma$ 固定。因此 $\det A=\sigma(\det\operatorname{Gram}(y))$。两个对角块行列式的绝对值分别是 $\mathrm{covolumeSq}$ 在 $\sigma'$ 和 $\sigma$ 的值。对半正定块矩阵使用行列式 Cauchy–Schwarz，得
$$
|\det A|^2\le \mathrm{covolumeSq}(y,\sigma')\,
                          \mathrm{covolumeSq}(y,\sigma)\le e^{2V}.
$$
取非负平方根即得要求的界。  [半正定块矩阵的行列式 Cauchy–Schwarz 不等式](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean#l78-norm_det_sq_le_of_possemidef) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=223#L219)

### L229 LevelPlaces.LevelForm.covolumeSq_le

假设族 $z$ 的 $k$ 个形式在 $\sigma$ 下的范数平方均至多 $e^\beta$。L211 给出配对矩阵半正定，其第 $a$ 个对角项为 $\mathrm{normSqAt}_\sigma(z_a)\ge0$。Hadamard 不等式把行列式绝对值界为对角项之积，故共体积平方至多 $e^{k\beta}$。 [Hadamard 行列式不等式](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l125-hadamard_det_inequality) · [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=233#L229)

### L237 LevelPlaces.LevelForm.covolumeSq_elim_le

把合并族 $y\oplus z$ 的配对矩阵按两族分成块。它半正定，两个对角块为原来的 $y$ 和 $z$ 的配对矩阵。Fischer 不等式给行列式绝对值至多是两个对角块行列式绝对值的积。用给定界 $e^V$ 与 L229 的界 $e^{k\beta}$，得到 $e^{V+k\beta}$。  [Fischer 行列式不等式](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l111-fischer_det_inequality) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=239#L237)
