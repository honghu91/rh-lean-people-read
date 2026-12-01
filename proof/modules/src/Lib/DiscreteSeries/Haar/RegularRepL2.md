# 酉群的范数球、衰减积分与右正则表示

令 $J$ 是 $N$ 阶 Hermitian 对合矩阵，酉群记为 $U(J)$。矩阵范数取 Euclidean 算子范数。因为 $g^{-1}=Jg^*J$，有 $\|g^{-1}\|=\|g\|$，且维数为正时 $\|g\|\ge1$。以下先用有限个小邻域覆盖一个范数球，再对范数的次水平集作分层积分。 [数学证明 · 酉群矩阵逆的范数](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean#l46-unorm_inv) · [数学证明 · 分离点的体积界与分层积分公式](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l97-integral_rpow_neg_le_of_layers)

### L19 IsProperMap.monoidHom_id

恒等同态的紧集原像是同一个紧集，因此是 proper 映射。 [Lean 源码 · 恒等同态保持紧集原像](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean&view=source#L19)

### L21 酉群继承矩阵距离

$U(J)$ 向全体矩阵的包含是闭嵌入。沿包含拉回矩阵距离得到 $d(g,h)=\|g-h\|$，其诱导拓扑与酉群拓扑相同。 [矩阵中的闭嵌入](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSkewCoordinates.lean#l22-isclosedembedding_u) · [Lean 源码 · 拉回矩阵空间的度量](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean&view=source#L21)

### L23 酉群的闭球紧

有限维矩阵空间的闭球紧。$U(J)$ 是闭子空间，故酉群中的闭球是环境闭球的闭子集，也紧。这给出酉群的 proper 度量结构。 [Lean 源码 · 将紧矩阵闭球沿闭嵌入拉回](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean&view=source&end=24#L23)

### L26 isCompact_U_norm_le

矩阵满足 $\|g\|\le T$ 当且仅当落在零矩阵为中心的闭球中。将该闭球与闭嵌入的酉群相交，得紧集。 [Lean 源码 · 用以零为中心的矩阵闭球](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean&view=source&end=27#L26)

### L31 measure_sublevel_ne_zero

若连续函数 $a$ 满足 $a(1)<R$，则 $\{s:a(s)<R\}$ 是包含单位元的开集。按测度对非空开集的正性，它有正测度，故包含它的 $\{s:a(s)\le R\}$ 也有正测度。 [Lean 源码 · 严格不等式给出正测度邻域](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean&view=source&end=33#L29)

### L39 measure_ball_le_covering

设 $j:S\to U(J)$ 是群同态，$\nu$ 在 $S$ 上右不变，固定 $y\in U(J)$。取 $D,R\ge1$，令 $E_R=\{s:\|j(s)y\|\le R\}$、$B_D=\{s:\|j(s)-I\|\le D^{-1}\}$。在 $E_R$ 中取极大的中心集，使 $j(s)y$ 的像两两相距至少 $\delta=(DR)^{-1}$。由实维数 $2N^2$ 的球装填界，中心数不超过

$$
(1+2R/\delta)^{2N^2}\le(3DR^2)^{2N^2}.
$$

极大性说明，每个 $s\in E_R$ 有一个中心 $t$ 使 $\|j(s)y-j(t)y\|\le\delta$。由于 $\|(j(t)y)^{-1}\|=\|j(t)y\|\le R$，

$$
\|j(st^{-1})-I\|
\le\|j(s)y-j(t)y\|\,\|(j(t)y)^{-1}\|
\le D^{-1}.
$$

因此 $s\in B_Dt$。每个右平移的测度都是 $\nu(B_D)$，对覆盖求和便有 $\nu(E_R)\le K^{2N^2}\nu(B_D)$，其中 $K\ge3DR^2$。 [数学证明 · 由分离小球控制中心数](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l118-encard_le_of_separated) · [Lean 源码 · 极大分离集与右平移覆盖](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean&view=source&end=51#L37)

### L57 measure_ball_ne_top_of_isProperMap

若 $j$ 是 proper 映射，$\{s:\|j(s)-I\|\le R\}$ 是酉群中紧闭球的紧原像。测度在紧集上有限，故该集合的测度有限。 [Lean 源码 · 对单位元闭球取紧原像](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean&view=source&end=59#L56)

### L66 integral_decay_le

设 $N\ge1$、$j$ 为 proper 映射，$\nu$ 右不变并在紧集上有限。令 $u(s)=\|j(s)y\|\ge1$、$V=\nu(B_1)<\infty$。在覆盖界中取 $D=1$，得 $\nu\{u\le R\}\le (3R^2)^{2N^2}V$。对整数 $c>8N^2$，增长指数 $4N^2$ 小于 $c$，且 $c/(c-4N^2)\le3$。分层积分给出 [范数球的右平移覆盖界](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean#l39-measure_ball_le_covering)

$$
\int_S \left(\frac{2}{u(s)}\right)^c d\nu(s)
\le 2^c\cdot 3^{2N^2}\cdot 3 V
\le16^cV .
$$

最后用 $2N^2+1\le c$，于是 $2^c3^{2N^2+1}\le6^c\le16^c$。有限上界同时给出可积性。 [数学证明 · 分层积分如何使用体积增长指数](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l97-integral_rpow_neg_le_of_layers) · [Lean 源码 · 取增长指数并比较指数常数](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean&view=source&end=72#L63)

### L74 lintegral_decay_le

L66 的被积函数非负且可积，所以它的普通积分转成扩展非负实数后就是非负积分。因 $V$ 有限，同样将右侧转为扩展非负实数，得到 $\int^-(2/u)^c\le16^cV$。 [Lean 源码 · 把实积分界换成扩展非负积分界](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean&view=source&end=77#L74)

### L83 rightRegularL2

在对角形式的酉群 $G$ 上，令 $(R_g f)(x)=f(xg)$。右 Haar 不变性使它只依赖于 $f$ 的 $L^2$ 等价类，并保持 $L^2$ 范数。因为 $R_gR_h=R_{gh}$ 且 $R_1=1$，它构成取值于连续线性算子的表示。 [Lean 源码 · 在 $L^2$ 上定义右平移并验证乘法](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean&view=source&end=87#L81)

### L89 isUnitaryRep_rightRegularL2

右平移保持 Haar 测度，故保持 $L^2$ 内积。内积共轭对称，且非零向量的平方范数为正。每个右平移的算子范数至多一，所以增长指数可取零。为证强连续性，先取连续紧支撑的 $f$。当 $g$ 在一个紧邻域 $K$ 内变化，若 $\operatorname{supp}f\subseteq C$ 且 $C$ 紧，则平移后的支撑包含在紧集 $CK^{-1}$ 中。函数还一致有界，故逐点连续性和支配收敛给出 $L^2$ 连续性。再由连续紧支撑函数在 $L^2$ 中稠密、所有右平移等距，将连续性延伸到任意 $L^2$ 向量。 [Lean 源码 · 验证强连续性、内积保持和零次增长](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean&view=source&end=92#L89)
