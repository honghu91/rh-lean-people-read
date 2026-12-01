# Fischer 内积、振子算子的伴随与调和性

令 $\eta_{a,c}$ 为变量 $X_{a,c}$ 的签名。Fischer 内积用多项式系数定义，第一变量共轭线性。在这个内积下，乘变量的伴随是对同一个变量求偏导。下面用该关系从正交性或最高权性质导出 Laplace 条件。 [数学证明 · Fischer 内积等于 Fock 模型内积](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean#l64-realinner_polyvector)

### L23 IsMatch.swap

交换后中心参数互换，变量签名取负。匹配位置原来满足 $\xi_r=-\xi'_c$，所以交换后的签名乘中心参数仍是同一个正阈值比较量。两侧间隔条件、未匹配区间及相应的秩差也对换，故交换后的参数仍匹配。 [Lean 源码 · 核对交换后的中心参数和签名阈值](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean&view=source&end=24#L21)

### L28 IsJointHarmonic.swap

用 L23 交换参数的匹配性。原联合最高权条件本来包含行和列的全部性质，因两次交换恢复原数据，所以原来的列最高权和列调和成为新的行条件，原来的行条件成为新的列条件。 [Lean 源码 · 以双交换恒等式重排联合最高权条件](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean&view=source&end=29#L26)

### L39 Fischer.oscRows_E_eq_polarisation_sub

若 $\varepsilon_a=\varepsilon_b$，则同一列的两个变量 $(a,c),(b,c)$ 同号。对正变量，$A_{a,c}B_{b,c}=X_{a,c}\partial_{b,c}$。对负变量，由乘积法则，

$$
A_{a,c}B_{b,c}=-\partial_{a,c}X_{b,c}
=-X_{b,c}\partial_{a,c}-\delta_{ab}I.
$$

按列求和，就得到正符号极化减去交换行指标的负符号极化。常数项将 $\gamma$ 减去负变量数，恰为 $\delta_{ab}$ 乘该行的真空权重。 [数学证明 · 二次行振子作用的定义](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean#l64-fockdualpairoscrows) · [Lean 源码 · 按同列两个变量的符号展开行算子](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean&view=source&end=42#L37)

### L44 Fischer 多项式的范数结构

对 $P=\sum_\nu p_\nu X^\nu$、$Q=\sum_\nu q_\nu X^\nu$，令

$$
\langle P,Q\rangle_F=\sum_\nu \nu!\,\bar p_\nu q_\nu,
\qquad \nu!=\prod_j \nu_j!.
$$

有限和逐项给出半双线性和共轭对称性。对 $P=Q$，每项为非负实数，若 $P\ne0$，有一项严格正。故该正定形式诱导范数 $\|P\|_F=\sqrt{\langle P,P\rangle_F}$，并给出赋范加法群。 [Lean 源码 · 以 Fischer 配对及正定性构造范数](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean&view=source&end=47#L44)

### L49 Fischer 多项式的内积空间

L44 所用的 Fischer 形式具有内积公理，且其平方范数正是该形式的自配对。将这一形式注册到同一赋范空间，就得到复内积空间结构。 [Lean 源码 · 由 Fischer 形式的核心公理取得内积空间](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean&view=source&end=49#L49)

### L51 Fischer.inner_X_mul

若将 $P$ 乘 $X_b$，其指数从 $\nu$ 移到 $\nu+e_b$，该项阶乘权重变成 $(\nu_b+1)\nu!$。这与先对 $Q$ 求 $\partial_b$ 再在 $\nu$ 处配对的系数相同，所以 $\langle X_bP,Q\rangle_F=\langle P,\partial_bQ\rangle_F$。共轭交换两端得第二个伴随等式。 [Lean 源码 · 在 Fischer 配对中把乘变量移成偏导](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean&view=source&end=53#L51)

### L57 Fischer.polyDegreeLE

定义 $\mathcal P_{\le j}$ 为只允许总次数不超过整数 $j$ 的单项式出现的子空间。若 $j<0$，它只有零多项式。 [Lean 源码 · 按允许的单项式支撑定义次数截断空间](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean&view=source&end=57#L55)

### L59 固定次数的多项式空间有限维

有限个变量中，非负总次数至多 $\max(j,0)$ 的单项式只有有限多个。它们张成次数截断空间或包含该空间的更大空间，故 $\mathcal P_{\le j}$ 有限维。 [Lean 源码 · 把整数次数截断包含到有限维的自然次数截断](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean&view=source&end=60#L59)

### L62 Fischer.glOp_mem_polyDegreeLE

$A_a$ 对次数的改变为 $\eta_a$，因为它在正签名时乘变量，在负签名时求偏导。$B_b$ 对次数的改变为 $-\eta_b$。因此 $A_aB_b$ 将次数界 $j$ 送到 $j+\eta_a-\eta_b$。若该数至多 $i$，结果在 $\mathcal P_{\le i}$ 中。被偏导消去的项也是这个子空间的元素。 [Lean 源码 · 按升降算子的四种符号组合核对次数](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean&view=source&end=64#L62)

### L68 Fischer.perpInDegree

对给定子空间 $G$，在次数 $\le j$ 的范围中取 $G\cap\mathcal P_{\le j}$ 的 Fischer 正交补，再限到 $\mathcal P_{\le j}$。这就是 $\operatorname{perpInDegree}(j,G)$。 [Lean 源码 · 定义次数截断内的正交补](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean&view=source&end=68#L66)

### L70 Fischer.eq_zero_of_mem_perpInDegree

若 $P$ 属于该正交补又属 $G$，则由于 $P$ 次数至多 $j$，可取 $P$ 自身作正交测试向量。于是 $\langle P,P\rangle_F=0$，由正定性得 $P=0$。 [Lean 源码 · 对同时属于两空间的向量取自配对](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean&view=source&end=71#L70)

### L76 Fischer.fockLaplacian_eq_zero

设 $G$ 包含所有次数严格小于 $j$ 的多项式，$P$ 属于 $\operatorname{perpInDegree}(j,G)$。对异号行 $a,b$，令

$$
Q=\mathcal L_{ab}P=-\sum_{\eta_{a,c}=-1}\partial_{a,c}\partial_{b,c}P.
$$

它的次数至多 $j-2$，故 $Q\in G$。另假设 $E_{ba}Q\in G$。在 $E_{ba}Q$ 中，$\eta_{a,c}=-1$ 的项为乘 $X_{a,c}X_{b,c}$，其余项为二阶偏导，两部分有共同的符号系数 $\sigma$。二阶偏导部分次数更低，已在 $G$，故

$$
R=\sum_{\eta_{a,c}=-1}X_{a,c}X_{b,c}Q
$$

也在 $G$。它的次数至多 $j$，因此 $\langle R,P\rangle_F=0$。将两个乘变量移到第二变量成为偏导，得 $\langle R,P\rangle_F=-\langle Q,\mathcal L_{ab}P\rangle_F=-\|Q\|_F^2$，于是 $Q=0$。 [Lean 源码 · 把两次乘变量从行算子中分离，再用伴随得到 Laplace 范数](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean&view=source&end=85#L73)

### L90 Fischer.fockLaplacian_eq_zero_of_isKHighest

设 $P$ 为紧群最高权向量，权重 $\nu$，记 $Q_{ab}=\mathcal L_{ab}P$。对同号的 $x,z$，将行算子与 Laplace 算子展开，用升降算子的交换关系计算，得 [升降算子的交换关系](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean#l15-canonical_commutation)

$$
[E_{xz},\mathcal L_{ab}]
=\delta_{za}\mathcal L_{xb}-\delta_{bx}\mathcal L_{az}.
$$

对角方向给出 $Q_{ab}$ 的权重 $\nu+e_a-e_b$。在有限个异号行对上按整数 $l_b-l_a$ 从小到大归纳。若 $E_{xz}$ 为紧升算子，则 $l_z<l_x$，且 $E_{xz}P=0$。交换子右侧若出现 $Q_{xb}$，有 $z=a$，它的比较数 $l_b-l_x$ 更小。若出现 $Q_{az}$，有 $x=b$，其比较数 $l_z-l_a$ 也更小。因此由归纳这些项为零，$Q_{ab}$ 被所有紧升算子消去。

于是 $Q_{ab}$ 满足假设中的移位最高权条件，按假设就为零。逐对归纳得到所有行 Laplace 算子都消去 $P$。 [Lean 源码 · 用交换子计算移位权重并按有限行对归纳](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean&view=source&end=98#L90)

### L100 Fischer.mapsTo_perpInDegree

同号行的 $E_{ab}$ 保持次数界。在 Fischer 内积下，由 L39 与 L51，$E_{ab}$ 的伴随为 $E_{ba}$。设 $E_{ba}$ 把 $N$ 映入 $G$，当 $P\in\operatorname{perpInDegree}(j,G)$ 时，对任意次数至多 $j$ 的 $Q\in N$，有

$$
\langle Q,E_{ab}P\rangle_F=\langle E_{ba}Q,P\rangle_F=0.
$$

因为 $E_{ba}Q$ 的次数仍至多 $j$，且在 $G$。故 $E_{ab}P$ 属于 $\operatorname{perpInDegree}(j,N)$。 [Lean 源码 · 用紧行算子的伴随将正交性转给目标空间](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean&view=source&end=104#L100)
