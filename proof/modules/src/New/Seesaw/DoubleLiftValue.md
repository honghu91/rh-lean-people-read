# 两次周期展开与双提升的矩阵系数

把两条相邻边 $V\to V'\to V''$ 的 theta 数据合并到 $\operatorname{Hom}(V',V^-\oplus V'')$。在此空间上可先取次数零部分的常数项，再去掉配对中多余的双曲平面。对应的积分等式使两次展开只依赖于两个正定核的张量数据。 [配对求值所用的两层分裂](/proof/notes?file=src%2FNew%2FSeesaw%2FEdgePair.lean#l159-arrowpairhomzeropart "从这组定义或引理的第一条中文小节开始")

## 从双积分到双提升

### L27 integral_theta_eq_lift₂

设映射族 $k_o,k'_o$ 分别满足 theta 提升的矩阵系数定义。固定初始线性泛函 $t$ 和配对 Hom 空间的无穷向量 $u$。要找一个线性泛函 $t''$，使迭代 theta 积分等于 $t''$ 给出的双提升 $k'_o\circ k_o$ 的矩阵系数，而且同一个 $t''$ 对所有 $o$、有限数据、输入形式和目标点有效。 [Lean 源码 · 两次 theta 积分和目标矩阵系数的陈述](/?file=src%2FNew%2FSeesaw%2FDoubleLiftValue.lean&view=source&end=32#L24)

先取无穷向量由两个独立变量块上的多项式 $P,Q$ 的乘积给出，并取有限张量为纯张量。theta 的配对乘积公式把合并的核化为两条边的核之积，乘一个固定常数 $z$。翻转空间及特征标也按配对公式分到两条边上。因为正定群的自守商紧，连续自守被积函数可积，故可用 Fubini 依次积分。先以 $P,t$ 应用 $k_o$ 的性质，得到中间泛函 $t'$；再以 $zQ,t'$ 应用 $k'_o$ 的性质，得到所需的 $t''$。每次取泛函时，定义都保证其与 $o$ 和有限数据无关。对有限张量的线性性将结果推广到任意有限数据。 [引用引理 · 配对数据的 theta 等于两条边的 theta 之积](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean#l112-theta_arrowproduct) · [Lean 源码 · 换序、先后应用两次提升并扩展到张量](/?file=src%2FNew%2FSeesaw%2FDoubleLiftValue.lean&view=source&end=53#L33)

分块多项式的乘积张成合并变量上的多项式空间。其 Fock 向量在无穷向量空间稠密。将等式的两侧视为对所有 $(o,y,\phi,g)$ 取值的函数族。积分一侧关于 $u$ 连续，由紧商上连续的积分作用得到。由所有 $t''$ 所给的矩阵系数族是一个有限维线性子空间，因而在该乘积拓扑中闭。既然稠密多项式向量的积分族都落在这个子空间内，任意 $u$ 的积分族也落在其中，故存在一个同时适用的 $t''$。 [引用引理 · 多项式 Fock 向量稠密](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean#l70-denserange_polyvector) · [Lean 源码 · 用有限维闭子空间延拓矩阵系数表示](/?file=src%2FNew%2FSeesaw%2FDoubleLiftValue.lean&view=source&end=48#L41)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FDoubleLiftValue.lean&view=source&end=53#L27)

## 配对的两个 Bessel 周期

### L58 ArrowPair.integral_constTermAtT_mul

两条边的常数项，分别对相应 Hom 空间中的正次数方向取有理格商平均。配对 theta 的乘积公式给出非零常数 $z$。把两个商平均写成直积上的平均，再经第一块的伴随映射与第二块的包含合并到堆叠矩阵，所得正是合并 Hom 空间沿正次数坐标所取的零项。因此两条边常数项之积，等于对堆叠频率平移后的配对数据取此零项，再乘 $z^{-1}$。 [Lean 源码 · 将两个有理格商平均合并为次数零部分的零项](/?file=src%2FNew%2FSeesaw%2FDoubleLiftValue.lean&view=source&end=78#L64)

将此乘积与泛性函数 $P(gt)$ 相乘，作两次 Bessel 商积分。被积函数连续，且对两个 Bessel 群的有理点分别左不变。第一条弦为奇长，其幺幂扰动提升次数至少 $2$。在第一变量上，$P$ 的幺幂相位恰与相应常数项的相位抵消。因此按 Bessel 积分公式，第一变量的幺幂平均是常数，可将积分归约到 $U(X)$，产生只依赖固定空间的常数 $\kappa$。此时剩下的两个商紧，Fubini 可交换它们的积分。 [引用引理 · 以幺幂方向的平均替换 Bessel 周期](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean#l112-gradingintegral_besselmeasure_eq_of_mean) · [Lean 源码 · 验证有理不变和相位抵消，再交换积分](/?file=src%2FNew%2FSeesaw%2FDoubleLiftValue.lean&view=source&end=93#L79)

在第二变量上，记 $\mathcal T$ 为两条弦的堆叠频率矩阵。幺幂扰动 $n-1$ 提升次数至少 $1$，而 $\mathcal T$ 的次数至少 $-1$，故 $\mathcal T(n-1)$ 的次数至少 $0$。配对数据中的 $\mathrm{gradeOne}$ 识别其中的零次项，它位于将要去除的双曲平面的各向同性方向。其余正次数项已由第一层零项消去。借伴随频率乘积公式，两条边因翻转空间而带来的相位相消。因此第二个 Bessel 公式留下 $U(X')$ 的积分及沿这些各向同性方向的平均，后者正是配对分裂的第二层零项。 [弦频率的伴随乘积公式](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FDegreeOfT.lean#l37-gradingformadjoint_stringmap_mul_stringmap) · [Lean 源码 · 用伴随频率等式验证相位，并以次数控制零项中的坐标](/?file=src%2FNew%2FSeesaw%2FDoubleLiftValue.lean&view=source&end=118#L94)

将第二次的固定积分常数 $\kappa'$ 与 $\kappa z^{-1}$ 合并。剩下的被积函数为 $P(Y.\operatorname{inclX}(g)t)$ 乘 $U(X')$ 上的配对 theta 系数。其数据来自对堆叠频率平移后的向量沿整个 $\operatorname{ArrowPair.splitting}$ 取零项。利用零项与三重 Weil 作用的相容性把群作用送到保留空间，得到两次 Bessel 周期与两个正定积分的等式。 [零项与三重 Weil 作用相容](/proof/notes?file=src%2FNew%2FSeesaw%2FEdgePair.lean#l179-arrowpairzeroterm_splitting_tripleweil) · [Lean 源码 · 合并固定常数并识别完整分裂下的零项](/?file=src%2FNew%2FSeesaw%2FDoubleLiftValue.lean&view=source&end=99#L79)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FDoubleLiftValue.lean&view=source&end=118#L58)
