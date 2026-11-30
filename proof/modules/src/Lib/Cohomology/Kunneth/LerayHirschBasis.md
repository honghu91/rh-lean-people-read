# 从剩余域到测试环的 Leray–Hirsch 基

### L18 IdealFamily.ofMaximalIdeal

对每个 $A$-测试环 $C$，赋予 $\mathfrak m_A$ 在 $C$ 中生成的理想。测试环间的映射保 $A$-结构，故把这个理想再取扩张正是直接从 $A$ 扩张，兼容性由 `Ideal.map_map` 给出。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FKunneth%2FLerayHirschBasis.lean&view=source&end=20#L18)

### L27 lerayHirsch_bijective_of_fields

设 $A$ 是绝对整闭局部整环，素数 $\ell$ 在 $A$ 中可逆。记 $L$ 为局部常值 $\mathbb Z/\ell$ 系数，固定由齐次类给出的 Leray–Hirsch 映射，并假设所用上同调可逐点检测。对测试环 $c$，用 `sectionEquiv` 将映射的定义域识别为 $\operatorname{Spec}c$ 上局部常值函数的有限支撑族。对每个素点 $P$，$\kappa(P)$ 上的局部常值函数都是常数。由域上的双射假设，$c$ 上任意总上同调类 $y$ 限制到 $\kappa(P)$ 后对应唯一的有限支撑常系数族 $m_P$。 [上同调逐点检测的条件](/proof/notes?file=src%2FLib%2FCohomology%2FProperBaseChange%2FPointwiseTests.lean#l35-isdetectedatpoints)

对任何局部常值系数族 $m$，其 Leray–Hirsch 像限制到 $\kappa(P)$ 等于在 $m(P)$ 处的域上 Leray–Hirsch 像。因为 $\operatorname{Spec}\kappa(P)\to\operatorname{Spec}c$ 的像为 $P$，系数限制就是在 $P$ 求值，而由 `lerayHirsch_mapRange_comp`，Yoneda 乘积和求和都与这一步相容。因此 $m_P=m(P)$ 等价于 $y-\mathrm{LH}(m)$ 的各次数在 $P$ 为零。

固定 $P$，用常值函数把 $m_P$ 提到 $c$ 上。与其 Leray–Hirsch 像的差只有有限个非零次数，且在 $P$ 的剩余域上一律为零。由 `IsDetectedAtPoints`，取这些次数消没开集的交，所得 $P$ 的邻域内该差仍消没。域上系数唯一，故 $Q\mapsto m_Q$ 局部常值。谱拟紧，所以这个映射的取值有限，所有取值的支撑的并也有限。这些系数拼成一个局部常值函数的有限支撑族 $m$。现在 $y-\mathrm{LH}(m)$ 在每个素点逐次数为零，由逐点检测知它为零。若另一族也映到 $y$，它在每个 $P$ 的值必为 $m_P$，故逐系数逐点相等。由唯一原像判据，所需映射双射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FKunneth%2FLerayHirschBasis.lean&view=source&end=47#L27)

### L54 exists_lerayHirsch_basis

令 $u_i$ 为次数齐次的类 $i$ 沿常函数 $1$ 拉回到点的总上同调所得的类。$\ell$ 杀掉总上同调，故它是 $\mathbb Z/\ell$ 上的向量空间。若 $u_j\ne0$，以单个索引 $j$ 开始，否则以空集开始。由 `exists_linearIndepOn_extension` 延拓到索引集 $b$，使 $u_i$ 在 $b$ 上线性无关且张成所有 $u_i$ 的张成空间。由 `M.comp_oneLocConst_surjective`，点上的类都来自总上同调，而总上同调由齐次类相加得到，故这些 $u_i$ 张成点上的总上同调。这给出以 $b$ 编号的基及指定非零类的包含性。

记 $k_0=A/\mathfrak m_A$。一个测试环杀掉 $\mathfrak m_A$ 时，由商环的泛性质恰有一条来自 $k_0$ 的 $A$-代数映射。于是 $h_{k_0}$ 到点的映射在这个稠密子函子上是逐点双射，由 `isCohomEquiv_of_fromPreimage` 诱导上同调等价。若 $k$ 是接收来自 $c$ 的映射的域，且 $c$ 杀掉 $\mathfrak m_A$，则 $k$ 也接收来自 $k_0$ 的映射。由逐点检测假设中域间等价的部分，$h_k\to h_{k_0}$ 诱导上同调等价。所以 $h_k$ 和点的总上同调经复合拉回同构。

在域 $k$ 上，局部常值系数由常数给出。由自由阿贝尔群函子上逐生成元的比较，系数 $1$ 的项在上述同构下恰对应 $u_i$。任意 $\mathbb Z/\ell$ 系数是 $1$ 的自然数倍，故同样对应于该系数乘 $u_i$。对有限支撑族求和得到一个交换方块，左边的线性组合映射是所选基给出的双射，竖边是系数识别与上同调同构，因此域上的 Leray–Hirsch 映射双射。最后用 L27 传到每个杀掉 $\mathfrak m_A$ 的测试环 $c$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FKunneth%2FLerayHirschBasis.lean&view=source&end=77#L54)

### L79 TestOver.hasCoveringPoints

给定带 $A$ 结构的环 $B$，对其底层环取测试包络 $B\to E(B)$，由复合 $A\to B\to E(B)$ 赋予包络 $A$ 结构。任意从 $B$ 到 $A$ 测试环 $C$ 的代数映射都可在底层环上通过包络分解。分解的第二箭头保 $A$ 结构，因为与 $B\to E(B)$ 的复合等于原来的代数映射。因此它是测试对象中的分解，给出所需逐点满射性。 [函子化测试包络](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FTestEnvelope.lean#l56-envelopeexists_functorial_test) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FKunneth%2FLerayHirschBasis.lean&view=source&end=83#L79)

### L85 isAffinelyCovered_projLinePow

由 `isProperOver_projLinePow` 的闭对角条件，线的积可用理想判定两点取值后相等，故满足可分条件。用有 $u_j,v_j$ 两套变量的 $A$ 上多项式环，取通用点，其第 $j$ 项在射影线的商呈现中由 $(u_j,v_j)$ 代表，齐次坐标为 $(1+u_jv_j,v_j)$。任给测试环上的点族，对各分量取一对代表，按这两套数给变量取值。逐分量的商类就是原分量，故通用点的映射逐点满射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FKunneth%2FLerayHirschBasis.lean&view=source&end=88#L85)

### L90 isDetectedAtPoints_projLine

射影线自然同构于以单元素集编号的射影线积。用该同构作基变换方块的同构边，将 `isProperOver_projLinePow` 的固有性传给射影线。取恒为零的理想族，零点条件在所有测试点成立，故其零点轨迹上同调稠密。系数比较取恒等，在该轨迹上双射。应用固有函子的逐点检测定理即得结论。 [固有函子的逐点检测定理](/proof/notes?file=src%2FLib%2FCohomology%2FProperBaseChange%2FPointwiseTests.lean#l48-idealfamilyisdetectedatpoints_of_proper) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FKunneth%2FLerayHirschBasis.lean&view=source&end=94#L90)
