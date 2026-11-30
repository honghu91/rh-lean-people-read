# 赋值判据与原始比较

### L21 PadicTest.bijective_generic_points

写 $S=\prod_i S_i$，其中 $S_i$ 为测试的赋值环分量，$F_i$ 为相应分式域。固定适当态射 $Y\to\operatorname{Spec}R$ 和 $R$ 到 $S$ 的结构映射。由于各 $S_i$ 都是整环且 $p$ 在其中非零，乘 $p$ 在 $S$ 上单射，从而 $S\to S[1/p]$ 单射。适当态射的逐点相等判据因此给出 $Y(S)\to Y(S[1/p])$ 的单射性。 [联合单射的环映射检测点的相等](/proof/notes?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean#l47-isproperoverext_of_jointly_injective)

对泛纤维点 $z$，将各投影复合 $S_i\hookrightarrow F_i$。$p$ 在 $F_i$ 中可逆，故这些复合通过 $S[1/p]$，给出与底环映射相容的赋值方块。由 UniversallyClosed.eq_valuativeCriterion，每个 $F_i$ 上的点延拓到 $S_i$ 上。$Y$ 拟紧，pointsPi_surjective 将各分量延拓拼为 $x\in Y(S)$。pointsPi_injective 表明它到基底的复合是给定的 $R$ 结构映射，因为各分量都相同。

最后 $S[1/p]\to F_i$ 这族映射联合单射。一个局部化元素可写成来自 $S$ 的元素乘单位，若它在所有 $F_i$ 中为零，分子在所有 $S_i$ 中都为零。由分离性，$x$ 的泛纤维与 $z$ 在这族映射上的相等推出它们相等。于是限制也是满射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FPrimitive%2FPrimitiveComparison.lean&view=source&end=40#L21)

### L44 toGenericPoints

在每个测试上取 $S\to S[1/p]$。两条 $R$ 到 $\mathbb C_p$ 的结构映射由假设 $he$ 相等，且测试的结构映射与泛纤维相容，故局部化是 $R$-代数映射。泛纤维映射与标准局部化映射交换，因此对点函子应用这族映射，得到将 $Y(S)$ 的点限制到 $Y(S[1/p])$ 的自然变换。 [测试态射与标准局部化交换](/proof/notes?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean#l94-padictestmapgeneric_algebramap) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FPrimitive%2FPrimitiveComparison.lean&view=source&end=48#L44)

### L58 finite_and_primitive_comparison

设 $\Omega$ 代数闭，$Y$ 在 $R$ 上适当，且满足相对于 $\Omega$ 的图表条件。系数假设 $ac$ 要求每个完美 $\mathcal O^\flat$-代数上的倾斜点函子对张量系数无高次上同调，零次由系数在表示对象上的值给出。令 $X$ 为 $Y_\Omega$ 在普通测试环上的点函子。域映射 $\Omega\to\mathbb C_p$ 使 $p$ 在 $\Omega$ 中可逆。取 $M$ 在 $\mathbb F_p$ 上的一组基 $b_i$，以 $L$ 表示 $\mathbb F_p$ 值的局部常值系数。张量换基及交换给出自然同构 $M\otimes_{\mathbb F_p}L\simeq(\mathcal O^\flat\otimes_{\mathbb F_p}L)\otimes_{\mathcal O^\flat}M$。沿泛纤维函子用 $\mathrm{primitiveMap}\otimes M$ 将这一系数与倾斜侧比较。把 $x\mapsto b_i\otimes x$ 接到这一步，得到零次比较类 $\theta_i$。两种系数均满足射影直线公式，因而组成所需的比较理论。 [完美代数上的倾斜无环条件](/proof/notes?file=src%2FLib%2FPadicComparison%2FDescent%2FAlmostAcyclic.lean#l32-isacycliconperfect) · [倾斜系数的射影直线公式](/proof/notes?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean#l143-haslineformula_tilttheory) · [局部常值系数的射影直线公式](/proof/notes?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean#l293-haslineformula_locallyconstant)

对满足平坦换基的点函子，按基 $b$ 取 $L$ 系数总上同调的直和。用张量的基分解、逐次换基和上述系数同构，将这个直和识别为原始比较的源。逐个在第 $i$ 个直和分量、第 $n$ 次核对，泛纤维限制和系数比较的复合恰是与 $\theta_i$ 作 Yoneda 复合的 Leray–Hirsch 映射。当两侧点函子由逐点同构对应时，Leray–Hirsch 映射双射等价于逐次比较双射。 [Leray–Hirsch 映射在单个直和分量上的公式](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l85-lerayhirsch_single)

对结构点 $\operatorname{Spec}\Omega$，倾斜侧由初始 $\mathcal O^\flat$-代数表示，而泛纤维侧由初始 $\Omega$-代数表示，两者逐点都是单元集。域的谱上的局部常值函数均为常数，将这些值张量到 $\mathcal O^\flat$ 得 $\mathcal O^\flat$ 本身。初始对象的箭头唯一，故由 $ac$ 在 $\mathcal O^\flat$ 处给出的比较双射可传到这两个系数。通常测试侧由可表函子给出，正次上同调消失。其 $L$ 系数零次是 $\mathbb F_p$ 的常数截面，所以总上同调有限。于是结构点满足同时要求 Leray–Hirsch 双射及总上同调有限的闭类条件。 [表示对象之间转移比较双射](/proof/notes?file=src%2FLib%2FPadicComparison%2FDescent%2FAlmostAcyclic.lean#l24-comparisonisbijectivetransfer)

应用有图表对象的比较引理，把结论从结构点传到 $Y_\Omega$。为验证引理中的相对项，取离开闭纤维的子函子 $U$。域 $\Omega$ 的极大理想为零，故该理想在测试环中的像为单位理想只可能发生在零环。由于这种测试环没有极大理想，空子函子在 $U$ 上满足 Zariski 局部全体条件。由下降，$\mathbb Z[U]$ 与零函子上同调等价，也属于闭类。相对自由阿贝尔群的短正合列因此使闭类条件在 $\mathbb Z[Y_\Omega]$ 与其相对商之间等价。 [有图表对象的比较引理](/proof/notes?file=src%2FLib%2FCohomology%2FSmoothBaseChange%2FSmoothBaseChange.lean#l30-comparedtheorymem_of_isclosedclass_of_ischarting)

适当的 $Y$ 在 $\Omega$-测试上的点由仿射开覆盖，因而满足平坦换基。由系数换基的交换方块及几何基变换诱导的上同调双射，将这一性质传到 $\mathbb Z[X]$。每次 $\mathbb F_p$ 上同调嵌入已证有限的总上同调，再沿同一双射传到 $X$，故逐次有限。最后给定 $R\to\mathcal O_C$ 及相容性时，赋值判据说明泛纤维限制逐测试双射。之前的 Leray–Hirsch 判准给出 $\mathrm{primitiveMap}\otimes M$ 的比较双射，再与几何基变换的比较复合，得到结论中的映射。 [点函子的仿射覆盖](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FProperAtlas.lean#l58-isaffinelycovered_algpoints) · [换基与拉回的交换方块](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FTensorCohomology.lean#l26-basechangemap_pull) · [几何基变换比较双射](/proof/notes?file=src%2FLib%2FCohomology%2FSmoothBaseChange%2FSmoothBaseChange.lean#l59-isbijective_algtobasechange) · [泛纤维限制的双射](/proof/notes?file=src%2FLib%2FPadicComparison%2FPrimitive%2FPrimitiveComparison.lean#l21-padictestbijective_generic_points) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FPrimitive%2FPrimitiveComparison.lean&view=source&end=111#L58)
