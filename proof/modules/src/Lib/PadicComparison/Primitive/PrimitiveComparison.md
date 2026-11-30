# 赋值判据与原始比较

### L21 PadicTest.bijective_generic_points

写 $S=\prod_i S_i$，其中 $S_i$ 为测试的赋值环分量，$F_i$ 为其分式域。记 $Y\to\operatorname{Spec}R$ 为给定的适当态射。由于 $S\to S[1/p]$ 单射，适当态射的分离性（ext_of_jointly_injective）给出 $Y(S)\to Y(S[1/p])$ 的单射性。

对泛纤维点 $z$，将各投影复合 $S_i\hookrightarrow F_i$。$p$ 在 $F_i$ 中可逆，故这些复合通过 $S[1/p]$，给出与底环映射相容的赋值方块。由 UniversallyClosed.eq_valuativeCriterion，每个 $F_i$ 上的点延拓到 $S_i$ 上。$Y$ 拟紧，pointsPi_surjective 将各分量延拓拼为 $x\in Y(S)$。pointsPi_injective 表明它到基底的复合是给定的 $R$ 结构映射，因为各分量都相同。

最后 $S[1/p]\to F_i$ 这族映射联合单射。一个局部化元素可写成来自 $S$ 的元素乘单位，若它在所有 $F_i$ 中为零，分子在所有 $S_i$ 中都为零。由分离性，$x$ 的泛纤维与 $z$ 在这族映射上的相等推出它们相等。于是限制也是满射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FPrimitive%2FPrimitiveComparison.lean&view=source&end=40#L21)

### L44 toGenericPoints

在每个测试上取 $S\to S[1/p]$。两条 $R$ 到 $\mathbb C_p$ 的结构映射由 $he$ 相等，且测试的结构映射与其泛纤维相容，因此该局部化映射是 $R$-代数映射。mapGeneric_algebraMap 给出它与任意测试态射交换。对点函子逐点应用这族映射，即得把 $Y(S)$ 中的点限制到 $Y(S[1/p])$ 的自然变换。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FPrimitive%2FPrimitiveComparison.lean&view=source&end=48#L44)

### L58 finite_and_primitive_comparison

令 $X$ 是 $Y_\Omega$ 在通常测试环上的点函子。$\Omega\to\mathbb C_p$ 使 $p$ 在 $\Omega$ 中可逆。以 $\mathbb F_p$ 为标量选 $M$ 的一组基 $b_i$。令 $L$ 表示值在 $\mathbb F_p$ 的局部常值系数。由张量基变换和交换，有与测试自然相容的同构 $M\otimes_{\mathbb F_p}L\simeq(\mathcal O^\flat\otimes_{\mathbb F_p}L)\otimes_{\mathcal O^\flat}M$。沿泛纤维函子用 $\mathrm{primitiveMap}\otimes M$ 比较这一系数与倾斜侧的系数。将 $x\mapsto b_i\otimes x$ 接到此比较，得到零阶比较类 $\theta_i$。两边分别由 hasLineFormula_tiltTheory 和 hasLineFormula_locallyConstant 满足射影直线公式，故可组成 ComparedTheory。

对任何有平坦系数基变换的点函子，先将其 $L$ 系数的总上同调按基 $b$ 取直和。通过张量基同构、各阶平坦基变换及上述系数同构，这个直和同构到原始比较的源。逐个在第 $i$ 个直和分量、第 $n$ 阶核对，lerayHirsch_single 表明，经此同构再作泛纤维限制和系数比较，与同 $\theta_i$ 作合成的 Leray–Hirsch 映射相同。因此当两边的点函子由逐点同构对应时，Leray–Hirsch 映射双射恰等价于逐阶比较双射。

对点 $\operatorname{Spec}\Omega$，倾斜侧由初始 $\mathcal O^\flat$ 代数表示的点函子、以及泛纤维侧由初始 $\Omega$ 代数表示的点函子都逐点为单元集。域的谱上的局部常值函数为常数，故将这一值张量到 $\mathcal O^\flat$ 得 $\mathcal O^\flat$ 本身。用假设 $ac$ 在 $\mathcal O^\flat$ 处的无上同调性及初始对象态射的唯一性传递比较。该点的 $L$ 系数总上同调来自 $\mathbb F_p$ 的常数截面，因而有限。于是该点属于同时具有 Leray–Hirsch 双射与有限总上同调的闭类。

用 ComparedTheory.mem_of_isClosedClass_of_isCharting 将此结论推广到题设有图表的 $Y_\Omega$。应用它所需的相对项处理如下。对非闭纤维子函子 $U$，因域 $\Omega$ 的极大理想为零，有 $U$ 点的测试环只能是零环。空子函子在这里满足 Zariski 局部全体条件，因为有点处不存在极大理想。由下降与等价不变性，$\mathbb Z[U]$ 属于上述闭类，如同零函子。于是由 relFreeAb.shortExact，闭类性质在 $\mathbb Z[Y_\Omega]$ 与其相对商之间传递。

适当的 $Y$ 在 $\Omega$-测试上的点有仿射覆盖，isAffinelyCovered_algPoints 给出平坦基变换。用 isBijective_algToBaseChange 和 baseChangeMap_pull 的交换方块，将这性质传到 $\mathbb Z[X]$，即 FP。每一阶 $\mathbb F_p$ 上同调嵌入已证明有限的总上同调，再沿同一比较双射传到 $X$，故逐阶有限。最后给出 $R\to\mathcal O_C$ 及相容性时，PadicTest.bijective_generic_points 使 toGenericPoints 逐测试是同构，前述 Leray–Hirsch 判准遂给出 $\mathrm{primitiveMap}\otimes M$ 的比较双射，再同 algToBaseChange 的比较复合，正是结论中的映射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FPrimitive%2FPrimitiveComparison.lean&view=source&end=111#L58)
