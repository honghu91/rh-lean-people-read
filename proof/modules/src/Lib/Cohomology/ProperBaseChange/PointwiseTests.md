# 用剩余域检测带支集的上同调

### L12 isProperOver_projLinePow

对每个坐标 $i$，取两个射影线点的齐次幺模行的交叉行列式。沿任意环映射，这两个点的像相等当且仅当该行列式的像为零。用所有坐标的这些行列式生成的理想即给闭对角线。 [射影线齐次行的等价关系](/proof/notes?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean#l150-projlinesetoid)

统一覆盖环取指标 $i$ 的两族变量的自由交换环，统一点的第 $i$ 行为 $(1+U_iV_i,V_i)$。第一项减去 $U_i$ 乘第二项等于 $1$，故该行幺模。给定代数闭域的赋值环 $O$，分式域上每行按赋值可比性可写成与 $(1,c)$ 或 $(c,1)$ 等价，其中 $c\in O$。前者取 $(U_i,V_i)=(0,c)$，后者取 $(c-1,1)$。各坐标同时赋值，得到统一覆盖环到 $O$ 的映射，其泛纤维实现原点族。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FPointwiseTests.lean&view=source&end=21#L12)

### L28 residueTest

取素点 $P$ 的剩余域作为带 $A$ 结构的环。该点的局部环是绝对整闭的局部环，因此其剩余域代数闭，从而是测试环。$c\to\kappa(P)$ 与 $A$ 的结构映射相容，给出 $c$ 下的对象。 [测试环在素点处的局部化](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean#l65-istestexists_valuationsubring_atprime) · [绝对整闭的预赋值整环是测试环](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean#l34-istest_of_prevaluationring) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FPointwiseTests.lean&view=source&end=30#L28)

### L35 IsDetectedAtPoints

第一项要求对任意测试 $c$、次数 $n$ 和上同调类，类限制为零的剩余域点集是开集，且若此集是全谱，原类为零。第二项要求任意两个底环为域的测试之间的箭头，在各次数的上同调诱导双射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FPointwiseTests.lean&view=source&end=37#L35)

### L41 IdealFamily.pullToTests

从测试与 $X$ 点的二元组得到 $X\times\operatorname{Spec}A$ 的点，取 $X$ 点和 $A$ 结构映射两个分量。自然性分别由测试箭头送点的等式以及其交换 $A$ 结构映射的等式给出。沿这个截面提升拉回 $I$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FPointwiseTests.lean&view=source&end=43#L41)

### L48 IdealFamily.isDetectedAtPoints_of_proper

设 $X$ 在 $\mathbb Z$ 上固有，素数 $\ell$ 在 $A$ 中可逆，系数比较 $\beta$ 在 $I=0$ 处双射，且此处对 $F$ 上同调稠密。将 $X$ 基变换到 $A$，取 $I=0$ 的子函子 $W$。理想族的兼容性使它是子函子，闭对角线的理想沿包含限制。取 $X_A$ 的统一赋值覆盖点 $a\in X_A(T)$，令 $J$ 为 $a$ 对应的理想。沿任一环映射，点进入 $W$ 当且仅当该映射消掉 $J$，故 $a$ 模 $J$ 取值于 $W$。任给 $W$ 的相容域值点，用某个 $T\to O$ 实现其在 $X_A$ 中的像。泛纤维上复合映射消掉 $J$，而 $O$ 嵌入分式域，所以 $T\to O$ 已消掉 $J$ 并经 $T/J$ 分解。这给 $W$ 的统一赋值覆盖，证明 $W$ 在 $A$ 上固有。

固定测试 $c$。可表函子 $\operatorname{Hom}(c,-)$ 的 $I=0$ 部分由带 $A$ 结构的测试 $B$、其中的 $X$ 点及 $c\to B$ 构成。这些数据忘掉附带标记后给 $W_c$ 在普通测试环上的点。反过来，每个 $W_c$ 的测试点的结构映射、$X$ 点和 $c$ 到该环的映射本身给一个统一提升。其他提升所用箭头由底层环箭头唯一决定，因为点条件给出其 $A$ 线性和对指定点的相容性。系数比较 $\beta$ 在这些提升上双射，故相应上同调比较双射。利用 $I=0$ 对 $F$ 上同调稠密，先限制到该部分，再逆转比较，得到原上同调与 $W_c$ 的局部常值系数上同调之间的加法同构。 [统一提升与系数比较给出上同调双射](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FBijectiveComparisons.lean#l191-comparisonhasunivpointsisbijective)

比较关于测试箭头 $c\to c'$ 自然。预合成测试箭头与基变换过渡映射都在点数据中把 $c'$ 到底环的箭头预合成 $c\to c'$。故等式在自由群生成元上成立，并由比较的拉回自然性传到上同调。沿同构搬运固有函子的零集判据，得到剩余域消失集的开性及联合检测。对域测试的箭头，将自然性交换方块与固有函子的域扩张不变性一起应用，得到第二项的双射性。 [比较与拉回可交换](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean#l101-comparisonmap_pull_eq_pull_map) · [固有情形的零集开性与联合检测](/proof/notes?file=src%2FLib%2FCohomology%2FProperBaseChange%2FFieldExtension.lean#l60-isproperoverisopen_zero_set_and_eq_zero) · [固有情形在代数闭域扩张下的不变性](/proof/notes?file=src%2FLib%2FCohomology%2FProperBaseChange%2FFieldExtension.lean#l36-isproperoveriscohomequiv_field_extension) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FPointwiseTests.lean&view=source&end=80#L48)
