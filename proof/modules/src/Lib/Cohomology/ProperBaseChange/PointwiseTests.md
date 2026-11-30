# 用剩余域检测带支集的上同调

### L12 isProperOver_projLinePow

对每个坐标 $i$，取两个射影线点的齐次行的交叉行列式。两个点沿任意环映射后相等，按 `projLineSetoid` 正等价于该行列式映为零。对所有坐标取这些元素生成的理想，得到闭对角线条件。

统一覆盖环取指标 $i$ 的两族变量的自由交换环，统一点的第 $i$ 行为 $(1+U_iV_i,V_i)$。给定代数闭域的赋值环 $O$，域上每一行按赋值可比性可写成与 $(1,c)$ 或 $(c,1)$ 等价，其中 $c\in O$。前者可取 $(U_i,V_i)=(0,c)$，后者取 $(c-1,1)$。各坐标同时赋值，得到从统一覆盖环到 $O$ 的映射，泛纤维实现原点族。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FPointwiseTests.lean&view=source&end=21#L12)

### L28 residueTest

取素点 $P$ 的剩余域作为带 $A$ 结构的环。`exists_valuationSubring_atPrime` 提供其所需的代数闭性，`isTest_of_preValuationRing` 给测试环结构。$c\to\kappa(P)$ 与 $A$ 的结构映射相容，因而给出 $c$ 下的对象。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FPointwiseTests.lean&view=source&end=30#L28)

### L35 IsDetectedAtPoints

第一项要求对任意测试 $c$、次数 $n$ 和上同调类，类限制为零的剩余域点集是开集，且若此集是全谱，原类为零。第二项要求任意两个底环为域的测试之间的箭头，在各次数的上同调诱导双射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FPointwiseTests.lean&view=source&end=37#L35)

### L41 IdealFamily.pullToTests

从测试与 $X$ 点的二元组得到 $X\times\operatorname{Spec}A$ 的点，取 $X$ 点和 $A$ 结构映射两个分量。自然性分别由测试箭头送点的等式以及其交换 $A$ 结构映射的等式给出。沿这个截面提升拉回 $I$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FPointwiseTests.lean&view=source&end=43#L41)

### L48 IdealFamily.isDetectedAtPoints_of_proper

将 $X$ 基变换到 $A$，取其中 $I=0$ 的子函子 $W$。理想族的兼容性使它是子函子。闭对角线理想沿包含沿用。对 $X_A$ 取统一赋值覆盖点 $a\in X_A(T)$，令 $J$ 是它的理想。沿任一环映射，点进入 $W$ 当且仅当该映射消掉 $J$，因此 $a$ 模 $J$ 给 $W$ 的统一覆盖点。具体，$W$ 的域值点从 $a$ 经某个 $T\to O$ 实现，泛纤维上该复合消掉 $J$，而 $O$ 嵌入分式域，故 $T\to O$ 已消掉 $J$ 并经 $T/J$ 分解。这证明 $W$ 固有。

固定测试 $c$。可表函子 $\operatorname{Hom}(c,-)$ 的 $I=0$ 部分由带 $A$ 结构的测试 $B$、其中的 $X$ 点及 $c\to B$ 构成。这些数据在忘掉附带标记后给 $W_c$ 在普通测试环上的点。反过来，每个 $W_c$ 的测试点的结构映射、$X$ 点和 $c$ 到该环的映射本身给一个统一提升。任意其他提升所用箭头由底层环箭头唯一决定，因为点条件给它的 $A$ 线性和对点的相容性。系数比较 $\beta$ 在这些提升上双射。由 `Comparison.HasUnivPoints.isBijective`，相应上同调比较是双射。又 $I=0$ 对 $F$ 稠密，因此先限制到该部分，再逆转比较，得到原上同调与 $W_c$ 的局部常值系数上同调之间的加法同构。

比较关于测试 $c\to c'$ 自然。预合成测试箭头与基变换过渡映射都在点数据中把 $c'$ 到底环的箭头预合成 $c\to c'$。故自然性等式在自由群生成元上成立，并由 `Comparison.map_pull_eq_pull_map` 传到上同调。将 `IsProperOver.isOpen_zero_set_and_eq_zero` 沿同构搬运，得到剩余域消失集的开性及联合检测。把域扩张的交换方块与 `isCohomEquiv_field_extension` 一起应用，得到第二项的双射性。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FPointwiseTests.lean&view=source&end=80#L48)
