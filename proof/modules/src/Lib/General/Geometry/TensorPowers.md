# Segre 积、Veronese 幂和射影嵌入的坐标

### L14 类型类实例 L14

由 `HasProjEmbedding` 的见证取一个给定态射的射影嵌入线束。其 `IsProjEmbedding` 字段已经包含该态射固有，取该字段。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean&view=source#L14)

### L16 LineBundle.IsProjEmbedding.ext

在 $L$ 沿 $a$ 的拉回覆盖上检验两态射相等。每个测试点沿 $a$ 与 $b$ 都落在同一图，因拉回束相等。相应过渡坐标值也由这个等式相等，且两复合到 $S$ 相等。射影嵌入的逐图点分离性质给两像相等，由 `hom_ext_of_cover` 得 $a=b$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean&view=source&end=18#L16)

### L23 LineBundle.IsProjEmbedding.comp

沿闭浸入 $p$ 拉回线性系统。闭浸入与固有态射的复合固有。若两测试点在拉回图中的坐标和基点一致，原嵌入先给它们沿 $p$ 的像相等，再消去单态射 $p$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean&view=source&end=25#L23)

### L29 LineBundle.IsProjEmbedding.mul

在线性系统上，先拉回 $N$ 再与 $L$ 相乘。复合态射固有。若两个测试点的乘积坐标相同，固定 $L$ 的图坐标在基准指标（其过渡值为 $1$）并改变 $N$ 的指标，先得到它们在 $S$ 上的像的 $N$ 坐标相同。由于在 $Y$ 上基点相同，由 $N$ 的嵌入性质得到在 $S$ 中的像相同。再固定 $N$ 的基准指标并比较各 $L$ 坐标，用 $L$ 的嵌入性质得原点相同。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean&view=source&end=31#L29)

### L36 LineBundle.IsProjEmbedding.exists_isClosedImmersion

由 `exists_hom_projSpace` 得 $S$ 上的 $j:X\to\mathbb P^\iota\times S$，把超平面束拉回为 $L$。因 $X\to S$ 固有且目标在 $S$ 上分离，复合判据给 $j$ 固有。若两态射经 $j$ 后相同，则它们到 $S$ 的复合与 $L$ 的拉回都相同，L16 给两态射相同，故 $j$ 为单态射。由 `IsClosedImmersion.iff_isProper_and_mono` 即为闭浸入。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean&view=source&end=40#L36)

### L44 LineBundle.IsProjEmbedding.exists_affine_chart

用 L36 把 $X$ 闭嵌入 $\mathbb P^\iota\times\operatorname{Spec}R$。图 $U_i$ 是标准仿射图的闭原像，故仿射。以 $U_i$ 的通用点上的过渡坐标 $g_{ij}$ 作为变量值，以结构映射作为系数映射，定义 $\phi:R[X_j]\to\Gamma(U_i,\mathcal O)$。它在常数上的映射给图的结构态射。图中任一点由通用点沿环映射得到，过渡函数正则，所以其上的 $\phi(P)$ 就是以该点坐标求值的结果。

为证满射，取目标射影图的多项式环值点，其第 $i$ 个坐标为 $1$，其余为 $X_j$。沿 $\phi$ 送出后，按定义它的坐标和基点与 $U_i$ 通用点闭嵌入后的相同，故由射影坐标分离性两点相等。目标仿射图上的截面拉到 $U_i$ 满射。给任一 $U_i$ 截面，取其提升，先在多项式环值点上求值得多项式。沿 $\phi$ 求值相当于在 $U_i$ 的通用点取原截面，故该多项式映到它。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean&view=source&end=60#L44)

### L66 LineBundle.pi

对每个指标元组取各图的交。在源图与目标图之间，把选定有限集 $s$ 内各因子的过渡函数相乘。用线束的 `mk` 以这些数据构造张量积，默认选全指标集。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean&view=source&end=67#L66)

### L71 LineBundle.pow

取以 $\operatorname{Fin}(m)$ 为指标且各因子都是 $L$ 的 L66 张量积，图由 $m$ 重指标给出。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean&view=source#L71)

### L76 LineBundle.picClass_pi

对有限集 $s$ 归纳。空集的过渡函数都是 $1$，通过共同细化与平凡束同类。添加 $a$ 时，将 $N_a$ 与先前张量积相乘。来自 L66 的图细化了这两族图，在细化上过渡函数逐项相同，故 `picClass_eq_of_le` 给类相等。再用二元张量积的类相加和归纳假设。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean&view=source&end=78#L76)

### L80 LineBundle.IsLinearSystem.pi

各过渡函数正则，有限积也正则。若点未落在图的交，它在某一因子图外，该因子的过渡值为零，故乘积为零。在基准图的交中，转向另一图所需的过渡乘积为单位，当且仅当所有因子均为单位，正对应落在各目标图。图内坐标的过渡比值逐因子成立，相乘即是乘积坐标的过渡式。这些是线性系统条件。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean&view=source&end=84#L80)

### L86 LineBundle.pull_pi

拉回图是逆像，逆像保持交。每个过渡值沿态射拉回，保持有限乘积。逐字段相等。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean&view=source#L86)

### L91 LineBundle.isProjEmbedding_pi

由 L80 和各线性系统的拉回性质得一个线性系统，$W$ 在 $S$ 上固有已知。若两个测试点在同一乘积图且坐标、基点相同，固定所有因子指标为该图的基准，单独改第 $l$ 个。其余过渡值都是 $1$，所以得到第 $l$ 个因子的任一坐标相等。由 $N_l$ 的射影嵌入性质，两点在 $Z_l$ 中的像相同。对全部 $l$ 用假设的联合分离性，得两点相同。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean&view=source&end=96#L91)

### L98 LineBundle.picClass_pow

展开 $L^m$ 为 $m$ 个 $L$ 的张量积，L76 把它的类化为 $\operatorname{Fin}(m)$ 上同一类的和，故为 $m[L]$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean&view=source#L98)

### L100 LineBundle.IsProjEmbedding.pow

对 $m$ 个因子均取 $L$、映射均取 $X$ 的恒等，应用 L91。固有性由 $L$ 的嵌入性质。$m>0$，故这些恒等映射联合分离，只需取其中一个。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean&view=source&end=102#L100)
