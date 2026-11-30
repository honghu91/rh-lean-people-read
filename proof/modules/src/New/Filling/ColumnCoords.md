# 从分级群到正交框架和列坐标

设 $Y$ 的分级与填充数据相容。将原弦的基指标 $0,\ldots,2o$ 依次对应于 $e_0,\ldots,e_{o-1},z,e_{o-1}^*,\ldots,e_0^*$，次数零块 $X_0$ 保持原指标。这里需要同时换算群元素的作用和列向量所用的表示坐标。 [标准指标的对应](/proof/notes?file=src%2FNew%2FTrace%2FGoodIdempotent.lean#l16-shapebesselindexequiv) · [分级与填充数据相容的条件](/proof/notes?file=src%2FNew%2FFilling%2FPoincareSeries.lean#l26-fillingfits)

坐标换基需要的局部 Bessel 系统由离散级数与截断引理构造。 [数学证明 · 构造实位 Bessel 系统](/proof/notes?file=src%2FNew%2FFilling%2FFillingData.lean#l56-dataexists_besselsystem)

列坐标随后成为 Poincaré 级数的系数，其内积由有限同余条件筛出的振幅和给出。 [数学证明 · Poincaré 级数的内积展开](/proof/notes?file=src%2FNew%2FFilling%2FPoincareSeries.lean#l177-petersson_poincare)

## 分级矩阵的有限与无穷坐标

### L19 mem_unipotent_iff

在上述指标对应下，$\mathrm{grade}(i)=2o-2\,\mathrm{level}(i)$。对 $X_0$ 也成立，因为该处 $\mathrm{level}=o$。因此 $g-I$ 严格升次数等价于只允许从较大层号到较小层号的矩阵项，这就是 $\mathcal U$ 的上单位三角条件。对 Bessel 子群，原条件只检查非负次数的弦列，即 $e_a$ 和 $z$ 对应的列。在这些列上，行次数不高于列次数的矩阵项必须与单位矩阵相同，正是 $\mathcal S$ 在同一框架上的条件。故两种子群分别被匹配到 $\mathcal U,\mathcal S$。 [分级一侧的子群定义](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean#l44-gradinggradeof "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 按指标逐项比较两个子群](/?file=src%2FNew%2FFilling%2FColumnCoords.lean&view=source&end=21#L19)

### L23 adelicToFin_adelicEquiv_inclX

在有理框架中，$Y.\mathrm{inclX}(a)$ 作用为 $a$ 的 $X_0$ 块与弦上的恒等块。取其有限分量，再以格基换算，得到有限分块嵌入 $\mathrm{inclHFin}(a_f)$，因为后者正用同一个块矩阵和格基。 [Lean 源码 · 比较嵌入的有限矩阵项](/?file=src%2FNew%2FFilling%2FColumnCoords.lean&view=source&end=25#L23)

### L27 finiteEquiv_inclX

$\mathrm{finiteEquiv}$ 在有限分量换到格基后，再以 $\mathrm{inclHFin}(\eta)$ 共轭。因为 $\eta$ 在 $U(X_0)(\mathbb A_f)$ 中与每个 $a_f$ 交换，嵌入后也交换。所以上一条中的 $\mathrm{inclHFin}(a_f)$ 经过共轭仍不变。 [Lean 源码 · 由于 $\eta$ 居中而消去附加共轭](/?file=src%2FNew%2FFilling%2FColumnCoords.lean&view=source&end=28#L27)

### L30 adelicToInf_inclX

在每一个无穷位，原矩阵只在 $X_0$ 块上作用 $a_v$，弦上为恒等。无穷框架的缩放在 $X_0$ 上都是 $1$，而弦上的恒等块与缩放交换。所以换算后仍是 $a_v$ 作用于 $X_0$ 并固定所有其他基向量，即 $\mathrm{toBesselH}(a_v)$。 [Lean 源码 · 逐块比较换算后的无穷位矩阵](/?file=src%2FNew%2FFilling%2FColumnCoords.lean&view=source&end=34#L30)

## Weyl 表示到 Bessel 列的坐标同构

### L38 weylBesselEquiv

在每个无穷位，令 $W_v$ 为完整的 Bessel 函数。由 Bessel 型的假设取互逆矩阵 $M_v,M'_v$，其中 $M_v$ 把该函数的向量变到 Weyl 坐标。其等变关系为

$$
M_v W_v(g_v y_v)=S_v(g_v^{\mathsf T})^{\mathsf T}M_v W_v(y_v).
$$

把这些矩阵取 Kronecker 积，按指标的乘积重排得到互逆的 $M,M'$。同时 $W$ 是各 $W_v$ 的张量，所以局部等变式相乘得到 $M W(g y)=S(g^{\mathsf T})^{\mathsf T}M W(y)$，其中 $S$ 为各位点 Schur 矩阵的张量。 [引用引理 · Bessel 型提供局部矩阵和等变式](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean#l21-fillingisbessel) · [Lean 源码 · 构造 Kronecker 积及其逆](/?file=src%2FNew%2FFilling%2FColumnCoords.lean&view=source&end=43#L38)

列系数与函数向量用双线性点积配对。取 $A=M^{\mathsf T}$ 作用于系数，则

$$
(A v)\cdot W(g y)
=v^{\mathsf T}M W(g y)
=\bigl(A S(g^{\mathsf T})v\bigr)\cdot W(y).
$$

因此 $A$ 是所需的线性同构，逆由 $(M')^{\mathsf T}$ 给出。 [Lean 源码 · 将 Schur 作用移到点积的系数一侧](/?file=src%2FNew%2FFilling%2FColumnCoords.lean&view=source&end=46#L44)

[Lean 源码](/?file=src%2FNew%2FFilling%2FColumnCoords.lean&view=source&end=46#L38)

### L51 columnCoords

列层的各类稳定子都平凡。故在类代表处取值，把代数形式同构到每个类配一个 Weyl 系数向量的空间。对每个类的向量施加上一条的 $A$，得到分别以 Bessel 坐标编排的向量。最后把两级索引 $(c,i)$ 合并为 $\mathrm{Classes}\times\mathrm{BesselCoord}$，以有限维欧氏空间表示。三步都是可逆线性映射，复合给出列坐标同构。 [引用引理 · 稳定子平凡时在类代表处取值](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean#l109-freelevelequiv) · [Lean 源码 · 依次复合取值、坐标同构和索引重排](/?file=src%2FNew%2FFilling%2FColumnCoords.lean&view=source&end=53#L48)
