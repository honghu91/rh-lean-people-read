# 线束的过渡函数和约化闭包

### L13 specMap

将环同态 $\phi:A\to B$ 看作交换环范畴中的箭头，施加反变的谱函子，得到 $\operatorname{Spec}B\to\operatorname{Spec}A$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source&end=14#L13)

### L17 LandsIn

要求 $U$ 的逆像包含 $Y$ 的最大开集，即 $Y$ 的每一点都经 $t$ 落在 $U$ 中。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source#L17)

### L21 PointFn

一个点函数对每个交换环 $A$ 和每个 $A$-值点 $t:\operatorname{Spec}A\to X$ 给出一个值 $f_A(t)\in A$。这是取遍 $(A,t)$ 的乘积类型，环运算逐点定义。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source#L21)

### L23 landsIn_inf

对源中每个点 $y$，$t(y)$ 属于两个开集的交等价于它分别属于两个开集。把全称量词分配到这两个条件，得到结论。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source#L23)

### L25 landsIn_top

最大开集的逆像仍是最大开集，所需包含关系是自反关系。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source#L25)

### L27 landsIn_preimage

沿 $s$ 取 $t^{-1}(U')$ 的逆像，逐点就是沿 $t\circ s$ 取 $U'$ 的逆像，因此两条件相同。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source#L27)

### L29 LandsIn.comp

若 $t$ 的所有值都在 $U$ 中，则对任意 $a$ 和任何源点 $z$，将此性质用于 $a(z)$，便知 $t(a(z))\in U$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source#L29)

### L33 PointFn.IsRegularOn

任取环同态 $\phi:A\to B$ 和落在 $U$ 的 $A$-点 $t$，要求 $f_B(t\circ\operatorname{Spec}\phi)=\phi(f_A(t))$。这里的正则性就是在 $U$ 上与所有环取值映射相容。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source&end=34#L33)

### L37 PointFn.evalSection

落在 $U'$ 的 $t$ 给出从 $\Gamma(X,U')$ 到 $\Gamma(\operatorname{Spec}A,\operatorname{Spec}A)$ 的截面拉回。再用仿射谱全局截面与 $A$ 的标准同构 `Scheme.ΓSpecIso` 得到取值映射。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source&end=38#L37)

### L42 PointFn.ofSection

对截面 $s$，在落在 $U$ 的点上用 L37 取值，在其余点上取零。在前一种情形，L37 是环同态，故保零、加法和乘法。在后一种情形，这些等式都化为零之间的等式。逐点验证给出非幺环同态。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source&end=43#L42)

### L47 LineBundle

指定开盖 $U_i$ 和过渡函数 $g_{ij}$。要求这些函数在重叠处与换环相容，在 $U_i$ 上有 $g_{ii}=1$，在三重重叠上有 $g_{ij}g_{jk}=g_{ik}$。这些式子也给出默认验证。由原开盖取交所得的覆盖用上确界的分配律，有限个覆盖的组合用有限分配律。在重叠处对各因子使用原过渡律与正则性，再合并乘积。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source&end=58#L47)

### L65 PointFn.pull

给定 $Y$ 的 $A$-值点 $t$，将其经 $p$ 看成 $X$ 的 $A$-值点，定义 $(p^*f)_A(t)=f_A(p\circ t)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source#L65)

### L67 类型类实例 L67

对每个 $t:\operatorname{Spec}A\to X$，经 $X$ 的结构态射得到 $R\to A$，用它作该点的标量映射。逐点取这些环同态的乘积，得到点函数环的结构映射和相应的 $R$-代数结构。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source&end=68#L67)

### L72 LineBundle.pull

用 $p^{-1}(U_i)$ 作开集，用 L65 的 $p^*g_{ij}$ 作过渡函数。逆像保持开覆盖。对任何落在相应逆像的点，用 L27 知其像落在原来的相应开集，由此逐项继承正则性、对角恒等式和三重重叠律。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source&end=73#L72)

### L76 LineBundle.one

覆盖只有 $X$ 一项，唯一过渡函数是常数 $1$。它与换环相容，在二重和三重重叠处所需的恒等式为 $1=1$ 及 $1\cdot1=1$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source#L76)

### L79 LineBundle.inv

保留原开盖，令新过渡函数 $h_{ij}=g_{ji}$。重叠处 $g_{ij}g_{ji}=g_{ii}=1$，故这是取逆。新正则性和对角等式来自旧结构，三重等式由交换乘法和 $g_{kj}g_{ji}=g_{ki}$ 得到。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source#L79)

### L83 LineBundle.mul

以 $U_i\cap V_a$ 作开盖，它覆盖 $X$，因为两个原开盖都覆盖 $X$。从 $(i,a)$ 到 $(j,b)$ 的过渡函数是 $g_{ij}h_{ab}$。换环及对角条件逐因子成立。对三次重叠，把两组的过渡因子分别相乘，用旧的三重等式得到新等式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source&end=84#L83)

### L88 LineBundle.IsSection

要求每个 $s_i$ 在 $U_i$ 上按 L33 正则，并在任意同时落在 $U_i,U_j$ 的环值点取值时满足 $s_i=g_{ij}s_j$。这些是各局部截面拼成一个全局截面的条件。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source&end=89#L88)

### L93 LineBundle.IsFrame

在 L88 的截面条件之外，要求对每个落在所用图中的 $A$-值点，$s_i$ 的取值都是 $A$ 的单位。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source#L93)

### L96 LineBundle.IsIsomorphic

按定义，若 $L\otimes M^{-1}$ 有一个全局标架，就称 $L$ 与 $M$ 同构。此标架是 L93 给出的带单位取值的截面。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source#L96)

### L99 LineBundle.H0

在所有图上点函数族组成的 $R$-模中，取满足 L88 的条件、且在各自图外取零的族。零函数族满足这些条件。加法与标量乘法保持正则性，因为取值是环同态并与结构标量相容。重叠等式对这两种运算也封闭，由分配律和标量与过渡函数的交换性可见。图外取零在两种运算下保持。因此该集合是子模。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source&end=101#L99)

### L105 exists_lift_of_dense_preimage

设 $\mathcal I$ 为闭浸入 $i$ 的定义理想层。其支集对应 $i$ 的闭像。拉回的定义理想在 $f^{-1}(\mathrm{im}\,i)$ 上的零点集合稠密，而该零点集合是闭的，故覆盖整个 $X$。由 `support_eq_top_iff`，约化的 $X$ 上该理想为零。用理想层逆像和像之间的伴随关系改写，这恰给出 `IsClosedImmersion.lift_fac` 的分解条件，所以 $f$ 经 $i$ 分解。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source&end=108#L105)

### L111 IsDenseFamily

以每个 $\operatorname{Spec}\mathbb C$ 的唯一点在 $X$ 中的像形成一个点集，要求该点集在 $X$ 中稠密。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source#L111)

### L115 IsSeparatingFamily

要求 $X$ 约化，同时由 L111 要求这族复点在 $X$ 中稠密。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source#L115)

### L119 exists_reduced_closure

取复点像集的拓扑闭包 $C$，令 $Y$ 为消失理想层 $\mathcal I(C)$ 定义的闭子概形，$i:Y\hookrightarrow X$ 为其闭浸入。每个复点的像属于 $C$，故它的唯一点属于闭像的逆像。用 L105 分解为 $i\circ e_z$。在闭子概形从 $X$ 的仿射开得到的覆盖上，各坐标环是按相应消失理想取商。消失理想是根理想，故每个商环约化，进而 $Y$ 约化。$i$ 是到其像的拓扑嵌入，且复点的闭包含整个像 $C$，因此 $e_z$ 在 $Y$ 中稠密。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean&view=source&end=126#L119)
