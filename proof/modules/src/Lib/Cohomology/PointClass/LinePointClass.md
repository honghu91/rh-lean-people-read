# 射影直线点类的 Hodge–Tate 像

### L20 Gm.ofCoord

一维幺模点的单个坐标生成单位理想，所以它是单位。将对应的自由生成元送到这一坐标的单位，按 freeAb.desc 扩张到自由阿贝尔群。环同态保持该坐标及其单位结构，因此所得映射自然。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FLinePointClass.lean&view=source&end=22#L20)

### L26 thickeningOver.oneSubMu

在每个测试中取 $t\mapsto1-\mathrm{mulMu}(t)$，并把单位群用加法记号表示。$\mathrm{mulMu}$ 的像在投影的平方零核内，故 $(1-\mathrm{mulMu}(t))(1+\mathrm{mulMu}(t))=1$，且两项的交积为零，得到 $1-\mathrm{mulMu}(t+s)=(1-\mathrm{mulMu}(t))(1-\mathrm{mulMu}(s))$。map_mulMu 和环同态保持 $1$ 及减法给出自然性。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FLinePointClass.lean&view=source&end=30#L26)

### L32 thickeningOver.shortExact_oneSubMu

由 exact_mulMu_proj，逐对象的 $\mathrm{mulMu}$ 单射且其像恰为 $\operatorname{ker}(\mathrm{proj})$，同时 $\mathrm{proj}$ 满射。故 $t\mapsto1-\mathrm{mulMu}(t)$ 单射，且投影为 $1$ 的单位恰可这样写。对任一目标单位，先取环中的提升。它在除以投影核的商环中是单位，而核平方为零，由 IsNilpotent.isUnit_quotient_mk_iff 知提升本身即为单位。逐对象短正合性用 shortExact_of_app 合起来。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FLinePointClass.lean&view=source&end=40#L32)

### L45 hodgeTateMap_symbolClass

由 symbolClass_one，符号类是开对 $(\mathbb A^1,\mathbb A^1\setminus0)$ 上 $dX/X$ 的边界。Comparison.pull_comp_restrictAlong 使取此边界与限制到 Hodge–Tate 对交换。因此只需在开部比较 $dX/X$ 的一次收缩类与沿坐标拉回的单位扩张类。

在一个 Hodge–Tate 对上，坐标单位来自纤维积 $B\times_T(T\oplus M)$。记两分量为 $b,a+m$，则 $\mathrm{proj}(b)=a$，且 symbolClass_one 给出 $m=aw$，微分形式的值为 $w$ 在外代数中的像。选第一分量 $b$ 作目标单位的提升。对测试间的箭头，单位扩张的余循环由这个提升的不自然性给出。具体地，把提升乘 $1-\mathrm{mulMu}(-c)$，其中 $c$ 是 $w$ 的收缩再取零次分量。用 mulMu_proj_mul 展开乘积，再用 $\mathrm{proj}(b)=a$、$m=aw$ 与投影自然性，得到目标侧提升正是此乘积。这个差恰是 $dX/X$ 后合收缩的余循环。由 Cocycle.cohomClass_comp_eq_extClass，两类相等。再取相对对的边界，即得所述两次 Ext 的 Yoneda 复合。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FLinePointClass.lean&view=source&end=64#L45)

### L66 thickeningOver.teichmullerLift_epsTilt

Teichmüller 提升与从 $\mathcal O^\flat$ 到测试倾斜环的映射相容。$[\epsilon]-1=\mu$，且 mulMu_thickeningProj 将 $\mathrm{mulMu}(1)$ 识别为 $\mu$ 在加厚环的像，故有等式。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FLinePointClass.lean&view=source&end=70#L66)

### L75 projSpace.exists_hodgeTateMap_pointClass_line

在标准图 $0$ 上，点为 $[1:X]$。由 mk_eq_mk_iff_cross_mul，$X=0$ 正切出 $[1:0]$。用 exists_isLocalSymbol 取相对点类 $\xi$，其在该图上是符号类，并以重数 $1$ 映到全局点类。对由一维图覆盖的空间和开子函子，可由相对短正合列的二取三性质把 PairRestrictBijective 从空间和开部传到相对商。由此在 $p$ 进测试上取相对类 $\xi_T$，使其限制是 $\xi$ 的 Hodge–Tate 像。记它向全局射影直线上同调的像为 $\eta$，自然性给出所求的第一条等式。对标准图上的相对商再用 PairRestrictBijective 的单射性和 hodgeTateMap_symbolClass，可知 $\xi_T$ 在该图上的限制是单位扩张边界类的拉回，记该边界类为 $\beta$。

用两张完美圆盘、它们交叠的完美环面以及第二张圆盘的原点作 gluing。将圆盘坐标送到加厚环中的 Teichmüller 提升，记其在一般纤维中的值为 $b$。两条圆盘扭转把坐标分别乘 $\epsilon$ 或其逆，然而 $\mathrm{proj}([\epsilon])=1$，所以 $b$ 不变。在环面上，两个坐标提升的乘积是 $1$，因为它们来自互逆的单项式。因而以第一个提升作单位，沿 projFirst 送进加厚环的单位群，并以环面各点到 $1$ 的增广作加性系数映射。对额外原点，projFirst 的值为零。检查 toda_squares 的交换条件时，投影给回 $b$，一减扭转后 $b$ 的差为零，单位提升的差由 $(1-\mu)[\epsilon u]=[u]$ 给出，因为 $[\epsilon]=1+\mu$、$\mu^2=0$。坐标同态与投影的交换性给出最后一个方块。于是得到 $j$，可沿它拉回 $\beta$，且可用 toda_squares 的提升与消去结论。

把第一、第二张圆盘分别映到 $[1:b]$、$[b:1]$，并对各自由生成元减去第二张圆盘原点之像。此映射杀掉 gluing，因为环面两坐标互逆所以两投影点相等，额外原点也被减掉。它也杀掉一减扭转，因为各 $b$ 不变。在相对商中，第二张图的所有点与所减原点都为零，因为其第二坐标是 $1$。第一张图对应于将仿射坐标求值到图的坐标环。由 toda_squares 的提升结论，得到到射影直线自由阿贝尔群的 $j'$，相对化后沿第一张图和 $j$ 复合。仿射坐标求值是取图坐标的截面，因为求值 $X$ 给回该坐标。故由 $\xi_T$ 在图上的等式，$j^*\beta=(j')^*\eta$。

现在设 $x\smile\eta=0$。令 $\Phi=N\otimes-$，由 $N$ 逐点平坦，$\Phi$ 正合。由 isCohomEquiv_gluing_generic 和 subsingleton_coker_gluing，$\Phi$ 作用后的粘合余核在所用系数下各次上同调为零。把 $x$ 张量上 genericCoeff 后再合系数乘法，记所得类为 $m$。由上式和杯积的自然性，$j^*(\beta m)$ 等于沿 $j'$ 拉回的 $x\smile\eta$，因而为零。在 toda_squares 的消去等式中取另一类为零，得到沿第一张圆盘原点再施加增广的 $m$ 的拉回为零。该增广值为 $1$，乘法配对满足乘 $1$ 为恒等，故此拉回就是 $x$ 的总上同调像。由 DirectSum.of_injective 得 $x=0$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FLinePointClass.lean&view=source&end=147#L75)
