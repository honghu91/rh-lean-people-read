# 几何约化、挠性截面与复阿贝尔簇的一致化

### L19 isReduced_of_etale

取 $A$ 的分式域 $F$。由 étale 映射的平坦性，$B\to F\otimes_A B$ 单射。基变换后 $F\otimes_A B$ 在域 $F$ 上 étale，由 FormallyUnramified.isReduced_of_field 为约化环。约化性沿单射传回 $B$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FUniformisationExists.lean&view=source&end=21#L19)

### L23 类型类实例 L23

对任一域值基变换，光滑性由 of_isPullback 保持。给定基变换纤维的点，选其标准光滑仿射邻域。标准光滑表示给出到域上的多项式代数的 étale 局部描述。多项式代数是整环，L19 给出相应坐标环约化。点的茎是该环的局部化，故也约化。对所有点和所有域值基变换使用此论证。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FUniformisationExists.lean&view=source&end=27#L23)

### L31 类型类实例 L31

光滑性给几何约化，平坦且局部有限型的基变换结论给出 $A$ 约化。为证不可约，利用适当有限型概形只有有限个不可约分支。$A(k)$ 的平移给出对该有限集合的置换作用。令 $m$ 为作用核的有限指数，则 $m>0$。每个 $m$ 倍点都在作用核中。由阿贝尔概形的乘 $m$ 映射满射及 $k$ 代数闭，每个 $k$ 点都是一个 $m$ 倍点，因此每个平移都保留每个分支。取含单位点的分支，它于是含所有 $k$ 点。若其补集非空，局部诺特性质和代数闭域上的取点引理在补集中给出一个 $k$ 点，矛盾。因此这一分支是整个空间，结合约化性得整性。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FUniformisationExists.lean&view=source&end=44#L31)

### L50 section_eq_zero_of_torsion

令 $I$ 为使截面 $x$ 通过零截面的闭条件理想。对每个 $R$ 代数，拉回的 $x$ 为零恰当且仅当代数映射杀掉 $I$。零截面的局部有限表示性给出 $I$ 有限生成。将题设的 $\operatorname{Spec}K$ 值点写成 $R\to K$，则 $I$ 包含于其核。$K$ 非平凡，所以该核为真理想，因而包含在 $R$ 的极大理想中。在 $R/I^2$ 上看 $x$，它模 $R/I$ 为零且仍被 $m$ 杀掉。理想 $I/I^2$ 平方为零，$m$ 仍为单位，所以无穷小点的数乘公式迫使截面在 $R/I^2$ 上为零。于是 $I\subseteq I^2$。因 $I$ 有限生成且包含在 Jacobson 根中，Nakayama 引理给出 $I=0$，所以 $x=0$。 [无穷小点的自然数倍](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean#l178-isinfinitesimalnsmul_injective_and_eq_zero) · [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FUniformisationExists.lean&view=source&end=63#L50)

### L78 eq_pull_zero_section

用线丛 $L$ 代表 $c$。题设给出 $L$ 在 $A\times_S A'$ 上的一组平凡化。将 $L$ 除张量以它沿 $(x,a)\mapsto(x,0)$ 的拉回，并把已有平凡化同其在零截面处的拉回之逆相乘。所得平凡化在零截面上取标准值。检验其在 fpqc 覆盖的两重交上的相容性。对同底像的两种提升 $T\to A$，它们诱导的原平凡化相差 $T\times_S A'$ 上的可逆函数。由 hasConstFunctions_of_isPullback，用到 $A'$ 是整的适当阿贝尔簇的基变换，该函数从 $T$ 拉回，因而由它在零截面的值决定。归一化恰好消去该值，所以两种归一化平凡化相同。由 exists_isFrame_of_fpqc 得到原底上的平凡化，故两线丛的 Pic 类相等。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FUniformisationExists.lean&view=source&end=92#L78)

### L97 pairing_eq_of_fpqc_cover

在 $A_1\times_S A'$ 上取配对类 $c.\mathrm{pairing}(\mathrm{fst}\cdot a,\mathrm{snd}\cdot b)$ 与对应的 $c'$ 类之差。题设用于覆盖上的两投影，使此差在 $A\times_S A'$ 上为零。由 L78，它等于沿第二坐标取零后得到的拉回。$b,b'$ 加性，故在零截面上两配对都为零，差类为零。再沿 $(x,y)$ 拉回并展开配对的函子性，得到结论。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FUniformisationExists.lean&view=source&end=102#L97)

### L112 类型类实例 L112

赋予复点集由正则函数求值产生的拓扑。对开集 $U$、在 $U$ 正则的 $f$ 和复平面开集 $O$，以同时满足点落在 $U$ 且 $f$ 的值落在 $O$ 的点集作为生成的开集。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FUniformisationExists.lean&view=source&end=113#L112)

### L115 continuousAt_complexPoint_iff

若 $\gamma$ 在 $t_0$ 连续，拉回 L112 的生成开集。取 $O=\mathbb C$ 首先得到最终落在 $U$，再取任一含基点求值的 $O$，得到拉回求值函数连续。反之，这两个局部条件使任一含像点的生成开集的原像是 $t_0$ 的邻域，故由诱导拓扑的定义得到连续性。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FUniformisationExists.lean&view=source&end=118#L115)

### L123 exists_holomorphic_chart

在 $x$ 选标准光滑仿射表示。令 $a(y)$ 是生成截面在 $y$ 处的值，令 $F(p)$ 为将系数按基点求值后、诸关系在坐标 $p$ 处的值。生成元代入与截面求值相容，按多项式归纳可证。因此图表中的点满足 $F(a(y))=0$。反过来，$F(p)=0$ 使多项式求值通过由这些关系生成的商，给出仿射图内唯一复点，并且 $a(y)=p$。

标准光滑表示的 Jacobian 子式可逆，使 $dF_{a(x)}$ 满射。取其线性右逆并用维数差 $d$ 将核同一为 $\mathbb C^d$，得到线性同构，其第一分量为 $dF_{a(x)}$。第二分量平移使其在 $a(x)$ 为零，记为 $c$。映射 $p\mapsto(F(p),c(p))$ 解析，在 $a(x)$ 的导数正是此同构，故解析反函数定理给出两侧局部逆。取 $\phi=c\circ a$。近 $0$ 的 $b$ 代入该局部逆的 $(0,b)$ 分支，再由关系的零点提升到唯一仿射图复点，得到 $\psi(b)$。生成截面求值连续，且 L115 保证复点附近最终落在图内，所以两侧局部逆在所需邻域内成立，$\phi$ 也在那里连续。反函数是解析的，图上每个截面的值是其坐标的多项式，故由 HasGermAt.of_affine，$\psi$ 在零点全纯。

若全纯族 $\gamma$ 过 $x$，各生成坐标 $a_j\circ\gamma$ 解析，故与 $c$ 复合仍解析。若族在方向 $v$ 一阶常值，由 isFirstOrderConst_iff 各生成坐标的方向导数为零。链式法则于是给出 $d(\phi\circ\gamma)(v)=0$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FUniformisationExists.lean&view=source&end=169#L123)

### L173 LineBundle.IsProjEmbedding.compactSpace_complexPoint

取由线性系统给出的闭浸入 $j$。用齐次坐标将有限维复坐标空间的单位球面送到投影空间的复点集。由 HasGermAt.of_isHomogCoords 及 L115，该映射连续。落在 $j$ 的闭像内的球面子集因而闭且紧。对其中每个点，由 exists_lift_of_dense_preimage，从约化的单点谱 $\operatorname{Spec}\mathbb C$ 唯一提升到源概形。仍用其齐次坐标及 L115，得到这个提升连续。对源的任意复点，取一组非零齐次坐标并除以范数，得单位向量，仍代表同一投影点。闭浸入的单态性使提升等于给定复点。于是源的复点集是紧集的连续满射像。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FUniformisationExists.lean&view=source&end=190#L173)

### L194 LineBundle.IsProjEmbedding.nonempty_uniformisation

在单位点用 L123 取全纯图 $(\phi,\psi)$，用 L173 得到复点群紧。由 HasGermAt.lift、复合及 L115，复点的加法和取负连续。局部坐标中的加法是 $(v,w)\mapsto\phi(\psi(v)+\psi(w))$，L123 的解析性条件给出其在零点解析。应用 Lie 指数定理得到加性映射 $e:\mathbb C^d\to A(\mathbb C)$。其核为满秩格，像有有限指数 $m>0$，且 $\phi\circ e$ 在零点导数为恒等。零点附近有 $e=\psi\circ\phi\circ e$，故 $e$ 在零点全纯。乘 $m$ 在复点上满射，而 $m$ 倍点都在 $e$ 的像中，故 $e$ 满射。 [紧交换 Lie 群的指数映射](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean#l222-exists_lie_exponential)

对一般点 $z$，通过平移将零点附近的全纯性传到 $z$。若在 $z$ 的某方向一阶常值，将该喷流平移回单位点。由 L123 的求导性质及 $\phi\circ e$ 的恒等导数，该方向为零。最后对任一在零点全纯的加性族 $\gamma$，L115 和 L123 给出它在零点连续且 $\phi\circ\gamma$ 可微。由 exists_lie_exponential 的泛性质，它经 $e$ 与一个连续复线性映射因子分解。因此 $e$ 及其核满足 Uniformisation 的全部字段。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FUniformisationExists.lean&view=source&end=213#L194)
