# 群概形的线性结构、平移与有限核

### L17 abbrev

将带交换加法的群对象定义为同时具备 `AddGrpObj` 和加法交换条件 `IsCommAddMonObj` 的对象。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source#L17)

### L25 ModuleObj

对每个测试概形 $T$，在加法群 $\operatorname{Hom}(T,A)$ 上指定 $O$-模结构。要求对任意 $a:T'\to T$，沿 $a$ 预合成与 $O$ 的标量乘法交换。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=27#L25)

### L33 IsAbelianScheme

要求 $A$ 是交换群对象，且结构态射光滑并固有。另要求每个非零自然数 $m$ 的乘法态射 $[m]$ 在底层概形上满射。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=34#L33)

### L41 IsGroupBaseChange

要求 $p:B\to A$ 和结构态射给出沿 $b:S'\to S$ 的拉回方块。并要求对每个 $S'$-概形 $U$，把 $B$ 的 $U$-点视为 $S$ 上的态射并与 $p$ 复合的映射是 $R$-线性的。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=44#L41)

### L48 IsAdditive

将 $f$ 的加法性定义为它是加法幺半群对象的同态，也就是保持加法和零态射。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source#L48)

### L51 abbrev

要求 $f$ 是加法同态，且其底层概形态射同时有限、平坦、满射。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source#L51)

### L55 IsLinear

要求 $f$ 是加法同态，且对每个 $c\in R$，先在 $A$ 上乘 $c$ 再用 $f$，等于对态射 $f$ 乘标量 $c$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source#L55)

### L59 IsLinear.smul_comp

将 L55 的标量恒等式与 $t$ 预合成。用 `ModuleObj.comp_smul`，把预合成与两边的标量作用交换，得到 $f\circ(ct)=c(f\circ t)$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=60#L59)

### L67 isAdditive_of_universal

给定等式是在 $A\times_S A$ 的两个通用点上检验保加法。用乘积的泛性质，它推出对任意两点的保加法等式。将两个通用点都取为零，得 $f(0)=f(0)+f(0)$，在目标的加法群中消去一项得 $f(0)=0$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=68#L67)

### L70 类型类实例 L70

对每个点群使用其标准 $\mathbb Z$-模结构。预合成保加法，因此保自然数倍、取负和整数倍，给出所需相容性。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source#L70)

### L72 类型类实例 L72

对 $A\times_S A$ 的两个通用点，先用 $f$ 保加法，再用目标点模的 $c$ 分配律，得 $cf$ 保这对点的和。由 L67 得加法同态。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=73#L72)

### L75 pullbackAddObj

拉回函子给出群对象的拉回。拉回的张量比较映射和交换对称相容，由 `LaxBraided.braided_assoc`，可把检验加法交换的图化为拉回前的图。后者由 $A$ 的交换律成立。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=76#L75)

### L78 类型类实例 L78

由基变换随伴，$S'$ 上到 $b^*A$ 的点与 $S$ 上到 $A$ 的相应点等价。该等价保加法，因为拉回上的加法由原加法经函子与乘积比较给出。沿这一加法等价反向传递 $R$-模结构。随伴同态等价在测试对象上自然，故预合成在线性结构下保标量。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=81#L78)

### L85 类型类实例 L85

将上范畴中的同构通过忘却函子送到底层概形。任一函子都把同构送成同构，应用 `map_isIso`。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source#L85)

### L87 类型类实例 L87

复合 $X\to Y\to S$ 是固有的，且 $Y\to S$ 可分。由 `IsProper.of_comp`，$X\to Y$ 固有。这也可由 $f$ 的图是 $X\times_S Y$ 的闭子概形及其到 $Y$ 的固有投影得到。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source#L87)

### L89 类型类实例 L89

拉回方块的第二投影是 $f$ 沿 $g$ 的基变换。应用指定相对维数的光滑性在基变换下稳定的引理 `smoothOfRelativeDimension_isStableUnderBaseChange`。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=91#L89)

### L94 specOver

对结构环同态 $R\to B$ 取谱映射 $\operatorname{Spec}B\to\operatorname{Spec}R$，并把这条态射作为对象的结构态射。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=95#L94)

### L98 translation

在 $A$ 的点上取恒等点加常值点。常值点由到终对象的态射后接截面 $z$ 给出，故作用在任一点 $x$ 上为 $x+z$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source#L98)

### L100 类型类实例 L100

取按 $-z$ 的平移作逆。两种复合在每个点上分别加 $z$ 再加 $-z$，或按反序相加，由加法群恒等式都等于原点。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source#L100)

### L105 Pic.atPoint

用点 $x$ 的底层概形态射拉回 Picard 类 $c$，所得是点的源概形上的 Picard 类。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source#L105)

### L109 Pic.pairing

先分别在 $x+y,x,y,0$ 上取 L105 的类，再按符号相加为 $(x+y)^*c-x^*c-y^*c+0^*c$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source#L109)

### L113 Pic.ParallelogramLaw

对每个测试概形 $T$ 及两点 $x,y$，要求用 L105 取值后满足 $(x+y)^*c+(x-y)^*c+2\cdot0^*c=2(x^*c+y^*c)$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=114#L113)

### L123 specOver.map

将 $R$-代数同态 $\phi:C\to D$ 取谱得到 $\operatorname{Spec}D\to\operatorname{Spec}C$。由于 $\phi$ 与两条 $R$-结构映射相容，取谱后结构三角形交换，故这是 $\operatorname{Spec}R$ 上的态射。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=124#L123)

### L126 specOver.map_comp

谱函子将 $\psi\circ\phi$ 送到反序复合的谱映射。两侧底层态射由 `Spec.map_comp` 相等，故由 `OverMorphism.ext` 在上范畴中相等。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=127#L126)

### L129 specOver.map_id

用 `Spec.map_id`，恒等代数映射的谱映射是恒等。上范畴的态射由底层态射确定，故等式成立。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source#L129)

### L131 specOver.map_bijective

先把通常的 $R$-代数同态识别为交换 $R$-代数范畴中的箭头，再在反范畴中反向。由 `algSpec.fullyFaithful` 的同态集等价，这些箭头与 $\operatorname{Spec}R$ 上相应的概形态射一一对应。该等价的正向作用就是 L123。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=132#L131)

### L136 locallyOfFinitePresentation_left

在 $f$ 的定义域与目标中取相容的仿射开集。$R$ 到目标开集坐标环的映射有限型，而经它到定义域开集坐标环的复合有限表示，由结构态射交换和结构映射的假设得到。应用 `of_comp_finiteType`，从这两个条件推出后一条环映射有限表示。这是在仿射开集上检验底层 $f$ 局部有限表示的所需条件。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=139#L136)

### L141 exists_isPullback_SpecMap

沿 $i:\operatorname{Spec}C\to Y$ 拉回仿射态射 $f:X\to Y$。拉回到 $\operatorname{Spec}C$ 的态射仍仿射，基又仿射，故拉回对象同构于某个 $\operatorname{Spec}P$。在该同构下，投影到 $\operatorname{Spec}C$ 由环映射 $C\to P$ 给出，见 `Spec.map_preimage`。沿此同构传递原拉回方块得到所需方块。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=143#L141)

### L145 eq_zero_iff_factors_zero_section

若 $f=0$，它按零态射的定义由结构态射后接零截面给出。反之，若底层 $f=\zeta_B\circ l$，与 $B$ 的结构态射复合，利用零截面确为截面，得 $l$ 是 $A$ 的结构态射。所以 $f$ 是定义中的零态射。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=146#L145)

### L150 类型类实例 L150

零截面是可分结构态射的截面。它的复合为恒等且恒等是闭浸入，由可分态射后的闭浸入抵消性质 `of_postcomp`，零截面是闭浸入。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source#L150)

### L155 exists_finite_kernel_ring

将有限态射 $f$ 沿零截面拉回。因有限态射仿射，由 L141 将拉回写成 $\operatorname{Spec}S$，其到 $\operatorname{Spec}R$ 的态射由某个 $R$-代数结构给出。有限性经基变换保持，仿射态射的有限性即 $S$ 为有限 $R$-模。若 $f$ 平坦，基变换后仍平坦，由 `Flat.SpecMap_iff`，$S$ 为平坦 $R$-模。拉回的另一投影 $\iota$ 是零截面的基变换，由 L150 为闭浸入。方块交换给 $f\circ\iota=0$。若 $f\circ y=0$，将 $y$ 与源到基的结构映射配对，由拉回泛性质得到所需 $z$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=160#L155)
