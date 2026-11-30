# Ext 上同调的平坦系数变换

### L17 baseChangeMap_tmul

系数变换映射由张量的泛性质构造。对纯张量 $m\otimes x$，它将 $x$ 沿系数映射 $v\mapsto m\otimes v$ 推前，这正是该映射在纯张量上的定义。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FTensorCohomology.lean&view=source&end=18#L17)

### L22 Comparison.pullₗ

取沿 $\phi$ 限制、沿 $\beta$ 在系数上推前及沿 $\alpha$ 拉回的上同调比较映射。它已保持加法。要验证 $S$ 线性，把乘标量视作系数端的推前。$\beta$ 的各分量 $S$ 线性，故标量变换的方块交换，`Comparison.pull_push` 将这交换关系传到上同调。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FTensorCohomology.lean&view=source&end=24#L22)

### L26 baseChangeMap_pull

用张量加法归纳，只须验证纯张量。对 $m\otimes y$，一边先比较再沿 $v\mapsto m\otimes v$ 推前，另一边先推前，随后用张量化的 $\beta$ 作比较。系数方块交换，因为 $(1\otimes\beta)(m\otimes v)=m\otimes\beta(v)$。应用 `Comparison.pull_push` 得到相等。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FTensorCohomology.lean&view=source&end=28#L26)

### L30 push_homReprEquiv_symm

在零次将 Ext 识别为 Hom。元素 $x$ 对应从自由可表函子到原系数的自然变换，其在 $A$ 的恒等元上的取值为 $x$。与 $\beta$ 后复合后，该取值变为 $\beta_A(x)$。用 `mk₀_comp_mk₀` 把这个复合传回 Ext。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FTensorCohomology.lean&view=source&end=32#L30)

### L34 Ten.freeAb_reprBy

对自由可表函子 $\mathbb Z[h_A]$，零次 Ext 经 `addEquiv₀` 与 `homReprEquiv` 识别为系数在 $A$ 的取值。该识别与标量作用相容，因为乘标量也是对系数的推前，见 L30。因而零次的系数变换在两边识别后就是 $M\otimes_S\Phi(A)$ 上的恒等。在纯张量上这是 L17 与 L30，进而由加法成立于所有张量。正次数中，自由可表函子是投射对象，源 Ext 和目标 Ext 都消失，故各映射双射。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FTensorCohomology.lean&view=source&end=38#L34)

### L40 hasFlatBaseChange_reprFunctor

`FP` 要求对每组标量环、每个平坦变换模、每个系数函子及次数的系数变换双射。L34 已在这些任意数据下给出双射，取为所需见证。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FTensorCohomology.lean&view=source&end=41#L40)

### L45 Ten.devissage

对短正合列 $0\to N_1\to N_2\to N_3\to0$，取 Ext 在第一变量上的长正合列，并把每一项张量上 $M$。$M$ 平坦，故起点的单射和随后各处的正合性仍成立。另一条长正合列使用张量后的系数。两条序列的各竖箭头取系数变换映射。

横箭头是与相应的零次态射或短正合列扩张类作 Yoneda 复合，均与系数的推前交换。在纯张量上，系数变换正是沿 $v\mapsto m\otimes v$ 推前，由此证明各方块交换，再由加法推广到所有张量。于是得到长正合列间的态射。`four_lemma` 给出中项前 $r$ 个条件和核项前 $r-1$ 个条件推出商项前 $r$ 个条件，此处条件按单射与满射交替排列。`five_lemma` 给出核项各次双射时，中项各次双射与商项各次双射等价。若 $N$ 为零对象，源与目标群都为零，比较自动双射。这三点给出 `Devissage`。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FTensorCohomology.lean&view=source&end=56#L45)

### L60 IsAcyclicAt

把测试范畴沿 $\phi$ 限制，比较原先以自由可表函子 $h_B$ 为源的上同调与限制后的上同调。系数箭头及限制后源的箭头均用恒等，要求每个次数的比较双射。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FTensorCohomology.lean&view=source#L60)

### L66 CoeffCompBij

把 $\beta$ 与模值函子 $F$ 右合成，获得系数之间的自然变换，再以 $\alpha$ 作源的比较箭头。要求由此定义的上同调比较逐次双射。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FTensorCohomology.lean&view=source&end=67#L66)

### L69 Comparison.IsBijective.baseChangeMap_bijective_iff

在每个次数使用 L26 的交换方块。上方是把已知双射的比较张量上 $M$，所以是双射。左边是 $N$ 的系数变换，由 `FP` 和平坦性为双射。因此右边的系数变换双射等价于下方在已张量的系数之间的比较双射。对所有次数取此等价，即得结论。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FTensorCohomology.lean&view=source&end=72#L69)
