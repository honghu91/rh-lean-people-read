# 由两个完美圆盘拼接的射影直线

### L17 类型类实例 L17

abTensor 在每个对象上的值是两个取值的张量积。由 HasFlatValues.flat，两个因子都平坦，平坦模的张量积平坦。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source&end=18#L17)

### L26 monoidAlg

取可加交换幺半群 $S$ 的幺半群代数 $\mathcal O^\flat[S]$，用系数嵌入赋予它交换 $\mathcal O^\flat$ 代数结构。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source#L26)

### L30 charTwist

将单项式 $T^s$ 送到 $\chi(f(s))T^s$。由 $f$ 可加且 $\chi$ 保乘，这些像保持 $T^{s+t}=T^sT^t$ 及 $T^0=1$，由 AddMonoidAlgebra.lift 线性延拓成代数同态。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source&end=32#L30)

### L36 discToTorus

用 mapDomainAlgHom 沿 $g$ 改变单项式指数。因为 $g$ 保加法与零，$T^a\mapsto T^{g(a)}$ 保乘与单位。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source#L36)

### L40 evalZero

用 AddMonoidAlgebra.lift 将 $T^0$ 送到 $1$，将所有正指数的单项式送到零。两个非负指数之和为零当且仅当两者都为零，故此赋值保乘。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source&end=41#L40)

### L45 pointOrTorus

布尔指标为真时取环面代数 $\mathcal O^\flat[\mathbb Q]$，为假时取点的代数 $\mathcal O^\flat$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source#L45)

### L49 tiltPointsSum

对测试环 $R$ 取各指标下 $\operatorname{Hom}(\psi(B_a),R^\flat)$ 的不交并。沿测试映射对每个分量的同态后复合，并保留指标。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source#L49)

### L53 twoDiscs

在 tiltPointsSum 中两个布尔分量都选 $\mathcal O^\flat[\mathbb Q_{\ge0}]$，给出两个圆盘点函子的不交并。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source#L53)

### L57 gluing

用自由阿贝尔群的泛性质在生成元上定义。环面点 $t$ 送到假圆盘中由 $T^a\mapsto T^{-a}$ 限制的点，减去真圆盘中由 $T^a\mapsto T^a$ 限制的点。点分量送到假圆盘的原点。限制映射先经 $\psi$，与沿测试映射后复合交换，故给出自然变换。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source&end=59#L57)

### L61 evalZero_comp

两边在 $T^0$ 上均取 $1$，在所有正指数单项式上均取零，且是 $\mathcal O^\flat$ 代数同态。因此相等。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source#L61)

### L68 origin

将每个测试环上自由群的每个生成元送到指定圆盘的原点生成元。原点由 evalZero 定义，由 evalZero_comp 在测试环变换下仍是原点，所以自由延拓自然。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source&end=69#L68)

### L73 projFirst

在自由群的生成元上，真分量保留其点，假分量置零。测试环的变换保留布尔指标，故逐点延拓给出自然映射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source&end=74#L73)

### L78 oneSub

对生成元 $[x]$，取 $[x]-[x\circ\Delta_a]$。沿测试映射后复合与沿 $\Delta_a$ 前复合可交换，故公式自然地延拓。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source&end=79#L78)

### L81 charTwist_comp_evalZero

在 $T^0$ 上，扭曲因子为 $\chi(0)=1$。对正指数，扭曲只乘系数，而后求值为零。因而在单项式上与 evalZero 相同。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source&end=82#L81)

### L84 charTwist_comp_discToTorus

对 $T^a$，先按 $g$ 扭曲再作指数映射得到 $\chi(g(a))T^{g(a)}$。先作指数映射，再按恒等指数扭曲也得此式。由单项式外延性成立。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source&end=85#L84)

### L87 oneSub_comp_gluing

在环面生成元上，正、负两种指数限制与各自的圆盘扭曲相容，由 charTwist_comp_discToTorus。两边因此都是原拼接项减去扭曲后的拼接项。在点生成元上，扭曲前后其假圆盘原点相同，由 charTwist_comp_evalZero，两边都为零。用 freeAb.hom_ext。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source&end=89#L87)

### L91 类型类实例 L91

环面的两代数映射若在真圆盘的限制相同，则在一切 $T^{|s|}$ 上取值相同。它们一致的指数成子群，因单项式在环面中可逆，所以在 $T^s$ 上也相同。这证明沿真圆盘限制的单射性。对每个测试环构造拼接的左逆。假圆盘生成元一律送到源的点生成元 $[*]$。真圆盘生成元若来自环面点 $t$，则 $t$ 由单射性唯一，送到 $[*]-[t]$。若无这样的 $t$，则送到 $[*]$。在环面拼接生成元上复合得到 $[*]-([*]-[t])=[t]$，点生成元往返仍为 $[*]$。故各分量为单态，应用 NatTrans.mono_iff_mono_app。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source&end=98#L91)

### L103 isCohomEquiv_gluing_tilt

记 $D=\mathcal O^\flat[\mathbb Q_{\ge0}]$、$G(B)=B\otimes_{\mathcal O^\flat}N$、$\psi(B)=c^\flat\otimes_{\mathcal O^\flat} B$。两个圆盘、点、环面的代数都是完美环，因为相应指数幺半群的乘 $p$ 双射，并且 $\mathcal O^\flat$ 完美。沿 $c^\flat$ 作张量积后仍完美，由 perfectRing_tensor。于是每个分量的正次上同调由 ac 消失，零次由 isBijective_reprBy_iff 识别为 $G(\psi(B))$。不交并的自由群上同调是这些组的乘积。类似地，每个分量由 homTiltIso 识别为可表函子而有平坦基变换。用张量积交换有限乘积，且在纯张量上核对变换的自然性，得两个自由群都满足 FP。

零次上同调的拼接拉回在张量前由以下 $\mathcal O^\flat$ 线性映射给出。
\[
 D\times D\longrightarrow \mathcal O^\flat\times\mathcal O^\flat[\mathbb Q],\qquad
 (y_0,y_1)\longmapsto (y_0(0),y_0(T^{-1})-y_1(T)).
\]
这是在点生成元和环面生成元上分别求值的结果。其逆把 $(a,w)$ 送到 $(a+w_-,a-w_+)$，其中 $w_+$ 是 $w$ 的非负指数部分，$w_-$ 把负指数部分的指数取反。常数项属于 $w_+$，所以 $w_-(0)=0$。直接代入可验两复合为恒等。施以 $(c^\flat\otimes-)\otimes N$ 保持这个同构。于是零次为双射，正次两边均零，从而 gluing 是给定系数的上同调等价。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source&end=139#L103)

### L144 isCohomEquiv_gluing_generic

由 isAcyclicAt_almostCoeff，almost 系数在完美环上无正次上同调。应用 isCohomEquiv_gluing_tilt，取得源和目标的平坦基变换及比较双射。用 periodAlg_of_almostCoeff，结合 isPeriodRingPair_OC、$\mathbb C_p$ 对 $\mathcal O_C$ 的平坦性，以及倾斜测试环的完美无挠性，将双射传到周期代数系数。最后由 exists_periodAlg_iso_genericAlg 换成 genericCoeff。 [完美环上 almost 系数的正次上同调消失](/proof/notes?file=src%2FLib%2FPadicComparison%2FDescent%2FAlmostAcyclic.lean#l62-isacyclicat_almostcoeff) · [从 almost 系数传到周期代数](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FPeriodLifting.lean#l95-coeffcompbijperiodalg_of_almostcoeff) · [周期代数与泛纤维系数的同构](/proof/notes?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean#l125-exists_periodalg_iso_genericalg) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source&end=150#L144)

### L154 subsingleton_coker_gluing

gluing 逐点为单态，平坦 $S$ 的张量积保持相应余核正合列。由 isCohomEquiv_iff_subsingleton，只须证明 $S\otimes\mathrm{gluing}$ 在所有次数诱导双射。由分解论证将平坦 $S$ 化到不交并的自由可表点函子。对每个代表测试 $c$ 和每个代数 $B_b$，从 $c^\flat\otimes B_b$ 到测试环倾斜的映射，等价于它的两条限制。第一条由倾斜的全忠实性读为从 $c$ 出发的测试映射，第二条是从 $B_b$ 出发的点。逆由张量积泛性质给出。自由阿贝尔群的积公式把比较识别为各 $c$ 的 gluing 基变换的比较的乘积。核对点和环面生成元，指数限制及 evalZero 都保持来自 $c^\flat$ 的限制，因此识别与 gluing 交换。每个分量由假设为双射，故乘积为双射，余核上同调在每个次数只有零元。 [上同调比较的分解](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean#l176-comparisondevissage) · [化至可表函子的不交并](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l160-devissagebijective_of_sigma_repr) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FPerfectLine.lean&view=source&end=168#L154)
