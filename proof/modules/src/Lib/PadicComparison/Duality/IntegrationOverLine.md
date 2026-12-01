# 射影直线积分、自然运算与上同调比较

### L22 map_restrictAlong_restrictAlong

设 $\psi:D\to C'$、$\varphi:C'\to C$。先沿 $\varphi$ 限制，再沿 $\psi$ 限制，所得的映射等于沿 $\varphi\circ\psi:D\to C$ 一次限制。这是 TotalH.map_map 的直接应用。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=23#L22)

### L27 lineBasis_naturality

按布尔指标分两种。杯积类这一项用 etaAt_naturality，因两边都是沿射影直线的点范畴拉回的同一自然类。恒等类这一项用 map_homClass 及恒等复合律。两支中各次限制沿 L22 合并，Ext 复合沿 map_comp_assoc 合并。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=33#L27)

### L37 TorsionCoeff.HasLineFormula.bijective_iff_of_hasUnivPoints

用 lerayHirsch_naturality 形成比较方块，两个基元素的相容性来自 L27。源端逐分量的比较由 $k$ 在全度 Ext 上给出的双射得到，目标端的双射由 $k$ 在点范畴上的比较得到。由 Comparison.bijective_iff_of_comm_sq，两横向 Leray–Hirsch 映射的双射性等价。 [Leray–Hirsch 映射的自然性](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l88-lerayhirsch_naturality) · [交换方块里的双射判据](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean#l58-comparisonbijective_iff_of_comm_sq) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=41#L37)

### L43 TorsionCoeff.HasLineFormula.onElements

由 lerayHirsch_bijective_of_repr，检验点范畴的代表函子即可。对任意代表点，hasUnivPoints_reprBy_elements 给出 L37 的通用点比较，遂把原来的射影直线公式移到所需代表函子上。 [在代表函子上检验 Leray–Hirsch 双射](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l172-lerayhirsch_bijective_of_repr) · [点范畴的代表函子具有通用点](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l238-hasunivpoints_reprby_elements) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=45#L43)

### L49 TorsionCoeff.HasLineFormula.integrate

对 Leray–Hirsch 双射取逆，将直线上的类分解成常数类与杯积类的两个系数。投影到布尔指标 false 对应的杯积类系数。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=50#L49)

### L52 TorsionCoeff.HasLineFormula.integrate_naturality

由原射影直线公式的满射性，任意类都可写为对系数族 $w$ 施加 Leray–Hirsch 映射所得。给定等式将 $f'$ 的作用改写成对 $w$ 逐分量应用 $f$。两边再取杯积类系数，即得相同结果。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=54#L52)

### L56 TorsionCoeff.HasLineFormula.integrate_mul_cupClass

将复合对加号展开。由 lerayHirsch_single，含杯积类的一项在 false 位置的系数恰为 $y$。从基底拉回的另一项由复合的自然性落在恒等类对应的位置，投影到 false 为零。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=60#L56)

### L66 ComparedTheory

在原理论之外记录索引集 $I$、从限制后的局部常值系数到该理论系数的零次 Ext 类 $b_i$，以及该理论和局部常值理论各自的射影直线公式。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=70#L66)

### L75 LineStage

记录到 $A$ 上测试范畴的函子及沿它给定的理论和射影直线公式，并给出在每个测试环上的 $(\mathbf P^1)^d$ 点，这些点须与测试态射相容。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=79#L75)

### L86 NaturalOp

对每个带 $d$ 个参数的阶段，指定从拉回后的 $N$ 到同一理论系数的全度 Ext、向以 $N'$ 为源的对应群的加性运算。要求限制测试范畴并用指定比较类改变系数后，运算与先做对应比较再运算相同。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=90#L86)

### L96 LineStage.consTautPoint

把阶段限制到射影直线的点范畴 $(c,p)$。用 L43 取得限制理论的直线公式，将 $p$ 放在首位，其余坐标取原截面在 $c$ 上的值。首坐标的自然性来自点范畴态射的定义，其余坐标来自原截面的自然性。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=98#L96)

### L102 NaturalOp.integrate

把输入类限制到直线的点范畴，在 L96 的阶段应用原运算，然后取杯积类的系数。对任一阶段比较，先用 L52 和基元素的自然性把比较移过积分，再用原运算的自然性把比较移过应用运算的步骤。恒等基元素的自然性把余下的比较与输入类的限制识别起来，得到所需交换式。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=106#L102)

### L110 finite_of_exact

由正合性，$g$ 的核等于有限集 $f(K)$。$g$ 的像包含于有限群 $P$。应用 finite_iff_finite_ker_range。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=112#L110)

### L121 ComparedTheory.IsGood

要求 $b_i$ 的 Leray–Hirsch 映射在 $N$ 上双射，并要求 $N$ 到基底局部常值系数的全度 Ext 群有限。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source#L121)

### L123 ComparedTheory.isClosedClass_isGood

对恒等态射为零的函子，Leray–Hirsch 性由 isClosedClass_lerayHirsch 给出，各次 Ext 由 H.subsingleton_of_id_eq_zero 平凡。对短正合列且第一项满足 IsGood，第二、三项的 Leray–Hirsch 性等价仍由该引理给出。局部常值系数的全度 Ext 正合三角分别把第二项群、第三项群夹在另两个群之间，逐向用 L110 得第二、三项的有限性等价。 [Leray–Hirsch 性质在短正合列中的封闭性](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l154-isclosedclass_lerayhirsch) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=126#L123)

### L128 ComparedTheory.isGood_of_shortExact

将短正合列产生的 Leray–Hirsch 长正合比较列旋转，在每个 $n+1$ 处用五引理，把第二、三项的双射性传给第一项。再用 bijective_lerayHirsch_iff 合回全度群。对局部常值系数，取全度 Ext 正合三角中以第一项群为中间群的一段，由 L110 得其有限性。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=131#L128)

### L133 ComparedTheory.isGood_iff_of_isCohomEquiv

对局部常值理论和 $D$ 分别应用 $h$，因两者都有 Zariski 下降，沿 $\alpha$ 的拉回在各自全度 Ext 群上双射。由 lerayHirsch_mapRange_comp，两个 Leray–Hirsch 映射与这些拉回构成交换方块，故双射性等价。局部常值一侧的双射同时传递有限性。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=138#L133)

### L140 ComparedTheory.isGood_of_retract

写 $L$ 为局部常值系数，$B_M$ 为 $D.b$ 在 $M$ 上的比较，$Q=N/\ell N$。在常值理论和 $D$ 中，各取无参数的阶段。每个自然运算都与比较交换，因 lerayHirsch_naturality 可逐个用 $b_i$ 的相容性建立交换式。由 $N$ 取值平坦及系数的扭性质，comp_abCoker_surjective 使两种理论中的 $\pi^*$ 都满射，这里 $\pi:N\to Q$。 [沿模素数商拉回的满射性](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l462-torsioncoeffcomp_abcoker_surjective)

先证 $B_N$ 满射。任意目标类写作 $\pi^*x$，按假设等于 $\sum_i\rho_i(r_i(x))$。各 $r_i(x)$ 属于 $B_{N'}$ 的像，比较与 $\rho_i$ 交换，故每个和项和总和都属于 $B_N$ 的像。

再证单射。把核中族逐分量提升为 $Q$ 上的族 $w$。交换式表明 $B_Q(w)$ 沿 $\pi$ 拉回为零。对 $0\to N\xrightarrow{\ell}N\to Q\to0$ 在限制后的理论取 Ext 正合三角，得 $B_Q(w)=\delta_D(v)$。由刚证的满射写 $v=B_N(u)$。比较与连接态射交换，故 $B_Q(w)=B_Q(\delta_L u)$。将两边作用以每个 $r_i$，利用相容性及 $B_{N'}$ 的单射，得逐分量 $r_i(w)=r_i(\delta_Lu)$。再用 $\sum_i\rho_i r_i=\pi^*$，原核中族逐分量等于 $\pi^*\delta_L u=0$。

常值理论下从 $\iota$ 个 $N'$ 的全度 Ext 群的积出发，取 $(v_i)\mapsto\sum_i\rho_i(v_i)$。$\pi^*$ 的满射性与同一求和恒等式给出此映射满射，故 $N$ 的常值全度 Ext 群有限。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=157#L140)

### L163 ComparedTheory.isGood_of_integrate_params

对参数数目 $d$ 归纳。$d=0$ 时，取从 $N$ 返回到 $Q=\operatorname{relFreeAb}(I.\mathrm{topPoints})$ 的自然运算为与限制后的 $\beta_i$ 复合。限制可沿组合函子合并，所以这些运算自然。要用 L140，只需验证运算总和等于从 $Q/\ell Q$ 沿商映射拉回。由 isBijective_relFreeAb_taut，可限制到 $(\mathbf P^1)^m$ 的点范畴并取其典范截面检查。自然性把总和及商映射都移到该阶段，此时所需等式正是给定公式在零参数下的情形。 [在典范截面上检验比较](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l253-isbijective_relfreeab_taut)

从 $d$ 到 $d+1$ 时，积分掉首参数，并将 $\sigma$ 改为 $j\mapsto\sigma(j+1)$。比较积分后的等式时，L52 及 lerayHirsch_mapRange_comp 允许把与 $\beta_i$、与截面限制映射的复合移到积分号内，积分也可越过有限和。在首个参数取直线点范畴的典范点后，给定公式识别积分号内的两边。把右端折叠分离出首因子，其余因子及商映射所给的拉回均来自基底，由限制保持复合及 etaAt 的自然性可一并拉回。首因子是杯积类加上来自 $q'_{\sigma(0)}$ 的基底类，故 L56 的积分留下其余因子的产物。这恰是归纳假设要求的公式。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=187#L163)

### L194 ComparedTheory.isGood_topPoints_of_surjective

令 $X=(\mathbf P^1)^m$ 的点函子，$Q=\operatorname{relFreeAb}(I.\mathrm{topPoints})$。先在带两个 $X$ 点的测试范畴中应用 IdealFamily.exists_move_kernel。该引理要求极大理想可实现为测试态射的核。对它应用 TestOver.exists_quotient 并把两个点沿商态射送下去，因极大理想等于自身根，所得核恰为该极大理想。坐标逐点取值的相容条件由 $X$ 的逐坐标定义给出。取两组典范点为移动参数，取 $I.\mathrm{constToZeros}$ 的态射类沿商投影的拉回为初始核。 [移动核的构造与证明](/proof/notes?file=src%2FLib%2FPadicComparison%2FDuality%2FMovingKernel.lean#l46-idealfamilyexists_move_kernel) · [极大理想的测试商](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l368-testoverexists_quotient)

在第二个点范畴取典范截面的限制是全度 Ext 上的双射，由 isBijective_relFreeAb_taut 给出。它与假设的满射复合仍满射，因此移得的核可写成某个有限支撑族 $\beta$ 的 Leray–Hirsch 像再取典范截面。对支撑中的 $i$ 定义运算 $T_i$，先用 extendToZeros 在第一组参数处把输入类延拓到零点系数，再与限制后的 $\theta_i$ 复合。zerosEquiv 的定义及限制与复合相容，给出这些运算的自然性。

对任意阶段及第二组截面 $q'$，把关于 $i$ 的和按复合的分配律合并成移得的核与延拓类的复合。由 zerosEquiv 的逆性质，延拓类沿原核拉回后，等于原输入经商投影及第一组截面拉回。故移动引理对该阶段给出 L163 所需的等式，坐标配对是恒等置换。应用 L163 即得 $D$ 在 $Q$ 上的 IsGood 性质。 [零点系数的等价与限制](/proof/notes?file=src%2FLib%2FPadicComparison%2FDuality%2FMovingKernel.lean#l33-idealfamilyzerosequiv) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FIntegrationOverLine.lean&view=source&end=220#L194)
