# 联合调和数据与 theta 提升的离散系列型

把第 $w$ 个无穷位的离散系列核写成 $e_{\lambda_w}$，把各位核之积写成 $e_\lambda$。型为 $e_\lambda$ 的自守形式满足 $R(e_\lambda)y=y$，其中 $R$ 表示右卷积。本节把局部 Fock 模型上的核作用搬到全局 theta 提升中，分别处理源和目标。 [自守形式的型与卷积条件](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean#l174-spaceisform)

### L29 IsHalfEdge

给定实配对作用 $\Omega$、核 $e,e'$ 和 Fock 向量 $\Phi$。一个从 $e$ 到 $e'$ 的半边具有三个条件。第一，$e$ 是阶数 $0$ 的尖点核。第二，归一化系数

$$
\int \langle\Phi,\Omega(x,1)\Phi\rangle\,\frac{\overline{e(x)}}{e(1)}\,dx
$$

非零。第三，设全局 theta 核的无穷位作用与 $\Omega$ 通过实积分相容，且 $y$ 是源侧型为 $e$ 的形式。令 $F$ 为用 $\Phi\otimes f$ 作数据的提升。若 $F$ 有有限层，则 $F$ 是型为 $e'$ 的形式。对任意多项式 Fock 向量 $v$，用 $v\otimes f$ 作数据的提升等于 $R(\alpha_v)F$，其中目标无穷群上的 $\alpha_v$ 连续紧支撑，选取只依赖于 $v$。 [Lean 源码 · 半边的三个字段](/?file=src%2FLib%2FWeil%2FLift%2FEdge.lean&view=source&end=35#L26)

### L39 IsEdge

在正向半边条件之外，以同一数据 $\Phi$、交换后的实配对作用以及核 $\bar e',\bar e$ 再要求一个半边。两条条件一起表述交换两侧后的型对应。 [Lean 源码 · 正向和交换后的半边](/?file=src%2FLib%2FWeil%2FLift%2FEdge.lean&view=source&end=40#L37)

### L43 negIf

对带取负运算的元素 $l$，布尔参数为真时取 $-l$，为假时取 $l$。 [Lean 源码 · 定义布尔参数控制的取负](/?file=src%2FLib%2FWeil%2FLift%2FEdge.lean&view=source&end=43#L42)

### L47 ParamsCorrespond

给定符号 $s,t$、无穷权 $\gamma,\gamma'$ 及参数族 $l,l'$。要求在每个无穷位 $w$，就符号次序 $(t,s)$ 和权 $(\gamma_w,-\gamma'_w)$ 的标准 Fock 双对偶而言，参数 $l'_w,-l_w$ 满足匹配条件。 [Lean 源码 · 把参数对应读成逐无穷位匹配](/?file=src%2FLib%2FWeil%2FLift%2FEdge.lean&view=source&end=47#L45)

### L52 jointHarmonic

在各 $w$ 取满足上述联合调和条件的多项式 $\Phi_w$，在不存在时以任意默认元素给出总定义。给每份多项式的变量加上位索引 $w$，再相乘为 $\prod_w\Phi_w(X_w)$。假设参数对应后，存在性保证每个所取因子都有所需的联合调和性质。 [数学证明 · 匹配参数时构造联合调和多项式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicExists.lean#l91-ismatchexists_isjointharmonic) · [Lean 源码 · 将各位多项式置于各自变量并相乘](/?file=src%2FLib%2FWeil%2FLift%2FEdge.lean&view=source&end=54#L49)

### L61 integral_piTensor_eq_integratedRep

设各 $k_w$ 连续且 $k_w(x_w)\|x_w\|^A$ 可积，各 $\pi_w$ 的算子范数由常数乘 $\|x_w\|^A$ 控制。令 $v_w$ 是各位 Fock 数据，$T$ 是到任意复 Banach 空间的有界线性映射。各位向量函数 $k_w(x_w)\pi_w(x_w)v_w$ 的范数可积。有限张量映射的范数由这些范数之积乘常数控制，所以整个张量值函数可积，也可将 $T$ 移出积分。

要比较张量积分和各地积分的张量，只需逐点求值。张量数据的求值是各因子求值的积，各求值泛函连续。乘积测度的 Fubini 公式逐位拆开标量积分。故

$$
\int T\!\left(\bigotimes_w k_w(x_w)\pi_w(x_w)v_w\right)\,dx
=T\!\left(\bigotimes_w \pi_w(k_w)v_w\right).
$$

[引用引理 · 加权核可积时可对表示积分](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean#l51-integrable_smul_rep "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 用算子范数控制积分并逐点应用 Fubini](/?file=src%2FLib%2FWeil%2FLift%2FEdge.lean&view=source&end=71#L60)

### L76 isHalfEdge_of_oscillatorPair

设两侧秩均为正。无穷位 $w$ 上有振子表示对 $(\pi_w,\pi'_w)$，$\Phi_w$ 是参数 $(l_w,l'_w)$ 的联合调和多项式对应的 Fock 向量，$\Omega$ 在纯张量上分别按 $\pi_w$ 与 $\pi'_w$ 的张量作用。记 $\Phi=\bigotimes_w\Phi_w$。目标是证明从 $e_{-l}$ 到 $e_{l'}$ 的半边条件。

**源核与非零配对。** 联合调和条件包含各位参数的大间隔条件，因此 $e_{-l}$ 是阶数 $0$ 的尖点核。又有 $\overline{e_{-l}(x)}=e_l(x)$。用 L61 把配对积分分到各位，再用张量内积公式，归一化积分为

$$
\frac{1}{e_{-l}(1)}\prod_w
 \langle\Phi_w,\pi_w(e_{l_w})\Phi_w\rangle.
$$

每个因子的实部严格为正，且尖点核在单位元非零，所以这个积非零。 [数学证明 · 由大间隔得到尖点核](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l84-iscuspkernel_typekernel) · [数学证明 · 局部投影配对的正性](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FLocalThetaCorrespondence.lean#l33-oscillatorpairre_inner_integratedrep_pos) · [Lean 源码 · 因式分解并验证非零](/?file=src%2FLib%2FWeil%2FLift%2FEdge.lean&view=source&end=88#L80)

**源投影可移到自守形式上。** 令 $L_y$ 表示先与有限数据 $f$ 作无穷积分、再按源自守形式 $y$ 提升。对纯张量 $\bigotimes_w v_w$，在 Fock 侧加上各位 $\pi_w(e_{l_w})$，等价于对 $\Omega(x,1)$ 加权积分。把源 Weil 作用移到 $y$ 上变成源右逆平移。Haar 测度在取逆下保持，且 $e_l(x^{-1})=e_{-l}(x)$，所以经过 Fubini，源函数变为 $R(e_{-l})y=y$。此处积分交换由源函数的快速衰减、核的适度增长和 L61 给出的加权向量可积性保证。于是

$$
L_y\!\left(\bigotimes_w\pi_w(e_{l_w})v_w\right)
=L_y\!\left(\bigotimes_w v_w\right).
$$

[数学证明 · 源 Weil 作用转成源逆平移](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean#l77-thetakernellift_omega_left) · [Lean 源码 · 交换源商与实核的积分并调用源侧型条件](/?file=src%2FLib%2FWeil%2FLift%2FEdge.lean&view=source&end=99#L89)

**目标核固定联合调和提升。** 局部对应引理说 $\pi'_w(e_{l'_w})$ 固定 $\pi_w(e_{l_w})\Phi_w$，因为 $e_{l'_w}$ 按卷积幂等。把局部积分用 L61 合成，并以目标右平移公式将 $\Omega(1,y)$ 移到提升的目标变量上，得到 $R(e_{l'})F=F$，其中 $F=L_y(\Phi)$。同一估计给出此卷积逐点可积。提升连续且左有理不变，有有限层时为自守函数。应用尖点核卷积产生该型形式的引理，得 $F$ 有界并属于型 $e_{l'}$。 [数学证明 · 局部匹配核的固定性质](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FLocalThetaCorrespondence.lean#l50-oscillatorpairintegratedrep_fix) · [尖点核卷积产生有界形式](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FReproducingKernel.lean#l68-spaceisform_realconv) · [Lean 源码 · 证明目标核固定提升](/?file=src%2FLib%2FWeil%2FLift%2FEdge.lean&view=source&end=109#L100)

**一般多项式数据由紧支撑卷积得到。** 对每个单项式，把各位的因子记为 $v_{\nu,w}$。局部生成引理给连续紧支撑核，表示 $\pi_w(e_{l_w})v_{\nu,w}$ 为 $\pi_w(e_{l_w})\Phi_w$ 的目标侧平滑。用 L61 合并这些核为各位的乘积。在提升中，可借上面的源投影等式消去两边的 $\pi_w(e_{l_w})$，目标平滑变为对 $F$ 的右卷积。最后按多项式系数将有限多个紧支撑核相加，即为任意 $v$ 所需的 $\alpha_v$。 [数学证明 · 局部多项式投影由紧支撑核生成](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FLocalThetaCorrespondence.lean#l72-oscillatorpairexists_bump_integratedrep_eq) · [Lean 源码 · 逐单项式合成整体卷积核](/?file=src%2FLib%2FWeil%2FLift%2FEdge.lean&view=source&end=111#L100)

[Lean 源码](/?file=src%2FLib%2FWeil%2FLift%2FEdge.lean&view=source&end=111#L76)

### L118 isEdge_of_isJointHarmonic

假设各位 $\Phi_w$ 对标准 Fock 数据 $(t,s,\gamma_w,-\gamma'_w)$ 具有参数 $(l'_w,-l_w)$ 的联合调和性质。标准振子对与实际实 Weil 作用的比较公式给出两组局部表示，含所需的行列式扭转。交换行列一侧后，联合调和参数成为 $(-l_w,l'_w)$，此时 L76 给出从 $e_l$ 到 $e_{l'}$ 的正向半边，因为 $-(-l)=l$。

对原次序应用 L76，得从 $e_{-l'}$ 到 $e_{-l}$ 的半边。核的共轭公式将这两个核识别为 $\bar e',\bar e$，而实际表示是交换群后的配对作用。最后，将 Fock 张量识别成各位多项式变量分离的乘积。两条半边遂组成所需的边。 [数学证明 · 行列式扭转后的振子对](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean#l141-oscillatorpair_dettwist) · [数学证明 · 多项式乘积与 Fock 张量](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean#l172-pitensor_polyvector) · [Lean 源码 · 分别应用半边定理再取核的共轭](/?file=src%2FLib%2FWeil%2FLift%2FEdge.lean&view=source&end=124#L113)

### L129 ParamsCorrespond.isEdge_jointHarmonic

参数对应给出每个无穷位的匹配条件。由匹配推出联合调和多项式存在，定义中选取的每个 $\Phi_w$ 因而满足其联合调和性质。将这些逐位证明代入 L118，得到 $\operatorname{jointHarmonic}$ 对应型 $e_l,e_{l'}$ 的边。 [数学证明 · 逐位联合调和数据给出边](#l118-isedge_of_isjointharmonic) · [Lean 源码 · 用匹配条件验证选定数据](/?file=src%2FLib%2FWeil%2FLift%2FEdge.lean&view=source&end=131#L126)
