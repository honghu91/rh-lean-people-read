# PEL 环面的周期格与规范 theta 坐标

### L15 类型类实例 L15

分别从两个射影嵌入见证中取带坐标线丛。用 `LineBundle.IsProjEmbedding.mul` 将两级嵌入的坐标作积，给复合结构态射一个射影嵌入。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=16#L15)

### L21 HasProjEmbedding.pi

对每个 $A_i/S$ 选带坐标的射影嵌入。各投影联合单态，由 isProjEmbedding_pi，它们的积线丛嵌入有限纤维积。再与 $i$ 的闭嵌入复合，得到 $W/S$ 的射影嵌入。 [有限乘积的射影嵌入](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean#l91-linebundleisprojembedding_pi) · [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=25#L21)

### L29 PeriodMap.isSignedFrameFor

标架条件由周期映射数据给出。对每个无穷位置 $v$，在极化公式中用只支撑于 $v$ 的向量，求和便只剩该位置。Riemann 形式的交错性及与复结构相容，结合 $D.\xi$ 的纯虚性，给所得局部矩阵的 Hermitian 对称性；可用两个标准向量及任意复标量逐项检验。对非零向量 $u$，它的单位置嵌入经 $Q$ 后仍非零，Riemann 正性给对角二次型严格为正，符号方向由 $\operatorname{Im}(D.\xi)>0$ 及 $v_0$ 处的反射因子识别。用 of_dotProduct_mulVec_pos 得各要求的正定矩阵，组成 IsSignedFrameFor。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=40#L29)

### L46 PEL.rescaledBeta

在整数环中定义 $\beta_1=|T|\beta-\lfloor |T|/2\rfloor$，第二项由自然数包含到整数环。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source#L46)

### L48 PEL.lagrangian_le_T

将任意扭类选取代表后，用 mem_lagrangian 和 mem_T 的判据。前者要求与拉格朗日子群的全部阿代尔配对平凡，代入其所包含的零子群条件，便满足后者。因而有子群包含。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=49#L48)

### L52 PEL.rTorsion

取扭模上乘 $r$ 的加法同态，拉回零子群。所得核正是被 $r$ 杀死的扭类。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source#L52)

### L58 ratLift

以 frameTorsionClass 的满射性选代表函数 $\sigma$，再以 $\sigma(s)-\sigma(0)$ 为新代表，从而选择在零类处归一化。 [标架扭类映射的满射性](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean#l26-frametorsionclass_surjective) · [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source#L58)

### L60 frameTorsionClass_ratLift

frameTorsionClass 可加，原选出的 $\sigma(s)$ 的类为 $s$，$\sigma(0)$ 的类为零。因此两者相减仍给类 $s$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=61#L60)

### L65 PeriodMap.intAction

先将 $\mathcal O_E$ 包含到 $E$，再取其 CM 嵌入所规定的乘法算子，最后由周期映射把这些算子搬到 $V$。复合给环同态。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source#L65)

### L70 ThetaTorus

在极化周期映射上给定反射，要求 $c$ 与 $\bar c$ 的作用互为 $B$ 的伴随。另要求存在到标准球纤维的复线性同构，使整数环作用在各分量依次成为指定 CM 嵌入、其共轭及其他位置的标量。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=74#L70)

### L80 PeriodMap.latticeOver

先取 $E^n$ 中标架扭类属于 $S$ 的向量，再经实嵌入和周期映射取其像，得到 $V$ 中的格。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source#L80)

### L84 PeriodMap.periodLattice

在 latticeOver 中取零子群。这样选入的正是标架坐标为整的向量在周期映射下的像。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source#L84)

### L88 PeriodMap.multiplier

取 $B$ 对整数作用算子 $F(\beta_1)$ 的规范乘子，即用该算子和 Riemann 形式的指数定义。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source#L88)

### L92 PeriodMap.periodPoint

将有理向量 $y$ 先用 toRealVectors 置入实向量空间，再施周期映射 $Q$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source#L92)

### L96 PeriodMap.torsionLift

以 ratLift 选择扭类在 $E^n$ 中的代表，再用 periodPoint 将它送入 $V$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source#L96)

### L106 PeriodMap.torsionLift_zero

ratLift 在零类给 $\sigma(0)-\sigma(0)=0$，两个线性映射都保零，故周期提升也为零。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source#L106)

### L108 PeriodMap.mem_latticeOver

展开格为预像子群的像。toRealVectors 和 $Q$ 都单射，所以给定周期点属于这个像，当且仅当其原向量的标架扭类属于 $S$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=109#L108)

### L111 PeriodMap.latticeOver_mono

若 $S\subseteq S'$，相应扭类的预像包含，取周期像保持包含。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source#L111)

### L113 PeriodMap.dualLattice_inf_latticeOver_top

在 $x.\operatorname{latticeOver}(\top)$ 中，每点可写成某个 $y\in E^n$ 的周期像。借 riemannForm_eq 及 fourierChar_polarisationForm，将该点与 $S$ 上格的 Riemann 相位为 $1$ 的条件，转为标架坐标下相应阿代尔配对的 Fourier 特征为 $1$。标架的单位因子不改变取值为 $1$ 的判据。反向转换需要把检验从有理坐标延伸到阿代尔坐标。属于给定扭类子群的原像是开条件，特征值等于 $1$ 是连续函数的闭条件，所以「属于原像则特征值为一」是闭条件。有理标架坐标稠密，应用 isClosed_property 即将该蕴含延伸到全体阿代尔坐标。于是按假设，这恰要求 $y$ 的标架扭类属于 $S'$。由 mem_latticeOver，两侧成员等价。 [极化形式与阿代尔特征的比较](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FRiemannFormAdelic.lean#l116-fourierchar_polarisationform) · [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=121#L113)

### L123 PeriodMap.intAction_mem_periodLattice

在 $E^n$ 表示周期格的元素。整数环作用与 toRealVectors 及周期映射相容；整数乘法保持整标架坐标，故其像仍在周期格。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=124#L123)

### L126 PeriodMap.nsmul_mem_latticeOver

因特征为零且 $m\ne0$，乘 $m$ 在 $E^n$ 上可逆。因此若 $mu$ 落在格上，可把其有理代表除以 $m$ 得到 $u$ 的有理代表。对该代表，乘 $m$ 的扭类由扭类映射可加性计算，于是条件正是原类落在 $S$ 的乘 $m$ 原像中。反向同样逐代表计算。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=128#L126)

### L130 PeriodMap.relIndex_latticeOver

沿单射的实嵌入与 $Q$ 取像不改相对指数。回到标架扭类的原像后，用 frameTorsionClass 满射和 relIndex_comap，化为扭模里 $S$ 相对于 $S'$ 的指数。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=132#L130)

### L134 PeriodMap.card_nsmul_mem_periodLattice

周期格在 $T$ 上格中的相对指数等于 $[T:0]=|T|$，由 relIndex_latticeOver。任意商元素被商的基数杀死，故相应整数倍落入周期格。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=135#L134)

### L137 PeriodMap.intAction_rescaledBeta_mem_latticeOver

$u$ 也在 $T$ 上的格，故 $|T|u$ 在周期格。乘 $\beta$ 后仍在周期格，因而在 $S$ 上格。另一方面 $\lfloor|T|/2\rfloor u$ 本就在 $S$ 上格。展开 $\beta_1$ 的作用为二者的差，使用子群减法封闭。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=141#L137)

### L143 PeriodMap.riemannForm_intAction_rescaledBeta

写 $|T|=2m+1$。用 $\bar\beta=1-\beta$ 得 $\bar\beta_1=1-\beta_1$。在极化公式中，第一变量的 $\beta_1$ 作用可移到第二变量成为共轭作用。代入刚算出的共轭并展开差，得到所列 Riemann 形式等式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=147#L143)

### L149 PeriodMap.isAppellHumbert_of_le

用规范乘子的 Appell–Humbert 判据。其伴随条件由 riemannForm_intAction_rescaledBeta，实部的复结构条件由 re_symm。对 $L$ 中格点，$\beta_1$ 的作用仍在拉格朗日上格（由 lagrangian_le_T 和 intAction_rescaledBeta_mem_latticeOver）。该格在自己对偶格与全有理周期像的交中恰等于自己，由 dualLattice_inf_latticeOver_top 和 D.mem_lagrangian。故所需两格点间的 Riemann 相位为 $1$，可应用该判据。 [规范乘子的 Appell–Humbert 判据](/proof/notes?file=src%2FLib%2FShimura%2FComplexTheta%2FCanonicalMultiplier.lean#l45-isappellhumbert_canonicalmultiplier) · [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=152#L149)

### L154 PeriodMap.isAppellHumbert_periodLattice

零子群包含在 D.lagrangian 中，因此周期格包含于拉格朗日上格。对这一包含应用 isAppellHumbert_of_le。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=155#L154)

### L157 PeriodMap.isAppellHumbert_latticeOver_lagrangian

在 isAppellHumbert_of_le 中取格为拉格朗日上格自身，包含是自反的。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=158#L157)

### L160 PeriodMap.dualLattice_le_latticeOver_top

$S$ 上格包含周期格，故它的对偶点也属于周期格的对偶格。由 Appell–Humbert 的对偶格有限阶判据，某个非零整数倍把该点送入周期格。用 nsmul_mem_latticeOver 得原点属于某个扭类子群上格，再扩大到全扭模上的格。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=163#L160)

### L165 PeriodMap.dualLattice_periodLattice

L160 表明周期对偶格已包含在全扭模上格中，故与它取交无改变。应用 dualLattice_inf_latticeOver_top 及 D.mem_T，把该交识别为 $T$ 上格。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=166#L165)

### L168 PeriodMap.discreteTopology_latticeOver_lagrangian

拉格朗日上格包含于 $T$ 上格，即由 L165 给出的周期对偶格。后者是满秩格，具有离散拓扑；其子空间仍离散。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=170#L168)

### L172 PeriodMap.sub_mem_periodLattice_iff

用 periodPoint 的可加性将两周期点之差写成差向量的周期点。用 mem_latticeOver 在零子群的情形，等价于差扭类为零，即两扭类相等。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=173#L172)

### L175 PeriodMap.torsionLift_mem

所选代表的类就是给定的 $s\in T$。由 mem_latticeOver，其周期像属于 $T$ 上格。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source#L175)

### L177 PeriodMap.riemannPhase_rescaledBeta_eq

记 $N=|T|$、$m=\lfloor N/2\rfloor$。$F(\beta)(Nu)$ 在周期格中，故与 $T$ 上格中的 $\operatorname{periodPoint}(y)$ 的相位为 $1$。展开 $F(\beta_1)u=F(\beta)(Nu)-mu$，剩下负项；交换 Riemann 形式的两个变量抵消负号。又 $y,z$ 扭类相同，周期点之差在周期格，与 $u$ 的相位为 $1$。因此把 $y$ 换为 $z$ 后得到右侧。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=184#L177)

### L188 PeriodMap.bicharacter

零扭类的提升为零，所以相位取 $1$。对和 $s+t$，取两代表相加为替代代表，确实给出同一扭类。riemannPhase_rescaledBeta_eq 允许在此相位中更换同类代表，再按变量的可加性将和的相位拆成积。于是定义一个加法特征。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=191#L188)

### L193 PeriodMap.bicharacter_neg_eq_swap

特征在 $-t$ 的值为在 $t$ 的逆。用 L177 将两边写成两提升之间作用 $m=\lfloor|T|/2\rfloor$ 的相位，再用 Riemann 形式的交错性，交换提升给相同的逆相位，故等式成立。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=195#L193)

### L199 PeriodMap.mem_lagrangian_of_bicharacter_sq

令 $u$ 为 $s$ 的提升。对拉格朗日上格中任意格点 $l$，用其扭类代表在 L177 化简假设中的特征平方。因为 $2\lfloor|T|/2\rfloor=|T|-1$，得到 $l$ 与 $(|T|-1)u$ 的相位为 $1$。而 $|T|u$ 在周期格，$l$ 属于周期对偶格，所以其相位也为 $1$。相除即得 $l$ 与 $u$ 的相位为 $1$。故 $u$ 在拉格朗日上格的对偶中，又 $u$ 本属全扭模上格，应用 dualLattice_inf_latticeOver_top 的拉格朗日情形得 $u$ 属于拉格朗日上格。由其代表类为 $s$，结论成立。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=206#L199)

### L210 PeriodMap.exists_thetaSpace_lagrangian_le_span

由 L113、L160 以及拉格朗日的自零化性，拉格朗日上格等于自己的对偶格。用 finrank_sq_eq_relIndex，相关 theta 空间的复维数平方为 $1$，故维数为 $1$。用 finrank_eq_one_iff' 选非零生成元，所有元素都是它的复数倍。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=213#L210)

### L218 PeriodMap.thetaCoord

将刚选的一维 theta 空间生成元按 $t$ 的周期提升作归一化平移，得到第 $t$ 个坐标函数。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=219#L218)

### L221 PeriodMap.thetaCoord_mem_thetaSpace

选定生成元的变换式限制到周期格仍成立。$t$ 的提升属于周期对偶格，由 thetaShift_mem_of_dual，沿它扭平移保持周期格对应的 theta 空间。另乘规范标量仍在同一子空间。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=223#L221)

### L225 PeriodMap.thetaCoord_mem_thetaSpace_lagrangian

对拉格朗日上格用 thetaShift_mem。平移给原乘子在 $l$ 处额外乘相位 $B.\mathrm{riemannPhase}(l,a_t)$。归一化的常数倍不改变此变换律，故属于所列空间。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=227#L225)

### L229 PeriodMap.thetaCoord_ne_zero

施以反向扭平移。thetaShift_thetaShift 将结果化为原选生成元乘非零标量，因为指数和规范乘子均非零。原生成元非零，所以平移后的坐标函数非零。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=231#L229)

### L233 PeriodMap.thetaCoord_eq_of_mem_lagrangian

$s$ 属于拉格朗日时，其提升落入对应上格。对一维空间生成元，其沿该格的归一化平移为恒等（mem_thetaSpace_iff_normalizedShift）。故该坐标和零提升所得坐标相同。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=235#L233)

### L239 PeriodMap.thetaCoord_eq_normalizedShift

给定代表和所选代表的周期点之差 $l$ 在周期格。由 L221，按 $l$ 归一化平移固定当前 theta 坐标。再由 normalizedShift_normalizedShift，改把两次平移合为一次，只产生以 $F(\beta_1)l$ 与所选提升配对的相位；前者仍在周期格，后者在对偶格，故因子为 $1$。由此可换成给定代表。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=247#L239)

### L249 PeriodMap.thetaShift_thetaCoord

先把通常扭平移写成归一化平移乘相应规范乘子。连续两次归一化平移由合成公式得到以 $F(\beta_1)\operatorname{periodPoint}(y)$ 和 $t$ 提升配对的相位，它就是所定义的 bicharacter。合并后的代表向量是 $y+\operatorname{ratLift}(t)$，其类为 $s+t$。再用 thetaCoord_eq_normalizedShift。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=254#L249)

### L258 PeriodMap.exists_thetaCoord_sign_smul

整数单位只有 $1,-1$。$1$ 情形取 $\varepsilon=1$。$-1$ 情形，将原一维生成元与 $z\mapsto-z$ 复合；用规范乘子的公式及格变换律，它仍在同一 theta 线，因此等于原生成元乘某个 $\varepsilon$。对各坐标，把 $-t$ 的代表改成原代表的负数。展开两归一化平移并用双线性，得到同一 $\varepsilon$ 对所有 $t,z$ 都成立。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=263#L258)

### L267 PeriodMap.valuation_multiplier_mul_bicharacter

$u$、$t$ 的提升及 $F(\beta_1)u$ 都在 $T$ 上格。乘 $|T|$ 后均落入周期格。由 exp_riemannForm_pow_eq_one，这些向量给出的规范乘子和配对相位是单位根。域的乘法赋值在单位根上为 $1$，故乘积赋值为 $1$。 [Riemann 形式指数的有限阶](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean#l179-isappellhumbertexp_riemannform_pow_eq_one) · [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=271#L267)

### L276 PeriodMap.hasGoodReduction_trivial

Appell–Humbert 条件与正性来自周期映射，规范乘子平方为 $1$，因为 $\beta_1$ 保持周期格且格相位整。对偶相对周期格的商被某个非零自然数杀死，该数在平凡赋值下为 $1$；$r>1$ 及其赋值为 $1$ 由 PEL 的次数条件。
 
平凡赋值下，大小在非零取值处为 $1$，在零处为 $0$。非零 theta 函数在扭点上必有非零值，由 eq_zero_of_torsionPoints，因此其上确界范数为 $1$；零函数范数为零。两个非零整函数的积非零（eq_zero_of_entire_mul_eq_zero），所以对两个因子均非零的情形乘性成立；任一为零时由 sizeAt_mul 也成立。由此得到 HasGoodReduction。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=284#L276)

### L286 PeriodMap.thetaNorm_thetaCoord

沿第 $i$ 个提升平移零坐标，thetaShift_thetaCoord 给第 $i$ 坐标乘一个规范及特征因子，其赋值为 $1$。另一方面对偶格平移保持 theta 范数，由 thetaNorm_thetaShift。合并两式得第 $i$ 个与零坐标的范数相同。 [theta 范数的平移不变性](/proof/notes?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean#l113-isampletypethetanorm_thetashift) · [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=290#L286)

### L292 PeriodMap.formSpan_eq_normBall

先证次数一：每个坐标与指定坐标同范数，且属于 theta 空间，所以整系数张成包含于相应范数球。反向用 mem_of_mem_normBall，只须该张成含有指定坐标的所有对偶格平移。对偶格是 $T$ 上格，故这些平移由 thetaShift_thetaCoord 是某坐标乘标量；标量赋值为 $1$，可在赋值整数环内乘。于是该球恰等于坐标张成。对 $r^j$ 次幂，应用 normBall_pow_pow；其对偶阶条件来自 $r$ 扭子群包含于拉格朗日及 nsmul_mem_latticeOver，而在拉格朗日上格的变换式由 L225 给出。所得范数球等于次数 $r^j$ 的坐标积张成。 [范数球的生成判据](/proof/notes?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean#l160-hasgoodreductionmem_of_mem_normball) · [范数球的幂](/proof/notes?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean#l190-hasgoodreductionnormball_pow_pow) · [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=301#L292)

### L305 PeriodMap.thetaCoord_vector_ne_zero

由 exists_apply_ne_zero，在 $z$ 处存在一个度 $r$、与周期数据相容的 theta 函数取值非零。用平凡赋值下的 exists_eq_smul_normBall 将它写成范数球中函数的标量倍，参考函数可取非零的 $\theta_0^r$。由 formSpan_eq_normBall，球中函数由次数 $r$ 的坐标积张成。若所有 $\theta_t(z)=0$，这些正次数积在 $z$ 都为零，所有线性组合及其标量倍也为零，与选取的函数矛盾。 [给定点存在非零 theta 取值](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FSigmaFunction.lean#l24-isappellhumbertexists_apply_ne_zero) · [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean&view=source&end=312#L305)
