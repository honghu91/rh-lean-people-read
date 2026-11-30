# 生成有限 Weil 数据的 CM theta 截面及其共轭

### L15 Parameters.bigOmega_pos

$\Omega$ 的定义由正的根判别式、正的 $\pi$ 和实指数的正值组成，因此它严格为正。[Lean 源码 · 正性](/?file=src%2FNew%2FCurve%2FConjugateGenerator.lean&view=source&end=15#L13)

### L18 Parameters.jetScale_ne_zero

导数尺度由 $\mathrm{periodFactor}$ 乘非零面积尺度、再除以非零格周期组成。真空根的模平方由正根判别式给出，Chowla–Selberg 的归一化常数非零，故两者之商 $\mathrm{periodFactor}$ 非零。因而 $\mathrm{jetScale}\ne0$。[真空根的共轭范数](/proof/notes?file=src%2FNew%2FCurve%2FPeriodDefs.lean#l19-parametersnorm_gal_vacuumroot) · [Lean 源码 · 归一化尺度非零](/?file=src%2FNew%2FCurve%2FConjugateGenerator.lean&view=source&end=20#L17)

### L26 Parameters.exists_isJetConjugate_generator

**构造生成元。** 固定 CM 曲线格 $\Omega_0\mathcal O_K$。取根单位幂的紧框架，将各带重数的向量重复，取得重数为一的框架。用每个因子次数为一的规范截面，框架存在定理给标准空间 $V$ 的有限数据 $F$。对应曲线 theta 函数的乘积中各因子在原点为一，故 $\theta(F)=1$。该定理还给有限真空展开。令展开的线性泛函为 $\theta$，右边是非零倍的真空，所以真空在 $F$ 的有限 Heisenberg 平移的张成中。真空的平移张成有限部分，且 $F$ 的平移张成对进一步平移稳定，故 $F$ 的平移生成有限部分。 [真空的有限展开公式](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FConjugateJetDefs.lean#l30-spacevacuumexpansion) · [紧框架的有限截面](/proof/notes?file=src%2FNew%2FCurve%2FFrameSections.lean#l89-parametersexists_finitepart_of_istightframe) · [Lean 源码 · 由展开和原点归一化取生成元](/?file=src%2FNew%2FCurve%2FConjugateGenerator.lean&view=source&end=45#L37)

**选统一的有限互反参数。** 对 $\sigma\in\mathrm{Gal}(\mathbb C/K)$，用 CM theta 互反律为共轭曲线取格面积公式、周期代表 $\Omega_\sigma$ 及其在共轭周期格中的正整数倍。互反律还给从有限参数集合索引的有理缩放，并给这些缩放在有限阿代尔中的聚点。将聚点嵌入 $E$ 的有限阿代尔，记为 $B_\sigma$，它可在选标准空间之前固定。在共轭曲线上用同一紧框架和上述整数倍构造 $F'$。对有理平移，两边的 theta Taylor 乘积中，每个一变量平移参数由框架坐标的迹给出。把全部这些迹放进 CM 律的同一有限参数集。由有限平移对有限数据局部常值，选靠近聚点的有理缩放，使在 $F'$ 上给出的平移与 $B_\sigma$ 的平移相同。互反律逐项比较两边，经 $\sigma$ 重排无穷位匹配线性变量。利用有理平移稠密以及两侧对有限平移局部常值，得到对所有有限平移的等式 [数域对角像在有限阿代尔向量中的稠密性](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFockThetaFunctions.lean#l25-denserange_finiteimage) · [有限 Heisenberg 平移的局部常值性](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean#l36-spaceislocallyconstant_rho_finvec)

$$
\sigma T_{\mathrm{per}}(\rho(x)F)
=T_t(\rho(B_\sigma x)F')
\quad\text{（重排无穷位）}.
$$

新尺度 $t=\sigma(\mathrm{periodFactor})\,\mathrm{areaScale}/\Omega_\sigma$，由真空根的模、共轭格面积和 Chowla–Selberg 关系得 $|t|^2=\Omega^{-1}$。[CM 平移公式及阿代尔聚点](/proof/notes?file=src%2FLib%2FCM%2FFormalGroup%2FFormalHeight.lean#l38-cmlatticecomplex_multiplication_theta) · [Lean 源码 · 同时匹配有限迹参数和 Taylor 变量](/?file=src%2FNew%2FCurve%2FConjugateGenerator.lean&view=source&end=82#L51)

**得到整且共轭有界的缩放真空。** 用原点归一化和真空展开选使平移后的 $F$ 的 theta 值非零的一项。将展开的泛函取为与相应平移真空的内积，除掉展开的共同整数倍数。真空的自配对公式给出系数为零或单位模的有限 Heisenberg 相位，右侧得到非零的 $c$ 乘真空，故 $c\,\mathrm{vac}$ 是 $F$ 的有限个平移的线性组合。每个 $p$ 进嵌入下，框架截面取值整且相位的模为一，得到 $c\,\mathrm{vac}$ 的取值整。再由曲线参数在各 $p$ 进嵌入下的整性取一个代数多项式，曲线的共轭参数落在该多项式的有限根集中。各曲线上规范 theta 平移的值的模有紧值域，可从有限多个曲线统一取界。取 Taylor 等式的常数项，将 $F$ 的平移在 $\sigma$ 下的共轭化为共轭曲线 theta 值的乘积。每个标准空间的因子数为 $N_1^2 n$，展开项数为 $N_1^{2fn}$，其中 $f$ 为无穷位数且 $f\le N_1$。相位取共轭后仍为单位模。由 $\log N_1\le N_1$，有限和与逐因子界合并给 $\exp(CN_1^2 n)$ 的真空值上界，$C$ 可独立于 $s$、秩及标准空间选取。 [真空在 Heisenberg 平移下的矩阵系数](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l203-spacedatainner_rho_of_vacelem) · [有限相位在各嵌入下模为一](/proof/notes?file=src%2FNew%2FCurve%2FFrameSections.lean#l79-parametersnorm_map_psi%E2%82%80) · [由各素数处的整性得到代数性](/proof/notes?file=src%2FLib%2FCM%2FGenus%2FQuadraticZeta.lean#l17-isalgebraic_of_padic) · [theta 平移的范数值域紧](/proof/notes?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean#l75-isappellhumbertiscompact_range_norm_thetashift) · [Lean 源码 · 选择非零真空缩放](/?file=src%2FNew%2FCurve%2FConjugateGenerator.lean&view=source&end=50#L32) · [Lean 源码 · 用共轭平移的紧界及有限和](/?file=src%2FNew%2FCurve%2FConjugateGenerator.lean&view=source&end=85#L56)

[Lean 源码](/?file=src%2FNew%2FCurve%2FConjugateGenerator.lean&view=source&end=85#L26)
