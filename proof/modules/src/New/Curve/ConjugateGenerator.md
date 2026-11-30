# 生成有限 Weil 数据的 CM theta 截面及其共轭

### L15 Parameters.bigOmega_pos

$\Omega$ 的定义由正的根判别式、正的 $\pi$ 和实指数的正值组成，因此它严格为正。[Lean 源码 · 正性](/?file=src%2FNew%2FCurve%2FConjugateGenerator.lean&view=source&end=15#L13)

### L18 Parameters.jetScale_ne_zero

导数尺度由 $\mathrm{periodFactor}$ 乘非零面积尺度、再除以非零格周期组成。真空根的模平方由正根判别式给出，Chowla–Selberg 的归一化常数非零，故两者之商 $\mathrm{periodFactor}$ 非零。因而 $\mathrm{jetScale}\ne0$。[真空根的共轭范数](/proof/notes?file=src%2FNew%2FCurve%2FPeriodDefs.lean#l19-parametersnorm_gal_vacuumroot) · [Lean 源码 · 归一化尺度非零](/?file=src%2FNew%2FCurve%2FConjugateGenerator.lean&view=source&end=20#L17)

### L26 Parameters.exists_isJetConjugate_generator

**构造生成元。** 固定 CM 曲线格 $\Omega_0\mathcal O_K$。取根单位幂给的紧框架，必要时重复向量以使每个截面次数为一。框架 theta 截面的存在定理给标准空间 $V$ 的有限数据 $F$，对应曲线 theta 函数的乘积，各因子在原点归一为一。所以 $\theta(F)=1$。它还有有限真空展开。将展开里的测试泛函取为 $\theta$，右边是非零倍的真空，故真空属于 $F$ 的有限 Heisenberg 平移的张成空间。真空的平移生成有限部分，所以 $F$ 的平移也生成它。[紧框架的有限截面](/proof/notes?file=src%2FNew%2FCurve%2FFrameSections.lean#l89-parametersexists_finitepart_of_istightframe) · [Lean 源码 · 由展开和原点归一化取生成元](/?file=src%2FNew%2FCurve%2FConjugateGenerator.lean&view=source&end=45#L37)

**选统一的有限互反参数。** 对 $\sigma\in\mathrm{Gal}(\mathbb C/K)$，CM theta 互反律给共轭曲线的格面积和一个周期代表 $\Omega_\sigma$。它也对每个有限相位参数集给有理缩放，且这些缩放作为集合增大时在有限阿代尔中有聚点。将该聚点嵌入 $E$ 的有限阿代尔，记为 $B_\sigma$。在共轭曲线使用同一紧框架及格周期的整倍数，构造 $F'$. 先对有理平移写出两个 theta Taylor 乘积。其一变量相位是框架坐标的迹，将这些迹同时列入 CM 律的有限参数集。在这个集上共轭因子逐一等于共轭曲线的平移，且有限数据局部常值，故可选接近聚点的有理缩放而与 $B_\sigma$ 给出相同的有限向量。比较线性变量时按 $\sigma$ 重排无穷位。Taylor 等式由稠密的有理平移延拓到所有有限平移，得到

$$
\sigma T_{\mathrm{per}}(\rho(x)F)
=T_t(\rho(B_\sigma x)F')
\quad\text{（重排无穷位）}.
$$

新尺度 $t=\sigma(\mathrm{periodFactor})\,\mathrm{areaScale}/\Omega_\sigma$，由真空根的模、共轭格面积和 Chowla–Selberg 关系得 $|t|^2=\Omega^{-1}$。[CM 平移公式及阿代尔聚点](/proof/notes?file=src%2FLib%2FCM%2FFormalGroup%2FFormalHeight.lean#l38-cmlatticecomplex_multiplication_theta) · [Lean 源码 · 同时匹配有限迹参数和 Taylor 变量](/?file=src%2FNew%2FCurve%2FConjugateGenerator.lean&view=source&end=82#L51)

**得到可整化且共轭有界的真空。** 用真空展开的内积正交性，选一个平移后 theta 值非零的真空项，并在展开中用与这个平移真空配对的泛函。由有限真空的自配对公式，得到某个非零 $c$，使 $c\,\mathrm{vac}$ 写成 $F$ 的有限平移和，系数为整倍数及单位模相位。框架截面取值在每个有限嵌入下整，故这给 $c\,\mathrm{vac}$ 的整性。另一方面，相关规范化曲线系数是代数数，共轭取值落在有限个曲线参数上；各曲线的规范化 theta 平移范数有紧值域。共轭乘积中逐因子的界与有限展开的项数一起给 $\exp(CN_1^2 n)$ 的真空值界，$C$ 可独立于标准空间的秩及 $s$ 取定。[Lean 源码 · 选择非零真空缩放](/?file=src%2FNew%2FCurve%2FConjugateGenerator.lean&view=source&end=50#L32) · [Lean 源码 · 用共轭平移的紧界及有限和](/?file=src%2FNew%2FCurve%2FConjugateGenerator.lean&view=source&end=85#L56)

[Lean 源码](/?file=src%2FNew%2FCurve%2FConjugateGenerator.lean&view=source&end=85#L26)
