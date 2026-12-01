# 用紧框架构造有限 theta 数据

紧框架把多变量的 Hermitian 型分成曲线上一变量 Hermitian 型的和。因此曲线截面的乘积有标准 theta 的变换律，可由有限 Weil 向量实现。下面还比较了这种实现的 Taylor 系数和整性。

### L22 Space.taylor_line_eq_subst_jetSeries

设符号全正且 $f$ 在有限 Weil 部分。沿直线 $z=a u v$，把整 theta 函数写成实真空、实截面上的 $f$ 和指数核的乘积积分。按 $u$ 展开指数，系数是相应线性形式的幂除以阶乘。对 $u$ 的任意固定有界圆盘，指数级数的绝对和由指数增长界控制。有限部分的向量在实方向带高斯因子，实截面值有界。指数界乘高斯真空后仍可积，允许逐项积分。jet 的线性代入公式把这些积分识别为 $T_a f$ 在 $z_i=v_i u$ 下的系数。因此两个一变量 Taylor 级数相等。 [整 theta 的积分公式](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FEntireTheta.lean#l28-spaceentiretheta_eq_integral) · [jet 级数的线性代入](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FJetChainRule.lean#l40-jet_subst_linearseries) · [Lean 源码 · 高斯控制、交换求和以及线性代入](/?file=src%2FNew%2FCurve%2FFrameSections.lean&view=source&end=38#L20)

### L42 Space.eq_zero_of_jetSeries_eq_zero

若 $a\ne0$ 且 $T_a f=0$，沿每个方向的整函数的 Taylor 级数都为零。由整函数的唯一性，沿该直线在 $u=a^{-1}$ 也为零。这给出整 theta 函数在所有实向量上的零值。实向量上的整 theta 值由 $f$ 的实截面值除以非零高斯因子得到。实截面取值能检测 Weil 向量，故 $f=0$。 [沿直线的 Taylor 公式](/proof/notes?file=src%2FNew%2FCurve%2FFrameSections.lean#l22-spacetaylor_line_eq_subst_jetseries) · [实截面取值的单射性](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FEntireTheta.lean#l22-spaceeq_zero_of_realvec) · [Lean 源码 · 整函数唯一性及实取值的单射](/?file=src%2FNew%2FCurve%2FFrameSections.lean&view=source&end=46#L42)

### L51 Space.jetSeries_eq_prod

设 $\Theta_f(cz)=\prod_i G_i(\mu_{c,i}\cdot z)$，其中 $G_i$ 整。在 $z=0$，得 $\theta(f)=\prod_iG_i(0)$。比较任意齐次次数的多变量 Taylor 部分，可令 $z=u v$，阅读一变量 $u$ 的同阶系数。由 L22 得左边的系数，右边由一变量 Taylor 级数的乘法和线性代入得到。对所有 $v$ 相等意味着这一阶的两个齐次多项式相等。逐阶得到

$$
T_c f=\prod_i\bigl(\operatorname{Taylor}_0 G_i\bigr)(\mu_{c,i}\cdot z).
$$

[Lean 源码 · 用齐次多项式逐点比较级数](/?file=src%2FNew%2FCurve%2FFrameSections.lean&view=source&end=67#L48)

### L72 Parameters.latticeModule_cmCurve

曲线和 $\Omega_0$ 从同一个缩放理想存在定理中选出。取该定理给出的等式，得到曲线的格模为 $\Omega_0\mathcal O_K$。 [具有指定缩放理想格的曲线](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean#l198-quadfieldexists_latticemodule_eq_scaledideal) · [Lean 源码 · 取得格模等式](/?file=src%2FNew%2FCurve%2FFrameSections.lean&view=source&end=73#L72)

### L76 Parameters.omega₀_mem_cmCurve_lattice

因为 $1\in\mathcal O_K$，L72 给 $\Omega_0=\Omega_0\cdot1$ 属于该格。[Lean 源码 · 缩放理想中的元素](/?file=src%2FNew%2FCurve%2FFrameSections.lean&view=source&end=77#L75)

### L79 Parameters.norm_map_psi₀

标准有限加法角色的值为有限阶。任意到带范数域的保单位乘法映射保持此关系，所以像的模为一。[Lean 源码 · 有限阶元素的模](/?file=src%2FNew%2FCurve%2FFrameSections.lean&view=source&end=81#L79)

### L89 Parameters.exists_finitePart_of_isTightFrame

设 $\delta\bar\delta=N\ne0$，$w_i$ 是长度 $M$ 的带次数紧框架，给曲线格点 $a$，面积为 $|a|^2M\sqrt d/(2N)$。对每个框架向量及每个空间坐标 $k$，取线性形式

$$
A_{i,k}(z)=\frac{a}{\bar\delta\,\mathrm{areaScale}}
\sum_\tau\overline{\Phi_\tau(w_i)}z_{\tau,k}.
$$

将次数为 $m_i$ 的曲线单项式截面拉回 $A_{i,k}$ 后逐项相乘。紧框架的正交关系使带 $m_i$ 的秩一 Hermitian 型在求和时消去 $\tau\ne\tau'$ 的项，同位点给 $M$。结合面积等式，得到拉回型之和恰为所需标准 Hermitian 型。[Lean 源码 · 逐坐标核对紧框架与面积](/?file=src%2FNew%2FCurve%2FFrameSections.lean&view=source&end=108#L83)

对来自标准格的有理平移，框架内积属于基域整数环。相应的曲线移量在格中，因为归一化平移的格条件先乘了 $\bar\delta$，消掉线性形式的分母，剩下的整数作用保持格且 $a$ 属于格。各因子的平移乘子按次数相乘，Riemann 形式依前一段的等式相加，故乘积满足标准 theta 的变换律。由整 theta 的实现引理，得到有限向量 $F$ 和相应的模数 $\delta$ 的真空展开。 [从整 theta 实现有限 Weil 向量](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFockThetaFunctions.lean#l64-spaceexists_entiretheta_eq) · [Lean 源码 · 检查格平移和乘子并实现为 Weil 向量](/?file=src%2FNew%2FCurve%2FFrameSections.lean&view=source&end=117#L109)

有理 Heisenberg 平移把每个曲线因子变成归一化平移函数 $G_{i,k}$，用 Taylor 乘积引理读出原点值和级数。对任意有限点，取一个有理点，其有限平移在 $F$ 上作用相同。于是该点的 $F$ 值等于这些曲线原点值的乘积。清除有理点的分母，再利用 $\delta\bar\delta=N$，可见每个曲线移量是格的挠点。对各原点值应用曲线平移的局部整性界，得到 $F$ 的有限取值在每个 $p$ 进嵌入下范数至多一。 [有限平移的有理近似](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFockThetaFunctions.lean#l32-exists_finiteimage_approx) · [平移后的曲线局部高度界](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIntegralParameter.lean#l190-cmlatticenorm_translate_le_naiveheight_pow) · [Taylor 乘积公式](/proof/notes?file=src%2FNew%2FCurve%2FFrameSections.lean#l51-spacejetseries_eq_prod) · [Lean 源码 · 有理点近似、曲线值整性及 Taylor 比较](/?file=src%2FNew%2FCurve%2FFrameSections.lean&view=source&end=126#L118)

[Lean 源码](/?file=src%2FNew%2FCurve%2FFrameSections.lean&view=source&end=126#L89)
