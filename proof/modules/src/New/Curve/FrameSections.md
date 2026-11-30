# 用紧框架构造有限 theta 数据

紧框架把多变量的 Hermitian 型分成曲线上一变量 Hermitian 型的和。因此曲线截面的乘积有标准 theta 的变换律，可由有限 Weil 向量实现。下面还比较了这种实现的 Taylor 系数和整性。

### L22 Space.taylor_line_eq_subst_jetSeries

设符号全正，$f$ 在有限 Weil 部分内。沿直线 $z=a u v$，把整个 theta 函数写成实真空乘指数核的积分。将指数按 $u$ 展开，其系数为相应线性形式的幂除以阶乘。在任意固定半径的 $u$ 范围，指数增长乘实真空仍由可积函数控制，因此可逐项积分。jet 对线性代入的公式将同一积分识别为对 $T_a f$ 作代入 $z_i=v_i u$ 后的系数。所以两个一变量 Taylor 级数相等。[Lean 源码 · 高斯控制、交换求和以及线性代入](/?file=src%2FNew%2FCurve%2FFrameSections.lean&view=source&end=38#L20)

### L42 Space.eq_zero_of_jetSeries_eq_zero

若 $a\ne0$ 且 $T_a f=0$，L22 说明沿每个方向的整函数 Taylor 级数都为零。由整函数的唯一性，沿该直线在 $u=a^{-1}$ 也为零，故整个 theta 函数在每个方向的对应点为零。在实向量处，整个 theta 的值是非零高斯因子归一化后的 $f$ 值。实向量取值可检测有限 Weil 数据，因此 $f=0$。[Lean 源码 · 整函数唯一性及实取值的单射](/?file=src%2FNew%2FCurve%2FFrameSections.lean&view=source&end=46#L42)

### L51 Space.jetSeries_eq_prod

设 $\Theta_f(cz)=\prod_i G_i(\mu_{c,i}\cdot z)$，其中 $G_i$ 整。在 $z=0$，得 $\theta(f)=\prod_iG_i(0)$。比较任意齐次次数的多变量 Taylor 部分，可令 $z=u v$，阅读一变量 $u$ 的同阶系数。由 L22 得左边的系数，右边由一变量 Taylor 级数的乘法和线性代入得到。对所有 $v$ 相等意味着这一阶的两个齐次多项式相等。逐阶得到

$$
T_c f=\prod_i\bigl(\operatorname{Taylor}_0 G_i\bigr)(\mu_{c,i}\cdot z).
$$

[Lean 源码 · 用齐次多项式逐点比较级数](/?file=src%2FNew%2FCurve%2FFrameSections.lean&view=source&end=67#L48)

### L72 Parameters.latticeModule_cmCurve

曲线及 $\Omega_0$ 从同一个缩放理想存在定理中选出。取其等式的分量，得该曲线的格模为 $\Omega_0\mathcal O_K$。[Lean 源码 · 取得格模等式](/?file=src%2FNew%2FCurve%2FFrameSections.lean&view=source&end=73#L72)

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

对标准格中的有理平移，框架内积落在基域整数环；乘周期 $a$ 后相应移量属于曲线格。曲线截面的平移乘子按次数相乘，且其 Riemann 形式由上一段的等式相加。因此乘积满足标准 theta 的变换律。整个 theta 的实现定理给有限向量 $F$，并给它关于模数 $\delta$ 的有限真空展开。[Lean 源码 · 检查格平移和乘子并实现为 Weil 向量](/?file=src%2FNew%2FCurve%2FFrameSections.lean&view=source&end=117#L109)

施加有理 Heisenberg 平移后，每个曲线因子变为相应的归一化平移函数 $G_{i,k}$，L51 给其值与 Taylor 乘积公式。任意有限点都可用保持局部常值的有理点近似；清掉有理近似的分母后，曲线移量满足格条件。对每个因子的原点取值应用曲线平移的局部整性界，乘积仍整，故 $F$ 的有限取值在每个 $p$ 进嵌入下范数至多一。[Lean 源码 · 有理点近似、曲线值整性及 Taylor 比较](/?file=src%2FNew%2FCurve%2FFrameSections.lean&view=source&end=126#L118)

[Lean 源码](/?file=src%2FNew%2FCurve%2FFrameSections.lean&view=source&end=126#L89)
