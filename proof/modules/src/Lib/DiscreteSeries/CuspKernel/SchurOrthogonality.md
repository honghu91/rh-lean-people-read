# 从系数构造离散系列模与 Schur 正交

设 $G=U(\operatorname{diag}\varepsilon)$，$K$ 为其紧酉子群。写 $\psi=\psi_\lambda$、$\Lambda$ 为最低 $K$ 型权、$c_\Lambda=\int_K|m_\Lambda|^2$。右平移记为 $(R(x)f)(g)=f(gx)$。 [系数与权的定义](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l112-hcparamdscoeff)

### L22 HCParam.DsModule

在群上光滑函数的右导数模中，取包含 $\psi$ 且在所有复化右导数下保持的最小子空间，记为 $D_\lambda$。等价地，它由对 $\psi$ 作有限次 Lie 代数作用所得的函数线性生成。 [Lean 源码 · 由一个光滑函数生成模](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean&view=source&end=22#L20)

### L26 HCParam.dsAction

将群上光滑函数的复化右导数限制到 $D_\lambda$，给出这个生成模上的 $\mathfrak{gl}_N(\mathbb C)$ 作用。 [群上的右导数作用](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean#l77-rightderiv) · [Lean 源码 · 作用限制到生成的子模](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean&view=source&end=26#L24)

### L29 HCParam.dsGenerator

$D_\lambda$ 的生成元是系数 $\psi$ 本身，对应于不施加任何 Lie 代数作用的项。 [Lean 源码 · 将生成函数放入子模](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean&view=source&end=29#L28)

### L35 isKHighest_dsGenerator

由反参数和取逆的公式，$\psi_\lambda(g)=\psi_{-\lambda}(g^{-1})$。右边在每个 $g$ 附近经矩阵逆得到复解析延拓。考察 $g\mapsto gb$，其中 $b$ 在单位元附近、同号分块且按 $-l$ 三角。令 $a$ 是 $g^{-1}$ 的分块部分。$(gb)^{-1}=b^{-1}g^{-1}$ 的分块部分是 $b^{-1}a$，剩余因子仍为 $a^{-1}g^{-1}$。于是 Flensted–Jensen 积分中只有分子的 $m_{-\Lambda}(b^{-1}ak)$ 改变。用反权公式将它写成 $m_\Lambda(k^{-1}a^{-1}b)$，再用三角变换律提出 $\operatorname{diagChar}_\Lambda(b)$。 [反参数和取逆](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiBasic.lean#l38-dscoeff_inv) · [Lean 源码 · 从取逆后的分块表达式提出三角字符](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean&view=source&end=43#L34)

沿 $b=I+tE_{ij}$ 求导。对角方向给 $\Lambda_i\psi$，允许的非对角方向因对角字符恒为 $1$ 而给零。群上的右导数等于该解析延拓在对应矩阵方向的导数，故生成元满足权 $\Lambda$ 的 $K$ 最高向量条件。 [三角字符的微分](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean#l21-fderiv_eq_of_borel_equivariant) · [Lean 源码 · 对矩阵单位验证两个条件](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean&view=source&end=43#L35)

### L46 norm_dsCoeff_le_one

对系数的行列式衰减界取指数 $c=0$，这样只需零间隙条件，且系数的平方模至多 $1$。取非负平方根得结论。 [行列式衰减界](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiDecay.lean#l20-norm_dscoeff_sq_mul_det_pow_le_one) · [Lean 源码 · 将指数取零](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean&view=source&end=47#L45)

### L55 integral_mul_dsCoeff_translate

设 $w$ 可积，并满足 $\int_K\overline{m_\Lambda(k)}w(k^{-1}g)\,dk=c_\Lambda w(g)$。将该平均代入 $c_\Lambda\int w(g)\psi(xga)\,dg$。系数有界而 $m_\Lambda$ 在紧群可积，所以可交换积分。在外层用 Haar 左移 $g=ky$，得到

$$
\int_G w(y)\left(\int_K\overline{m_\Lambda(k)}\psi(xkya)\,dk\right)\,dy
=c_\Lambda\psi(x)\int_G w(y)\psi(ya)\,dy .
$$

第二步是最低 $K$ 型投影公式。除以正的 $c_\Lambda$ 即得平移分离。 [最低 K 型的投影公式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FKTypeProjection.lean#l21-integral_conj_weightminors_mul_dscoeff) · [Lean 源码 · 展开卷积并使用投影公式](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean&view=source&end=62#L52)

### L66 exists_smear_dsCoeffSmooth_eq

取在 $I$ 附近取一的实光滑截断 $\chi$，设 $\beta(y)=\chi(yy^*)^2\psi(y)$。因为 $\|yy^*\|=\|y\|^2$，$\beta$ 光滑且紧支撑。权 $w(g)=\beta(g^{-1})$ 的截断因子在 $g\mapsto k^{-1}g$ 下保持，因为 $k$ 标准酉。于是最低 $K$ 型的投影公式把 $\int_K\overline{m_\Lambda(k)}w(k^{-1}g)$ 化为 $c_\Lambda w(g)$。上一条给

$$
\int \beta(y^{-1})\psi(gy)\,dy
=\psi(g)\int \chi(y^{-1}(y^{-1})^*)^2|\psi(y)|^2\,dy .
$$

右边的标量严格正，因为被积函数非负连续，且在单位元取正值。故 $\psi$ 本身可写成这种以紧支撑光滑函数作卷积的形式。 [Lean 源码 · 选光滑截断并得到生成元的卷积表示](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean&view=source&end=79#L64)

对任意这种卷积，右导数可通过 Haar 换元移到光滑截断上，所得仍是紧支撑光滑函数。因此所有这类卷积的像构成在右导数下保持的子空间，且包含 $\psi$。由生成模的最小性，每个 $D_\lambda$ 元素都有这种表示。 [右导数移到光滑截断](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBumpConvolution.lean#l63-rightderiv_smear) · [Lean 源码 · 用卷积像的稳定性应用生成条件](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean&view=source&end=75#L71)

### L85 HCParam.HasLargeGap.exists_decay_bound

将 $f$ 写成 $\int\beta(y^{-1})\psi(gy)\,dy$。因为 $\|g\|\le\|gy\|\|y^{-1}\|$，且符号酉元满足 $\|y^{-1}\|=\|y\|$，系数的衰减界给

$$
|\psi(gy)|\le\|y\|^c(2/\|g\|)^c .
$$

对 $\beta$ 的紧支撑积分，常数可取 $\int|\beta(y^{-1})|\|y\|^c\,dy<\infty$。 [系数的范数衰减](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiDecay.lean#l52-norm_dscoeff_le_pow) · [Lean 源码 · 用次乘性分离 $g$ 与积分变量](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean&view=source&end=90#L83)

### L92 HCParam.HasLargeGap.integrable_norm_pow_smul

设 $C\le A+1$，取衰减指数 $c=C+8N^2+1$。对 $N\ge1$，它至多 $500N^3+A$。将上条乘 $\|g\|^C$，剩下常数乘 $(2/\|g\|)^{8N^2+1}$，由酉群的体积衰减积分界可积。因此 $f(g)\|g\|^C$ 可积。 [Lean 源码 · 给增长权留下可积的衰减指数](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean&view=source&end=96#L92)

### L98 HCParam.HasLargeGap.memLp

在加权可积性中取 $C=0$ 得 $f\in L^1$，在衰减界取 $c=0$ 得 $f$ 有界。因此 $|f|^2\le\|f\|_\infty|f|$ 可积，给 $f\in L^2$。 [Lean 源码 · 用有界性与一次可积性得到平方可积](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean&view=source&end=100#L98)

### L104 formalDegree_pos

$|\psi|^2$ 连续、非负且可积，在群单位元取 $1$。含单位元的小开集有正 Haar 测度，因此其积分严格正。形式维数为积分的倒数，也严格正。 [Lean 源码 · 从单位元的非零值取得正积分](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean&view=source&end=106#L102)

### L110 HCParam.HasLargeGap.integrable_norm_pow_smul_dsKernel

反参数仍满足同一间隙，且 $\psi_{-\lambda}=\overline{\psi_\lambda}$。对反参数的生成元用加权可积性，再乘形式维数，得到 $\|g\|^C e_\lambda(g)$ 可积。 [Lean 源码 · 把共轭系数识别为反参数系数](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean&view=source&end=112#L108)

### L116 dsCoeff_schur_orthogonality

取 $w(y)=\psi(y^{-1})=\overline{\psi(y)}$。对 $\psi(y^{-1}k)$ 使用最低 $K$ 型投影可见 $w$ 满足平移分离的前提，且可积。于是

$$
\int \psi(xya)\overline{\psi(y)}\,dy
=\psi(x)\int \psi(ya)\overline{\psi(y)}\,dy .
$$

在第二个积分先作 $z=ya$ 的右 Haar 换元，再对 $z$ 取逆，得到 $\int\psi(ay)\overline{\psi(y)}\,dy$。再用平移分离，等于 $\psi(a)\int|\psi|^2$。乘形式维数后即为 $\psi(x)\psi(a)$。 [Lean 源码 · 用取逆、平移和最低 K 型投影得到乘积公式](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean&view=source&end=122#L114)

### L126 HCParam.HasLargeGap.toL2

每个 $f\in D_\lambda$ 平方可积，取其 $L^2$ 等价类，再乘 $\sqrt{\deg_\lambda}$。等价类映射保线性，故得到 $\iota:D_\lambda\to L^2(G)$。 [Lean 源码 · 取函数类并按形式维数归一化](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean&view=source&end=126#L124)

### L133 HCParam.HasLargeGap.toL2_spec

按 $\iota$ 的定义计算 $L^2$ 内积，直接有

$$
\langle\iota y,R(x)\iota z\rangle
=\deg_\lambda\int z(gx)\overline{y(g)}\,dg .
$$

若 $y(g)=\int\beta(t^{-1})\psi(gt)\,dt$，相应的 $L^2$ 右平移向量为 $\int\beta(t^{-1})R(gt)\iota\psi\,dt$。以稠密的简单函数测试两边，用 $\psi$ 的有界性和 $\beta$ 的紧支撑交换积分，可验证这个 $L^2$ 等式。 [Lean 源码 · 用简单函数验证卷积与右平移的向量等式](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean&view=source&end=145#L128)

对该向量积分与 $\iota\psi$ 配对。Schur 正交给 $\langle\iota\psi,R(gt)\iota\psi\rangle=\psi(gt)$，于是 $\langle\iota\psi,R(g)\iota y\rangle=y(g)$。最后沿 $\exp(tY)$ 求右平移的导数。把卷积写成对紧支撑光滑 $\beta$ 的积分，可将导数传给 $\beta$，这与函数模里的右导数移入卷积公式相同。因此 $\iota$ 将 Lie 代数作用送到 $L^2$ 右平移的导出作用。 [卷积的曲线导数](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBumpConvolution.lean#l43-hasderivat_smear) · [Lean 源码 · 由乘积公式取值得到再生性质并验证导出作用](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean&view=source&end=151#L146)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean&view=source&end=151#L133)

### L155 HCParam.HasLargeGap.离散系列模的范数实例

用 $\iota$ 从 $L^2$ 拉回范数。如果两个向量的 $L^2$ 像相等，它们与每个右平移再取生成元配对相同。再生公式推出它们在每个点取值相同，所以原向量相等。因 $\iota$ 单射，拉回确为范数。 [Lean 源码 · 由再生公式证明嵌入的单射性](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean&view=source&end=156#L155)

### L158 HCParam.HasLargeGap.离散系列模的内积实例

以 $\langle y,z\rangle=\langle\iota y,\iota z\rangle_{L^2}$ 定义内积。它从 $L^2$ 继承共轭对称、线性与正定性，并诱导上一条的范数。 [Lean 源码 · 通过线性嵌入拉回内积](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean&view=source#L158)

### L164 isUnitaryCasimirGe_dsAction

因 $\iota$ 将作用送到酉右平移的导数，Lie 代数作用满足相应的符号伴随等式。Casimir 与全 Lie 代数作用交换，且生成元已经是特征值 $\|\lambda\|^2-\|\rho\|^2$ 的特征向量，所以在整个生成模上等于该标量，满足所需二次型下界。 [生成元的 Casimir 方程](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FCasimirOnPsi.lean#l21-casimir_dscoeffsmooth) · [Lean 源码 · 传递不变内积与 Casimir 等式](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean&view=source&end=170#L162)

在单位元处对生成元使用再生公式，得 $\|\iota\psi\|^2=\psi(1)=1$。再对 $\langle\iota\psi,R(g)\iota y\rangle=y(g)$ 用 Cauchy–Schwarz 和右平移的酉性，得到 $|y(g)|\le\|y\|$。 [Lean 源码 · 单位元值给单位范数，内积界给逐点估计](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean&view=source&end=170#L166)
