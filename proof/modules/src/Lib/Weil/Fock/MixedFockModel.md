# 加权 Fock 矩、密度与混合模型的衰减

记 $\mu$ 为归一化 Lebesgue 测度，$\|y\|_\infty$ 为最大范数，$e(y)=e^{-|y|^2/2}$ 为 Gaussian 真空，$U(y)$ 为实 Heisenberg 位移。写 $v_P(y)=P(\zeta(y))e(y)$。 [数学证明 · 多项式向量的构造](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean#l77-polyvector)

### L23 weightedNorm

对非负整数 $N$，定义第 $N$ 阶加权矩

$$
M_N(v)=\int(1+\|y\|_\infty)^N|v(y)|\,d\mu(y)\in[0,\infty].
$$

一般模型向量只保证零阶矩有限。 [Lean 源码 · 定义带权的非负积分](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=23#L21)

### L25 weightedNorm_zero

取 $N=0$，权重恒为 $1$，所以 $M_0(v)=\|v\|_{L^1}$，视为扩展非负实数。 [Lean 源码 · 识别零阶矩与模型范数](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=26#L25)

### L28 weightedNorm_smul

$|cv(y)|=|c|\,|v(y)|$，将固定非负因子移出下积分得 $M_N(cv)=|c|M_N(v)$。公式也适用于 $c=0$，此时两边为零。 [Lean 源码 · 把标量的模移出带权积分](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=29#L28)

### L31 weightedNorm_eq

因 $1+\|y\|_\infty$ 和 $|v(y)|$ 都是有限非负实数，可以先在实数中形成乘积 $(1+\|y\|_\infty)^N |v(y)|$，再嵌入 $[0,\infty]$ 取下积分。 [Lean 源码 · 将扩展非负数的乘积化为实数乘积](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=32#L31)

### L34 weightedNorm_realHeisOp_le

Heisenberg 因子的模为 $1$，所以 $|U(y)v(x)|=|v(x-y)|$。置 $w=x-y$，由平移不变性和 $1+\|w+y\|_\infty\le(1+\|w\|_\infty)(1+\|y\|_\infty)$，得到 $M_N(U(y)v)\le(1+\|y\|_\infty)^N M_N(v)$。 [Lean 源码 · 将位移移到权重并由三角不等式分离](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=37#L34)

### L40 IsRapidDatum

称 $v$ 具有快速衰减数据性质，若每个非负整数 $N$ 的矩 $M_N(v)$ 都有限。 [Lean 源码 · 以所有加权矩有限定义快速衰减数据](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=40#L39)

### L44 norm_le_weightedNorm

设连续线性泛函 $\ell$ 满足 $|\ell(U(z)e)|\le S(1+\|z\|_\infty)^N$。重建公式给出 $\ell(v)=\int v(z)\ell(U(z)e)\,d\mu(z)$。用积分的三角不等式并代入增长界，得 $|\ell(v)|\le S M_N(v)$。 [数学证明 · 连续线性映射与真空重建积分](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l203-heisenbergisvacuummap_eq_integral) · [Lean 源码 · 用真空位移上的增长界控制任意向量](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=47#L44)

### L49 weightedNorm_polyVector_ne_top

多项式界给出 $|P(\zeta(y))|\le C e^{k\|y\|_\infty}$，因为实 Fock 坐标变换保最大范数。由 $1+r\le e^r$，带权函数至多为 $C e^{(N+k)\|y\|_\infty}e(y)$，可被积分。故 $v_P$ 的每个矩有限。 [数学证明 · 多项式的指数增长界](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean#l64-exists_norm_eval_le_exp) · [Lean 源码 · 用 Gaussian 吸收多项式增长与权重](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=53#L49)

### L55 isRapidDatum_vacVector

真空对应常数多项式 $1$。将 L49 应用于 $1$，得 $M_N(e)$ 对每个 $N$ 都有限。 [Lean 源码 · 用常数多项式的矩控制真空](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=56#L55)

### L60 weightedNorm_integral_le

设 $F(t)$ 取值于 Fock 空间，测度 $\nu$ 为 σ 有限。若 $F$ Bochner 可积，由连续点值有 $(\int F\,d\nu)(y)=\int F(t)(y)\,d\nu(t)$。用积分三角不等式，乘 $(1+\|y\|_\infty)^N$，再用 Tonelli 交换非负积分，得到

$$
M_N\!\left(\int F\,d\nu\right)\le\int M_N(F(t))\,d\nu(t).
$$

联合几乎处处可测性来自连续点值和 $F$ 的几乎处处强可测性。若 $F$ 不可积，Lean 约定积分为零，不等式也成立。 [Lean 源码 · 将非负矩估计与 Bochner 积分交换](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=65#L58)

### L67 isRapidDatum_integral

设 $F$ 几乎处处强可测，且 $\int M_N(F(t))\,d\nu(t)$ 对每个 $N$ 有限。$N=0$ 给出范数可积，所以 $F$ 本身 Bochner 可积。对每个 $N$ 再用 L60，得到积分向量的所有矩有限。 [Lean 源码 · 先证明向量可积，再控制各阶矩](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=69#L67)

### L74 lintegral_weightedNorm_smul_le

若 $M_{N'}(F(y))\le C(1+\|y\|_\infty)^N$，L28 给出 $M_{N'}(v(y)F(y))=|v(y)|M_{N'}(F(y))$。积分并将 $C$ 提出，得 $\int M_{N'}(v(y)F(y))\,d\mu(y)\le C M_N(v)$。 [Lean 源码 · 按点移出系数并使用加权增长假设](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=78#L71)

### L82 pow_mul_realVac_le

设 $s,t\ge0$ 且 $s\le(1+\|u\|_\infty)t$。令 $r=\|u\|_\infty$。有

$$
s^N e^{-|u|^2/2}
\le t^N e^{Nr-r^2/2}
\le t^N e^{N^2}.
$$

第一个不等式用 $1+r\le e^r$ 和 $r^2\le |u|^2$。第二个来自对 $Nr-r^2/2$ 配方。 [Lean 源码 · 将幂权变成线性指数，再由 Gaussian 吸收](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=85#L80)

### L89 exists_tendsto_weightedNorm

设 $M_N(v)$ 对每个 $N$ 有限。在真空重建的核

$$
K(y,w)=e(y)e(w)\exp(\zeta(y)^*\zeta(w))
$$

中将指数换成前 $n$ 项 Taylor 和，积分系数 $v(y)$ 后得到 $v_{P_n}(w)$。具体地，展开内积的 $k$ 次幂为指标词 $p=(p_1,\ldots,p_k)$ 上的和。若 $X_p=\prod_j X_{p_j}$，则对应项的 $y$ 积分为 $\langle v_{X_p},v\rangle$，$w$ 因子为 $v_{X_p}(w)$，并有系数 $1/k!$。因此这给出一个明确定义的多项式序列。 [数学证明 · 把再生核写成 Gaussian 与指数的乘积](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean#l44-beta_mul_realvac) · [Lean 源码 · 展开指数截断得到有限多项式和](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=113#L101)

逐点有截断核趋于原核。原核与截断核的差，取模后至多为

$$
2\exp\!\left(-\tfrac12\sum_i(|y_i|-|w_i|)^2\right).
$$

这是因为指数部分的绝对值用 $\sum_i|y_i||w_i|$ 控制。固定 $N$，选择整数 $m>2|\iota|$，使 $(1+\|w\|_\infty)^{-m}$ 可积。写 $u_i=|w_i|-|y_i|$，则 $1+\|w\|_\infty\le(1+\|u\|_\infty)(1+\|y\|_\infty)$。由 L82，$(1+\|w\|_\infty)^{N+m}e^{-|u|^2/2}\le C(1+\|y\|_\infty)^{N+m}$。故乘上 $|v(y)|(1+\|w\|_\infty)^N$ 的核差有可积支配函数

$$
2C\,|v(y)|(1+\|y\|_\infty)^{N+m}(1+\|w\|_\infty)^{-m}.
$$

积分三角不等式将 $M_N(v-v_{P_n})$ 控制为加权核差的双积分。支配收敛使双积分趋于零。此处的截断 $P_n$ 与 $N$ 无关，故同一序列在所有矩上收敛。 [Lean 源码 · 对核差使用 Gaussian 支配与双变量支配收敛](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=110#L87)

[Lean 源码](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=113#L89)

### L117 one_add_enorm_mulVec_le

以最大范数的算子范数记 $\|A\|$。由 $\|Ay\|_\infty\le\|A\|\|y\|_\infty$，得 $1+\|Ay\|_\infty\le(1+\|A\|)(1+\|y\|_\infty)$。 [Lean 源码 · 将线性变换后的权重分成矩阵与向量因子](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=118#L117)

### L120 weightedNorm_realWeil_le

在 Weil 积分中，真空位移 $U(uy)e$ 的 $N$ 阶矩由 L34 与 L117 控制为 $(1+\|u\|)^N(1+\|y\|_\infty)^N M_N(e)$。再用 L74 估计积分的矩，L60 将该估计传到积分向量，最终乘 Weil 乘子的模，得

$$
M_N(\omega_0(u)v)\le|\Delta_0(u)|(1+\|u\|)^N M_N(e)M_N(v).
$$

[Lean 源码 · 对 Weil 积分逐项使用矩的位移界](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=124#L120)

### L133 MixedModel

混合模型给出矩阵 $L,I,K$，使每个全空间向量可线性分解为 $La'+Iw+Kb$。每个切片参数 $a$ 配一个有界线性映射 $v\mapsto v[a]$ 到较小 Fock 空间。要求全位移切片等于相位乘 $U(w)v[a+a']$，相位为全正双字符 $\beta_+(2a+a',b)$。还要求真空切片为 $e^{-|a|^2}e_{\rm small}$。 [Lean 源码 · 定义线性分解、切片协变与真空归一化](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=139#L130)

### L143 MixedModel.exists_weightedNorm_slice_le

取线性分解 $y=LAy+IW y+KB y$。位移协变与真空切片公式给出

$$
(U'(y)e')[a]=\beta_+(2a+Ay,By)e^{-|a+Ay|^2}U(Wy)e.
$$

相位为单位模。由 L34，右侧的 $N$ 阶矩至多为 $e^{-|a+Ay|^2}(1+\|Wy\|_\infty)^N M_N(e)$。同时

$$
1+\|a\|_\infty\le(1+\|a+Ay\|_\infty)(1+\|Ay\|_\infty).
$$

所以乘 $(1+\|a\|_\infty)^M$ 后，L82 让 Gaussian 吸收第一个因子的 $M$ 次幂，L117 将剩余因子控制为常数乘 $(1+\|y\|_\infty)^{N+M}$。常数只依赖固定分解、两个阶数和真空矩。

用真空重建写 $v=\int v(y)U'(y)e'\,d\mu(y)$。切片是连续线性算子，可移入积分。再用 L60 和 L74，得某个有限 $C$ 使

$$
(1+\|a\|_\infty)^M M_N(v[a])\le C M_{N+M}(v)
$$

对所有 $a,v$ 成立。 [Lean 源码 · 先估计真空位移的切片，再积分恢复任意模型向量](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=156#L141)

### L160 MixedModel.isRapidDatum_slice

在 L143 取 $M=0$。若 $v$ 的 $N$ 阶矩有限，则切片的 $N$ 阶矩由有限常数乘该矩控制，因而有限。对每个 $N$ 适用，故 $v[a]$ 仍具快速衰减数据性质。 [Lean 源码 · 取零阶切片权重以传递各阶矩有限性](/?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean&view=source&end=162#L158)
