# 从主子式不等式得到系数衰减

### L12 weightMinors_pos

正定矩阵的每个主子矩阵正定，故其行列式严格正，空主子式为 $1$。权主子式中的各因子是这些正数，或它们除以正的全行列式。有效因子只有有限个，所以乘积严格正。 [Lean 源码 · 对有限乘积使用各主子式的正性](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiDecay.lean&view=source&end=14#L12)

### L20 norm_dsCoeff_sq_mul_det_pow_le_one

设 $c\le h$ 为非负整数，$h$ 是参数间隙。先设 $z$ 为正定的符号酉元，$a$ 为其块对角部分。由 $z^{-1}=JzJ$，有 $a=(z+z^{-1})/2$ 正定。行列式为正且符号酉性给出模为一，因此 $\det z=1$。记 $\mu=\lambda+\rho$，用 $m_{\mu+c}(a)=(\det a)^c m_\mu(a)$。对整数阈值 $t$ 设 $P=\{i:\mu_i\ge t\}$、$Q=\{i:\mu_i+c\ge t\}$、$D=Q\setminus P$。$D$ 内的参数落在半开区间 $[t-c,t)$。异号指标的 $\mu$ 差至少 $h$，因为 $2\rho$ 与 $l$ 同序，故 $D$ 非空时只含一个符号。于是 $a$ 在 $D$ 上的主块与 $z$ 相同。 [Lean 源码 · 把行列式的幂变成权的平移](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiDecay.lean&view=source&end=34#L18)

记 $\Delta_S$ 为在 $S$ 上的主子式。Jacobi 互补主子式公式给 $\Delta_Q(z^{-1})=\Delta_{Q^c}(z)$。对 $z$ 的两个不交块 $P,Q^c$ 用 Fischer 不等式，再用同一互补公式及矩阵与其逆的符号共轭关系，得到

$$
\Delta_P(z)\Delta_Q(z^{-1})
\ \ge\ \Delta_{P\cup Q^c}(z)=\Delta_D(z)=\Delta_D(a).
$$

对 $a$ 的不交块 $P,D$ 又有 $\Delta_Q(a)\le\Delta_P(a)\Delta_D(a)$。所以每个阈值均满足 $\Delta_Q(a)/\Delta_P(a)\le\Delta_P(z)\Delta_Q(z^{-1})$。取包含全部有效阈值的有限区间相乘。$\det z=\det z^{-1}=1$，而 $z^{-1}$ 的权主子式与 $z$ 相同，便得到 $(\det a)^c\le |m_{-\mu}(z)|^2$。 [Fischer 不等式](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l116-fischer_inequality) · [Jacobi 互补主子式](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l140-jacobi_complementary_minor) · [Lean 源码 · 比较每个阈值的主子式](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiDecay.lean&view=source&end=38#L30)

对一般 $g$，取极分解 $g=kz$，$k\in K$。分块部分的行列式模与 $a$ 相同。极分解积分的分母为 $m_{-\mu}(u^*zu)$。$u\in K$ 的共轭保持正定性，并保持分块部分的行列式模，故上面的比较统一给分母模至少 $|\det a|^{c/2}$。两份分子分别是 $m_\Lambda(ku)$ 与 $\overline{m_\Lambda(u)}$。由紧群 Haar 平移不变性，其积的绝对值积分用 Cauchy–Schwarz 限在 $c_\Lambda$。约去归一化常数，便有 $|\psi_\lambda(g)|^2|\det a_g|^c\le1$。 [系数的极分解积分](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiBasic.lean#l28-dscoeff_polar) · [Lean 源码 · 在极分解上估计分母并积分](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiDecay.lean&view=source&end=48#L39)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiDecay.lean&view=source&end=48#L20)

### L52 norm_dsCoeff_le_pow

若坐标集非空，块对角部分的行列式满足 $|\det a_g|\ge(\|g\|/2)^2$，其中使用算子范数。矩阵可逆使右端为正。代入上一条得 $|\psi_\lambda(g)|^2\le (2/\|g\|)^{2c}$。对非负量取平方根即得 $|\psi_\lambda(g)|\le(2/\|g\|)^c$。 [分块行列式的算子范数下界](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockDiagonalDet.lean#l19-sq_le_norm_det_blockdiagpart) · [Lean 源码 · 代入行列式下界并开方](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiDecay.lean&view=source&end=54#L50)
