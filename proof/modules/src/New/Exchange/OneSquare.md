# 单个 theta 方块的两条路线

在两个酉群之间，可经秩较大的空间先提升再下降，也可经秩较小的空间先下降再提升。将两条路线写成同一对端点上的配对，便可用互补秩的 theta 积分交换定理比较它们。[互补秩交换定理](/proof/notes?file=src%2FNew%2FExchange%2FExchangeTheorem.lean#l16-exchange_theorem) · [三角形怎样使用这条关系](/proof/notes?file=src%2FNew%2FExchange%2FTriangleArrows.lean#l113-dataexists_istriangle)

### L22 integral_integral_sum_eq

设有限和中的第 $i$ 个函数 $F_i$ 在系数 $c_i\ne0$ 时可积，且乘积空间上的积分为 $G_i$。系数为零的项是零函数，故所有 $c_iF_i$ 都可积。对和应用 Fubini，再用有限求和的线性性，每个积分为 $c_iG_i$，得到二重积分等于 $\sum_i c_iG_i$。[Lean 源码 · 按系数消失情形应用 Fubini](/?file=src%2FNew%2FExchange%2FOneSquare.lean&view=source&end=27#L22)

### L29 apply_eq_mul_of_formRep_one

设中间向量 $y=c\,u(f)$，最后向量 $w=c'\,d(y)$。在群单位处，表示作用为恒等，故这些等式和线性性给 $w=c'c\,d(u(f))$。应用线性泛函 $\ell$，再以 $C=c'c$ 代入，得到 $\ell(w)=C\,\ell(d(u(f)))$。[Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FOneSquare.lean&view=source&end=31#L29)

### L33 exists_integrable_kernel_bound

设核 $K_v(g,z)$ 以某个加权范数 $\|v\|_N$ 控制，增长至多为 $(g_1,g_2)$ 在直和空间中的高度的 $B$ 次幂。直和高度至多为两端高度的乘积。由于 $y,y'$ 快速衰减，可分别用该高度的 $-B$ 次幂乘常数控制它们，刚好抵消核的增长。角色在群点上的模为 $1$。故两形式、角色与核的乘积的绝对值处处至多为 $C'\|v\|_N$，取 $C'$ 为三个界常数的绝对值乘积。乘积商空间的测度有限，核的连续性与形式的可测性保证可积。[Lean 源码 · 消去高度幂并得到可积性](/?file=src%2FNew%2FExchange%2FOneSquare.lean&view=source&end=44#L33)

### L59 one_square

设两端为 $U_1,U_2$，中间空间为 $A,A'$，且 $\operatorname{rk}A-\operatorname{rk}A'=2e$。记 $n=\operatorname{rk}U_1+\operatorname{rk}U_2$，两端合计的负号数为 $q$，并假设它等于两个中间空间合计的负号数。权条件是每个无穷位 $v$ 上 $2q+2\le n\le2\mu(v)+2q$。每个族成员的角色 $\nu$ 对相应模数与权驯，涉及的边角色乘积为 $\nu^{-1}\upsilon^{\lfloor n/2\rfloor}$。给定 $U_1$ 的形式 $f$ 和 $U_2$ 端的线性泛函 $\ell$，以 $L(x)$ 表示经 $A$ 的提升再下降的值，以 $L'(y)$ 表示经 $A'$ 的下降再提升的值。矩阵 $x$ 按列拆成两条边的单点数据，矩阵 $y$ 按行拆分。 [Lean 源码 · 定理及两路线的定义](/?file=src%2FNew%2FExchange%2FOneSquare.lean&view=source&end=72#L46)

**用统一的比例连接积分与第一条路线。** 将端点拼成 $U_1\oplus U_2$，对 $(A,A')$ 应用互补秩交换定理。它给出某个快速衰减的 Fock 向量以及比例 $c\ne0$，满足 $|c|^2=C\,\mathrm{lValueProd}(\nu,e)$。还要把用该向量的积分与固定边型的复合识别。用在加权范数中收敛的多项式向量列逼近。每个多项式可拆成来自两个端点的重编号多项式乘积的线性组合。对乘积项，边的无穷位卷积公式与 Petersson 伴随把两端因子还原成所需的提升和下降。此时对所有扭转、数据和测试形式的积分族都在同一个固定配对所张成的至多一维空间里。由 L33，用加权范数误差控制每个积分的误差。该空间闭，故极限积分族也在其中，给出共同倍数 $\kappa$。[互补秩交换定理](/proof/notes?file=src%2FNew%2FExchange%2FExchangeTheorem.lean#l16-exchange_theorem) · [Lean 源码 · 多项式逼近、闭线性空间与卷积](/?file=src%2FNew%2FExchange%2FOneSquare.lean&view=source&end=99#L71)

**验证剩余群变换。** 以剩余环的可逆矩阵作用在恰当的行或列上。将它提升成整局部矩阵，两条边的点数据和相应形式作用按 Weil 等变性变换。边角色的乘积假设使两段的标量相乘为驯角色 $\chi(\det g)$。由 L29，$L(gx)=\chi(\det g)L(x)$，$L'(yg)=\chi(\det g)L'(y)$，各式中的 $g$ 取相应尺寸。[Lean 源码 · 逐边变换与标量相乘](/?file=src%2FNew%2FExchange%2FOneSquare.lean&view=source&end=111#L101)

**比较相配数据的有限和。** 设 $\Phi,\Psi$ 满足剩余环的配对条件。其非零项上的矩阵具有交换定理所需的满秩性质，所以对应的核配对可积。对第二路线先与测试形式取内积，再以 theta 伴随将下降改写为另一个端点上的核积分。端点的两份单点数据拼成整矩阵的数据。由 L22 可交换有限和与积分。此时在 $A$ 与 $A'$ 上的两份积分可用交换定理比较，再用共同倍数 $\kappa$ 识别 $A$ 一侧。对每个测试形式的等式给出向量等式，最后作用 $\ell$，得到

$$
\sum_y\Psi(y)L'(y)=\frac{\kappa}{c}\sum_x\Phi(x)L(x).
$$

该等式和行列式等变性合在一起给出 $\mathrm{SquareLaw}$。常数 $C,\kappa$ 对全族统一，$\kappa$ 可以为零。$c$ 随族成员选取，非零且其模平方由相应的 $L$ 值积给出。 [theta 方块关系的定义](/proof/notes?file=src%2FNew%2FExchange%2FSquareLawFourier.lean#l69-squarelaw) · [Lean 源码 · 逐项积分、核的交换和伴随](/?file=src%2FNew%2FExchange%2FOneSquare.lean&view=source&end=134#L112)

[Lean 源码](/?file=src%2FNew%2FExchange%2FOneSquare.lean&view=source&end=134#L59)
