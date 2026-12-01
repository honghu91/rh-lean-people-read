# 复 Gaussian 的行列式积分与 Haar 测度

用 $x^*$ 表示共轭转置。此处的复向量空间 $\mathbb C^\iota$ 带有限坐标，$\mu_\iota$ 是以标准 Gaussian 积分为 $1$ 归一化的 Lebesgue 测度。带线性项的复 Gaussian 公式用于构造 Fock 真空与 Weil 乘子。 [数学证明 · 真空再生恒等式](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean#l54-isvacuum_realvac) · [数学证明 · Weil 余循环](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockAction.lean#l29-realaction)

### L18 Matrix.IsAccretive

矩阵 $A$ 的增生性定义为 $A+A^*$ 正定。等价地，对每个非零向量 $v$ 有 $\Re(v^*Av)>0$。 [Lean 源码 · 定义矩阵的正定 Hermitian 实部](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=18#L17)

### L21 Matrix.PosDef.isAccretive

若 $A$ 正定，则 $A=A^*$，所以 $A+A^*=2A$ 正定。 [Lean 源码 · 正定矩阵及其共轭转置相加](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=21#L20)

### L23 Matrix.IsAccretive.det_ne_zero

对 $\Theta=A$、$H=A+A^*$ 应用 Ostrowski–Taussky 不等式。假设给出 $\det H>0$，而 $\Theta+\Theta^*-H=0$ 半正定。于是 $0<\det H\le 2^{|\iota|}|\det A|$，从而 $\det A\ne0$。 [数学证明 · Ostrowski–Taussky 不等式](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l97-ostrowski_taussky) · [Lean 源码 · 用正定部分的行列式排除零行列式](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=24#L23)

### L27 realMeasure

定义 $\mu_\iota=\pi^{-|\iota|}\operatorname{vol}_{\mathbb C^\iota}$，即每个复坐标的 Lebesgue 测度乘以 $\pi^{-1}$。 [Lean 源码 · 定义归一化实测度](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=28#L26)

### L30 归一化测度的 Haar 性

Lebesgue 测度是加法 Haar 测度，而 $\pi^{-|\iota|}>0$。乘正有限常数保留加法 Haar 性。 [Lean 源码 · 将 Haar 性传给正倍数](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=30#L30)

### L32 map_mulVec_haar

设 $u$ 是可逆复矩阵。将其线性作用限制标量到 $\mathbb R$，实行列式等于复行列式的域范数 $|\det_{\mathbb C}u|^2$。实线性换元定理遂给出推送测度 $u_*\mu=|\det u|^{-2}\mu$，对任意加法 Haar 测度 $\mu$ 都成立。 [Lean 源码 · 以限制标量的行列式计算 Haar 推送](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=34#L32)

### L38 lintegral_eq_det_mul

在 L32 的测度等式上对非负函数 $g$ 取下积分，得到 $\int g(uy)\,d\mu(y)=|\det u|^{-2}\int g(y)\,d\mu(y)$。因 $\det u\ne0$，可以乘回正有限常数，故

$$
\int g(y)\,d\mu(y)=|\det u|^2\int g(uy)\,d\mu(y).
$$

[Lean 源码 · 由测度推送等式得到非负积分的换元](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=41#L36)

### L43 star_dot_self_eq_sum

点积逐项为 $\bar x_i x_i=|x_i|^2$，故 $x^*x=\sum_i|x_i|^2$，右侧视为实数嵌入复数。 [Lean 源码 · 将共轭点积展开为模平方和](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=43#L43)

### L45 star_dot_self_eq_norm_sq

欧氏范数 $\|x\|_2$ 是 $\sum_i|x_i|^2$ 的平方根。结合 L43 得 $x^*x=\|x\|_2^2$。 [Lean 源码 · 将点积识别为欧氏范数平方](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=46#L45)

### L48 norm_sq_le_re_star_dot

各坐标模平方非负，每一项受平方和控制。取最大得 $\|x\|_\infty^2\le\|x\|_2^2=\Re(x^*x)$。 [Lean 源码 · 用欧氏范数控制最大范数](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=49#L48)

### L54 integral_gauss

假设 $A+A^*$ 正定，任取 $a\in\mathbb C^\iota$。要证明

$$
\int_{\mathbb C^\iota}e^{-x^*A(x-a)}\,d\mu_\iota(x)=(\det A)^{-1}.
$$

先取可逆 $B$ 使 $A+A^*=B^*B$。于是 $(B^{-1})^* A B^{-1}=\tfrac12 I+iK$，其中 $K$ 为 Hermitian 矩阵。以酉矩阵对角化 $K$，并将酉变换与 $B$ 合并，得 $A=P^*\operatorname{diag}(d_i)P$，所有 $\Re d_i=1/2>0$。换元 $z=Px$ 并令 $b=Pa$，积分变成 $|\det P|^{-2}$ 乘各坐标积分的积。 [Lean 源码 · 先分解正定部分，再酉对角化虚部](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=63#L54)

一坐标的指数为 $-d|z|^2+d\bar z b$。写 $z=r+it$，分成实变量指数 $-dr^2+db\,r$ 和 $-dt^2-i db\,t$。由于 $\Re d>0$，两实积分绝对可积。带线性项的一维复 Gaussian 公式给附加指数 $(db)^2/(4d)$ 和 $(-i db)^2/(4d)$，两者相加为零。两个积分各有因子 $\sqrt\pi/\sqrt d$，平方根取右半平面上在正实轴为正的分支，所以乘积为 $\pi/d$。乘归一化因子 $\pi^{-1}$，得 $1/d$。

故全积分等于 $|\det P|^{-2}\prod_i d_i^{-1}$。由 $\det A=|\det P|^2\prod_i d_i$ 即得结论。 [Lean 源码 · 将复坐标拆成两个实坐标，应用 Gaussian 积分并换元](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=69#L63)

[Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=69#L54)

### L71 norm_det_le_norm_det_of_posSemidef

设 $P$ 和 $Q-P$ 半正定。对 $\Theta=Q$、$H=2P$ 应用 Ostrowski–Taussky，因为 $Q+Q^*-2P=(Q-P)+(Q-P)^*$ 半正定。得到 $2^{|\iota|}|\det P|\le2^{|\iota|}|\det Q|$，约去公共因子。 [数学证明 · 行列式不等式](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l97-ostrowski_taussky) · [Lean 源码 · 用两倍的半正定矩阵比较行列式](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=73#L71)

### L78 norm_det_sq_le_of_posSemidef

设块矩阵 $\begin{pmatrix}P&A\\ A^*&Q\end{pmatrix}$ 半正定。若 $Q$ 奇异，取非零 $v\in\ker Q$。该块矩阵在向量 $(0,v)$ 上的二次型为零。半正定矩阵的零二次型向量属于核，所以 $Av=0$，$\det A=0$。

若 $Q$ 可逆，它正定，Schur 补给出 $P-AQ^{-1}A^*\ge0$。又 $AQ^{-1}A^*$ 半正定，故 L71 给出 $|\det(AQ^{-1}A^*)|\le|\det P|$。左侧为 $|\det A|^2/|\det Q|$，得 $|\det A|^2\le|\det P||\det Q|$。 [Lean 源码 · 分奇异块和可逆块，通过 Schur 补取行列式](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=88#L75)

### L93 posSemidef_bessel

$\|E\|_{\rm op}\le1$ 蕴含 $\|E^*v\|_2\le\|v\|_2$，故 $v^*(I-EE^*)v=\|v\|_2^2-\|E^*v\|_2^2\ge0$。以 $v=X^*w$ 代入，即知 $X(I-EE^*)X^*$ 半正定。 [Lean 源码 · 由压缩算子的范数界推出矩阵 Bessel 不等式](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=96#L91)

### L100 measurePreserving_sigma

设双射 $e$ 将有限族指标的无交并 $\bigsqcup_i n_i$ 枚举为 $Y$。重排即先沿 $e$ 改编号，再把各 $(i,j)$ 坐标合成以 $i$ 为外指标的乘积。对有限坐标矩形，推送测度是相同坐标测度的乘积。由有限乘积测度的唯一性，此重排保持测度。 [Lean 源码 · 用有限乘积测度分组及重编号证明测度保持](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=103#L98)

### L105 measurePreserving_curry

取 $n_i=Y$ 为常值指标族，将无交并识别为乘积 $\iota\times Y$。L100 的重排就是 $x(i,j)\mapsto(i\mapsto(j\mapsto x(i,j)))$，故这次重新分组保持积测度。 [Lean 源码 · 用常值指标族得到积坐标分组](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=106#L105)

### L108 measurePreserving_flip

在 L100 中选择把 $(j,i)$ 送到 $(i,j)$ 的指标双射，即得交换两个指标次序的映射也保持积测度。 [Lean 源码 · 用指标交换得到测度保持](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=109#L108)

### L113 addHaar_eq_of_integral_eq_one

设 $\mu,\nu$ 是第二可数局部紧加法群上的 Haar 测度，实函数 $f$ 对二者的积分都为 $1$。Haar 测度的唯一性给 $\mu=c\nu$，其中 $c>0$ 有限。对 $f$ 积分得 $1=c\cdot1$，所以 $c=1$，从而 $\mu=\nu$。 [Lean 源码 · 用一个共同归一化积分确定 Haar 比例](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean&view=source&end=116#L111)
