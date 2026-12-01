# Gaussian 积分、主子式与 Hua 行列式积分

本文先给出 Heisenberg 作用使用的实坐标和微分算子。中间部分把 Gaussian 积分化为倒数幂积分，末尾对正定矩阵逐次添一行，得到算术体积估计所用的 Hua 积分上界。 [数学证明 · Hua 界怎样用于实位框架的体积估计](/proof/notes?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean)

## 实 Heisenberg 数据与多项式算子

### L24 realHeis

写 $E=\operatorname{diag}(\varepsilon)$，其中 $\varepsilon_i=\pm1$。定义

$$
\beta(x,y)=\exp\!\left(\frac{y^*Ex-x^*Ey}{2}\right)
=\exp\!\left(i\,\Im(y^*Ex)\right).
$$

第二式用 $E^*=E$。指数在两个变量中分别对加法可加，所以 $\beta$ 在各变量上把加法化为乘法。对 $x=y$ 时指数为零，其余点上仍为纯虚指数，故始终有模一。所有运算连续，这就给出所需的连续双特征。 [Heisenberg 数据的各项条件](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l300-heisenberg) · [Lean 源码 · 构造双特征并验证条件](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=27#L22)

### L30 realVac

取 Gaussian 真空函数 $x\mapsto\exp(-x^*x/2)=\exp(-\|x\|_2^2/2)$。 [Lean 源码 · Gaussian 真空的公式](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=30#L29)

### L34 posProj

在 $\varepsilon_i=1$ 的坐标上置一，其余置零，得到对正号坐标的对角投影 $P_+$。更换为符号 $-\varepsilon$ 给出负号坐标的投影。 [Lean 源码 · 正号坐标投影](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=34#L32)

### L38 holCoord

用实线性复共轭 $C$ 定义 $\zeta=I+P_+(C-I)$。该算子在正号坐标施加共轭，在其余坐标保留恒等作用。 [Lean 源码 · 用坐标投影选择取共轭的位置](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=38#L36)

### L40 holCoord_eq

当 $\varepsilon_i=1$ 时，第 $i$ 坐标为 $x_i+(\bar x_i-x_i)=\bar x_i$。当 $\varepsilon_i=-1$ 时，投影项为零，坐标为 $x_i$。 [Lean 源码 · 分两个符号展开坐标](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=41#L40)

### L45 raiseOp

正号坐标的提升算子 $A_a$ 是乘变量 $X_a$，负号坐标的 $A_a$ 是负偏导 $-\partial_a$。 [Lean 源码 · 按符号选择提升算子](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=45#L43)

### L49 lowerOp

正号坐标的下降算子 $B_a$ 是偏导 $\partial_a$，负号坐标的 $B_a$ 是乘变量 $X_a$。 [Lean 源码 · 按符号选择下降算子](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=49#L47)

### L53 glOp

矩阵单位 $(a,b)$ 所对应的算子定义为 $A_aB_b$，即先作用 $B_b$，再作用 $A_a$。 [Lean 源码 · 两个坐标算子的复合](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=53#L51)

### L57 weilDeriv

对矩阵 $u$，将各矩阵项 $u_{ab}$ 乘其矩阵单位算子 $A_aB_b$ 再求和。由于取矩阵项与相加均为复线性，得到复线性算子值映射 $u\mapsto\sum_{a,b}u_{ab}A_aB_b$。 [Lean 源码 · 按矩阵单位线性延拓](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=57#L55)

### L61 heisDeriv

对向量 $x$，求和 $\sum_i(x_i A_i-\overline{x_i\varepsilon_i}B_i)$。代入各符号对应的算子，正号项为 $x_i X_i-\bar x_i\partial_i$，负号项为 $\bar x_i X_i-x_i\partial_i$。因此可统一写成 $\sum_i(\overline{\zeta_i(x)}X_i-\zeta_i(x)\partial_i)$。 [Lean 源码 · 用提升和下降算子定义 Heisenberg 微分](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=61#L59)

## 从 Gaussian 积分到倒数幂

### L68 HasGaussianIntegral

测度对 $q$ 具有指数 $a$ 的 Gaussian 归一化，表示每个 $t>0$ 都有

$$
\int e^{-t q(x)}\,dx=(\pi/t)^a.
$$

这也固定了 $t=\pi$ 时的积分值一。 [Lean 源码 · Gaussian 归一化条件](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=69#L66)

### L75 lintegral_inv_add_rpow

设测度为 σ-有限并具有上述 Gaussian 归一化。设 $q\ge0$ 可测，$c>0$，$s>0$ 且 $s>a$。对每个 $x$，Gamma 积分给出

$$
(c+q(x))^{-s}
=\frac1{\Gamma(s)}\int_0^\infty t^{s-1}e^{-t(c+q(x))}\,dt.
$$

被积函数非负，可用 Tonelli 先对 $x$ 积分。Gaussian 归一化把内积分化为 $(\pi/t)^a$，故

$$
\int (c+q(x))^{-s}\,dx
=\frac{\pi^a}{\Gamma(s)}\int_0^\infty t^{s-a-1}e^{-ct}\,dt
=\frac{\pi^a c^{a-s}\Gamma(s-a)}{\Gamma(s)}.
$$

最后一步需要 $s-a>0$，恰是给定条件。 [Lean 源码 · 用 Gamma 表示倒数幂，交换积分并代入 Gaussian 归一化](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=87#L73)

### L89 实轴 Gaussian 归一化

标准实 Gaussian 积分是 $\int_{\mathbb R}e^{-t x^2}dx=\sqrt{\pi/t}$，故 $q(x)=x^2$ 的指数是 $1/2$。 [Lean 源码 · 代入实 Gaussian 积分](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source#L89)

### L91 复平面 Gaussian 归一化

在复数的实部和虚部坐标中，$|z|^2=(\Re z)^2+(\Im z)^2$。两份一维 Gaussian 积分相乘得 $\pi/t$，故指数是一。 [Lean 源码 · 使用复平面 Gaussian 积分](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source#L91)

### L93 两空间乘积的 Gaussian 归一化

对 $q(x)+q'(y)$，指数函数分解成两变量的乘积。乘积测度的积分是 $(\pi/t)^a(\pi/t)^b=(\pi/t)^{a+b}$，所以指数相加。 [Lean 源码 · 乘积积分和实幂的加法公式](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=95#L93)

### L97 HasGaussianIntegral.pi

对有限坐标族 $(x_i)_i$，在 $q$ 的逐坐标和上取指数，每一项都给出同一份 $\int e^{-tq}$。取有限积得到 $(\pi/t)^{a|\iota|}$。 [Lean 源码 · 对每项使用 Gaussian 公式后取有限积](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=99#L97)

### L102 pow_le_exp_log_factorial_add

设 $x\ge0$、$v\in\mathbb R$。取 $u=xe^{-v}\ge0$。指数级数的第 $\ell$ 项给出 $u^\ell/\ell!\le e^u$。乘 $\ell!e^{\ell v}$ 得 $x^\ell\le\exp(\log(\ell!)+\ell v+xe^{-v})$。 [Lean 源码 · 用指数级数的单项控制自然数次幂](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=104#L101)

## 主子式和行列式

### L111 principalMinor

对指标集 $P=\{i:p(i)\}$，主子式是同一组行与列限制所得方块的行列式 $\Delta_P(X)=\det(X_{P,P})$。 [Lean 源码 · 取主方块的行列式](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=111#L110)

### L114 norm_principalMinor_le_pow

将 $Y=X_{P,P}$ 看作 $X$ 对坐标子空间的压缩，故 $\|Y\|\le\|X\|$。半正定矩阵 $Y^*Y$ 的所有本征值至多 $\|X\|^2$，因此 $|\det Y|^2=\det(Y^*Y)\le\|X\|^{2|P|}$。取平方根，得 $|\Delta_P(X)|\le\|X\|^{|P|}$。 [Lean 源码 · 比较主方块的 Gram 矩阵和标量单位阵](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=119#L113)

### L125 principalMinor_eq_det

令 $P_0$ 为指标集 $P$ 的坐标投影。矩阵 $I-P_0(I-X)$ 的 $P$ 行与 $X$ 相同，其余行为单位阵。按 $(P,P^c)$ 排列后，这是对角块为 $X_{P,P}$ 和 $I$ 的块上三角矩阵。因此其行列式等于 $\Delta_P(X)$。 [Lean 源码 · 将主子式写成替换其余行为单位阵后的行列式](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=127#L125)

### L129 principalMinor_fromBlocks

对块对角矩阵 $\operatorname{diag}(X,Y)$，限制行列后仍为块对角，两块分别是 $X,Y$ 在各自指标中的主方块。行列式于是等于两个主子式相乘。 [Lean 源码 · 在两块上分别取主子式](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=131#L129)

### L133 principalMinor_blockDiagonal

对任意有限块对角矩阵，按原块重排所选指标。限制所得矩阵仍为块对角，所以其行列式是各块中所选部分的主子式之积。 [Lean 源码 · 重排指标后使用块对角行列式](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=135#L133)

### L140 jacobi_complementary_minor

设 $X$ 可逆。由 L125，$\Delta_P(X^{-1})=\det(I-P_0+P_0X^{-1})$。将括号内矩阵右乘 $X$，得到 $(I-P_0)X+P_0$。其 $P$ 行来自单位阵，余下来自 $X$。因此它的行列式是 $\Delta_{P^c}(X)$。取乘积行列式并除以 $\det X$ 得

$$
\Delta_P(X^{-1})=\frac{\Delta_{P^c}(X)}{\det X}.
$$

[Lean 源码 · 将掩码矩阵右乘原矩阵后求行列式](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=141#L137)

### L143 continuous_principalMinor

取指定主方块是连续线性操作，行列式是矩阵项的多项式。因此主子式是连续函数。 [Lean 源码 · 复合取主方块与行列式的连续性](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source#L143)

### L145 principalMinor_of_forall

若全部指标都属于 $P$，主方块就是原矩阵按相同方式重排行列，行列式不变。 [Lean 源码 · 全指标主子式等于行列式](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source#L145)

### L147 principalMinor_of_forall_not

若 $P$ 为空，所取的是零阶行列式，值为一。 [Lean 源码 · 空指标主子式的值](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source#L147)

### L149 principalMinor_one

单位矩阵的任意主方块仍是对应阶数的单位矩阵，行列式为一。 [Lean 源码 · 单位阵的主子式](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source#L149)

### L151 principalMinor_transpose

先取主方块再转置，与先转置再取主方块相同。行列式在转置下保持，所以主子式也保持。 [Lean 源码 · 应用转置的行列式恒等式](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source#L151)

### L153 principalMinor_conjTranspose

共轭转置与取主方块相容。对该方块应用 $\det Y^*=\overline{\det Y}$，得到 $\Delta_P(X^*)=\overline{\Delta_P(X)}$。 [Lean 源码 · 对主方块取共轭转置的行列式](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=154#L153)

### L158 principalMinor_mul

对 $i,k\in P$，$\sum_jX_{ij}B_{jk}$ 中每个 $j\notin P$ 的项按假设为零。因此 $(XB)_{P,P}=X_{P,P}B_{P,P}$。取行列式得相应主子式相乘。 [Lean 源码 · 消去经过补指标的矩阵乘积项](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=160#L156)

### L162 principalMinor_submatrix

沿双射同时重排行列，把选出的指标集重标为其原像。主方块的行与列作同一排列，行列式不变。 [Lean 源码 · 将指标双射限制到所取主方块](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=163#L162)

### L167 U.principalMinor_coe_inv

对符号矩阵 $E$，由 $g^*Eg=E$ 得 $g^{-1}=Eg^*E$。因为 $E$ 对角，限制到 $P$ 后仍是对主方块左右乘同一个符号矩阵。它的两个行列式因子相乘为一，所以 $\Delta_P(g^{-1})=\Delta_P(g^*)=\overline{\Delta_P(g)}$。 [Lean 源码 · 写出逆矩阵并消去两个符号行列式](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=169#L165)

### L173 U.principalMinor_compl

将 Jacobi 公式应用于 $g$，再用上一条代替逆的主子式，得 $\Delta_{P^c}(g)=\det(g)\overline{\Delta_P(g)}$。 [Lean 源码 · 合并互补主子式公式与酉群的逆式](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=174#L171)

### L176 norm_det_le_norm_pow

取全部指标的主子式，把 L114 的公式写成 $|\det X|\le\|X\|^N$。 [Lean 源码 · 主子式的范数界取全部指标](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=177#L176)

### L181 lintegral_norm_add_rpow

设 $\Im z>0$ 且 $s>1/2$。平移实轴参数消去 $\Re z$，把 $|z+t|^{-2s}$ 化为 $(t^2+(\Im z)^2)^{-s}$ 的积分。对 L75 取 $a=1/2$ 与 $c=(\Im z)^2$，得到

$$
\int_{\mathbb R}|z+t|^{-2s}dt
=\sqrt\pi\,\frac{\Gamma(s-\tfrac12)}{\Gamma(s)}(\Im z)^{1-2s}.
$$

[Lean 源码 · 平移并用 Gaussian 归一化的倒数幂积分](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=185#L179)

## Hua 行列式积分

### L192 hua_integral_le

设 $M$ 是 $k$ 阶正定矩阵，$S$ 可逆，$c\ge0$，$r\ge k$。对 $m$ 行向量取 $y_i=x_iS+a_i$，须将

$$
\int c\det\!\left(M+\sum_{i=1}^m y_i^*y_i\right)^{-(m+r)}
\,dx_1\cdots dx_m
$$

估计为 $c\bigl(\pi^k/(k!|\det S|^2)\bigr)^m\det(M)^{-r}$。正定性保证整个积分中的行列式为正。 [Lean 源码 · 给出正定性、仿射行坐标及积分上界](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=196#L187)

对 $m$ 归纳。空行集给出等式。固定一行 $y=xS+a$，设 $M'=M+y^*y$，仍正定。对剩下 $m-1$ 行用归纳假设，参数取 $r+1$，使指数保持 $m+r$。去掉常因子后，只需估计 $\int \det(M')^{-(r+1)} dx$。 [Lean 源码 · 添上一行并对其余各行使用归纳假设](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=200#L197)

取可逆 $C$ 使 $M=C^*C$。令 $z=(xS+a)C^{-1}$，则 $M'=C^*(I+z^*z)C$。秩一扰动的行列式公式给出 $\det(I+z^*z)=1+\|z\|^2$。复仿射换元的逆实 Jacobian 为 $|\det C|^2/|\det S|^2=\det M/|\det S|^2$，因此 [复线性积分换元](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean#l38-lintegral_eq_det_mul)

$$
\begin{aligned}
\int \det(M')^{-(r+1)}dx
&=\frac{\det(M)^{-r}}{|\det S|^2}
\int_{\mathbb C^k}(1+\|z\|^2)^{-(r+1)}\,dz\\
&\le\frac{\det(M)^{-r}}{|\det S|^2}
\int_{\mathbb C^k}(1+\|z\|^2)^{-(k+1)}\,dz\\
&=\frac{\pi^k}{k!|\det S|^2}\det(M)^{-r}.
\end{aligned}
$$

中间一步用 $r\ge k$，末步在 L75 中取 Gaussian 指数 $a=k$、$s=k+1$、$c=1$。将这一行的因子乘回归纳估计即得结论。 [Lean 源码 · 正定分解、逐行仿射换元和倒数幂积分](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=209#L201)

[Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean&view=source&end=209#L192)
