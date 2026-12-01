# 初等估计、强积分与 Ostrowski–Taussky 不等式

本文整理数论、矩阵和积分中的几条辅助事实。末尾的行列式不等式把 Hermitian 部分的半正定下界传给复矩阵的行列式。 [数学证明 · 行列式不等式在实位体积下界中的应用](/proof/notes?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean)

### L12 le_totient_mul_log

设 $n\ge1$，不同素因子按 $p_1<\cdots<p_k$ 排列。因 $p_i\ge i+1$，

$$
\frac{\varphi(n)}{n}=\prod_{i=1}^k(1-p_i^{-1})
\ge\prod_{i=1}^k\frac{i}{i+1}=\frac1{k+1}.
$$

另有 $n\ge\prod_i p_i\ge2^k$，故 $k\log2\le\log n$。由 $\log2\ge1/2$，得 $k\le2\log n$，所以 $n\le\varphi(n)(2\log n+1)$。当 $n=1$，素因子积为空，上式仍成立。 [Lean 源码 · 比较素因子乘积、欧拉函数与对数](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=19#L12)

### L26 genericSchur

取一个 $a$ 阶通用首一多项式，低阶系数是整数多项式环中的独立变量。分别将 $T^{l_j}$ 除以它并取余式，按低于 $a$ 次的系数排成第 $j$ 列。该系数矩阵的行列式就是这里定义的通用 Schur 多项式。 [Lean 源码 · 用各幂的首一余式系数构造行列式](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=26#L24)

### L30 rootCoeffEval

对根的多重集 $s$，构造 $P_s(T)=\prod_{r\in s}(T-r)$。令第 $i$ 个通用系数变量取值为 $P_s$ 的 $T^i$ 系数，得到从整数多项式环到系数环的代入同态。 [Lean 源码 · 将变量代成根因子乘积的系数](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=31#L28)

### L33 rootCoeffEval_map

对环同态 $f:R\to S$，将根逐个送入 $S$ 所得的首一多项式，就是把 $P_s$ 的系数逐个经 $f$ 送入 $S$。因代入与环运算相容，在新根上代入等于先在原根上代入再作用 $f$。 [Lean 源码 · 用环同态保持多项式乘积与系数](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=34#L33)

### L36 rootCoeffEval_genericSchur_mul_det

在整环中，取根 $r_i$ 的多重集，将通用首一多项式专门化为对应的根因子乘积。首一除法的余式与系数代入相容。设 $C$ 为代入后的余式系数矩阵，$V_{ik}=r_i^k$ 为 Vandermonde 矩阵。首一除数在每个 $r_i$ 处为零，所以 $T^{l_j}$ 与余式在 $r_i$ 处的值相等，因而 $(VC)_{ij}=r_i^{l_j}$。取行列式得到

$$
\det V\cdot \operatorname{rootCoeffEval}(s)(\operatorname{genericSchur}(l))
=\det(r_i^{l_j})_{i,j}.
$$

这个乘法恒等式对重复根也成立。 [Lean 源码 · 用首一余式在根处的取值识别矩阵乘积](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=42#L36)

### L45 Subgroup.IsOpen

子群 $U$ 为开子群，表示它的底层集合是环境拓扑群的开集。 [Lean 源码 · 开子群的拓扑定义](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=46#L44)

### L50 IsCompact.eventually_forall_mem

设 $K$ 紧，$f$ 联合连续，$W$ 是每个 $f(x_0,y)$（$y\in K$）的邻域。对每个 $y$，连续性给出 $x_0$ 的邻域 $U_y$ 和 $y$ 的开邻域 $V_y$，使 $f(U_y\times V_y)\subseteq W$。用有限个 $V_y$ 覆盖 $K$，把对应的 $U_y$ 取交，得到一个对整个 $K$ 都有效的 $x_0$ 邻域。 [Lean 源码 · 把逐点的邻域条件通过紧性统一](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=53#L48)

### L55 Ideal.mk_span_eq_iff_dvd_sub

在模主理想 $(a)$ 的商环中，$x$ 与 $y$ 的像相等恰好当 $x-y\in(a)$。主理想成员关系即存在 $r$ 使 $x-y=ar$，也就是 $a\mid(x-y)$。 [Lean 源码 · 展开商类相等与主理想成员关系](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=56#L55)

### L63 strongIntegral

对算子族 $F(y)$，先得到按每个向量积分的函数 $x\mapsto\int F(y)x\,d\mu(y)$。若它是某个有界线性算子的底层函数，就取该算子。Lean 用取底层函数操作的选定逆构造此值，缺少这样的算子时该构造给出默认选值。 [Lean 源码 · 从按向量积分的函数取其有界算子原像](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=63#L61)

### L66 rep_apply_apply

幺半群同态 $\rho$ 将元素乘积送到算子复合，所以 $\rho(gh)v=\rho(g)(\rho(h)v)$。 [Lean 源码 · 在向量上应用算子同态的乘法等式](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=67#L65)

### L69 HasDerivAt.map_clm

连续复线性映射 $L$ 也连续实线性。与实参数可微曲线复合时，链式法则将曲线导数 $f'(t)$ 送到 $L(f'(t))$。 [Lean 源码 · 限制标量到实数后用链式法则](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=70#L69)

### L74 strongIntegral_apply

设 $X,Z$ 都是 Banach 空间，且每个 $x$ 的 $F(\cdot)x$ 可积。定义线性映射

$$
A:X\to L^1(\mu;Z),\qquad A x=[F(\cdot)x].
$$

若 $x_j\to x$、$Ax_j\to h$ 在 $L^1$ 中成立，则后者有一个几乎处处收敛到 $h$ 的子列。对几乎每个 $y$，由 $F(y)$ 连续，$F(y)x_j$ 沿该子列也趋于 $F(y)x$。极限唯一，故 $h=Ax$。于是 $A$ 的图闭，由闭图定理得 $A$ 连续。再与 $L^1$ 上的有界积分映射复合，得到有界线性算子 $x\mapsto\int F(y)x\,d\mu(y)$。该算子正是强积分，因此它在每个 $x$ 上取值为上述积分。 [强积分的定义](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l63-strongintegral) · [Lean 源码 · 通过 $L^1$ 中的闭图证明按向量积分构成有界算子](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=79#L72)

### L84 l2_opNorm_single

只有 $(i,j)$ 项为 $c$ 的矩阵把 $v$ 送成 $cv_j e_i$，所以其算子范数至多 $|c|$。代入单位向量 $e_j$ 取到这个值，故范数恰为 $|c|$。 [Lean 源码 · 用单项矩阵的 Gram 矩阵计算算子范数](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=86#L84)

### L88 l2_opNorm_le_of_apply

把矩阵写成各单项矩阵之和。若每项的模至多 $M$，则上一条和三角不等式给出 $\|A\|\le\sum_{i,j}|A_{ij}|\le mnM$。 [Lean 源码 · 将矩阵拆成单项矩阵并求和](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=90#L88)

### L92 norm_apply_le_l2_opNorm

第 $(i,j)$ 项是向量 $Ae_j$ 的第 $i$ 个坐标。坐标的模至多 Euclidean 范数，且 $\|Ae_j\|\le\|A\|\|e_j\|=\|A\|$。 [Lean 源码 · 对标准基向量应用算子范数界](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=93#L92)

### L97 ostrowski_taussky

设 $H,\Theta$ 为 $N$ 阶复矩阵，$H\succeq0$ 且 $\Theta+\Theta^*-H\succeq0$。若 $\det H=0$，目标不等式直接成立。若 $\det H\ne0$，则 $H$ 正定。令 $T=2H^{-1}\Theta$。对任一特征值 $\lambda$ 及非零特征向量 $v$，有 $2\Theta v=\lambda Hv$。左乘 $v^*$ 后取实部，得到

$$
2\Re(v^*\Theta v)=(\Re\lambda)v^*Hv.
$$

由 $\Theta+\Theta^*-H\succeq0$，左边至少为 $v^*Hv$。正定性给出 $v^*Hv>0$，除去该因子便得 $\Re\lambda\ge1$，从而 $|\lambda|\ge1$。行列式是按代数重数相乘的特征值之积，所以

$$
1\le|\det T|=\frac{2^N|\det\Theta|}{|\det H|}.
$$

移项即得 $|\det H|\le2^N|\det\Theta|$。 [Lean 源码 · 对 $2H^{-1}\Theta$ 的每个特征值取实部，再乘成行列式](/?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean&view=source&end=106#L95)
