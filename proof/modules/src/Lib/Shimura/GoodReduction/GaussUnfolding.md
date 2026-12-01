# Gauss 和与 Poincaré 核的平均

### L18 IsHermitianAction.gauss_sum_pow_four_real

令 $A=\kappa^{-1}L/L$，$N=|A|\ge 1$，并写 $Q(x)=B(x,F(r)x)$。若 $x$ 提升 $z\in A$，则 $Nx$ 与 $0$ 都提升零类，因为有限加法群 $A$ 被 $N$ 消去。由 $Q(Nx)=N^2Q(x)$ 和提升公式得到 $q(z)^{N^2}=1$。因此 $|q(z)|=1$，且 $\overline{q(z)}=q(z)^{N^2-1}$。

用四平方定理 `sum_four_squares` 写 $N^2-1=a^2+b^2+c^2+d^2$，取整矩阵
$$
M=\begin{pmatrix}a&b&c&d\\-b&a&-d&c\\-c&d&a&-b\\-d&-c&b&a\end{pmatrix}.
$$
行与列的内积给出 $MM^{\mathsf T}=M^{\mathsf T}M=(N^2-1)I$。由于 $NA=0$，$-M^{\mathsf T}$ 在 $A^4$ 上是 $M$ 的逆。固定 $z=(z_1,\ldots,z_4)$ 并选取提升 $x_j$。在 $\sum_i Q(\sum_jM_{ij}x_j)$ 中，$B(x_j,F(r)x_k)$ 的系数是 $(M^{\mathsf T}M)_{jk}$，故此和等于 $(N^2-1)\sum_jQ(x_j)$。取指数即 $\prod_i q((Mz)_i)=\prod_i\overline{q(z_i)}$。把两边的四次幂展开为对 $A^4$ 的和，再用双射 $z\mapsto Mz$ 重排，得到所求等式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FGaussUnfolding.lean&view=source&end=31#L18)

### L35 IsHermitianAction.exp_eq_of_mem_lattice

设 $E$ 为 $B$ 的 Riemann 形式。由 `sub_eq_riemannForm`，$s-t=B(x,y)-B(y,x)=2\pi iE(x,y)$。因 $x,y\in L$，$E(x,y)$ 是整数，所以 $\exp(s-t)=1$，从而 $\exp s=\exp t$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FGaussUnfolding.lean&view=source&end=37#L35)

### L39 IsHermitianAction.poincareSeries_add

写 $\chi=h.\mathrm{multiplier}$，用 $m\mapsto m+l$ 重排 $K(x+l,y)$ 的格点和。其新第 $m$ 项的分子指数与 $K(x,y)$ 第 $m$ 项相比多出
$$
-B(l,x)-B(l,l)/2+\bigl(B(l,m)-B(m,l)\bigr)/2 .
$$
这里 $y-(x+l)+(m+l)=y-x+m$，其余项按双加性展开。Appell–Humbert 的半特征关系给出 $\chi(m+l)=\chi(m)\chi(l)\exp((B(l,m)-B(m,l))/2)$，所以最后一个指数项被分母消去。将余下公共因子 $\chi(l)^{-1}\exp(-B(l,x)-B(l,l)/2)$ 提出无穷和，即得等式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FGaussUnfolding.lean&view=source&end=43#L39)

### L47 IsHermitianAction.isContPeriodic_poincareSeries

`poincareSeries_spec` 给出核 $K$ 的连续性以及它关于第二个变量的 theta 变换公式，故与两个连续作用及平移复合后仍连续。置 $v=x+w$，取 $l\in L$。记 $A=F(a)$、$A^\ast=F(a^\ast)$，则平移 $x\mapsto x+l$ 使核的两个自变量分别增加格向量 $A^\ast l$ 和 $Al$。由 `poincareSeries_add`，第一个自变量贡献
$\chi(A^\ast l)^{-1}\exp(-B(A^\ast l,A^\ast v)-B(A^\ast l,A^\ast l)/2)$。第二个自变量由 theta 变换贡献
$\chi(Al)\exp(B(Al,Av)+B(Al,Al)/2)$。
伴随性及 $aa^\ast=a^\ast a$ 给出 $B(Al,Av)=B(A^\ast l,A^\ast v)$，同理可把 $v$ 换为 $l$。再由 `multiplier_eq_exp`，将 $F(\beta^\ast)$ 与 $A,A^\ast$ 交换后应用同一恒等式，得 $\chi(Al)=\chi(A^\ast l)$。两因子之积为 $1$，故所得函数关于 $L$ 周期。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FGaussUnfolding.lean&view=source&end=51#L47)

### L56 IsHermitianAction.isSelfAdjoint_quotMean_pow

设 $\kappa=c-c^\ast\ne0$，记 $K$ 为 Poincaré 核，$g_a(v)=\exp B(v,F(\kappa a)v)$，并令 $\alpha=\beta^\ast\kappa-c$。取复基与坐标同构 $e:\mathbb C^d\to V$，把坐标上的 Lebesgue 测度除以 $\pi^d$ 后推到 $V$，所得测度记作 $\mu$。令 $M(a)$ 为形式 $(u,v)\mapsto B(u,F(a)v)$ 在此基中的矩阵，故 $M(a)^\ast=M(a^\ast)$。设 $A=M(\kappa c^\ast)^\ast=-M(\kappa c)$。对任意非零坐标向量 $x$，$A+A^\ast$ 在 $x$ 处的二次型等于 $B(F(\kappa)ex,F(\kappa)ex)>0$，这里用到 $\kappa^\ast=-\kappa$ 及非零元作用的单射性 `action_injective`。于是 $A$ 严格增生，$\det A\ne0$。由复高斯积分 `integral_gauss` 和 $M(\kappa c^\ast)=M(\kappa)[F(c^\ast)]$，
$$
\int_V g_c\,d\mu=\frac1{\det A}
=\frac1{\overline{\det M(\kappa)}\,\overline{\det F(c^\ast)}} .
$$
$A$ 的 Hermitian 部分正定，其二次型有一个下界，为某个正常数乘以坐标向量的欧氏范数平方。因此 $g_c$ 的绝对值由可积的实高斯函数控制，$g_c$ 的任意平移及常数倍也可积。 [严格增生矩阵的复高斯积分](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean#l54-integral_gauss)

先证明 $g_\alpha$ 在 $\kappa^{-1}L$ 上只依赖模 $L$ 的类。对 $x\in\kappa^{-1}L$ 与 $y$ 之差 $l=x-y\in L$，令 $T=F(\kappa\alpha)$，$t=Tx-TF(\beta)l$。由 $F(\kappa)x\in L$ 和各作用保格，$t\in L$。关系 $\beta+\beta^\ast=1$、$c-c^\ast=\kappa$ 给出 $\alpha^\ast=\alpha$，故 $T^\ast=-T$。将 $x=y+l$ 代入并用 $F(\beta)+F(\beta^\ast)=1$ 得
$$
B(x,Tx)-B(y,Ty)=B(l,t)-B(t,l).
$$
于是 `exp_eq_of_mem_lattice` 给出 $g_\alpha(x)=g_\alpha(y)$。

令 $H=\kappa^{-1}L/L$，为每个 $z\in H$ 固定代表元 $z_0$。映射 $(m,z)\mapsto F(\kappa)(z_0+m)$ 是 $L\times H\to L$ 的双射，因为代表元与格点之和穷尽 $\kappa^{-1}L$，而 $F(\kappa)$ 在有限维空间上可逆。在核 $K(F(c^\ast)x,F(c)x)$ 的级数中，用该双射重排。写 $w=z_0+m$，格点 $F(\kappa)w$ 那一项由 `multiplier_eq_exp` 展开为 $g_\alpha(w)g_c(x+w)$。具体地，分子与乘子合并后的指数为
$$
B(x,F(\kappa c)x)+B(x,F(\kappa c)w)+B(w,F(\kappa c)x)+B(w,F(\kappa^2\beta^\ast)w),
$$
正是这两个指数之和。利用代表元无关性和 `poincareSeries_spec` 给出的可求和性，得
$$
K(F(c^\ast)x,F(c)x)
=\sum_{m\in L}\sum_{z\in H}g_\alpha(z_0)\,g_c(x+m+z_0).
$$

该函数由 `isContPeriodic_poincareSeries` 连续且周期。对可积函数 $\sum_z g_\alpha(z_0)g_c(x+z_0)$ 应用 `quotMean_tsum_eq_integral` 展开商空间平均，再逐项平移积分。所求平均乘 $\overline{\det F(c^\ast)}$ 后等于
$$
\frac{\sum_{z\in H}g_\alpha(z_0)}
{\operatorname{covol}_{\mu}(L)\,\overline{\det M(\kappa)}} .
$$
满格的余体积是正实数。分子的四次幂由 `gauss_sum_pow_four_real` 为实数，因为二次相位 $v\mapsto B(v,F(\kappa\alpha)v)$ 的指数已证可下沉到 $H$。又 $M(\kappa)^\ast=-M(\kappa)$，取四次幂后两边相同，再取行列式，得 $\det M(\kappa)$ 的四次幂等于其共轭。故整个表达式的四次幂等于其共轭。 [把周期平均展开成整空间积分](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l111-quotmean_tsum_eq_integral) · [Gauss 和的四次幂为实数](/proof/notes?file=src%2FLib%2FShimura%2FGoodReduction%2FGaussUnfolding.lean#l18-ishermitianactiongauss_sum_pow_four_real) · [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FGaussUnfolding.lean&view=source&end=91#L56)
