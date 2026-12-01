# 正定 Theta 提升的 Schur 系数与分支期

正定双对的阿基米德权由 Schur 多项式记录。沿这些多项式取 Taylor 系数，得到作用在代数自守形式上的矩阵核。最后对块嵌入上的矩阵系数取紧群平均，将分支期化为有限阿代尔侧的类平均。

平均矩阵的等变性来自 Haar 平移，有限类平均的系数来自层指数。 [紧群上的交织平均](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean#l63-exists_intertwining_mean) · [商积分与层归一化](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean#l28-spaceintegral_eq_classintegral_of_islevel)

矩形 Schur 代换的行列式因子来自把满高度列提成公共因子。 [矩形 Schur 矩阵的右乘公式](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l168-schur_mul_right)

当秩恰好相差一时，可由两个置换核构造整数分支矩阵，并证明任何酉等变分支映射都是它的标量倍。 [整数分支矩阵与重数一](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean#l230-exists_branching_matrix)

## 权、有限 Weil 作用和抽象核

### L20 IsLiftWeight

设源秩为 $n$，目标秩为 $m$，要求 $n<m$。每个无限位 $\tau$ 的图形中，高度严格介于 $n$ 与 $m$ 间的列数为零。令 $\kappa_\tau(h)$ 为高度 $h$ 的列数，源指数须满足 $e_\tau=e_{b,\tau}+\kappa_\tau(n)$。后一项是矩形 Schur 矩阵右乘时出现的行列式幂。 [Lean 源码 · 定义两个秩之间的适配条件及源指数](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=21#L18)

### L30 schurCoeffPoly

令 $Z_\tau$ 为符号矩阵，$S_\kappa(Z)$ 为矩形 Schur 矩阵。选目标系数行 $A^{\mathsf T}$ 与源列 $\xi$，定义多项式 $P_{A,\xi}(Z)=A^{\mathsf T}S_\kappa(Z)\xi$。它分别对 $A$ 和 $\xi$ 线性。 [Lean 源码 · 以常系数行列收缩符号 Schur 矩阵](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=30#L28)

### L34 Space.heisFinPart

有限数据空间对有限 Heisenberg 平移稳定。将该平移限制到这个子空间，得到其线性自映射。 [Lean 源码 · 用有限部分的平移闭性限制算子](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=35#L32)

### L39 pairWeilFinite

给源、目标两个有限群元补上阿基米德恒等分量，再作用带扭转的双对 Weil 算子。其 Hom 群元只有有限分量，所以保持有限数据空间。乘上的字符是标量，也保持该空间。对全过程取限制，仍保持单位和复合，得到有限表示。 [Lean 源码 · 将两侧的有限群元嵌入并限制到有限数据](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=42#L37)

### L47 Kernel

抽象核由数据空间 $S$ 上的两侧有限群表示 $\omega$ 及线性矩阵核 $J:S\to\operatorname{Hom}(W_n,W_m)$ 组成。若 $\gamma,\delta$ 是两侧有理点，则要求

$$
J(\omega(\gamma_f,\delta_f)\Phi)\,\rho_n(\gamma)\xi
=\rho_m(\delta)J(\Phi)\xi,
$$

其中 $\rho_n,\rho_m$ 是有理点在各自权空间的作用。还要求每个数据轨道函数的右稳定子开。 [Lean 源码 · 记录矩阵核的有理等变性与光滑性](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=52#L44)

### L57 Kernel.ω_ω

因为 $\omega$ 是表示，先作用 $\omega(q)$ 再作用 $\omega(p)$ 等于作用 $\omega(pq)$。 [Lean 源码 · 应用表示的乘法关系](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source#L57)

### L63 Kernel.integrand_mem_smoothInvariants

固定 $\Phi,\phi,h$，考虑 $g\mapsto J(\omega(g,h)\Phi)\phi(g)$。若左乘源有理点 $\gamma_f$，代数形式的值同时变成 $\rho_n(\gamma)\phi(g)$。用 L47 的等变式并令目标有理点取单位，两处改变恰好抵消。有理左不变性成立。

在右侧同时取固定 $\phi$ 的开子群和经 $k\mapsto(k,1)$ 拉回的数据稳定子。二者的交开，且其中的元素保持被积函数，所以它的右稳定子开。 [Lean 源码 · 对有理左平移使用核等变性并取右稳定子的交](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=67#L60)

### L73 Kernel.lift

对源层 $K$ 归一化体积为 $1$，定义

$$
\operatorname{Lift}(\Phi,\phi)(h)
=\int_{\Gamma_f\backslash G_f}J(\omega(g,h)\Phi)\phi(g)\,dg .
$$

该积分用有限双陪集的类平均实现，L63 给出所需的光滑有理不变性。目标端在固定 $\Phi$ 的开右子群下不变。左乘目标有理点时，用核等变式将目标权作用移到积分外，得到目标代数形式的变换律。积分与两变量的加法和复标量相容，所以此提升双线性。 [Lean 源码 · 构造类平均并验证目标形式的光滑性及有理协变性](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=79#L71) · [双陪集类平均的定义](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l32-classintegral)

### L84 Kernel.lift_equivariant

以 $\omega(a,b)\Phi$ 作数据，同时将 $\phi$ 右平移 $a$。被积函数的两处源变量都变成 $ga$，目标变量变成 $hb$。源类平均在 $g\mapsto ga$ 下不变，故所得目标形式就是原提升的右平移 $b$。 [Lean 源码 · 在源类平均中作右平移换元](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=85#L81)

## 用 Schur 系数实现矩阵核

### L87 coe_map_conj_inv_eq_transpose

对正定酉矩阵 $u$，$u^{-1}=u^*=\overline{u}^{\mathsf T}$。逐项取复共轭便得 $\overline{u^{-1}}=u^{\mathsf T}$。 [Lean 源码 · 将酉矩阵的逆换成共轭转置](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=88#L87)

### L91 dotProduct_schurJet_mulVec

矩阵 $J(F)$ 的第 $(i,j)$ 项是对 $F$ 沿多项式 $S_\kappa(Z)_{ij}$ 取 jet。计算 $A^{\mathsf T}J(F)\xi$，由 jet 对多项式线性，可先把各多项式乘以 $A_i\xi_j$ 再求和。这个和是 $P_{A,\xi}$，故所得为 $\operatorname{jet}_{P_{A,\xi}}(F)$。 [Lean 源码 · 将行列收缩移入线性的 jet 运算](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=92#L90)

### L97 map_schurJet

环同态 $\varphi:R\to S$ 与沿固定多项式取 jet 相容，只需同时映射多项式和幂级数的系数。适配秩条件又给出 Schur 矩阵的基变换公式，因此 $\varphi$ 逐项作用在 $J(F)$ 上等于从 $F$ 的像重新取 Schur jet。 [Lean 源码 · 复合 jet 与 Schur 矩阵的基变换公式](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=99#L96)

### L102 eval_schurCoeffPoly

对符号矩阵的各变量代入给定矩阵族 $Z$。求值同态固定 $A,\xi$ 的系数，并由 Schur 基变换公式把符号 Schur 矩阵送到 $S_\kappa(Z)$。结果为 $A^{\mathsf T}S_\kappa(Z)\xi$。 [Lean 源码 · 将多项式求值移过 Schur 矩阵](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=104#L101)

### L110 realPairWeil_schurCoeffPoly

在定号双对上，实 Weil 算子把符号矩阵 $Z_\tau$ 改成 $y_\tau^{\mathsf T}Z_\tau(x_\tau^{-1})^{\mathsf T}$，并乘以 $\prod_\tau\det(y_\tau)^{e_{a,\tau}}\det(x_\tau)^{-e_{b,\tau}}$。由 L87，左方的 $y_\tau^{\mathsf T}$ 是 $\overline{y_\tau^{-1}}$，右方的 $(x_\tau^{-1})^{\mathsf T}$ 是 $\bar x_\tau$。把这些方阵从 Schur 矩阵内提出，有

$$
S_\kappa(\bar y^{-1}Z\bar x)
=\left(\prod_\tau\det(\bar x_\tau)^{\kappa_\tau(n)}\right)
 S_\kappa(\bar y^{-1})S_\kappa(Z)S_\kappa(\bar x).
$$

酉行列式满足 $\det(\bar x_\tau)=\det(x_\tau)^{-1}$。所以右侧的额外行列式幂与源扭转合并为指数 $e_{b,\tau}+\kappa_\tau(n)=e_\tau$。目标扭转则与 $S_\kappa(\bar y^{-1})$ 合成目标共轭 Weyl 作用。在 $A^{\mathsf T}$ 和 $\xi$ 上吸收左右矩阵，即得到新的两个系数分别为 $A^{\mathsf T}\rho_m(y^{-1})$ 与 $\rho_n(x)\xi$。 [Lean 源码 · 展开实 Weil 代换并整理 Schur 乘法及行列式指数](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=118#L107) · [矩形 Schur 矩阵右乘公式](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l168-schur_mul_right)

[Lean 源码](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=120#L110)

### L124 schurJet_jetSeries_eq_smul

缩放后的 Taylor 级数 $T_c f$ 把次数为 $r$ 的系数乘以 $c^r$。因此沿多项式取 jet 时，等价于相对 $T_1 f$ 将多项式的变量乘以 $c$。Schur 矩阵的缩放公式给出所有条目同时乘以 $c^L$，其中 $L=\sum_\tau\sum_{h<m}h\kappa_\tau(h)$。故 $J(T_c f)=c^L J(T_1 f)$。 [Lean 源码 · 把 Taylor 缩放送入 Schur 矩阵，再提出总次数](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=128#L120)

[Lean 源码](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=130#L124)

### L133 thetaKernel

在两侧标准正定空间上，以 L39 的有限表示作用于有限数据 $\Phi$，并取矩阵核 $J_c(\Phi)=J(T_c\Phi)$。假设两侧自守字符在无穷位的权分别为对应的目标、源指数。要验证 L47 的有理等变性，由 L124 先证明 $c=1$ 时的恒等式，再乘同一个 $c^L$。

取任意系数行 $A^{\mathsf T}$ 与源列 $\xi$。由 L91，$A^{\mathsf T}J_1(\Phi)\xi$ 等于将阿基米德 Fock 向量 $P_{A,\xi}$ 与有限数据合成后取 $\theta$。对两个有理点施加 Weil 作用，整体的 $\theta$ 不变。其有限部分把 $\Phi$ 变成 $\Phi'=\omega(\gamma_f,\delta_f)\Phi$，其无穷部分由 L110 把两系数变成 $A^{\mathsf T}\rho_m(\delta^{-1})$ 与 $\rho_n(\gamma)\xi$。故

$$
A^{\mathsf T}J_1(\Phi)\xi
=A^{\mathsf T}\rho_m(\delta^{-1})J_1(\Phi')\rho_n(\gamma)\xi.
$$

因为 $A$ 和 $\xi$ 任意，这就是所需的矩阵等变关系。有限数据在源、目标两侧各有一个开层，使两层的乘积固定该数据，所以数据的右稳定子开。 [双对 Weil 作用固定有限数据的两侧层](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FDatumLevel.lean#l12-exists_level_pairweil) · [Lean 源码 · 用有限与无穷位分解、Theta 有理不变性及开层构造核](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=141#L130)

## 分支周期的紧群平均

### L151 integral_algFormCoeff_blockEmb

设 $V$ 为标准正定空间，$j$ 为将小秩群与一维酉群作块对角嵌入的映射。设 $A$ 张成从大秩权空间到小秩权空间的分支映射。固定小秩向量 $c$ 和大秩线性泛函 $t$。将待积分函数写成 $\Phi(x,h)=L_h(\rho_0(x)c)$，其中 $x$ 是小秩无穷位群元，$h$ 是其有限分量。令 $v_h$ 为代数形式 $\psi$ 在有限块嵌入 $j((1,h),(1,u))_f$ 上的值。

大秩矩阵系数在该点的无穷位部分为 $t(\rho(j(x,1)^{-1})v_h)$。令 $M$ 为秩至多一的矩阵 $v\mapsto t(v)c$。对固定 $h$，两个系数的乘积便等于

$$
L_h\bigl(\rho_0(x)\,M\,\rho(j(x,1))^{-1}v_h\bigr).
$$

在紧的无穷位群上平均，得到一个矩阵 $B$，其满足 $B\rho(j(x,1))=\rho_0(x)B$。逐项共轭在酉群上是双射，因此对共轭 Weyl 作用的这个等变关系也可表为原 Weyl 作用的分支关系。由 $A$ 的张成条件，$B=C A$，其中 $C$ 只依赖原先固定的矩阵系数和平均。故无穷位平均等于 $C L_h(A v_h)$。 [Lean 源码 · 对秩一矩阵作紧群平均并使用分支空间的张成条件](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=163#L148) · [紧群平均得到交织矩阵](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean#l63-exists_intertwining_mean)

为应用无穷位和有限位的积分分解，先检查整个被积函数自守。大秩矩阵系数沿 $j$ 拉回保持连续性。有理左不变性沿有理块嵌入保留，有限平移的开稳定子沿有限块嵌入取原像仍开。与自守的 $\Phi$ 相乘即满足分解公式。标准整层 $K_f$ 的体积为 $1$，把有限类平均改用 $\operatorname{vol}(K)=1$ 时，外面乘以 $[K_f:K]^{-1}$。代入上述无穷位平均，原周期等于

$$
\frac{C}{[K_f:K]}\,
\operatorname{classIntegral}_{\Gamma_f,K}\bigl(h\mapsto L_h(A v_h)\bigr).
$$

[Lean 源码 · 验证限制后的自守性，再应用类平均与层体积换算](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=172#L164) · [标准空间上的积分与类平均比较](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean#l28-spaceintegral_eq_classintegral_of_islevel)

[Lean 源码](/?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean&view=source&end=172#L151)
