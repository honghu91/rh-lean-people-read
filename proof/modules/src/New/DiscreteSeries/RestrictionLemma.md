# 深层 Poincaré 周期与双系数积分下界

### L25 norm_poincare_period_sub_le

设 $F$ 为 $V$ 上的有界自守函数，$|F|\le S$，且在主同余层 $K(a)$ 上不变。把 $V$ 嵌入 $Z=V\oplus\langle1\rangle$，记新增基向量为 $e_*$。以参数 $l$ 的共轭离散级数系数构造无穷处测试函数 $\varphi$，两侧按 $\alpha,\omega$ 平移。有限端用较大群主层的指示函数。令 $\psi_g(r)=\varphi(g\,\iota(r))$，其中 $\iota$ 嵌入较小群。所求是将 Poincaré 级数与 $F$ 的周期写成 $v\,\operatorname{realConv}(\psi_1,F)(x)$ 加误差，其中 $v=\operatorname{vol}K(a)$，且误差模不超过 $10vLS/d$。这里尺度 $d\ge10$。 [Lean 源码 · 周期、层和秩的假设](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=40#L21)

**在每个实轨道上控制积分。** 用大间距的系数衰减及两次固定平移的算子范数，逐无穷位得到 $\psi_g$ 绝对可积。更具体地，若 $t\le\prod_w\|(g\iota(r))_w\|_{\rm op}$ 对所有 $r$ 成立，则

$$
\int|\psi_g(r)|\,dr\le L\,t^{-A}.
$$

这里 $L$ 是命题中的显式乘积。证明把一半衰减用于给定下界 $t$，另一半用可积的算子范数衰减积分控制。取 $g=1,t=1$ 得主项卷积所需的可积性。 [Lean 源码 · 分离统一衰减和可积衰减](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=57#L41) · [算子范数衰减的积分](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean#l66-integral_decay_le)

**有贡献的有理陪集互相分离。** 选较大有理群模较小有理群的陪集代表 $\gamma$，以 $y_\gamma=\gamma e_*$ 标记。这个向量确定陪集，因为固定 $e_*$ 的群就是嵌入的较小群。只保留能在某个较小群平移后满足有限主层条件的代表。把 $y_\gamma$ 写到以 $x$ 移动后的格坐标中，令 $f_\gamma$ 为其实坐标。有限层条件使任意两个有贡献代表的向量差属于 $a$ 倍的移动格。扩张的正号直线第一极小值为 $1$，而原第一极小值 $\lambda(x)$ 截于 $1$，故直和的第一极小值至少为 $\lambda(x)$。再用每个无穷嵌入的 $|a|\ge R$，得

$$
\|f_\gamma-f_{\gamma'}\|\ge R\lambda(x)\ge d^2
\quad(\gamma\ne\gamma').
$$

恒等代表 $o$ 的实坐标只有额外直线方向，$\|f_o\|\le d$，故其他代表满足 $\|f_\gamma\|\ge d^2/2$。 [Lean 源码 · 有限层条件给格距离下界](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=91#L58)

**展开并估计非恒等项。** 对每个有贡献的 $\gamma$，先移到满足有限主层条件的点，再积分。较小群有限端的指示函数给同一个体积 $v$。实端算子范数的乘积至少为 $\|f_\gamma\|/d$，因为它将最后一列的单位方向送到相应的实坐标。由 $|F|\le S$，非恒等项的绝对积分至多 $vLS(d/\|f_\gamma\|)^A$。实坐标维数为 $2f(\#n+1)$，题设 $A$ 比它至少大 $2$。分离点求和给 $\sum_{\gamma\ne o}\|f_\gamma\|^{-A}\le(10/d^2)^A$。因此绝对收敛，许可展开周期并交换和与积分，且非恒等项总误差至多 $vLS(10/d)^A\le10vLS/d$。 [Lean 源码 · 逐陪集的积分及绝对收敛](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=113#L92) · [分离点的幂次和](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l141-tsum_inv_pow_le_of_separated)

恒等陪集把有限端限制为 $K(a)$。$F$ 在此层不变，积分给体积因子 $v$。实端余下的就是以 $\psi_1$ 为核在 $x$ 处求值的卷积。将这一项和全部误差合并即得命题。 [Lean 源码 · 恒等陪集的卷积主项](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=124#L114)

[Lean 源码](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=124#L25)

### L134 IsTwoFactor.laplace_method

设两秩为 $n,m>0$，$N=(n+m)^2$，$\nu$ 为右不变且在紧集上有限的 Borel 测度。记 $\theta$ 为带相位的双系数被积函数，$g_L,g_R$ 为 $j(s)$ 的两个分量，置 $G(s)=2/\|g_L\|_{\rm op}$。大间距与纯虚相位给 $|\theta(s)|\le G(s)^c$，其中 $c\le18N$。因 $j_L$ 为适当映射且 $8N>8n^2$，算子范数的积分衰减界表明取 $c=8N$ 可得可积性。局部矩阵展开用 Frobenius 范数，覆盖和积分衰减用算子范数。 [Lean 源码 · 衰减及可积性的输入](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=153#L128) · [算子范数的积分衰减界](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean#l66-integral_decay_le)

**逐点控制积分实部。** 令 $T=N\log\beta$，$r=10^{-13}/T$，$d=\exp(-100T)$。若 $G(s)\le\beta^{-5}$，则 $|\theta|\le G^{18N}\le\beta^{-50N}G^{8N}$。否则 $d\le\beta^{-50N}G^{8N}$，此时分两种局部情形。若两分量异号块的范数平方之和超过 $r^2$，四次幂衰减给 $|\theta|^4\le(1+r^2)^{-h}$。用 $\log(1+r^2)\ge r^2/2$ 和 $h\ge10^{30}T^3$，得 $|\theta|\le d$。 [Lean 源码 · 用远离对角块的衰减控制负实部](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=178#L154) · [异号块的四次幂界](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean#l102-norm_dscoeff_pow_four_le)

若上述异号块之和至多 $r^2$，共同零权变换给保持 $\theta(s)$ 的代表，使两矩阵离单位元至多 $10r$。两边都可用高斯形状定理。右边的共轭系数是参数 $-k$ 的系数，故两指数相位的乘积由矩阵对数的权迹差给出，恰被 $\exp(-\phi)$ 消去。剩余值为 $(\kappa_1+\epsilon_1)(\kappa_2+\epsilon_2)$，其中 $0\le\kappa_i\le1$，$|\epsilon_i|\le\kappa_i/10+d$。展开可知它与 $K=\kappa_1\kappa_2$ 的距离至多 $K/4+4d$。于是 $|\theta|\le 2\operatorname{Re}\theta+32d$。连同前两种情形，统一有

$$
4|\theta|\le8\left(\operatorname{Re}\theta+16\beta^{-50N}G^{8N}\right).
$$

[Lean 源码 · 近单位元的两个高斯与相位抵消](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=172#L160) · [保持被积函数的零权变换](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean#l119-istwofactorexists_near_one) · [高斯形状的证明](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FGaussianShape.lean#l48-dscoeff_gaussian_shape)

**从小球取得主贡献。** 写 $M_1=\nu\{\|g_L-I\|_{\rm op}\le1\}$。这一区域内 $\|g_L\|_{\rm op}\le2$ 且 $\|g_R\|_{\rm op}\le\beta+1$。对两矩阵的直和用覆盖引理，取半径参数 $R=\beta+1$、缩放参数 $D=200\beta^5$、覆盖常数 $\beta^8$。于是 $M_1\le\beta^{16N}$ 倍的共同小球测度，其中两个增量范数都至多 $(200\beta^5)^{-1}$。该球上两个系数范数都至少 $1/2$，故 $4|\theta|\ge1$。对逐点实部界积分，得到

$$
M_1\le8\beta^{16N}\left|\int\theta\,d\nu\right|
   +128\beta^{-34N}\int G^{8N}\,d\nu .
$$

尾积分至多 $16^{8N}M_1$，且 $\beta\ge10^{12}$ 使余项系数小于 $1/2$。移到左边并用 $16\beta^{16N}\le\beta^{20N}$，得到所求下界。 [Lean 源码 · 覆盖小球、积分并吸收尾项](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=192#L179) · [覆盖引理](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean#l39-measure_ball_le_covering)

[Lean 源码](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=192#L134)

### L200 IsSteep.exists_isTwoFactor_restriction

设左参数的非零权为 $\lambda_i\in[-3B,-B]$，共有偶数 $M$ 项。右参数先取负，并逆序读其非零权，得到 $M+1$ 个正权 $\alpha_a\in[B,3B]$。将 $\alpha_a$ 依序放在 $\lambda_i$ 前组成严格递减的 $2M+1$ 个整数节点 $x_y$，节点差的绝对值至多 $6B$。目标是构造签名酉矩阵 $\omega$，使共轭后的嵌入在原秩上的压缩权为左权。 [Lean 源码 · 将两组权组成插值节点](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=212#L196)

令 $c_y^2=|\prod_{z\ne y}(x_y-x_z)|$，故 $c_y\ge1$。写 $P_-(t)=\prod_i(t-\lambda_i)$，$P_{+,a}(t)=\prod_{b\ne a}(t-\alpha_b)$，定义

$$
d_a=(-1)^aP_-(\alpha_a)/c_a,\qquad
R_{ya}=d_aP_{+,a}(x_y)/c_y.
$$

在正节点行上 $R_{ba}=\delta_{ba}$，因为在 $a$ 处的乘积恰为带相应符号的 $c_a^2$，而其他正节点是该多项式的根。对 $P_{+,a}P_{+,b}$ 用 Lagrange 首项系数公式。它是 $2M$ 次首一多项式，所以

$$
\sum_y(-1)^yR_{ya}R_{yb}=d_a d_b.
$$

取出正节点行，再用 $M$ 偶数，得到 $\sum_i(-1)^i R_{M+1+i,a}R_{M+1+i,b}+d_a d_b=(-1)^a\delta_{ab}$。因此以负节点行及最后一行 $(d_a)$ 组成的块保持两侧签名型。在共同的 $X$ 块取恒等，并按原编号反转右侧权，便得到所需酉矩阵 $\omega$。反序保持交替符号是因为 $M$ 为偶数。各条目由不超过 $2M$ 个大小至多 $6B$ 的因子控制，分母至少 $1$，从而算子范数满足给定的 $(n+1)^2(6B)^{2M+1}$ 上界。 [Lean 源码 · 插值正交性、构造酉矩阵及其范数](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=234#L209) · [Lagrange 首项系数公式](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean#l106-exists_lagrange_weights)

**验证相位恒为零。** 在负节点行 $\lambda_i$，有

$$
(\alpha_a-\lambda_i)R_{M+1+i,a}
=-\frac{\prod_b(\lambda_i-\alpha_b)}{c_{M+1+i}}\,d_a.
$$

右边是一个固定列乘最后一行。于是 $\omega$ 将右权对角作用送成左权对角作用加一个经过新增直线的秩一项。压缩回原空间时，涉及新增直线的这一项消失。对 $j(s)=(s,\omega^{-1}(s\oplus I)\omega)$，用迹的循环性可知权迹差为零，普通迹也相等。右权是零或在 $[B,3B]$ 中，符合右侧条件。因 $\omega$ 在共同 $X$ 块上恒等，每个 $U(X)$ 可同时实现为两个分量的同一零权块。右增量由公式直接是 $\omega^{-1}((s-I)\oplus0)\omega$。这些条件构成所需的双系数假设。 [Lean 源码 · 压缩对角作用与其余条件](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=243#L226)

[Lean 源码](/?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean&view=source&end=243#L200)
