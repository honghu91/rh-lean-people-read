# 离散系列核的投影、正性与系数刚性

记 $G$ 为带给定符号型的实酉群，$K$ 为最大紧子群。用 $l$ 表示两倍的 Harish–Chandra 参数，以 $\Lambda$ 表示最低 $K$ 型，$\psi_l$ 表示归一化系数。离散系列核是 $e_l=d_l\overline{\psi_l}$，其中 $d_l$ 为形式次数。对表示 $\pi$ 写 $\pi(f)$ 为沿群对 $\pi(g)$ 按 $f(g)$ 加权的积分。

### L17 continuous_dsKernel

系数 $\psi_l$ 连续。离散系列核由它取共轭再乘固定的形式次数得到，因此连续。 [Lean 源码 · 由系数的连续性得到核的连续性](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=17#L17)

### L21 conj_dsKernel_neg

在参数满足间隔条件时，$\psi_{-l}=\overline{\psi_l}$。取负保持形式次数，因为归一化中用的是系数绝对值的平方积分。把两条关系代入 $e_{-l}$ 的定义，得到 $\overline{e_{-l}}=e_l$。 [系数在参数取负时共轭](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiBasic.lean#l45-dscoeff_neg) · [Lean 源码 · 比较两个核及其形式次数](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=22#L19)

### L26 integratedRep

以 Haar 测度取算子族 $g\mapsto f(g)\pi(g)$ 的强积分。在 Banach 空间上，若每个向量对应的被积函数都可积，则强积分的作用为 $\pi(f)x=\int_G f(g)\pi(g)x\,dg$。下方用算子增长估计得到这一可积性。 [强积分在向量上的求值](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l74-strongintegral_apply) · [Lean 源码 · 用强积分定义加权表示算子](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=26#L24)

### L35 re_integral_pos

设复函数 $f$ 可积，测度非零，且 $\operatorname{Re}f$ 处处严格正。取实部与积分可交换。实部的非负函数在全空间非零，故其非零支撑的测度非零。非负可积函数的积分严格为正。 [Lean 源码 · 对实部使用正积分判据](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=37#L35)

### L44 HCParam.IsKHighest.integral_conj_weightMinors_smul

设 $v$ 为权重 $\nu$ 的紧最高向量，$\nu$ 与由 $-l$ 给定的紧 Borel 次序相容，且 $\pi$ 沿嵌入 $\iota$ 的导数作用是 $\rho$。对连续线性泛函 $\varphi$，群系数 $k\mapsto\varphi(\pi(k)\iota v)$ 的导数由 $\rho$ 给出。对角权重和紧升方向的消失正给出 Borel 权重关系，可对该系数应用紧群的权重子式积分式。记 $m_\nu$ 为权重子式，$c_\nu=\int_K|m_\nu(k)|^2\,dk$。于是

$$
\int_K\overline{m_\nu(k)}\,\varphi(\pi(k)\iota v)\,dk
=c_\nu\,\varphi(\iota v).
$$

[引用引理 · 按权重子式平均全纯系数](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean#l191-isholofweightintegral_mul_conj_weightminors) · [Lean 源码 · 将紧最高权条件用于表示系数](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=48#L39)

### L51 integrable_smul_rep

设 $f(g)\|g\|^A$ 可积，且 $g\mapsto\pi(g)x$ 连续，$\|\pi(g)\|\le C\|g\|^A$。群矩阵可逆，其范数严格为正，所以第一个条件给出标量权重可测。因而 $f(g)\pi(g)x$ 可测，其范数由 $C\|x\|\cdot |f(g)|\|g\|^A$ 控制，故可作向量积分。 [Lean 源码 · 用加权核的可积性控制向量积分](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=53#L50)

### L57 map_integratedRep

在 L51 的条件下，对任意有界线性算子 $T$，可将 $T$ 与向量积分交换，并用线性把 $f(g)$ 提出。于是 $T(\pi(f)x)=\int_G f(g)T(\pi(g)x)\,dg$。 [数学证明 · 向量积分的可积性](#l51-integrable_smul_rep) · [Lean 源码 · 将有界线性算子移入积分](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=58#L55)

### L64 HCParam.HasLargeGap.isIdempotentKernel_dsKernel

设秩为正，且 $l$ 满足 $500n^3+A$ 的间隔要求。积分估计取零阶，给出 $e_l\in L^1$。由 $\psi_l(g^{-1})=\overline{\psi_l(g)}$，得到 $e_l(g^{-1})=\overline{e_l(g)}$。又因 $\psi_l(1)=1$、$d_l>0$，有 $e_l(1)=d_l\ne0$。Schur 正交关系是

$$
d_l\int_G\psi_l(xza)\overline{\psi_l(z)}\,dz
=\psi_l(x)\psi_l(a).
$$

取相应的逆元并代入 $e_l=d_l\overline{\psi_l}$，可得 $\int e_l(z)e_l((zx)^{-1}y)\,dz=e_l(x^{-1})e_l(y)/e_l(1)$。在 $x=1$ 时即为卷积幂等。 [系数的 Schur 正交关系](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean#l116-dscoeff_schur_orthogonality) · [Lean 源码 · 检查离散系列核的幂等字段](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=67#L62)

### L71 HCParam.HasLargeGap.exists_bump_conv_dsKernel

紧支撑平滑引理给光滑紧支撑函数 $\alpha$，使 $\int_G\alpha(x^{-1})\psi_l(gx)\,dx=\psi_l(g)$。以 $g^{-1}$ 代入，乘形式次数。利用 $d_l\psi_l(g^{-1}x)=e_l(x^{-1}g)$，得到 $\alpha(\cdot^{-1})*e_l=e_l$。 [Lean 源码 · 先用平滑引理固定生成系数，再取逆](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=73#L69)

### L80 exists_integration_by_parts

对参数 $-l$ 的离散系列系数模中的 $f$，定义算子 $P(f)=d_l\pi(f)$。由该模的加权可积性和 L51，这给出线性映射；在生成元 $\psi_{-l}$ 上有 $P(\psi_{-l})=\pi(e_l)$。

沿实酉 Lie 代数方向 $Y$，对乘积

$$
f(g\exp(tY))\,\pi(g\exp(tY))\iota v
$$

作一元求导。导数是由 $Y$ 作用于 $f$ 的项与由 $\rho(Y)$ 作用于 $v$ 的项之和。对 $t\in[0,1]$ 用微积分基本定理，再对 $g$ 积分。两端的群积分因 Haar 测度右不变而相同。导数的两项可积，由系数模的加权可积性、表示增长界和每个 $t$ 的群右换元得到。因此两项积分之和为零。再用复 Lie 代数由实酉 Lie 代数复化而来，得

$$
P(f)\iota(\rho(Y)v)=-P(Yf)\iota(v)
$$

对所有复 Lie 代数方向成立。 [Lean 源码 · 沿右平移曲线求导并交换两重积分](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=93#L77)

### L95 integratedRep_dsKernel_casimir

将 L80 对每一项 $\rho(E_{ab})\rho(E_{ba})$ 应用两次，两个负号相消，核一侧的作用次序对换。对 $(a,b)$ 求和时交换指标，得到生成系数上的完整 Casimir。参数 $-l$ 的生成系数在 Casimir 下的特征值为 $c(-l)=c(l)$，因此

$$
\pi(e_l)\iota(\Omega v)=c(l)\,\pi(e_l)\iota(v).
$$

[引用引理 · 生成系数的 Casimir 特征值](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FCasimirOnPsi.lean#l21-casimir_dscoeffsmooth) · [Lean 源码 · 两次分部积分并交换求和指标](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=99#L95)

### L101 integratedRep_eq_zero_of_notMem_rootCone

设 $v$ 为权重 $\nu$ 的行紧最高向量，且 $\nu-\Lambda$ 在参数 $l$ 的根锥之外。固定群元 $y$，令 $z=\iota v$。可假设 $z\ne0$。不变正定形式 $B$ 下同号的 $E_{ab}$ 与 $E_{ba}$ 互为伴随。把一个紧升降对的交换子作用于最高向量，得到相应的权重差是平方范数除以 $\|z\|_B^2$，所以 $\nu$ 是适合 L44 的紧支配权。

取任意测试向量 $w$，由群积分和取逆换元，$B(w,\pi(e_l)\pi(y)z)$ 等于 $d_l$ 乘 $\int_G\psi_l(g)B(w,\pi(g^{-1}y)z)\,dg$。乘 $c_\nu>0$，并用 L44 把 $c_\nu$ 吸收到 $K$ 平均，所得双重积分为

$$
\int_G\int_K\psi_l(g)\overline{m_\nu(k)}
 B(w,\pi(g^{-1}yk)z)\,dk\,dg .
$$

作 $g=ykh$ 的群左换元。矩阵系数因 $B$ 不变而有界，$\psi_l$ 可积，$K$ 紧，故可交换积分。内层现在含 $\int_K\overline{m_\nu(k)}\psi_l(ykh)\,dk$，它由根锥外的权重投影公式恒为零。于是对所有 $w$ 的配对都为零，正定性推出 $\pi(e_l)\pi(y)z=0$。 [引用引理 · 根锥外的系数投影为零](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FKTypeProjection.lean#l21-integral_conj_weightminors_mul_dscoeff) · [Lean 源码 · 用紧群平均并重排群积分](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=116#L101)

### L118 re_integratedRep_dsKernel_pos

设 $z_0=\iota v$ 是最低 $K$ 型最高向量，并假设对每个正定酉矩阵 $z$ 有 $B(z_0,\pi(z)z_0)>0$。记 $b(g)=B(z_0,\pi(g)z_0)$、$m=m_\Lambda$、$c_\Lambda=\int_K|m|^2>0$。L44 给出关于同一个向量的右平均

$$
\int_K\overline{m(u)}\,b(gu)\,du=c_\Lambda b(g).
$$

再用 $B$ 的不变性及共轭对称性，给出左平均 $\int_Km(k)b(k^{-1}g)\,dk=c_\Lambda b(g)$。要计算 $\int_G e_l(g)b(g)\,dg$，利用 Haar 测度不变性，先在 $g$ 上加入 $k^{-1}gu$ 的双侧紧群平均。这不改变总积分，且可积性允许交换积分。

固定 $g=\kappa z$ 的极分解。向双侧平均中的 $e_l(k^{-1}gu)$ 代入极分解的系数公式。其第三个紧群变量记 $q$，分母为 $M(q,z)=m_{-\operatorname{paramAddRho}(l)}(q^*zq)$。分母严格为正，因为 $q^*zq$ 正定，主子式及其比值都正。令 $k=\kappa q k'$、$u=q u'$，并用 $m(k'^{-1})=\overline{m(k')}$。于是双侧平均的分子依次按上述左、右平均给 $c_\Lambda^2 b(q^{-1}zq)$。连同原公式的 $1/c_\Lambda$，得到

$$
d_l c_\Lambda\int_K
 \frac{b(q^{-1}zq)}{M(q,z)}\,dq .
$$

每个 $q^{-1}zq$ 都正定，分子由假设严格为正。故双侧平均对每个 $g$ 实部严格为正，最后的群积分也严格为正。 [引用引理 · 离散系列系数的极分解公式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiBasic.lean#l28-dscoeff_polar) · [数学证明 · 处处正实部的积分](#l35-re_integral_pos) · [Lean 源码 · 平均紧群角度后留下正定方向的配对](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=137#L118)

### L150 coeff_eq_dsCoeff_of_isKHighest

设 $v$ 是权重为最低 $K$ 型 $\Lambda$ 的紧最高向量，$x=\iota v$ 满足 $\iota(\Omega v)=c\,x$，$c\ge c(l)$。目标是识别 $B(x,\pi(g)x)$。先用正定形式 $B$ 将表示空间视为内积空间，再在 $\iota$ 的像中取由 $x$ 生成的 Lie 代数模。Lie 代数作用可降到像上，因为各矩阵单位都有带符号的伴随，所以核被这些算子保持。完整 Casimir 居中，在生成模上以 $c$ 作用，因而符合统一下界 $c(l)$。 [Lean 源码 · 用伴随把作用搬到像上，并在生成模验证 Casimir 下界](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=159#L144)

把这个生成模与参数 $l$ 的离散系列系数模作正交直和。设 $p=\psi_l$ 为后者中范数 $1$ 的生成元，取 $b=(x,p)$ 与 $a=(x,-\|x\|_B^2p)$。两个向量各分量的紧最高权都为 $\Lambda$，所以紧 Casimir 在 $a$ 上是同一个最低紧型的特征值。$a$ 与 $b$ 正交，且每个紧降算子作用后的向量仍与 $a$ 正交，因为它的伴随是消去 $a$ 的紧升算子。因此 $a$ 正交于由 $b$ 生成的第零层紧模。紧 Casimir 的正交传播引理将这种正交性推到每个 Lie 代数次数层。 [引用引理 · 紧 Casimir 将正交性推到所有生成层](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirGrowth.lean#l94-mem_orthogonal_filtration_of_casimirk) · [Lean 源码 · 在两个模的直和中选最高向量与正交测试向量](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=176#L160)

对直和定义系数差

$$
C_g(v_1,v_2)=B(x,\pi(g)v_1)-\|x\|_B^2\,v_2(g).
$$

它对两分量满足 Lie 导数公式。因为 $\pi$ 保持 $B$，系数模的逐点评价范数也有统一上界，故 $C_g$ 一致有界。在 $g=1$ 时，它就是和 $a$ 配对，故消去 $b$ 生成的所有次数层。解析向量引理给出 $C_g(b)=0$ 对所有 $g$ 成立。即 $B(x,\pi(g)x)=B(x,x)\psi_l(g)$。 [引用引理 · 系数映射在全部生成层为零则消失](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FAnalyticVectors.lean#l17-hcparamiskhighestcoeffmap_eq_zero) · [Lean 源码 · 用解析向量消去系数差](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=176#L166)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=176#L150)

### L185 integratedRep_fix_of_isKHighest

沿用 L150 的最低紧型和 Casimir 下界，设 $f$ 加权可积且 $f*e_l=e_l$。令 $x=\iota v$。对任意 $y$，用酉不变性及 L150，

$$
B\bigl(\pi(y)x,\pi(f)x\bigr)
=B(x,x)\int_G f(z)\psi_l(y^{-1}z)\,dz
=B(x,x)\psi_l(y^{-1}).
$$

最后一步是把 $e_l(z^{-1}y)=d_l\psi_l(y^{-1}z)$ 代入卷积条件。右边等于 $B(\pi(y)x,x)$。差向量 $\pi(f)x-x$ 因此正交于每个 $\pi(y)x$，也正交于它们的积分 $\pi(f)x$ 和 $y=1$ 处的 $x$。于是差向量的自内积为零，正定性给出 $\pi(f)x=x$。 [数学证明 · 最低紧型的系数刚性](#l150-coeff_eq_dscoeff_of_iskhighest) · [Lean 源码 · 用卷积恒等式比较配对并消去差向量](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=190#L179)

### L195 eq_casimirValue_of_ge

设 $x=\iota v\ne0$，且 $\iota(\Omega v)=c x$、$c\ge c(l)$。取 $f=e_l$，核幂等性与上一条给 $\pi(e_l)x=x$。对 Casimir 特征向量用 L95，得到 $c x=c(l)x$。因为 $x\ne0$，推出 $c=c(l)$。 [数学证明 · 核投影指定 Casimir 值](#l95-integratedrep_dskernel_casimir) · [Lean 源码 · 用幂等核固定非零向量后比较特征值](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean&view=source&end=198#L192)
