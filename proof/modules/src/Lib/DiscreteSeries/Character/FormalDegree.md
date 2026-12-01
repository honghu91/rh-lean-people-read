# 轨道积分、根锥与形式维数

记 $N$ 为坐标数，$G=U(\operatorname{diag}\varepsilon)$，$K$ 为紧酉子群，$l=2\lambda$。用 $m_\nu$ 记权主子式乘积，用 $\Lambda=\lambda+\rho-2\rho_c$ 记最低 $K$ 型权，用 $\mu=\lambda+\rho$ 记参数移位。参数和 Haar 测度的归一化沿用前面的系数构造。 [离散系列系数与形式维数](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l118-hcparamformaldegree) · [Weyl 特征标与 $K$ 型重数](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean)

### L28 Orbital.IsConeSeriesMultiple

给定指数 $a$ 和 Laurent 多项式 $D,P$，要求存在整数指数上的系数函数 $t$，使 $P_\gamma=\sum_\beta D_\beta t(\gamma-\beta)$，且 $t(a)=1$。若 $t(\gamma)\ne0$，则 $\gamma$ 必须出现在某个交错式的支撑里，而该交错式的起始指数 $\xi$ 满足 $\xi-a$ 属根锥。由于 $D$ 支撑有限，每个系数的卷积是有限和。 [Lean 源码 · 系数卷积、首项和根锥支撑](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=29#L26)

### L36 Orbital.exists_laurent_orbital_integral

设间隙为 $500N^3+10N^5$。记 $V_c$ 为紧正根的乘积，$\delta_c$ 为其最高单项式指数，$D$ 为反向非紧根乘积的 $M=4N^2+1$ 次幂。对整数指数 $\gamma$，先按保持符号的置换把它化为优势权 $\nu+\delta_c$，带相应符号 $s_\gamma$。同号块有重复坐标时取 $s_\gamma=0$。令 $X_\gamma=s_\gamma\chi_\nu$。由紧群 Weyl 公式，$V_c X_\gamma$ 的环面取值就是 $\gamma$ 的交错式。对 Laurent 多项式 $Q$，线性组合 $X_\gamma$ 给连续类函数，其乘 $V_c$ 后的环面取值是 $Q$ 的 Weyl 反对称和。特别地，若先取 $Q=V_cR$，则 $V_c$ 的反对称性使得到的类函数对应 $R$ 的 Weyl 对称和。 [指数的优势权化](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean#l127-orbitalexists_sign_iskdominant) · [紧群 Weyl 公式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean#l43-orbitalweyl_character_ktypechar) · [Lean 源码 · 将指数线性组合映为类函数](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=68#L31)

对任意连续函数 $\varphi$，若类函数 $d$ 的环面取值为 Laurent 多项式 $D$，则

$$
\langle X_\gamma,d\varphi\rangle_K
=\sum_\beta D_\beta \langle X_{\gamma-\beta},\varphi\rangle_K .
$$

这是因为左侧可把 $\bar d$ 移到第一变量，单位圆上共轭将单项式指数取负。乘 $\bar d$ 再作反对称和，因 $d$ 为类函数而与 Weyl 群交换，恰对应左指数平移。用零权的紧群积分与 Weyl 分母等式，得到 $\langle X_\gamma,X_\eta\rangle$ 等于 $\eta$ 的交错式在 $\gamma$ 的系数。因此优势权的 $\chi_\nu$ 构成正交归一族。环面上的 Laurent 多项式可一致逼近连续函数，平均成 Weyl 不变后仍可逼近类函数，且由上述线性组合表示。故这族特征标的线性包在连续类函数中稠密。 [环面逼近与系数确定性](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean#l82-orbitaldenserange_toruseval) · [Lean 源码 · 系数平移、正交性与构造 $D$ 的类函数](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=85#L69)

为对 $g$ 积分，将 $k\in K$ 写作 $y\operatorname{diag}(x)y^{-1}$。令 $u=y^{-1}g$、$z=u^{-1}\operatorname{diag}(x)u$。设正负块大小为 $p,q$。多项式 $F(T)=\prod_{\varepsilon_j=-1}(T-x_j)$ 的值 $F(\operatorname{diag}x)$ 只支撑在正块。于是 $F(z)$ 的正块行列式模为

$$
|\det \operatorname{blockDiag}(u)|
\prod_{\varepsilon_i=1,\ \varepsilon_j=-1}|x_i-x_j|.
$$

其中两个正块的行列式来自 $u$ 和 $u^{-1}$，由酉关系互为共轭，其模的乘积等于分块行列式模。另一方面 $\|F(z)\|\le(2\|z\|)^q$，其正块行列式模至多 $(2\|z\|)^{pq}$。分块行列式的下界为 $(\|u\|/2)^2$，所以非紧根乘积至多 $(2\|z\|)^{pq}(2/\|u\|)^2$。对 $\psi_\lambda(z)$ 用指数 $pqM$ 的衰减，抵消 $\|z\|^{pqM}$。因此 $|D(x)\psi_\lambda(g^{-1}kg)|\le 2^{2pqM}(2/\|g\|)^{2M}$，因为 $y$ 是标准酉元。这个界对 $k$ 一致，且 $2M>8N^2+1$，故可按 $g$ 积分。 [系数衰减](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiDecay.lean#l52-norm_dscoeff_le_pow) · [Lean 源码 · 消去环面共轭的范数并取得可积控制](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=105#L86)

令 $h(k)=\deg_\lambda\int_G d(k)\psi_\lambda(g^{-1}kg)\,dg$。由一致可积界和 Haar 换元，它是连续类函数。对 $g$ 积分后，上面的系数平移公式和 $K$ 型重数定理给

$$
\langle X_\gamma,h\rangle_K
=\sum_\beta D_\beta t(\gamma-\beta),\qquad
t(\gamma)=s_\gamma\,m(\nu_\gamma),
$$

其中 $m(\nu)$ 是非负整数重数。$D$ 的系数为整数，因此 $h$ 在正交特征标族中的系数也是整数。Bessel 不等式使这些系数平方可和，故只有有限个非零。由类函数中的稠密性和 Haar 满支撑，$h$ 等于对应的有限特征标和。乘 $V_c$ 后得到反对称 Laurent 多项式 $P$，其环面取值正是 $V_cD$ 乘归一化轨道积分。最低权的重数为一，给 $t(\Lambda+\delta_c)=1$。非零重数只出现在 $\nu-\Lambda$ 属根锥时，因此 $t$ 具有所需的交错支撑。 [K 型重数的整数性和根锥控制](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean#l128-orbitalexists_ktype_multiplicity) · [Lean 源码 · 整数的平方可和系数只留下有限特征标](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=135#L106)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=135#L36)

### L147 Orbital.offOrbitIntegral

在全紧酉群 $U(N)$ 上，取符号酉群相应的三角开轨道的补集。给定矩阵 $A$，在补集上积分 $m_{-\Lambda_0}(k^*Jk)/m_{-\mu}(k^*Ak)$，其中 $J=\operatorname{diag}\varepsilon$，$\Lambda_0=\lambda-\rho$ 为全紧的最低权。这个积分记为 $\operatorname{Off}(A)$。 [三角开轨道的定义](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean#l16-openorbit) · [Lean 源码 · 截取紧群的开轨道补集](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=149#L145)

### L154 Orbital.orbital_eq_char_sub_offOrbitIntegral

设环面点 $x$ 满足 $A=Jx$ 严格增生。在可逆矩阵群上取

$$
F(y)=m_{-\Lambda_0}(y^*Jy)/m_{-\mu}(y^*Ay).
$$

对顺序 $l$ 的上三角 $b$，在 $y\mapsto yb$ 后，两份矩阵都由 $b^*$ 左乘及 $b$ 右乘。权的两侧三角变换律给 $F(yb)=|\operatorname{diagChar}_{2\rho}(b)|^2F(y)$，因为 $\mu-\Lambda_0=2\rho$。所以开轨道换元给 $\int_G F=\int_{U(N)}F-\operatorname{Off}(A)$。 [开轨道的复积分换元](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean#l93-integral_haar_eq_integral_openorbit) · [Lean 源码 · 验证三角权并应用换元](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=175#L151)

对 $g\in G$，在 $\psi_\lambda(g^{-1}xg)$ 中用块对角因子 $J$，其余因子为 $g^*Ag$ 严格增生。分子的 $m_\Lambda(Jk)$ 等于 $m_\Lambda(J)m_\Lambda(k)$。展开积分，再用 $gk$ 的 Haar 换元，$|m_\Lambda(k)|^2/c_\Lambda$ 在 $K$ 上积分为一，得

$$
\int_G F=\sigma\int_G\psi_\lambda(g^{-1}xg)\,dg,\qquad
\sigma=m_{-\Lambda_0}(J)/m_\Lambda(J).
$$

$J$ 的对角项是 $\pm1$，故 $|\sigma|=1$。 [Flensted–Jensen 的分解无关性](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean#l121-dscoeff_eq_flenstedjensen) · [Lean 源码 · 固定分块并用右 Haar 平移消去紧平均](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=183#L177)

在全紧群上，对 $\psi_{\lambda,\mathrm{comp}}(y^{-1}xy)$ 选择分块因子 $y^{-1}J^{-1}y$，剩余因子 $y^{-1}Ay$ 严格增生。展开 Flensted–Jensen 积分并换变量 $v=yk$，分母只依赖 $v$。对 $k$ 的权投影积分，把两份分子换成 $c_{\Lambda_0}m_{\Lambda_0}(v^{-1}J^{-1}v)$。再用反权公式，余下恰为 $\int_{U(N)}F$。因为全紧情形的 $\psi$ 在紧群上等于 $m_{\Lambda_0}$，起初的共轭平均就是 $c_{\Lambda_0}\chi_{\Lambda_0}(x)$。将两边代回，得到所求的「紧特征标减开轨道补集积分」恒等式。 [权投影积分](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean#l191-isholofweightintegral_mul_conj_weightminors) · [Lean 源码 · 比较紧群的共轭平均和补集项](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=192#L184)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=192#L154)

### L199 Orbital.coeff_eq_zero_of_low_level

设 $P(x)=Q(x)\operatorname{Off}(Jx)$ 在 $Jx$ 严格增生的环面点成立。取整数顺序 $o$，使 $l_i>l_j$ 时 $o_i<o_j$，令 $L=\langle o,\mu\rangle+h$。若 $P$ 有系数非零，且某个这样的指数满足题设的低层条件，就取其支撑中的最小层 $b=\min_{\gamma:P_\gamma\ne0}\langle o,\gamma\rangle$。于是对 $Q$ 的每个支撑指数 $\beta$ 都有 $\langle o,\beta\rangle+L>b$。要证明 $P$ 在层 $b$ 上的所有系数为零，得到矛盾。 [Lean 源码 · 取支撑中的最低层并设定扰动](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=210#L196)

固定任意整数扰动向量 $e$，令 $A(z)=\operatorname{diag}(z^{so_i+e_i})$，其中 $s$ 是足够大的自然数。在单位圆上靠近 $z=1$ 时，$A(z)$ 对应所需的环面点 $x_i=\varepsilon_i z^{so_i+e_i}$，且严格增生。补集积分在 $A$ 严格增生处解析，因为其分母主子式非零，紧参数积分保持局部解析性。用全纯函数的恒等定理将一元等式传到正实 $z$，所以可在 $z=1/2$ 代入。设 $t=2^{-s}$，则单项式中关于 $s$ 的因子为 $t^{\langle o,\gamma\rangle}$，而扰动只给 $2^{-\langle e,\gamma\rangle}$。 [Lean 源码 · 沿一元对角曲线解析延拓到 $1/2$](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=231#L222) · [Lean 源码 · 把环面取值代回 Laurent 多项式](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=243#L241)

在开轨道补集，每个 $k$ 都有一个非零异号条目 $k_{ij}$，因为块对角紧酉元本身在开轨道内。这个补集紧，所以可用统一正的常数 $r$，使每个 $k$ 的某个这样的条目给

$$
|k_{ij}|^{2h}2^{\langle e,\mu\rangle-Ch}
\ \ge\ r\,|m_{-\Lambda_0}(k^*Jk)|,
$$

其中 $C\ge2\max_i|e_i|$。现在对分母用斜率间隙的对角合同不等式。取权 $-\mu$、对角指数 $-(so+e)$、倍率 $s-C$。异号的 $\mu$ 间隙至少为 $h$，而 $o$ 的严格次序使对角指数满足同样的比较条件。于是 $|m_{-\mu}(k^*A(1/2)k)|$ 至少是 $2^{sL}$ 乘上式左边，故 $|\operatorname{Off}(A(1/2))|\le r^{-1}t^L$。 [对角合同的权主子式下界](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean#l144-le_norm_weightminors_twopowdiagconj) · [Lean 源码 · 紧性给统一常数，再控制补集积分](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=240#L210)

将 $P=Q\operatorname{Off}$ 乘 $t^{-b}$ 后让 $t\to0$。右边趋于零，因为 $Q$ 的每个指数都有 $\langle o,\beta\rangle+L-b>0$。左边只剩层 $b$ 的项，故对所有 $e$ 有

$$
\sum_{\langle o,\gamma\rangle=b}P_\gamma\,m_\gamma(J)\,2^{-\langle e,\gamma\rangle}=0 .
$$

随着 $e$ 变化，$2^{-\langle e,\gamma\rangle}$ 是互不相同的乘法字符，线性无关。因 $m_\gamma(J)$ 均非零，层 $b$ 的所有系数都为零，和选取矛盾。 [Lean 源码 · 令尺度趋零并用字符线性无关性](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=221#L203)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=243#L199)

### L252 Orbital.dotProduct_add_gain_le_comp_perm

设较大的 $b_i$ 总与较小的 $o_i$ 配对。因 $o$ 为整数，即使将固定坐标 $o_i$ 加一或减一，仍保持这种相反的弱次序。对两种修正后的 $o$ 分别用重排不等式，得到

$$
\langle o,b\circ w\rangle-\langle o,b\rangle
\ge b_i-b_{w(i)},\qquad
\langle o,b\circ w\rangle-\langle o,b\rangle
\ge -(b_i-b_{w(i)}).
$$

取两者最大值即得绝对值的额外增益。 [Lean 源码 · 对同一坐标分别增减一后应用重排不等式](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=256#L250)

### L265 Orbital.harish_chandra_degree_and_orbital

设 $h_0=500N^3+10N^5$，$M=4N^2$。令 $o_i=\#\{j:l_j>l_i\}$，$\kappa=\mu+o=\lambda+(N-1)/2$。记 $D$ 为反向非紧根乘积，$\delta$ 为它的最高指数，$s=(-1)^{pq}$ 为反向全部非紧根的符号，故 $D=s V_{\mathrm{nc}}$。设 $b=\kappa+M\delta$。由紧根与非紧根的秩计数，$\Lambda+\delta_c=\kappa-\delta$，而全紧的最低权加全紧秩恰是 $\kappa$。记

$$
E_\varepsilon=D^M\operatorname{alternant}_\varepsilon(\kappa),
\qquad E_1=D^M\operatorname{alternant}_1(\kappa),
\qquad c=\deg_\lambda\,c_{\Lambda_0}s/\sigma .
$$

在 $Jx$ 严格增生的环面点，代入 $P=V_cD^{M+1}\deg_\lambda\int\psi_\lambda$ 和轨道公式。由于 $V_cD=sV_{\rm all}$，得到

$$
P-cE_1=-\frac{\deg_\lambda s}{\sigma}\,V_{\rm all}D^M\operatorname{Off}(Jx).
$$

这里 $V_{\rm all}$ 是全根的紧 Weyl 分母。 [轨道积分的多项式表示](#l36-orbitalexists_laurent_orbital_integral) · [减去开轨道补集的公式](#l154-orbitalorbital_eq_char_sub_offorbitintegral) · [Lean 源码 · 根计数和纳入全紧特征标](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=287#L258)

用 $\langle o,\gamma\rangle$ 给指数分层。根乘积的每个线性因子两种取项的层差至多 $N-1$。$V_{\rm all}D^M$ 从最高项到任意支撑项的层差，因子计数给上界 $(M+1)N^3<h_0$。$V_{\rm all}$ 的最高指数是反向全根的秩 $o$，因此其与 $D^M$ 的最高层加 $\langle o,\mu\rangle$ 恰为 $\langle o,b\rangle$。低层消失引理应用于上式，给 $P-cE_1$ 在所有层至多 $\langle o,b\rangle$ 的系数为零。 [根乘积的最高项](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean#l58-orbitalrootprod_mem_leadingmonomials) · [低层消失引理](#l199-orbitalcoeff_eq_zero_of_low_level) · [Lean 源码 · 用因子计数给支撑层的差值](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=293#L288)

$E_1$ 中多出的置换都不保持符号。对其中每一个 $w$，存在某个 $i$ 与 $w(i)$ 异号，故 $|\kappa_i-\kappa_{w(i)}|\ge h_0$。带增益的重排不等式给 $\langle o,\kappa\circ w\rangle\ge\langle o,\kappa\rangle+h_0$。而 $D^M$ 的任一支撑项比其最高层少于 $h_0$。因此这些额外置换只贡献到严格高于 $\langle o,b\rangle$ 的层。于是 $P$ 与 $cE_\varepsilon$ 在低层的系数完全相同。 [带增益的重排不等式](#l252-orbitaldotproduct_add_gain_le_comp_perm) · [Lean 源码 · 排除全紧交错式中跨符号的低层项](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=342#L332)

为了由低层确定全部系数，先看 $P$ 的根锥卷积表示。若某项由 $D^k$ 的指数 $\beta$ 与系数函数的指数 $\gamma-\beta$ 贡献，根锥条件给保持符号的 $w$，使 $(\gamma-\beta)\circ w$ 的层不超过首指数 $a$ 的层。$D$ 在同一置换下保持，故 $\beta\circ w$ 仍为 $D^k$ 的指数，层至多 $\langle o,k\delta\rangle$，且只有等于 $k\delta$ 时能取等号。对 $P$ 有 $k=M+1$、$a=\kappa-\delta$，对 $E_\varepsilon$ 有 $k=M$、$a=\kappa$。两者均有 $a+k\delta=b$，故任一非零系数都可通过符号保持置换移到低层。二者的 Weyl 反对称性遂给 $P=cE_\varepsilon$。 [根锥卷积条件](#l28-orbitalisconeseriesmultiple) · [Lean 源码 · 将所有支撑指数移到可比较的层](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=317#L298)

再取指数 $b$。它的坐标严格按 $l$ 排列。若 $\kappa_i-\kappa_j>MN$，原有差足以超过 $M\delta$ 的可能变化。若差至多 $MN$，大间隙使两点同号，且之间无异号参数，故两点的 $\delta$ 相同。于是若 $w\ne1$，重排增益给 $b\circ w$ 的层严格大于 $\langle o,b\rangle$。在首项的卷积中只能用 $w=1$、$\beta=k\delta$，因此 $P_b=(E_\varepsilon)_b=1$。由 $P=cE_\varepsilon$ 得 $c=1$，再取模得 $\deg_\lambda=c_{\Lambda_0}^{-1}$，由 Weyl 维数公式即为 $\prod_{\lambda_j<\lambda_i}(\lambda_i-\lambda_j)/\prod_{r<N}r!$。 [Weyl 维数公式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FSectorBound.lean#l115-weyl_dimension_formula) · [Lean 源码 · 以首项系数确定形式维数](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=322#L294)

最后设 $x$ 的各坐标互异，记 $\Theta(x)=\deg_\lambda\int_G\psi_\lambda(g^{-1}xg)\,dg$。由 $P=E_\varepsilon$ 消去 $D^M$，得到 $sV_{\rm all}(x)\Theta(x)=\operatorname{alternant}_\varepsilon(\kappa)(x)$。将 $x$ 换为 $x\circ\tau$，乘以置换的符号后对所有置换求和。$V_{\rm all}$ 重排时乘 $\operatorname{sgn}(\tau)$。展开右边的交错式，每个全置换可与每个保持符号的置换相配，恰出现 $|W_K|$ 次。于是

$$
sV_{\rm all}(x)\sum_\tau\Theta(x\circ\tau)
=|W_K|\,\operatorname{alternant}_1(\kappa)(x).
$$

$V_{\rm all}(x)\ne0$，用全紧 Weyl 公式除去它即得 $|W_K|\chi_{\Lambda_0}(x)$。取复共轭，把 $\deg_\lambda\overline{\psi_\lambda}$ 识别为 $e_\lambda$，得到所求的稳定轨道积分和。 [Lean 源码 · 对全置换求和并用 Weyl 公式消去分母](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=331#L318)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean&view=source&end=342#L265)
