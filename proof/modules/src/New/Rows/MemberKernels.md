# 定号 theta 核的分母、共轭界与点形式

theta jet 的算术估计控制核的每个值。点形式把类和化为在一个双陪集上的核求值，使这些估计可用于带指定剩余矩阵的比较形式。[真空数据的 Fourier 展开](/proof/notes?file=src%2FNew%2FExchange%2FCrudeModularData.lean#l121-parameterssmul_vacuumdatum_mem_standarddata) · [代数末端周期中的应用](/proof/notes?file=src%2FNew%2FExchange%2FCrudeRows.lean#l156-dataendperiod_le)

### L31 FitsRanks.sum_diagramWeight_eq_boxes

记源、目标秩为 $n,n'$，令 $\kappa_\tau(h)$ 为高 $h$ 的列数。在 $\sum_{i<n}\sum_{i<h<n'}\kappa_\tau(h)$ 中换求和次序。一列参与的指标数为 $\min(h,n)$。适合秩的条件给 $\kappa_\tau(h)=0$ 对 $n<h<n'$，所以非零项上这个数就是 $h$。逐位相加，得到盒数 $\sum_\tau\sum_{h<n'}h\kappa_\tau(h)$。[Lean 源码 · 换序与指标计数](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=35#L29)

### L37 Parameters.exists_algEquiv_norm_eq

$K=\mathbb Q(\sqrt{-d})$ 在 $\mathbb C$ 中只有原嵌入和共轭嵌入。若 $\sigma$ 在 $K$ 上是原嵌入，取 $\sigma'=\sigma$。若是共轭嵌入，取 $\sigma'=\operatorname{conj}\circ\sigma$，则它固定 $K$，而复共轭逐点保持绝对值。因此任一复域自同构作用后的模，均可用某个固定 $K$ 的自同构计算。[Lean 源码 · 二次域的两个限制](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=40#L37)

### L47 Parameters.norm_jet_le_of_isAdmissibleComb

设有限数据是归一化真空平移的有限线性组合，且每个复域自同构下的系数模之和至多 $B$。对数据施以有限 Weil 作用，按 $c\,\mathrm{jetScale}$ 取 jet 级数 $F$。记 $u=\log(|\sigma(c)|^2/\Omega)$，其中 $\Omega$ 是 CM 周期量，$c=0$ 时依 Lean 的实对数约定取 $u=0$。记变量数为 $d=f nn'$。对多项式 $Q$，设 $L$ 为非负整数、$A\ge0$，并假定只要 $\sum_i|\sigma(z_i)|^2\le e^u(2L+2)R$ 就有 $|\sigma(Q(z))|\le A e^{w+LR}$。则

$$
|\sigma(\operatorname{jet}(Q,F))|\le
AB\exp\!\left(C(N_1 nn'+1)^2+d\log(2L+2)+w\right),
$$

其中 $C$ 是参数中的真空估计常数。[Lean 源码 · 估计的两种形式](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=59#L42)

**多项式 jet。** 用 L37 将绝对值的计算化到固定 $K$ 的自同构，再用 jet 的半线性共轭公式。逐项处理真空平移，有限 Weil 作用给出的角色因子模为一，各共轭真空值由 $\exp(C(N_1 nn'+1)^2)$ 控制。将 jet 表成 Fock 多项式与真空的高斯积分。共轭后的变量按无穷位重排，缩放的模平方由 $e^u$ 控制。取 $R=\sum_i|y_i|^2/(2L+2)$ 即可应用球上的假设。因子 $e^{LR}$ 乘上高斯后仍由可积高斯控制，积分给 $(2L+2)^d$。再乘有限部分的界并对系数的模求和，得所示估计。 [jet 共轭的半线性公式](/proof/notes?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean#l164-parametersexists_semilinear_isjetconjugate) · [Lean 源码 · 半线性共轭及高斯积分](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=88#L68)

**Schur jet 的算子界。** 用 Weyl Gram 范数的对偶刻画，测试右侧向量 $\xi$ 的 Schur jet。相应的系数多项式在点 $z$ 的值，是测试向量与 $S_\kappa(\sigma z)\sigma(\xi)$ 的配对。Schur 矩阵的 Gram 范数界给非负数 $\rho_{\tau i}$，其和至多 $\sum_i|\sigma z_i|^2$，平方范数增长至多 $\prod_{\tau,i}\rho_{\tau i}^{\lambda_{\tau i}}$。其中 $\lambda_{\tau i}$ 是图形权。对每项用 $x^\lambda\le\lambda!\exp(\lambda v+xe^{-v})$，取 $v=u+1/L$。因为 $(L+1)e^{-1/L}\le L$，开平方后的增长项至多 $e^{LR}$，其余常数是

$$
\exp\!\left(\tfrac12\sum_{\tau,i}
(\log(\lambda_{\tau i}!)+\lambda_{\tau i}(u+1/L))\right).
$$

在 Schur 估计中取正整数 $L$。记上式指数为 $w_{\rm S}$，记前面的多项式界中乘 $A$ 的因子为 $M(L,w)$。以该系数多项式和上述常数应用多项式界，再在所有单位测试向量上取上界，得到

$$
\sqrt{\operatorname{weylNormSq}(\sigma\circ(\operatorname{schurJet}(\kappa,F)\xi))}
\le M(L,w_{\rm S})\sqrt{\operatorname{weylNormSq}(\sigma\circ\xi)} .
$$

[Schur 矩阵的 Gram 界](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean#l46-weylnormsq_schur_le) · [Lean 源码 · 对偶测试及指数估计](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=67#L60)

[Lean 源码](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=88#L47)

### L92 boxes_le_of_isHCParam

按降序写每个无穷位的双倍参数 $\ell_i$，相邻参数差至少二。设秩为 $n$，图形权为 $\lambda_i$。有 $\ell_i=2(e+\lambda_i)+n-1-2i$，且 $\lambda_{n-1}=0$，故 $\lambda_0=(\ell_0-\ell_{n-1})/2-(n-1)\le\beta$。其余 $\lambda_i$ 均不超过 $\lambda_0$。由 L31 在相等秩的情形求和，盒数至多 $|\Phi|n\beta$。又 $e=(\ell_{n-1}+n-1)/2$，利用 $\ell_0-\ell_{n-1}\ge 2(n-1)$ 及上下端的参数界，得 $|e|\le\beta$。[Lean 源码 · 用降序参数比较行权及行列式指数](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=96#L90)

### L98 exists_isHCParam_of_le

逐位按大小排列参数。设非空时的降序序列为 $\ell_0>\cdots>\ell_{n-1}$。对 $1\le k<n$，令新列数为 $(\ell_{k-1}-\ell_k)/2-1$，由间隙和共同奇偶性，这是非负整数。所需行列式指数为 $e'=(\ell_{n-1}+n-1)/2$。给定下界 $e\le \ell_i/2+\lfloor n/2\rfloor$ 使 $e'\ge e$，所以在高度 $n$ 取列数 $e'-e$。高度大于 $n$ 的列保持给定值。这样从最小参数出发逐个累加相邻差，重建全部 Harish–Chandra 参数。Lean 以删除当前最小参数的归纳实现这一构造，空集合时只保留高列条件。[Lean 源码 · 最小参数归纳与列数更新](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=107#L98)

### L111 exists_isHCParam_of_hasGap

对每个无穷位取一个所有 $\ell_i/2+\lfloor n/2\rfloor$ 的共同整数下界，再以高列预设为零应用 L98。其输出的权与调整后的行列式指数即给所求。[Lean 源码 · 构造权的直接应用](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=113#L109)

### L118 modKernel_embFin_mul

同时在两个有限端左乘有理矩阵 $\gamma,\gamma'$。用 theta 对角有理不变性，将有理平移移到无穷位的 Weil 作用。有限数据 $\Psi$ 留在原点；多项式变为两侧代入 $(\Phi_\tau(\gamma'^{-1}),\Phi_\tau(\gamma))$ 的结果。无穷位角色的行列式权给出

$$
\prod_\tau\Phi_\tau(\det\gamma')^{-e_\tau}\Phi_\tau(\det\gamma)^{e'_\tau}
$$

这一共同因子，乘上经代入后的核即是原来左平移的值。[Lean 源码 · 对角有理换元与多项式变换](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=125#L115)

### L127 sum_mem_integralAbove

设 $\gamma g$ 和 $\gamma'g'$ 在 $p$ 上方各位点都属于相应的整可逆矩阵群。分块扩张与有限嵌入相容，乘积的局部矩阵是对角块 $\gamma g,\gamma'g'$。矩阵及其逆均由整块组成，因而分块积也在 $p$ 上方整。[Lean 源码 · 逐位检查分块矩阵及逆](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=130#L127)

### L143 exists_modKernel_integral_bound

设 $Q$ 齐次、次数为 $a$，有限数据 $\Psi$ 在 $q$ 外整，且 $qg_{\rm prod}^2$ 属于模数理想。由真空数据的标准模估计，乘上只依赖基本数据的整数后，在 $p\nmid q$ 时得到 $g_{\rm prod}^2$ 的标准数据。若两个有限参数在 $p$ 上方整，Weil 作用保持该标准模。再按次数 $a$ 清除 jet 尺度的分母，得到一个与核数据和测试点无关的非零常数。它乘上核值后，对每个所给的 $p$ 进嵌入，只要 $Q$ 的系数在对应估值环中，所得范数就不超过一。 [整 jet 的范数上界](/proof/notes?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean#l89-parametersnorm_jet_jetseries_le_one) · [标准数据的整性](/proof/notes?file=src%2FNew%2FExchange%2FCrudeModularData.lean#l121-parameterssmul_vacuumdatum_mem_standarddata) · [Lean 源码 · 标准模稳定及整 jet](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=154#L138)

当 $q=1$、两秩至多 $40k$ 且 $a\le g_{\rm prod}$ 时，用真空组合估计。若 $\Psi$ 的共轭值至多 $M$，组合系数总模至多 $|\mathcal O_E/\mathfrak m|^{nn'}M$。已知 $Q$ 在坐标模至多 $g_{\rm prod}^4$ 时共轭值至多 $B$，在 L47 的任意球中用 $e^{-R}$ 缩放变量降到此区域；齐次性恢复因子 $e^{aR}$。因此可用 $L=a,w=0$ 的 jet 估计。模数、次数、秩与参数的界把剩余归一化和各指数因子吸收入 $e^{x_1}$，得到缩放核值的共轭模至多 $e^{x_1}MB$。[真空组合的范数界](/proof/notes?file=src%2FNew%2FExchange%2FCrudeModularData.lean#l133-parametersisadmissiblecomb_vacuumdatum) · [Lean 源码 · 用齐次性放大球并合并常数](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=167#L155)

[Lean 源码](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=167#L143)

### L172 exists_reduceAt_mul_incl_eq

在每个 $M$ 位点将满列秩的 $Y_i$ 扩成可逆矩阵，使其指定包含列恰为 $Y_i$。在 $Q$ 位点将标准包含列扩成可逆矩阵，再取转置，使指定行具有要求的值。有限层约化的逐位满射允许同时提升这些矩阵，且可在指定有限位点之外取单位。[Lean 源码 · 扩充列与同时提升](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=179#L171)

### L183 pointForm

以 L172 选出的平移 $k$ 将代表元 $h$ 改为 $hk$。将 Weyl 向量 $v$ 输入在该双陪集上的 delta 形式，得到辅助对的层形式。[Lean 源码 · 点形式](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=184#L181)

### L186 inner_pointForm

将层形式的内积写成关于双陪集的 Gram 配对和。第一项为点形式，只有 $hk$ 所在的类贡献；该类内各取法给相同值，因为 Weyl Gram 配对和有理作用相容，层角色的单位模使角色因子相消。因此内积等于 $\operatorname{Gram}(v,\phi(hk))$。[Lean 源码 · 用 delta 类和及层角色](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=191#L186)

### L194 theta_pointForm

将点形式代入 theta 下降。类和公式将其化为共轭核在 $(g,hk)$ 的值，多项式是 $\mathrm{harmonicPoly}(\bar v)$。用有限右平移公式将 $k$ 移进数据，左乘剩余矩阵 $\bar k^{-1}$。于是 $M$ 处的标准包含列条件变为新列矩阵 $Y_i$；$Q$ 处行列式角色读出嵌入 $e$ 指定的行，因为 $\bar k^{\mathsf T}\mathrm{inc}(e)=\mathrm{inc}(O.\mathrm{incl})$。这给出在 $(g,h)$ 的共轭核，数据在 $M$ 处满足指定列时才非零，并乘 $Q$ 处指定方块的行列式角色。[核的有限右平移](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l78-modkernel_mul_kf_right) · [Lean 源码 · delta 求值及更新剩余数据](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=203#L193)

### L207 kernelVector

给定有限数据与核的两点。按 Weyl 基逐个取负 Fock 字母构成的基多项式，在该点计算共轭 theta 核，各值组成一个向量。[Lean 源码 · 向量的坐标](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=208#L205)

### L212 rowFixingLevel

在有限最大紧群中，对原模数 $M^2Q$ 约化。要求矩阵在嵌入 $e$ 之外保留单位矩阵的列，且在模 $M^2$ 的再次约化 $A$ 上满足 $wA=w$。取这个子群的原像作为层。[Lean 源码 · 稳定子层](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=214#L210)

### L218 cosetKernelSum

对 L212 的标准双陪集取和。在代表元 $h$ 上，有限数据用列数据，正 Fock 多项式由向量 $y(h)$ 给出。将所得 theta 核在 $(g,h)$ 取值后求和。[Lean 源码 · 余类和](/?file=src%2FNew%2FRows%2FMemberKernels.lean&view=source&end=221#L216)
