# 薄双陪集上的 Schur 振幅估计

设 $\gamma$ 属于类 $(c,s,c')$，具有层 $j$，令 $\mathcal D=\mathcal U_c^0(g)\gamma\mathcal U_{c'}^0(g)$。记 $o=\varrho$、$n=o+1$、$m=\min(o,j)$、$f$ 为无穷位数、$\tau=b^{kf/4}$。设 $K=h_c^{-1}\gamma_f h_{c'}$，$I(K)$ 是前导行格的相对指数，$\nu$ 是幺幂共体积。这个估计将 $\mathcal D$ 中的项按有限位同余分组，对每组在无穷位平移积分变量。 [数学证明 · 类大小量及 Schur 积分](/proof/notes?file=src%2FNew%2FFilling%2FSchurTest.lean)

### L25 Filling.terms_of_class_spec

任意 $\delta\in\mathcal D$ 可以写成 $u\gamma v$，其中 $u\in\mathcal U_c^0(g)$、$v\in\mathcal U_{c'}^0(g)$。两者固定框架，所以 $F^*J u\gamma vF=F^*J\gamma F$。层的正常形及子式条件在这样的两侧作用下保持。由类幺幂子群的定义，两个乘数在相应类格的约化均为一，因此 $\delta$ 与 $\gamma$ 有相同的有限约化。 [数学证明 · 层的幺幂稳定性](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l64-fillingisstable_haslevel) · [Lean 源码 · 双陪集中的各项保持框架矩阵、层和约化](/?file=src%2FNew%2FFilling%2FThinClasses.lean&view=source&end=31#L25)

在类格坐标中，右侧的 $v$ 固定整模型的框架。左侧相对位置 $h_c^{-1}u_f h_c$ 属于主同余层，且作为 Bessel 幺幂元，其作用在框架中间分量上只添加对偶各向同性坐标的线性组合。该线性组合的系数被 $g$ 整除。$K F$ 的对偶各向同性坐标就是 $Z(K)$ 的前 $o$ 行，所以中间坐标之差的每个共轭行均在 $g$ 倍的相应整列格内。 [Lean 源码 · 展开左幺幂乘法的中间坐标并提取 $g$](/?file=src%2FNew%2FFilling%2FThinClasses.lean&view=source&end=39#L32)

[Lean 源码](/?file=src%2FNew%2FFilling%2FThinClasses.lean&view=source&end=39#L25)

### L48 Filling.tsum_schurIntegral_le

记 $\mu=\mathrm{minorNorm}(j,\gamma)>0$，$C_B=\prod_v|I_v|$，$J(c,c',\delta)$ 为 Schur 积分。目标为

$$
\sum_{\delta\in\mathcal D}J(c,c',\delta)
\le \nu C_B\,\tau^2(b^4g)^{-mkf}
\left(\frac{I(K)}{\sqrt{\mu}}\right)^{k+1}.
$$

将和移入非负积分，需控制 $W(y)=\sum_{\delta\in\mathcal D}w_{c',\delta}(y)$。若 $u$ 来自左侧离散框架固定群，$\delta\mapsto u^{-1}\delta$ 置换 $\mathcal D$，且 $\Delta(uy)=\Delta(y)$，所以 $W$ 左该群不变。对每个无穷位，记 $d_{v,a}=\kappa_v^{o-a}/\sqrt N$ 为框架尺度，$R_v=\operatorname{diag}_{a<m}(\pi g/(b d_{v,a}))$。用 $k\times m$ 复矩阵 $A_v$ 作参数，选框架固定幺幂元 $s(A)_v$，使其逆的作用将 $A_vR_v$ 乘到框架矩阵的前 $m$ 行并加在 $X_0$ 部分。以全体参数的单位盒作平均，按每个复坐标的面积 $\pi$，其测度至少为一。Schur 平均引理把问题归为对固定的 $u\in\prod_v\mathcal U_v^0$ 和盒内点 $y$，估计 $W(u s(A)y)$ 的参数积分，最后乘 $\nu C_B$。 [数学证明 · 逆幺幂元怎样移动 $X_0$ 坐标](/proof/notes?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean#l237-framex₀part_unipotentof_inv_mul) · [数学证明 · 盒截断的平均引理](/proof/notes?file=src%2FNew%2FFilling%2FSchurTest.lean#l145-fillinglintegral_boxcutoff_le_of_average) · [Lean 源码 · 选择幺幂平均的方向及参数集合](/?file=src%2FNew%2FFilling%2FThinClasses.lean&view=source&end=65#L48)

上一条表明每一条中间共轭行的差都属于 $g$ 倍完整各向同性行格。将这 $k+1$ 行按 $g$ 倍前 $m$ 行生成的子格取同余类，至多有 $I(K)^{k+1}$ 组。每组固定一个 $\delta_0$。同余框架引理给出有理矩阵 $\ell_\delta$，其列在类 $c$ 的 $X_0$ 格中，且 $\delta F$ 和 $\delta_0F$ 的中间部分相差 $g\ell_\delta$ 乘以 $Z$ 的前 $m$ 行。其余对偶各向同性坐标相同。将每项的参数独立改写成 $A_v-(b/\pi)\Phi_v(\ell_\delta)$。在实位标准化后，$R_v$ 恰使平移项抵消该中间差，因此所有这一组的体积比都由同一组位点核 $K_v(A_v)$ 控制。它们的仿射常数来自 $u_v^{-1}\delta_{0,v}F$ 的前 $j$ 列。 [数学证明 · 从有限位同余得到整格平移](/proof/notes?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean#l87-fillinghaslevelexists_frameimage_torows₂_eq_add) · [数学证明 · 实位体积权的可积核](/proof/notes?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean#l164-exists_kernel_framevolume_le) · [Lean 源码 · 按相对指数分组、平移并抵消框架中间差](/?file=src%2FNew%2FFilling%2FThinClasses.lean&view=source&end=107#L66)

固定平移后的参数 $A$。若两项均在支撑上，则二者平移前的参数都在单位盒内。它们的 $\ell_\delta$ 之差在各无穷位的每个坐标绝对值小于 $2\pi/b$，故每列平方范数小于 $k(2\pi/b)^2\le64/b<1$。这些列在类格中整，于是短列消失引理给出两项具有相同的 $\ell_\delta$。因此支撑上的框架像之差只剩各向同性 $e_a$ 坐标。每个无穷位的 $n$ 根框架向量之差都落在由同一组 $o$ 根向量张成的复空间，故差的总实维数至多 $2fno$。盒计数引理将截断权之和控制在 $b^{6n^2(2fno)}\le\tau$。所以一组的参数积分至多为 $\tau\prod_v\int K_v$。 [数学证明 · 整格中的短列为零](/proof/notes?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean#l63-fillingcol_eq_zero_of_norm_lt_one) · [数学证明 · 用框架维数控制盒内权重](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l513-fillingtsum_classcutoff_box_le) · [Lean 源码 · 同一参数的支撑共用中心，再应用盒计数](/?file=src%2FNew%2FFilling%2FThinClasses.lean&view=source&end=98#L78)

最后检查核积分的常数。设 $\theta=b^{6n+2}$、$h=j-m\in\{0,1\}$、$d_v=|\Phi_v(D_j(Z))|$。实位前 $j$ 阶主块的绝对行列式为 $d_v\prod_{a<j}d_{v,a}^2$，且 $\prod_v d_v=N^{fh}\sqrt\mu$。Hua 核在一处的积分界写成

$$
\left(\frac{(2\theta^2)^j}{d_v\prod_{a<j}d_{v,a}^2}\right)^n
\left(\frac{(2/\pi)^m b^{2m}(2\theta^2)^h N^h}{m!\,g^{2m} d_v}\right)^k .
$$

其中第二个括号来自 $R_v$ 的对角行列式，抵消了前 $m$ 列尺度。当 $h=1$，$m=o$ 且 $2\theta^2\le(g/b^6)^m$，因为 $g\ge b^{19}$、$o\ge10^5$。当 $h=0$，同样的比较以 $(2\theta^2)^h=1$ 成立。故第二个括号至多 $(b^4g)^{-m}N^h/d_v$。对第一个括号，$d_{v,a}^2\ge N^{-1}$，$N\le b^{60n}$，所以其 $n$ 次幂在全部位点的乘积至多 $b^{(72n+5)n^2 f}(\prod_v d_v)^{-n} \le \tau\,\mu^{-1/2}$。这里用 $D_j(Z)$ 是非零代数整数，故 $\prod_v d_v\ge1$，并用 $b^{(72n+5)n^2 f}\le\tau$。于是

$$
\prod_v\int K_v\le \tau(b^4g)^{-mkf}\mu^{-(k+1)/2}.
$$

乘上每组的框架计数 $\tau$、组数 $I(K)^{k+1}$ 和平均引理的 $\nu C_B$，得到所需 Schur 积分和。 [Lean 源码 · 代入框架尺度并吸收低次幂](/?file=src%2FNew%2FFilling%2FThinClasses.lean&view=source&end=123#L108)

[Lean 源码](/?file=src%2FNew%2FFilling%2FThinClasses.lean&view=source&end=123#L48)

### L131 Filling.tsum_amplitudeAbs_class_le

再假定 $\prod_v|\Phi_v(\mathfrak g(\gamma))|\le N^f\mu$。于是 $\mathrm{classGauge}$ 等于 $G=N^f\mu/(I(K)I(K^{-1}))$。单项的绝对振幅平方至多 $J(c,c',\delta)J(c',c,\delta^{-1})$。对双陪集用 Cauchy–Schwarz，第二个 Schur 和由取逆变成反向双陪集的 Schur 和。反向项的主子式范数仍为 $\mu$，相对位置为 $K^{-1}$。两边分别用上一条，得到

$$
\left(\nu^{-1}\sum_{\delta\in\mathcal D}\mathrm{amplitudeAbs}(c,c',\delta)\right)^2
\le C_B^2\tau^4(b^4g)^{-2mkf}
\left(\frac{I(K)I(K^{-1})}{\mu}\right)^{k+1}.
$$

[数学证明 · 单项振幅的 Schur 不等式](/proof/notes?file=src%2FNew%2FFilling%2FSchurTest.lean#l131-fillingamplitudeabs_sq_le) · [Lean 源码 · 对项求和并将第二个 Schur 积分反向](/?file=src%2FNew%2FFilling%2FThinClasses.lean&view=source&end=148#L140)

与 $\mathrm{classSize}(j,G)^2$ 比较，消去共同的 $\tau^4$、$g^{-2mkf}$ 及指数因子。余下要证 $C_B^2 b^{-8mkf} M_0N^{f(k+1)}\le D_j^{\rm energy}$。因为 $C_B^2 M_0N^{f(k+1)}=C_BD_1N^f$ 且 $C_B\le b^{2kf}=\tau^8$，左端至多 $N^f\tau^{8-32m}D_1$。由 $N^f\le\tau$，在低层 $m=j$ 时它至多 $\tau^{13-32j}D_1$。在顶层，它至多 $\tau^{44}D_1$，由可容许性这又至多主能量。故两种情形都满足需求。取非负平方根便得绝对振幅和至多 $\nu\,\mathrm{classSize}(j,G)$。 [数学证明 · 项类大小的能量归一化](/proof/notes?file=src%2FNew%2FFilling%2FSchurTest.lean#l65-fillingclasssize) · [Lean 源码 · 用可容许性比较两种层上的能量](/?file=src%2FNew%2FFilling%2FThinClasses.lean&view=source&end=149#L131)
