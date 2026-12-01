# 锥积分、适配有限切片与中心系数

本节前半部分描述如何在各向同性分裂下切开无穷位和有限位数据。后半部分从局部等变性推导中心 Fourier 系数对矩阵剪切的变换。 [数学证明 · 适配分裂的实混合模型](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean#l44-spacesplittingisadaptedmixedmodel)

### L29 coneIntegrand

令 $K$ 为 $V'$ 的极大紧子群，$a=(a_w)_w$ 是无穷位 idèle，各分量非零。先用 $k\in K$ 的无穷部分作用于实数据 $v$，取所选 $\beta$ 线模型在 $a$ 的实切片。再用无穷权 $\mu$ 和实指数 $\sigma$ 乘上

$$
\prod_w(a_w/|a_w|)^{2\mu_w}
\left(\prod_w|a_w|^2\right)^{\sigma}.
$$

所得数据向量是锥积分在 $(k,a)$ 的被积函数。 [Lean 源码 · 定义相位、范数幂和实切片的乘积](/?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean&view=source&end=31#L27)

### L37 integrable_coneIntegrand

设 $\sigma\ge1$、$v$ 的全部加权矩有限。以 $M_N$ 表示第 $N$ 阶矩。无穷紧群上的 Weil 乘子模与矩阵算子范数统一有界，故对每个整数 $M\ge0$，先用 Weil 作用的矩界，再用实切片的矩界，得到

$$
M_N\bigl(\operatorname{coneIntegrand}_{\beta,\sigma}(v)(k,a)\bigr)
\le C_{N,M}\,
\frac{\prod_w|a_w|^{2\sigma}}{(1+\max_w |a_w|)^M}.
$$

相位角色的模为一。令 $d$ 为无穷位数，取整数 $P>2\sigma$ 及 $M\ge dP$。由于每个 $1+|a_w|$ 都不超过 $1+\max_w|a_w|$，分母控制 $\prod_w(1+|a_w|)^P$。令 $r=|a_w|$。当 $0<r\le1$ 时，$r^{2\sigma}(1+(\log r)^2)$ 有界。当 $r\ge1$ 时，$(1+r)^{-P}r^{2\sigma}(1+(\log r)^2)$ 有界。于是各 $N$ 阶矩都具有形如下式的可积上界。

$$
C_N\prod_w(1+(\log |a_w|)^2)^{-1}
$$

的可积上界。可积性来自乘法 Haar 测度在对数半径下的推前，以及紧群因子的有限体积。被积向量连续，零阶矩给其范数的可积性。最后以积分的矩不超过矩上界的积分，对每个 $N$ 得到锥积分向量本身仍是快速衰减数据。 [数学证明 · Weil 作用的矩界](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean#l120-weightednorm_realweil_le) · [数学证明 · 适配实切片的矩界](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean#l143-mixedmodelexists_weightednorm_slice_le) · [数学证明 · 对数半径的 Haar 可积上界](/proof/notes?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean#l140-integrable_prod_inv_one_add_log_sq) · [Lean 源码 · 取足够高的矩并将矩界传到积分](/?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean&view=source&end=61#L33)

### L72 ReadsAt.ψ

设 $\pi:\mathbb A_{E,f}\to F$ 读取 $S$ 上的有限分量，$\sigma:F\to\mathbb A_{E,f}$ 为其支撑在 $S$ 上的连续加法截面。定义 $F$ 上的加法字符为 $\psi_F(y)=\psi_0(\sigma(y))$，其中 $\psi_0$ 是 Weil 数据归一化后的有限字符。 [Lean 源码 · 用有限分量截面拉回加法字符](/?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean&view=source&end=72#L70)

### L74 ReadsAt.psi_apply

截面满足 $\sigma(\pi z)=e_S z$，其中 $e_S$ 是有限位的支撑幂等元。代入定义即得 $\psi_F(\pi z)=\psi_0(e_Sz)$。 [Lean 源码 · 使用截面与投影的相容式](/?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean&view=source&end=75#L74)

### L77 ReadsAt.hasIntegralConductor_psi

连续性来自截面与全局有限字符的连续性。固定 $y\in F$，用其支撑在 $S$ 的截面代表。读取分量将 $S$ 上整的条件化成 $F$ 的整数环条件。对任意 $x\in\mathcal O_F$，$\psi_F(xy)$ 可在这些代表上写成 $\psi_0(\sigma(x)\sigma(y))$，因为截面复合读取就是乘 $e_S$。截面外的坐标对乘积无贡献。故 $\psi_F(xy)=1$ 对所有整 $x$ 成立，当且仅当 $\sigma(y)$ 与全有限整格在 $\psi_0$ 下正交。由整格的字符自对偶性，此条件等价于 $\sigma(y)$ 整，也就是 $y\in\mathcal O_F$。 [数学证明 · 有限整格的字符自对偶性](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l43-forall_psi₀_mul_eq_one_iff) · [Lean 源码 · 沿截面传递整数环导子条件](/?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean&view=source&end=81#L77)

### L86 mixedTerm_localDatum

设分裂 $D$ 在基变换 $u$ 下适配。记归一化尺度为 $b$，切片参数为 $u^{-*}b\,x$。在适配标架的有限坐标中，固定第一个块为 $\pi(x_f)$。假设有限函数在其余两块 $(z,y)$ 上分解为 $\Psi(y)\prod_i\mathbf1_{\mathcal O_F}(z_i)f_i(z_i)$。

实有限分离的切片公式使无穷积分因子成为 $\operatorname{slice}(x_\infty,v)$，其中 $b$ 正好抵消实坐标的归一化尺度。对有限因子，适配模型的局部命名公式给出部分 Fourier 切片，并乘该分裂的真空常数 $c_D\ne0$。真空在位置 $S\cup\bar S$ 外保留整格指标，故只在 $e_{(S\cup\bar S)^c}x_f$ 整时有贡献。在 $S$ 上的变量，读数 $\pi$ 把相应有限整数盒的归一化 Haar 测度推到 $\mathcal O_F$ 的积概率测度。由加法字符的乘法性和有限乘积积分，有限标量为

$$
c_D\prod_i\int_{\mathcal O_F}
\psi_F\bigl(\pi(\overline{x_{i,f}})t\bigr)f_i(t)\,dt .
$$

余下函数恰为 $\Psi$。把该标量、实切片及有限函数合成即得结论。 [数学证明 · 无穷积分的切片分解](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean#l64-mixedterm_integrated) · [数学证明 · 适配分裂的有限名称变换](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l504-spacesplittingisadaptedomega_name_of_ismixedlaw) · [Lean 源码 · 把有限 Fourier 积分推到局部整数环并逐坐标分解](/?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean&view=source&end=108#L83)

### L112 adaptedFrame

取适配分裂的三个阿代尔标架 $k,\iota,l$ 与对偶坐标 $k^\flat,\iota^\flat,l^\flat$，只读出在 $S$ 的有限分量。原标架的有限分量整。对偶坐标由共轭转置和标准型组成，有限标准型为单位型，所以对偶坐标也整。标架与坐标的逆关系在沿 $\pi$ 取值后保持，故两组三块拼接成互逆的整矩阵。 [Lean 源码 · 读取适配标架的有限分量并验证两边互逆](/?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean&view=source&end=119#L110)

### L127 ReadsAt.sourceTerm_localDatum

设源混合参数为 $b\,x$，$b$ 是归一化尺度，$y=x_f$。在有限处记适配源标架为 $(K,I,L)$，对偶行块为 $(K',I',L')$。假设在 $Y K=\pi(y)$ 的截面上，原有限函数是 $Y$ 整时的 $G(YK\mid YI)$，其余处取零。

用对偶标架将截面上的矩阵写成 $\pi(y)K'+ZI'+BL'$。这里 $Z$ 是余空间参数，$B$ 是被积分的坐标。因标架和逆都整，此矩阵整等价于三个块都整。于是有限切片中需要 $\pi(y)$ 和 $Z$ 整，被积时对 $B$ 只有整数环指标。该指标的 Fourier 积分在对应字符参数整时为 $1$，其余为零，由 L77 等价于 $y$ 在 $\bar S$ 上整。L86 还要求 $y$ 在 $S\cup\bar S$ 外整，合并恰为 $y$ 各有限位都整。

在这个条件下，有限函数成为 $Z\mapsto\mathbf1_{\mathrm{int}}(Z)G(\pi(y)\mid Z)$，无穷端为源实切片，标量是真空因子。$y$ 有不整的有限分量时，切片为零。 [数学证明 · 适配归一化基的混合切片](#l86-mixedterm_localdatum) · [Lean 源码 · 把截面坐标与整数环 Fourier 指标逐块对齐](/?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean&view=source&end=149#L123)

### L154 SplitTameChar.invOnUnits_mul_div_star

若有限 idèle $u$ 在各处为整数单位，$\nu^{\rm bc}_f(u)$ 可用 $u/\bar u$ 的 $S$ 分量写成 $\chi(u_S/\bar u_S)$。整单位上 $\operatorname{invOnUnits}(\chi,x)=\chi(x)^{-1}$，故分子中的 $\chi(u_S)^{-1}\chi(u_S/\bar u_S)$ 等于 $\chi(\bar u_S)^{-1}$，和分母抵消。 [Lean 源码 · 展开基变换在整单位上的局部角色](/?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean&view=source&end=158#L154)

### L160 exists_idele_star_eq_unif

在每个 $w\in S$ 取局部均匀化元，其 idèle 在其余位置取 $1$。乘上这些 idèle 再取共轭，得到 $c$，其支撑位于 $\bar S$，而 $\bar c$ 在 $S$ 的分量正是所需均匀化元组。单个均匀化元的范数为 $(\mathrm Nw)^{-1}$，共轭保持范数，故 $|c^{-1}|_f=\prod_{w\in S}\mathrm Nw$。 [Lean 源码 · 组装均匀化元 idèle 并逐位取范数](/?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean&view=source&end=165#L160)

### L174 IsEquivariantLift.centreCoeff_shear

设 $\mathcal D$ 是在 $S$ 上等变的提升，$\Psi$ 在其有限数据子空间 $M$，且 $kc=0$。给定剪切群元 $\nu$，其矩阵在 $S$ 上为 $1+ck$，在共轭位置作相应变换，其余位为恒等。在群点 $x$ 处令 $g=x^{-1}\nu x$。它仍支撑在 $S\cup\bar S$，在 $S$ 读得 $1+CD$，其中 $C=(x^{-1}c)_S$、$D=(kx)_S$。因为 $DC=0$，Sylvester 行列式恒等式给 $\det(1+CD)=\det(1+DC)=1$。

所以将 $\Psi$ 拉回到 $Y\mapsto(1+CD)Y$ 得到 $\Psi'\in M$，且右乘 $g$ 的等变性没有额外角色。在中心平均中取等变式的点为 $n(Z)\nu^{-1}x$，右乘 $g$ 变为 $n(Z)x$。由此 $\mathcal D\Psi'$ 在 $x$ 的中心系数等于 $\mathcal D\Psi$ 在 $\nu^{-1}x$ 的中心系数。 [Lean 源码 · 读出共轭剪切并用行列式恒等式消去角色](/?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean&view=source&end=186#L174)

### L191 IsEquivariantLift.exists_linear_centreCoeff

固定 $x$。对 $\Psi\in M$，中心系数对 $\mathcal D\Psi$ 线性，因为它是乘固定字符后的紧商积分。因此 $\Psi\mapsto C_T(\mathcal D\Psi)(x)$ 是 $M$ 上的线性泛函，可线性延拓成全函数空间上的 $L$。

给定 $S$ 上的剪切参数 $z$，取一个支撑在 $S$ 的阿代尔提升 $Z$。中心元 $n(Z)$ 的矩阵为 $1+k_H(Z-Z^*)l_H^\flat$，其中 $l_H^\flat k_H=0$。因为 $S$ 与其共轭不交，$Z^*$ 在 $S$ 的分量全为零。用 L174，剪切后的 $L\Psi'$ 等于原中心系数在 $n(Z)^{-1}x$ 处的值。中心字符的平移公式将它化成 $\psi(\operatorname{tr}(TZ))L\Psi$。注意中心系数的定义用的是正号字符，而群点在此左乘中心元的逆，所以这里的因子也是正号。

设 $\delta=\operatorname{invDifferentIdele}$。有限标准字符满足 $\psi_0(t)=\psi_f(\delta_f t)$。将 $Z$ 的支撑代入、用 $\pi$ 读取后，字符因子写成

$$
\psi_F\left(\operatorname{tr}\bigl((\delta^{-1}T)_S z\bigr)\right).
$$

这证明剪切仍在 $M$，且对 $L$ 的作用由所述字符给出。 [数学证明 · 局部剪切的等变性](#l174-isequivariantliftcentrecoeff_shear) · [数学证明 · 中心系数的平移字符](/proof/notes?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean#l103-spacesplittingcentrecoeff_radicalcentre_mul) · [Lean 源码 · 用支撑在 S 上的提升并换成归一化有限字符](/?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean&view=source&end=205#L188)

### L208 IsEquivariantLift.comp_mul_mem_ker

给定 $g\in\operatorname{GL}_m(F)$，用分裂位的酉群提升选出支撑在 $S\cup\bar S$ 且在 $S$ 读为 $g$ 的有限酉元 $k$。若 $\Psi\in M$ 且 $\mathcal D\Psi=0$，等变性给 $\Psi(g\,\cdot)\in M$。它的提升在任意右移点 $xk$ 等于角色乘 $\mathcal D\Psi(x)=0$。由于右乘 $k$ 是双射，提升处处为零。 [将局部可逆矩阵提升为有限酉元](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLocalCharacters.lean#l32-splittamecharexists_atplaces_eq) · [Lean 源码 · 用等变性保持提升的核](/?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean&view=source&end=210#L207)
