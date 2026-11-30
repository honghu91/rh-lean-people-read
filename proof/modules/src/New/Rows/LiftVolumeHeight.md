# 单次 theta 提升的逆体积比

固定一个提升步 $j$。本篇用 $u$ 表示该步的提升，$g$ 表示比较形式的线性映射。令 $L=\operatorname{im}u$，$\pi_L$ 为正交投影，$\kappa=\mathrm{smallHookNumber}(j)>0$。压缩 Gram 算子是 $T=\kappa\pi_L gg^*|_L$。 [归一化因子](/proof/notes?file=src%2FNew%2FRows%2FComparisonForms.lean#l17-smallhooknumber) · [压缩算子的定义](#l26-datacompressedgramop)

## 伴随与行列式

### L26 Data.compressedGramOp

对大空间中的子空间 $L$，先将 $z\in L$ 送到 $g^*z$，再施加 $g$ 并正交投影回 $L$，最后乘标量 $\kappa$。即 $T=\kappa\pi_L gg^*|_L$。[Lean 源码 · 定义](/?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean&view=source&end=27#L24)

### L31 Data.adjoint_comp_eq_conj_smul

若 $u^*g=\gamma A$，在两边取伴随。复合的伴随反转次序，标量变为复共轭，故 $g^*u=\bar\gamma A^*$。 [Lean 源码 · 取伴随并共轭标量](/?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean&view=source&end=32#L29)

### L35 Data.det_compressedGramOp

记 $\lambda(u)=\det(u^*u)$，即平方体积。一般取 $\kappa\in\mathbb C$。令 $C=g^*|_L$，则 $C^*=\pi_L g$，所以 $T=\kappa C^*C$。若 $u$ 不单射，$u$ 与 $g^*u$ 的平方体积均为零。若 $u$ 单射，视为到 $L$ 的同构 $u_L$，有

$$
(g^*u)^*(g^*u)=u_L^* C^*C u_L .
$$

取行列式并用 $\det(u_L^*u_L)=\lambda(u)$，得

$$
\lambda(u)\det T=\kappa^{\dim L}\lambda(g^*u).
$$

[Lean 源码 · 压缩算子的伴随恒等式与体积乘法](/?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean&view=source&end=37#L34)

## 有限位点和复端的两个界

### L47 Data.norm_det_compressedGramOp_padic_le

**命题。** 固定一个 $p$ 进嵌入 $\iota$。假定 $g^*|_L$ 单射，$gg^*(L)$ 中的向量满足测试条件。要求对 $p$ 上的每个嵌入，只要一张表的共轭在共轭嵌入处为整，比较映射 $g$ 在原表上的值就在该嵌入处为整。若 $L$ 还满足分母条件 $\operatorname{DenominatorLe}(\beta)$，则 $|\iota(\det T)|_p\le e^{\dim L\cdot r\beta}$，其中 $r$ 是行秩参数。

**表的坐标检测。** 对每个有限双陪集代表，先选有限位点的整格坐标变换 $\delta$。用整数 Fock 配对矩阵的列、$\delta^{-1}$ 和复共轭构造一族表 $f_a$。利用 Weyl Gram 矩阵乘 Fock 配对矩阵的恒等式，先取 $\zeta$ 的共轭，换到上述局部坐标，再对相应坐标值取共轭并乘以 $\kappa$，就得到 $\langle f_a,\zeta\rangle$。因而这些内积检测所有坐标，且 $f_a$ 的相应共轭表在素数 $p$ 上的各嵌入处都是整的。 [Lean 源码 · 选局部坐标并计算这些内积](/?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean&view=source&end=59#L51) · [Lean 源码 · 整数配对矩阵的整性](/?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean&view=source&end=69#L66)

**用 Auerbach 基同时控制坐标与分母。** 对 $z\in L$ 令 $\ell_a(z)=\langle f_a,g^*z\rangle$。因为所有坐标都被检测到且 $g^*|_L$ 单射，这些泛函共同的核为零。用 Auerbach 引理取 $L$ 的基 $z_i$ 与下标 $a_i$，使 $\ell_{a_i}$ 组成坐标泛函，并且 $|\iota(\ell_a(z_i))|_p\le1$ 对所有 $a,i$ 成立。由坐标检测，后一条件使 $\kappa g^*z_i$ 的共轭表在相应共轭嵌入处为整。于是 $g f_{a_i}$ 在 $p$ 上的各个嵌入处为整，$gg^*(\kappa z_i)$ 在 $\iota$ 处为整且满足测试条件。 [Auerbach 基的证明](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean#l19-exists_auerbach) · [Lean 源码 · 分离性、选基及测试条件](/?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean&view=source&end=70#L60)

最后，$T$ 在这组基下的矩阵项为

$$
\ell_{a_i}(Tz_j)=\langle g f_{a_i},\pi_L gg^*(\kappa z_j)\rangle.
$$

对左、右两族应用分母条件，它正好给出此行列式在 $\iota$ 处的界 $e^{\dim L\cdot r\beta}$。 [分母条件的精确定义](/proof/notes?file=src%2FNew%2FSelmer%2FFitTwists.lean#l50-denominatorle) · [Lean 源码 · 将矩阵送入分母条件](/?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean&view=source&end=70#L64)

[Lean 源码](/?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean&view=source&end=70#L47)

### L76 Data.norm_det_compressedGramOp_arch_le

**命题。** 保持分离性和测试条件，设 $L$ 是该步良形式提升的像，且比较映射对每个复自同构 $\sigma$ 和每张表 $\zeta$ 满足

$$
\kappa\|g\zeta\|_\sigma^2\le e^\beta \sum_a\|\sigma\zeta_a\|_{\mathrm{Weyl}}^2 .
$$

则 $|\sigma(\det T)|\le e^{\dim L\cdot\beta}$。

对 $Tz=\alpha z$ 的任一非零特征向量 $z$，取 $\zeta=g^*z\ne0$。令 $J$ 表示复共轭，$\sigma^\sharp=J\sigma J$，并令 $\widetilde\zeta=J\sigma^{-1}J\sigma\zeta$。于是 $\sigma^\sharp\widetilde\zeta=\sigma\zeta$。表空间的 Weyl Gram 系数是有理数，所以

$$
\sigma\langle \widetilde\zeta,\zeta\rangle
=A_\sigma:=\sum_a\|\sigma\zeta_a\|_{\mathrm{Weyl}}^2>0 .
$$

将特征方程与 $g\widetilde\zeta$ 配对，得到

$$
|\sigma(\alpha)|A_\sigma=
\kappa\bigl|\sigma\langle g\widetilde\zeta,\pi_L g\zeta\rangle\bigr|
\le\kappa\|g\widetilde\zeta\|_{\sigma^\sharp}\|\pi_L g\zeta\|_\sigma .
$$

这里最后一步用对共轭取值的 Cauchy–Schwarz。因 $g\zeta$ 满足测试条件且 $L$ 是良形式提升像，可取一个避开指定层的分裂位点应用投影范数引理，得 $\|\pi_L g\zeta\|_\sigma\le\|g\zeta\|_\sigma$。对 $g\widetilde\zeta$ 和 $g\zeta$ 分别用假设中的界，右边至多为 $e^\beta A_\sigma$。消去 $A_\sigma$ 得 $|\sigma(\alpha)|\le e^\beta$。将所有特征值按代数重数相乘即得行列式界，零维时为空积。 [Lean 源码 · 特征值、共轭表与消去范数](/?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean&view=source&end=95#L73) · [引用引理 · 共轭内积界](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean#l168-levelplaceslevelformnorm_map_inner_le) · [引用引理 · 测试形式的投影界](/proof/notes?file=src%2FNew%2FSelmer%2FFitTwists.lean#l96-auxpairnormsqat_starprojection_le)

## 合成逆体积比

### L103 Data.heightLe_liftVolume_ratio

设扭转族满足 `IsFitFamily`。令 $D_0$ 为行空间维数，$B_0=\mathcal B/(mk)$，$\mathscr U$ 为方向代价。要证单步逆比 $\lambda_j(1)/\lambda_j(\vartheta_\iota^j)$ 的高度至多为 $D_0k(B_0\log b-\mathscr U)$。

存在比较映射 $g_\vartheta$、非零标量 $\gamma_\vartheta$ 与公共满射 $A$，满足 $u_\vartheta^*g_\vartheta=\gamma_\vartheta A$。令 $L_\vartheta=\operatorname{im}u_\vartheta$、$d_\vartheta=\det(\kappa\pi_{L_\vartheta}g_\vartheta g_\vartheta^*|_{L_\vartheta})$。伴随恒等式和行列式公式给出

$$
\lambda_j(\vartheta)d_\vartheta
=\kappa^{D_0}|\gamma_\vartheta|^{2D_0}\det(AA^*)\ne0 .
$$

这里每个良形式空间的维数都等于 $D_0$。从压缩算子可逆可推出 $g_\vartheta^*$ 在提升像上单射，因而前两个界可用。再对平凡扭转和所选扭转的等式相除，

$$
\frac{\lambda_j(1)}{\lambda_j(\vartheta)}
=\frac{d_\vartheta}{d_1}
\left(\frac{|\gamma_\vartheta|^2}{|\gamma_1|^2}\right)^{-D_0}.
$$

[Lean 源码 · 取比较形式、证明压缩算子非退化并形成比例](/?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean&view=source&end=125#L105) · [引用引理 · 良形式空间维数一致](/proof/notes?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean#l116-datafinrank_rows_eq_finrank_goodforms)

以非零的 $d_1$ 为共同辅助数。复端对平凡扭转取 $\beta=2rB_0$，给贡献 $2D_0rB_0$。在有限位点，适配扭转的层范数与嵌入所标记的素数互素，故比较映射满足整性条件。由分母控制取局部贡献 $D_0r\beta_p$，且每个有限素数集 $S$ 都满足 $\sum_{p\in S}\beta_p\le B_0$。所以行列式比的高度上界是 $3D_0rB_0$。比较形式的标量平方比是这一步的 Hecke 值比，该比的倒数已有高度上界 $10m x^{999}+k(6B_0-\mathscr U)$。加上行列式项，共得 $D_0[3rB_0+10m x^{999}+k(6B_0-\mathscr U)]$。数据的尺度界给出 $3rB_0+10m x^{999}+6kB_0\le kB_0\log b$，即所需结论。 [Lean 源码 · 合并局部、复端、Hecke 比和尺度界](/?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean&view=source&end=127#L118) · [引用引理 · 比较标量](/proof/notes?file=src%2FNew%2FRows%2FComparisonForms.lean#l200-exists_comparison_forms) · [Hecke 值比的高度证明](/proof/notes?file=src%2FNew%2FRows%2FHeckeValueHeight.lean#l223-dataheightle_inv_heckevalueprod_div)

[Lean 源码](/?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean&view=source&end=127#L103)
