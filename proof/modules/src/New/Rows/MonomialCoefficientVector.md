# 投影后的行估计与读出单项式的整数向量

[粗行的整性和共轭范数](/proof/notes?file=src%2FNew%2FExchange%2FCrudeRows.lean#l191-datacrude_rows) · [定号 theta 核的 jet 共轭界](/proof/notes?file=src%2FNew%2FRows%2FMemberKernels.lean#l47-parametersnorm_jet_le_of_isadmissiblecomb)

### L20 Data.Pair.norm_conj_intAlgPart_le

设配对是平坦的，即每个无穷位 $c_\tau=z$，提升目标秩为 $2z\ge4$。平凡扭转的 jet 次数全部为零，输入 Weyl 向量的平方范数为一。将平凡提升 $X$ 写成带有限数据的类和。其单点数据的共轭值由一控制；真空组合的系数总模以剩余环矩阵数控制。代入 Schur jet 估计，再乘类数，给出每个 $\sigma$ 下的类和平方范数 $\|X\|_\sigma^2$ 的统一界。

归一化代数部分等于 $M_k\,\mathrm{den}^2\|X\|^2$，因为平凡扭转的层范数是一。内积共轭后用 Cauchy–Schwarz，右边为两种自同构下的类和范数的乘积。把刚才的统一界用于二者，再用源、目标主层的类数界和 $M_k,\mathrm{den}$ 的显式尺度，取对数可将所有因子控制在 $x^{34}$ 内。故 $|\sigma(\mathrm{intAlgPart})|\le e^{x^{34}}$。[归一化代数部分](/proof/notes?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean#l254-datapairintalgpart) · [Lean 源码 · 逐类范数与尺度合并](/?file=src%2FNew%2FRows%2FMonomialCoefficientVector.lean&view=source&end=36#L18)

### L38 Data.iota_goodProjTranslate_apply

记 $e_0=\sum_t a_t[t]$ 为 $\mathbb C[G]$ 中的良型中心投影。将 $|G|e_0$ 的作用展开成群基上的和，再乘先施加的平移 $s$，各群元素变成 $ts$。提升 $\iota_\vartheta$ 与有限层的 $G$ 作用交织，所以在点 $g$ 得到

$$
\iota_\vartheta(|G|e_0sz)(g)
=\sum_{t\in G}|G|a_t\,(\iota_\vartheta z)(g\,\mathrm{groupLift}_\vartheta(ts)).
$$

[Lean 源码 · 群代数展开与提升交织](/?file=src%2FNew%2FRows%2FMonomialCoefficientVector.lean&view=source&end=41#L38)

### L47 Data.goodProjTranslate_mem_integralForms

假设 $a\,\iota_\vartheta z$ 的 Weyl 规范在给定 $p$ 进嵌入下至多一。按 L38 展开投影后的提升。$\mathrm{groupLift}_\vartheta(ts)$ 在有限整数紧群中，Weyl 规范对这种右平移按对应局部坐标保持。中心投影系数乘 $|G|$ 是特征标值，因而是代数整数，经嵌入后的模至多一。每个求和项仍在单位格，非阿基米德三角不等式给全和也在单位格。[Lean 源码 · 平移及特征标系数保持整性](/?file=src%2FNew%2FRows%2FMonomialCoefficientVector.lean&view=source&end=54#L43)

### L58 Data.normSqAt_goodProjTranslate_le

在平凡扭转中设每个 $\sigma(\iota_1z)(g)$ 的 Weyl 平方范数至多 $e^B$。共轭后的 $e_0$ 仍是中心投影，其卷积作用在 $\ell^2(G)$ 上是收缩。作用到单位点的 delta 函数给 $\sum_t|\sigma(a_t)|^2\le1$。再用 Cauchy–Schwarz，$\sum_t|\sigma(a_t)|\le\sqrt{|G|}$。由 L38 和范数三角不等式，投影后的每点范数至多 $|G|^{3/2}e^{B/2}$。把平方界逐类求和，类权至多一。类数界和 $|G|$ 整除所选群阶的界给 $\#\mathrm{classes}\cdot |G|^3\le e^{x^{99}}$，所以类和范数平方至多 $e^{x^{99}+B}$。[中心投影卷积收缩](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FCentralConvolution.lean#l22-iscentralprojsum_norm_conv_le) · [Lean 源码 · 从逐点界到类和界](/?file=src%2FNew%2FRows%2FMonomialCoefficientVector.lean&view=source&end=70#L56)

### L80 exists_int_vector_harmonicPoly_eq

设 $x^\alpha$ 使用嵌入 $e$ 所指定的行，并且每个无穷位的总次数是 $d_\tau=\mathrm{jetDeg}(\tau)$。将该单项式重编号到 Weyl 多项式模型的单列，记作 $m$。一列模型的权为每位 $d_\tau$ 次对称幂，所以 $m$ 位于这组权的多项式空间。设 $b_i$ 是整数 Weyl 基多项式，令 $v_i$ 为 $b_i$ 中 $m$ 的系数，则 $v_i\in\mathbb Z$。

Fock 配对使不同单项式正交，$m$ 与自身的配对为 $\alpha!=\prod_j\alpha(j)!$。因此 $\langle m,b_i\rangle_{\mathrm{Fock}}=\alpha!v_i$。Weyl 的多项式和坐标配对由钩长数归一化，此权的钩长数是 $\prod_\tau d_\tau!$。于是由坐标 $v_i$ 还原的 Fock 多项式是

$$
\frac{\prod_\tau d_\tau!}{\alpha!}\,x^\alpha
$$

在原来指定的行中。$v$ 的系数为整数，取复共轭仍为 $v$。[多项式与 Fock 字母的重编号](/proof/notes?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean#l170-lvaluedatatopoly_eq_rename_harmonicpoly) · [钩长数化为阶乘](/proof/notes?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean#l218-lvaluedatahooknumber_eq_prod_factorial) · [Lean 源码 · 整数系数向量的构造](/?file=src%2FNew%2FRows%2FMonomialCoefficientVector.lean&view=source&end=90#L77)

对任意特征零域，若 $g$ 的 $e$ 列等于单位矩阵的相应列，则 $g^{\mathsf T}$ 的行代入固定 $m$。利用 Fock 配对的转置伴随性，这等价于取 $m$ 系数的泛函在 $g$ 的 Schur 作用下固定。将作用写在 $b_i$ 基上，得到 $\mathrm{WeylRep}(g)v=v$，这里一列权的行列式指数为零。[Lean 源码 · 用单项式不变性和转置伴随性](/?file=src%2FNew%2FRows%2FMonomialCoefficientVector.lean&view=source&end=94#L91)

[Lean 源码](/?file=src%2FNew%2FRows%2FMonomialCoefficientVector.lean&view=source&end=94#L80)
