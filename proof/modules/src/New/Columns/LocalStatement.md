# 逐素数控制提升链的整除与大小

设 $B_\mu$ 为由好 datum $\Psi$ 给出的提升链，再接上末端分支限制。对每个素数 $p$ 固定一个嵌入 $\iota_p$ 后，有限端要在一个指数代价小的整列子模上保证 $B_\mu$ 的 $p$ 进赋值达到要求。这一子模只由 $p$ 和列数据决定，可同时用于层范数与 $p$ 互素的所有扭转。复端则对平凡扭转比较每一行的阶乘尺度与这批局部整除要求。

## 移动 Hecke 算子

### L42 Data.liftLoss

令 $\mathfrak r$ 为满足 $m\le p^{\mathfrak r}$ 的最小自然数。给定标记集 $\Lambda$，令 $S=\{\sigma:l(\sigma)\in\Lambda\}$，并记 $r_\sigma$ 为第 $j$ 次提升权中除高度一以外的列数。该级的损失记为
$\operatorname{liftLoss}(\Lambda,j)=\mathfrak r\sum_{\sigma\in S}r_\sigma-J_j(p,S)$。首项计标记位点上对角 Hecke 作用的代价，第二项扣除 jet 提供的整除指数。 [Lean 源码 · 单级损失定义](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=43#L40) · [jet 指数定义](/proof/notes?file=src%2FNew%2FColumns%2FJetExponentBound.lean#l115-datajetexponent)

### L50 Data.IsGoodDatum.exists_hecke_transfer

设 $l\in\Lambda$，固定支集中的一项 $x$。由于 $p$ 避开 $g_0g_1N$ 和扭转层，平移在 $l,\bar l$ 整，原 datum 保持该处真空分量。各级特征标在该处不分歧，所以 datum 在目标的局部最大紧子群下球形，输入球形形式经逐级提升后也球形。记 $\operatorname{ord}(\operatorname{place}(-p))=2h$，则 $q_l=p^{2h}$。权公式将特征标的均匀化元值的 $p$ 进范数化为各无穷位点的加权乘积。标记与共轭处的权和相等，所以这些值的 $p$ 进范数至多为 $1$。 [Lean 源码 · 排除分歧、保留球形真空并平衡权和](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=78#L56) · [数学证明 · 标记与共轭处的平衡](/proof/notes?file=src%2FNew%2FColumns%2FJetExponentBound.lean#l88-dataismarkedsum_inducedplace_sub_star_eq_zero)

对各级使用球形 Hecke 的配对转移。记前 $e$ 次提升为 $C_e$，并取 $l$ 处球形的输入 $\phi$。记 $T_{l,i}^{(e)}$ 为第 $e$ 级的 Hecke 算子。固定最终级 $j+1$，将第 $e$ 级算子多项式写为 $H_e(U)=\sum_i U^iy_{e,i}T_{l,i}^{(e)}$，其中 $y_{e,i}=p^{hi(n_{j+1}-n_e)}q_l^{\binom i2}$，相邻秩的差为 $t+1$。在前缀每增加一次提升时，转移公式在原端产生相应的参数缩放，并在目标端添上 $t+1$ 个一次因子。归纳得到

$$
H_{j+1}(U)C_{j+1}\phi
=Q(U)\,C_{j+1}\bigl(H_0(U)\phi\bigr),
\qquad Q\in\mathcal O_\iota[U],\quad Q(0)=1.
$$

$Q$ 的系数整来自上述特征标值和非负的 $p$ 幂。这个多项式只依赖各级权和特征标，给所有支集项同一组系数。 [引用引理 · 双线性配对的 Hecke 转移](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean#l101-hecke_transfer_of_pairing) · [Lean 源码 · 对前缀提升归纳](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=89#L79)

在形式幂级数环乘 $Q^{-1}$ 并取 $U^{\mathfrak r}$ 系数。输入侧只余 $y_{0,\mathfrak r}C_{j+1}T_{l,\mathfrak r}^{(0)}\phi$。因 $j<m$、$h\le f$，有
$v_p(y_{0,\mathfrak r})=h\mathfrak r(n_{j+1}-n_0+\mathfrak r-1)\le\delta_p$，其中 $\delta_p=\mathfrak r f(n_m+\mathfrak r)$，且 $n_{j+1}\le n_m$。乘 $p^{\delta_p}/y_{0,\mathfrak r}$ 后仍为整系数，于是目标侧为 $\sum_{i\le\mathfrak r}c_iT_{l,i}^{(j+1)}C_{j+1}\phi$，等于输入侧的 $p^{\delta_p}C_{j+1}T_{l,\mathfrak r}^{(0)}\phi$。 [引用引理 · 用常数项为一的倒数提取系数](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l240-sum_coeff_invofunit_smul_eq) · [Lean 源码 · 乘统一的整缩放](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=101#L90)

[Lean 源码](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=101#L50)

### L106 Data.IsGoodDatum.mem_raises

设每个 $l\in\Lambda$ 上的平移来自第 $i_l\le\mathfrak r$ 个 Hecke 双陪集。将代表写成整可逆矩阵、在坐标集 $J_l$ 上乘 $p$ 的对角矩阵、整可逆矩阵三因子的乘积，其中 $|J_l|=i_l$；在共轭位点的对角元相应为 $p^{-1}$。另外好 datum 处于标准模 $\mathrm{Std}_1$，所以可以对中间对角矩阵应用加权 jet 界。 [Lean 源码 · 取双陪集对角代表并核对标准 datum](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=121#L103) · [引用引理 · 从加权 Schur jet 范数得到 gauge 界](/proof/notes?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean#l121-parametersmem_raises_of_jet_bound)

应用 Schur jet 整除时，排除集取 $S=\{\sigma:l(\sigma)\in\Lambda\}$。在 $S$ 端给高度一、坐标不在 $J_l$ 的盒子加一个指数，在共轭端给坐标在 $J_l$ 的全部盒子加一个指数。被豁免的奇次 Frobenius 配对交换这两端，所以至少有一端得到正指数。于是 jet 估计的指数为所加指数总和减 $J_j(p,S)$。 [引用引理 · 带逐盒指数的 Schur jet 整除](/proof/notes?file=src%2FNew%2FCurve%2FJetDivisibility.lean#l65-norm_schurjet_le) · [Lean 源码 · 选择逐盒指数并检查配对](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=130#L122)

权嵌入含一个复共轭，故在 $S$ 端，对角矩阵在 $J_l$ 上的规范贡献为正指数，在共轭端为负指数。共轭端的负指数抵销其逐盒附加指数。行列式幂的贡献按标记权的平衡式相消。$S$ 端的高度一部分把 $J_l$ 内外合并，得到 $\sum_l A_l$；每个较高列的坐标互异，至多有 $|J_l|\le\mathfrak r$ 个盒子贡献正指数。因此余下代价至多为 $\mathfrak r\sum_{\sigma\in S}r_\sigma$。总 gauge 因子至多为 $p^{\sum_l A_l+\operatorname{liftLoss}(\Lambda,j)}$。 [Lean 源码 · 抵销并逐列计算剩余指数](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=143#L130)

[Lean 源码](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=143#L106)

### L148 Data.IsGoodDatum.exists_move_markOperator

对互异的标记位点列表 $L$ 归纳。空列表取 datum 的恒等映射，gauge 界由双陪集估计给出。加上一个 $l$ 时，已处理的位点与 $l,\bar l$ 不交，故修改后的 datum 仍在 $l$ 球形。把 Hecke 转移给出的目标和作用于该 datum，并乘 $p^{A_l-\delta_p}$。所得新映射与源群和目标整层的作用交换。等变性允许先把目标的 Hecke 和移出提升，再用转移式将它变成输入的 $p^{A_l}T_{l,\mathfrak r}=Y_l$。这样已移动的输入算子增加了 $Y_l$。 [Lean 源码 · 列表归纳及以目标算子替代输入算子](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=172#L145)

在 gauge 估计中，展开新算子为整系数的第 $i\le\mathfrak r$ 个双陪集平移和。原列表的界适用于每一项，因为新 $l$ 尚未处理，且其余平移的条件照旧。公共缩放因子范数为 $p^{\delta_p-A_l}$，系数与有限和在超度量范数下不增加其他代价。故上界的指数增加 $\delta_p-A_l$。 [Lean 源码 · 展开局部平移并加上新位点的代价](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=179#L173)

[Lean 源码](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=179#L148)

### L184 Data.IsGoodDatum.gaugeLe_markOperator_pow

令 $Y$ 为列表中全部 $Y_l$ 的乘积。在第 $j$ 级使用上条的全部位点修改 $t_j$。归纳得修改后的 $j$ 级前缀作用于 $v$，等于原前缀作用于 $Y^jv$。在单级 gauge 指数中，$\sum_l(\delta_p-A_l)$ 与 $\sum_lA_l$ 合为 $|\Lambda|\delta_p$。由联合不变性，对各级双陪集展开并相乘，整列输入得到

$$
\operatorname{gauge}(B_\mu(Y^mv))\le
p^{\sum_{j<m}(|\Lambda|\delta_p+\operatorname{liftLoss}(\Lambda,j))}.
$$

这里 $p\ne N$，末端分支限制保持该上界。 [引用引理 · 修改 datum 后逐级传递 gauge](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l324-dataisgooddatumgaugele_chain) · [数学证明 · 末端限制保留 gauge](/proof/notes?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean#l37-datagaugelerestricttoy) · [Lean 源码 · 归纳计算 $Y^j$ 并完成限制](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=194#L181)

## 平凡扭转的复端大小

### L201 Data.weylNormSq_Bmu_le

设输入列在任意有限点的 $\sigma$ 共轭平方范数至多 $e^B$。对平凡扭转按双陪集展开链，在每个元组上应用复共轭 Schur jet 的算子范数界，取截断参数 $a+1$。记第 $j$ 次提升在 $\tau$ 的第 $i$ 行长度为 $\ell_{j,\tau,i}$。由于 $|\sigma(\bar\pi_G)|^2=g_0g_1$，复端界中的逐行阶乘项是 $\operatorname{st}(\ell_{j,\tau,i})$，另有较小的 $\ell_{j,\tau,i}/(a+1)$ 项。相乘后按三角不等式计入每级至多 $e^{x^{30}}$ 个类和 datum 系数总大小 $e^{x^{60}}$。末端分支的平方范数乘数至多 $\exp(x^{70}-\log N\sum_\tau\operatorname{branchExp}(\tau))$。 [引用引理 · 单级复共轭 Schur jet 的范数](/proof/notes?file=src%2FNew%2FRows%2FMemberKernels.lean#l47-parametersnorm_jet_le_of_isadmissiblecomb) · [Lean 源码 · 展开、逐项取范数并计数](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=214#L198)

第一行的基准长度为 $\kappa_\tau(1)$，后续 $0<i<k$ 行为 $w_0(\tau)$，其余为零。写 $g=g_0g_1$，令 $\Omega$ 为分圆扩张的周期尺度，则 $\operatorname{st}(r)=\log(r!)+r\log(g/\Omega)$。用行长上界与 $\operatorname{st}(r+e)-\operatorname{st}(r)$ 的界代入这些基准。名义首行中只有顶位点贡献 $\operatorname{st}(a)$；$w_0$ 的方向费用至多出现 $k$ 次。分支指数至少为 $\kappa_\tau(1)-2b$，贡献主项 $-|\mathcal T|a\log N$。下面将这些误差一起控制在预算 $\mathcal B=fa(\log b)^3$ 内。

记 $B_b=\log b$、$W=\log x_1$、$n_*=n_m$。由尺度界，$m\le x$、$n_*\le x^6$、$f\le x^{12}$、$N_1\le x^{12}$、$P.c,B_b\le x$。又有 $b_1,b_2\le3b$、$n_*h_2^2\le b$、$xb\le a\le2xb$。因此每个位点、每级的行长增量之和至多 $7b$。每行的基准长度加上增量至多 $2a$，且 $\log(2a+1)\le2B_b$、$0\le\log(g/\Omega)\le23B_b$。阶乘增量合计至多 $175mfbB_b$，分支余项由 $\log N\le30mB_b$ 控制在 $60mfbB_b$ 内。

单级 jet 范数界的公共指数至多 $P.c(N_1 n_*^2+1)^2+fn_*^2\log(2a+4)\le x^{51}$。连同 $\ell_{j,\tau,i}/(a+1)\le2$、类数、系数总大小及分支的 $x^{70}$ 项，平方范数中的其余指数至多 $2mx^{51}+2mfn_*+2mx^{30}+2x^{60}+x^{70}\le x^{71}\le b$。由于 $m\le x$、$a\ge xb$ 且 $B_b\ge 16$，总误差 $235mfbB_b+b$ 至多为 $\mathcal B$。故平方范数至多为下式的指数。

$$
B+m\left(|\mathcal T|\operatorname{st}(a)+k\sum_\tau\operatorname{st}(w_0(\tau))\right)
-|\mathcal T|a\log N+\mathcal B .
$$

[引用引理 · 行长上界](/proof/notes?file=src%2FNew%2FColumns%2FSizeEstimates.lean#l43-datadiagramweight_le_by_index) · [引用引理 · 阶乘增量](/proof/notes?file=src%2FNew%2FColumns%2FSizeEstimates.lean#l55-datajetsize_le_add) · [参数的尺度界](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#%E7%A7%A9%E4%BD%8D%E7%82%B9%E5%92%8C%E7%B4%A0%E6%95%B0) · [层素数的对数界](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l161-datalog_n_mem_icc) · [周期尺度的上下界](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l128-%E5%91%A8%E6%9C%9F%E5%B8%B8%E6%95%B0%E7%9A%84%E7%95%8C) · [Lean 源码 · 代入行长与各尺度不等式](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=223#L215)

将高度定义中的 $\operatorname{Ask}$ 按素数幂分组。顶位点的要求乘 $m$，其余方向的要求乘 $mk$，这两部分的和恰为 $2\sum_{p<x_1,\ \chi_K(p)\ne1}\operatorname{gain}(p)\log p$。所以同一个指数可写成 $B+\operatorname{heightPerRow}+2\sum_p\operatorname{gain}(p)\log p+\mathcal B$。 [数学证明 · 将全局要求按素数重排](/proof/notes?file=src%2FNew%2FColumns%2FSizeEstimates.lean#l29-dataprimesum_eq_sum_localask) · [Lean 源码 · 合并复端高度和有限端要求](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=226#L224)

[Lean 源码](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=228#L201)

## 统一的整除子模

### L233 Data.IsMarked.hasType_prod_markOperator_pow

设 $\mathcal A$ 为整列模，取截断 $s=j_p=\lceil 2mfa/p\rceil$。各标记算子保持 $\mathcal A$。逐个复合算子时，行列式指数的见证相乘，所以指数上界相加。将标记列表重复 $m$ 次，$\mathcal A$ 到 $Y^m\mathcal A+p^s\mathcal A$ 的指数上界至多为

$$
m\left(\frac{128\log b}{mp}\sum_{l\in\Lambda}A_l+
|\Lambda|\left(\frac{s}{x^{14}}+x^{40}\right)\right)\dim\mathcal C.
$$

每个顶位点只诱导一个有限位点，所以 $\sum_l A_l\le fa$，且 $|\Lambda|\le f$。用 $s<2mfa/p+1$ 代入。由 $m\le2\sqrt x$、$f\le x^{12}$ 可得 $2m^2f/x^{14}\le1$，且 $m/x^{14}+mx^{40}\le2x^{41}\le a/p$，最后一步用 $p<x_1$、$a\ge xb$ 及 $W\le B_b/10^6$。再用 $B_b\ge128$，括号乘 $m$ 至多为 $(128B_b+2)fa/p\le 3\operatorname{loss}(p)$。 [引用引理 · 单个标记算子的指数](/proof/notes?file=src%2FNew%2FColumns%2FMarkedPrimeType.lean#l15-dataismarkedhastype_markoperator) · [引用引理 · 复合的指数上界相加](/proof/notes?file=src%2FNew%2FCore%2FModuleIndex.lean#l60-hastypeprod) · [Lean 源码 · 复合 $m$ 轮并吸收尺度项](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=240#L230)

### L246 Data.IsGoodDatum.gaugeLe_one

设 $p\ne N,d$，且 $p$ 与扭转层范数互素。合适 datum 的各平移在乘 $\pi_G$ 后，于 $p$ 上为整，所以对应 datum 属于 $\mathrm{Std}_{\pi_G}$。单级核的缩放含 $\bar\pi_G$，它抵销标准 datum 的 gauge 界所含的 $\bar\pi_G$；剩余分母 $d$ 是 $p$ 进单位。故每级保持整性，且好 datum 的系数、有限和与末端限制也保持整性。 [Lean 源码 · 用标准 datum 令各级损失为零](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=250#L244)

### L255 Data.IsGoodDatum.gaugeLe_Bmu_of_isMarked

若标记完整，$S$ 外的碰撞和为零。顶位点非空且都由标记共轭对覆盖，故 $p$ 已服务而惰性，$(1-\chi_K(p))/2=1$。将 jet 下界和标记代价上界相减，两边的 $|\mathcal T\cap S|a/x_1$ 恰好抵销。因此每级的 $|\Lambda|\delta_p+\operatorname{liftLoss}(\Lambda,j)$ 至多为 $(2\operatorname{loss}(p)-\operatorname{gain}(p))/m$。对 $m$ 级求和，得到 $B_\mu(Y^mv)$ 的 gauge 至多 $p^{2\operatorname{loss}(p)-\operatorname{gain}(p)}$。 [Lean 源码 · 抵销标记位点的贡献并对全链求和](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=260#L252)

### L264 Data.IsGoodDatum.gaugeLe_collisionSum

若 $p<x_1$ 非分裂，取空标记集，$Y$ 即恒等映射。它的移算子费用及排除集修正都为零。每级 jet 下界保留 $\operatorname{gain}(p)/m$，扣除碰撞和及至多 $\operatorname{loss}(p)/m$ 的误差。求和取相反数得到 gauge 指数上界 $m\,\mathrm{coll}(p,\varnothing)+\operatorname{loss}(p)-\operatorname{gain}(p)$。 [Lean 源码 · 将空标记代入逐级估计](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=268#L262)

### L272 Data.IsGoodDatum.gaugeLe_pow_jetCeil_smul

所有碰撞的指数都至少为 $1$，故 $\mathrm{coll}(p,\varnothing)\le2fa/p$。取 $j_p=\lceil2mfa/p\rceil$ 后，$j_p\ge m\,\mathrm{coll}(p,\varnothing)$。$B_\mu$ 线性，将输入乘 $p^{j_p}$ 后，gauge 额外乘 $p^{-j_p}$，抵销碰撞项。所得 gauge 至多 $p^{\operatorname{loss}(p)-\operatorname{gain}(p)}$。 [Lean 源码 · 用向上取整的幂抵销碰撞损失](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=276#L270)

### L285 Data.exists_indexDvd_Bmu_divisible

给定素数 $p$，将 $g_p$ 记为小非分裂素数的 $\operatorname{gain}(p)$，其余取 $0$，并令 $e_p=\operatorname{allowedLoss}(p)$。给定整数 $\beta<g_p-e_p+1$。要构造 $S\subseteq\mathcal A$，使其指数有整除见证 $p^\ell$、$\ell\le e_p\dim\mathcal C$，且对层范数与 $p$ 互素的任意扭转、任意合适的 $\Psi$ 及分歧列 $\phi\in S$，$p^{-\beta}B_\mu\phi$ 为整。若已知 gauge 至多为 $p^c$，只须验证 $c\le-\beta$，因为 $|p^{-\beta}|_p=p^\beta$。 [Lean 源码 · 将指数界换成归一化后的整性](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=291#L280)

- **层素数 $p=N$。** 取 $S$ 为整列与 $F^{\varrho+1}$ 下 $d_0$ 处整列的逆像之交。原逆像的行列式见证同时仍给出交集的见证，因为对整列的整系数线性组合仍为整列。Fourier 算子的指数引理给出 $\ell\le4mfb\dim\mathcal C$。层素数的 gauge 指数至多为 $3mfb$，而 $mfb\ge1$ 连同 $\beta<-4mfb+1$ 给出 $\beta\le-3mfb$。 [数学证明 · Fourier 幂的逆像指数](/proof/notes?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean#l128-dataexists_indexdvd_fourierop_pow) · [数学证明 · $N$ 处的 gauge](/proof/notes?file=src%2FNew%2FColumns%2FTwistedHeckeType.lean#l113-datagaugele_bmu_at_n) · [Lean 源码 · 层素数情形](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=296#L292)
- **$p<x_1$ 非分裂且已服务。** 选全标记，取 $S=Y^m\mathcal A+p^{j_p}\mathcal A$。两部分分别由标记链估计和乘幂估计控制，gauge 指数都至多 $2\operatorname{loss}(p)-g_p$，它们的和仍满足同一界。指数上界 $\ell\le3\operatorname{loss}(p)\dim\mathcal C$ 由标记算子复合给出。因 $\operatorname{loss}(p)\ge1$，所取 $\beta$ 满足 $\beta\le g_p-2\operatorname{loss}(p)$。 [Lean 源码 · 选全标记并在两个像空间分别证明整性](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=303#L297)
- **$p<x_1$ 非分裂且未服务。** 取 $S=\mathcal A$，指数见证取 $\ell=0$。因为 $m\,\mathrm{coll}(p,\varnothing)\le\operatorname{loss}(p)$，碰撞估计使 gauge 指数也至多为 $2\operatorname{loss}(p)-g_p$，仍可用同一个 $\beta$ 比较。 [引用引理 · 未服务素数的总碰撞界](/proof/notes?file=src%2FNew%2FColumns%2FJetExponentBound.lean#l138-datamul_collisionsum_le_loss) · [Lean 源码 · 无需缩小整列模](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=305#L297)
- **其余素数。** 此时 $p\ne N,d$，因为 $d<x_1$ 且 $\chi_K(d)=0$。取 $S=\mathcal A$，指数见证取 $\ell=0$，使用 gauge 至多一的结论。这里 $g_p=e_p=0$，由整数条件 $\beta<1$ 得 $\beta\le0$。 [Lean 源码 · 排除 $d$ 并应用整性](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=307#L304)

四种情形的子模都先于扭转和 datum 的选取，因此结论同时适用于全部合适扭转。 [Lean 源码 · 子模、扭转和 datum 的量词顺序](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=288#L280)

[Lean 源码](/?file=src%2FNew%2FColumns%2FLocalStatement.lean&view=source&end=307#L285)
