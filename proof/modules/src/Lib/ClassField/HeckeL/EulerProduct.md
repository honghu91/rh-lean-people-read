# 有限伊代尔、欧拉乘积与一次素处的 Dirichlet 密度

### L21 principalIdele

将对角代数映射 $K\to\mathbb A_{K,f}$ 作用在单位上。所得同态把 $x\in K^\times$ 送到各分量均为 $x$ 的局部像的主伊代尔，并把 $x^{-1}$ 送到其逆。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L21)

### L27 locIdele

只在 $v$ 处分量非零的映射 `singleAdele` 是非保幺环同态。`unitsMapNonUnital` 在其支撑上取给定单位 $x$，在互补支撑上补 $1$，因此得到分量为 $x$ 于 $v$、为 $1$ 于其他处的伊代尔。各分量乘法保证这是群同态。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L27)

### L31 finIdeleIncl

把有限 adele $a$ 送到 $(1,a)$ 是保幺环同态。作用在单位上即得到所定义的有限伊代尔嵌入，所有无限分量均为 $1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L31)

### L35 locFullIdele

先用 `unitsMapNonUnital` 得到只在有限处 $v$ 有指定分量的有限伊代尔，再用 `finIdeleIncl` 补上无限处分量 $1$。两步都是群同态。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L35)

### L38 ideleAt

有限 adele 的分量映射 `evalAt` 保幺，故把单位送到 $K_v^\times$ 的单位，把原逆元送到局部逆元。由此得到取 $v$ 分量的同态。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L38)

### L41 idelesUnitOff

对每个 $v\notin S$，把 `ideleAt` 与局部单位上的乘法赋值复合，取其核。交遍这些核，就得到 $S$ 外的分量赋值全为 $1$ 的子群。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L41)

### L43 locIdele_same

展开 `locIdele`。`singleAdele` 在指定的 $v$ 处取 $x$，而 `unitsMapNonUnital` 补上的互补分量在 $v$ 处为零。所以伊代尔在该处的值为 $x$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L43)

### L45 ideleAt_locIdele

两边均为局部域的单位。用 `locIdele_same` 比较两者的底层域元素，再应用单位的外延性。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L45)

### L47 continuous_ideleAt

`continuous_evalAt` 给出有限 adele 分量映射连续。连续环同态诱导的单位群映射也连续（`Continuous.units_map`），所以 `ideleAt` 连续。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L47)

### L49 finite_idele_val_ne_one

由 `unitsEquiv_finite_valued_eq_one`，有限 adele 的单位恰可视为几乎处处为整单位的一族局部单位。也可分别对 $a$ 与 $a^{-1}$ 应用有限 adele 的限制条件，得到余有限多个处同时有 $v(a_v)\le1$ 与 $v(a_v)^{-1}\le1$，即 $v(a_v)=1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=50#L49)

### L52 coe_idelesUnitOff_empty

有限伊代尔属于 `idelesUnitOff ∅` 当且仅当每处的乘法赋值等于 $1$。对每处，这等价于 $a_v$ 与 $a_v^{-1}$ 的赋值都不超过 $1$。全体这些条件恰表示 $a$ 及其逆都属于有限整 adele 环 $\widehat{\mathcal O}_K$（`mem_Ô`）。由该子环的单位判据 `mem_units_iff`，两子群相等。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=53#L52)

### L55 isOpen_idelesUnitOff

由 `coe_idelesUnitOff_empty`，处处为整单位的子群是有限整 adele 环的单位群。该子环开（`isOpen_Ô`），所以其单位群开。对任意 $S$，`idelesUnitOff S` 包含这个开子群，因而自身开。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=56#L55)

### L60 locIdele_of_ne

若 $w\ne v$，`singleAdele` 在 $w$ 的分量为零，而 `unitsMapNonUnital` 补上的互补单位分量在 $w$ 等于 $1$。故所取分量等于 $1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L60)

### L62 ideleAt_locIdele_of_ne

由 `locIdele_of_ne`，`ideleAt` 所取的底层元素为 $1$。由单位的外延性，取出的局部单位就是 $1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=63#L62)

### L65 mem_idelesUnitOff

子群交的成员条件是逐个 $v\notin S$ 落入对应核。该核要求局部单位的乘法赋值为单位元，这等价于底层分量的赋值为 $1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=66#L65)

### L68 idelesUnitOff_mono

由 $S\subseteq T$，每个在 $T$ 外的处也在 $S$ 外。因此满足 $S$ 外的赋值等于 $1$ 的伊代尔，也满足 $T$ 外的全部要求。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L68)

### L70 isCompact_idelesUnitOff_empty

有限整 adele 环紧（`isCompact_Ô`），其单位群在伊代尔拓扑中紧（`units_isCompact`）。由 `coe_idelesUnitOff_empty`，该紧集正是所求子群。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=71#L70)

### L73 principalIdele_mem_idelesUnitOff

由 `mem_idelesUnitOff`，主伊代尔的成员条件是在每个 $v\notin S$ 处为整单位。对角嵌入保持相应的归一化赋值，所以这等价于 $x$ 在每个 $v\notin S$ 的赋值为 $1$，即 $x$ 为 $S$-单位。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=74#L73)

### L76 exists_finset_cover_mulSupport_ideleAt

设 $J$ 是处处为整单位的有限伊代尔群。由 `isCompact_idelesUnitOff_empty`，$J$ 紧；$U$ 开，故 $J\setminus U$ 紧。其中任一 $a$ 都与 $1$ 不同，因为 $1\in U$。因此存在 $v$ 使 $a_v\ne1$。由 `continuous_ideleAt`，各集合 $\{a:a_v\ne1\}$ 都开，它们覆盖 $J\setminus U$。取有限子覆盖即可。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=80#L76)

### L84 mem_of_locIdele_mem

设 $H$ 为闭子群，且 $a$ 的每个单处分量 idèle 都属于 $H$。假设 $a\notin H$，令 $U=a^{-1}H^{\mathrm c}$ 为开邻域，其中左乘表示平移。它包含 $1$。由有限覆盖引理，取有限集 $T$，使 $J\setminus U$ 中每个 idèle 至少在一个 $v\in T$ 处的分量不等于 $1$。将 $T$ 与 $a_v$ 不为整单位的有限处集合并为 $T'$。把 $a$ 在 $T'$ 的单处 idèle 相乘得 $b$，由假设 $b\in H$，所以 $a^{-1}b\notin U$。这个 idèle 在 $T'$ 上分量为 $1$，其余分量为整单位，故属于 $J\setminus U$。但它在 $T$ 上的分量全为 $1$，与覆盖性质矛盾。 [紧集的有限分量覆盖](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean#l76-exists_finset_cover_mulsupport_ideleat) · [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=89#L84)

### L91 locIdele_mem_idelesUnitOff

由 `locIdele_same` 和 `locIdele_of_ne`，该伊代尔在 $v$ 处的赋值为给定的 $1$，在其他处是单位元的赋值 $1$。用 `mem_idelesUnitOff` 即得。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=92#L91)

### L95 IsTotallyPositive

`IsTotallyPositive` 要求每个实嵌入 $\phi:K\to\mathbb R$ 下都有 $\phi(x)>0$。没有实嵌入时，这个全称条件自动成立。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L95)

### L99 eventually_unramified

将 `exists_finset_cover_mulSupport_ideleAt` 用于开集 $\ker\psi$，它含 $1$。得到有限集 $T$。若 $v\notin T$ 且 $x$ 为 $v$ 处整单位，则 `locIdele_mem_idelesUnitOff` 使局部伊代尔属于处处为整单位的子群。它在所有 $T$ 处分量都是 $1$，按覆盖性质必在核中。故 $\psi$ 在余有限多个处的整单位上平凡。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=102#L99)

### L111 IsHeckeOfType

要求 $\psi$ 有开核，并要求对每个 $x\in K^\times$，把 $\psi$ 在其主伊代尔上的值乘以无限处相位的加权乘积 $\prod_w(\Phi_w(x)/|\Phi_w(x)|)^{n_w}$，结果为 $1$。这表示有限部分和指定的无穷型在主伊代尔上相消。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=112#L111)

### L116 CharUnramifiedAt

对每个乘法赋值为 $1$ 的 $u\in K_v^\times$，要求 $\psi(\operatorname{locIdele}(v,u))=1$。也就是 $\psi$ 在嵌入的整局部单位群上平凡。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L116)

### L120 heckeCoeff

取 $S^{\mathrm c}$ 的指示函数作用于 $v\mapsto\psi(\operatorname{locIdele}(v,\pi_v))$。所得系数在 $v\in S$ 时为零，在其余处等于特征在选定一致化元伊代尔上的复数值。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L120)

### L124 eulerProd

先在实数 $s>1$ 的范围写
\[
s\longmapsto
\exp\!\left(-\sum_v\log(1-a_v q_v^{-s})\right).
\]
`extendFrom` 从该开区间作延拓。凡从 $s>1$ 一侧的极限存在，延拓在对应的点取该极限。区间内的收敛与取值由 `eulerProd_eq_exp` 证明。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source#L124)

### L128 HasPrimeDensity

密度 $\ell$ 的条件是存在复值余项 $R(s)$，在实数 $s\downarrow1$ 时满足 $R(s)=O(1)$。且在 $1$ 的某个右邻域内，由 $q_v$ 为素数的处组成的加权级数收敛，和等于 $R(s)-\ell\log(s-1)$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=129#L128)

### L136 sum_inv_minFac_sq_le_finrank

对每个有理素数 $p$，分解恒等式 `sum_ramification_inertia_eq_finrank` 给出 $\sum_{v\mid p}e_v f_v=[K:\mathbb Q]$。每个 $e_v f_v$ 是正整数，所以 $p$ 上方的处数至多 $[K:\mathbb Q]$。又 $q_v=p^{f_v}$，故 $q_v$ 的最小素因子正是 $p$。将有限和按该素因子分组，得到上界 $[K:\mathbb Q]\sum_p p^{-2}$，其中和仅遍历出现的素数。由 `sum_Ioo_inv_sq_le`，这类有限和至多 $1$：可用从 $j=2$ 到最大出现的 $j$ 的 $\sum 1/(j(j-1))\le1$ 作上界。空和也满足结论。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=151#L136)

### L155 summable_absNorm_rpow

固定 $s>1$。由 `tendsto_sub_one_mul_dedekindZeta_nhdsGT`，在 $1$ 右侧附近 $(t-1)\zeta_K(t)$ 趋向非零留数。取 $1<t\le s$ 使 $\zeta_K(t)\ne0$。Dedekind zeta 在 $t$ 的值是按理想范数分组的 Dirichlet 级数；Lean 的无限和在不可求和时为零，所以该非零值保证分组后的级数可求和。由 `LSeriesSummable.of_re_le_re`，分组后的级数在 $s\ge t$ 也可求和。每个给定范数的理想纤维有限，里边的实项非负。对非负级数用 `summable_partition` 撤去按范数的分组，得到所需的可求和性。零理想在这些和中贡献零。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=160#L155)

### L164 log_euler_factor_bounds

令 $p_v$ 为 $q_v$ 的最小素因子，$w=-a_v q_v^{-s}$。由 $|a_v|\le1$ 及 $s\ge\sigma\ge1$，对任意 $t\le s$ 有 $|w|\le q_v^{-t}$；尤其 $|w|\le1/q_v\le1/2$。这使 $1+w$ 落在主对数的割线域内，且由 `norm_log_one_add_half_le_self`，$|\log(1+w)|\le 2|w|\le 2q_v^{-\sigma}$。

若 $q_v$ 为素数，则 $p_v=q_v$。由 `norm_log_one_add_sub_self_le`，$|\log(1+w)-w|\le2|w|^2\le2/p_v^2$。若 $q_v$ 不是素数，则 $q_v\ge p_v^2$，且被减的项为零，故 $|\log(1+w)|\le2/q_v\le2/p_v^2$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=173#L164)

### L177 eulerProd_eq_exp

取 $1<\sigma<s$。在 $s$ 的邻域内令实变量 $t\ge\sigma$。由 `log_euler_factor_bounds`，各项 $\log(1-a_vq_v^{-t})$ 连续，且模由 $2q_v^{-\sigma}$ 控制。由 `summable_absNorm_rpow` 限制到素理想，这个控制族可求和。因此级数在 $s$ 可求和，且由 `tendsto_tsum_of_dominated_convergence`，总和在 $s$ 连续，取负也连续。指数的连续性给出从 $t>1$ 一侧的极限，故 `extendFrom_eq` 认定 `eulerProd` 在 $s$ 等于所给的指数。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=185#L177)

### L189 hasProd_eulerProd

由 `log_euler_factor_bounds`，每个 $1-a_vq_v^{-s}$ 都在主对数的割线域内，故非零。由 `eulerProd_eq_exp`，其对数和收敛。用 `hasProd_of_hasSum_log` 取指数，得到这些因子的无条件乘积；再逐项取倒数（`HasProd.inv₀`），乘积是对数和取负后的指数，即 `eulerProd` 的值。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=191#L189)

### L196 eulerProd_erase

对有限集 $Q$，记 $P(s)=\prod_{w\in Q}(1-a_w q_w^{-s})$。每个局部幂 $q_w^{-s}=\exp(-s\log q_w)$ 关于复变量解析，因为 $q_w>0$。故有限乘积解析，限制到实轴后在 $1$ 实解析。局部对数界表明，在 $s=1$ 每个因子 $1-a_w/q_w$ 位于主对数的割线域，因而非零，故 $P(1)\ne0$。对 $s>1$，将 $Q$ 上的系数置零，恰把这些处的逆因子换成 $1$。由绝对收敛的乘积公式，新乘积等于旧乘积乘 $P(s)$。 [绝对收敛的欧拉乘积](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean#l189-hasprod_eulerprod) · [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=202#L196)

### L206 hasPrimeDensity_of_tendsto

假设 $c\ne0$，且 $(s-1)^\ell\operatorname{eulerProd}(a,s)\to c$，其中 $s$ 从右趋于 $1$。对 $s>1$ 写 $L(s)=\sum_v \log(1-a_vq_v^{-s})$、$Q(s)=\ell\log(s-1)-L(s)$。由欧拉乘积的指数表示，有 $\exp(Q(s))/c\to1$，而 $Q$ 在 $s>1$ 连续。选右区间 $(1,b]$，使 $\exp(Q(s))/c$ 始终落在主对数的割线域内。于是函数
\[
Q(s)-\log(\exp(Q(s))/c)
\]
连续且指数恒为 $c$。由 `isCoveringMap_exp.constOn_of_comp`，在连通区间上它恒定，因为指数的纤维离散。又主对数项趋于零，故 $Q(s)=O(1)$。

令 $S(s)$ 为 $a_vq_v^{-s}$ 在素数范数的处上的和。由 `log_euler_factor_bounds`，将 $L(s)$ 的每一项与 $S(s)$ 对应的项相加（在其余处补零），所得项的模由 $2/p_v^2$ 控制。由 `sum_inv_minFac_sq_le_finrank`，这个控制族可求和，所以 $S(s)$ 由两收敛级数之差给出且 $L(s)+S(s)=O(1)$。代入 $Q$，得到 $S(s)=-\ell\log(s-1)+O(1)$，正是所定义的密度。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=219#L206)

### L225 abs_log_norm_eulerProd_le

设 $s\ge\sigma\ge2$，且各处系数的模至多一。由欧拉乘积的指数表示，乘积非零，模长的实对数等于负对数级数和的实部。它的绝对值至多各项模之和，每项由局部对数界控制为 $2q_v^{-\sigma}$。因 $q_v\ge p_v$、$q_v\ge2$ 且 $2-\sigma\le0$，有 $q_v^{-\sigma}=q_v^{-2}q_v^{2-\sigma}\le p_v^{-2}2^{2-\sigma}$。对有限部分和应用 L136 后取极限，得到上界 $2[K:\mathbb Q]\,2^{2-\sigma}$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=231#L225)

### L237 hasSum_eulerProd

记 $F(I)=\chi(I)N(I)^{-s}$，零理想项在 Lean 中为零。由 `summable_absNorm_rpow` 及 $|\chi(I)|\le1$，此级数绝对收敛。给定有限处集 $T$，令 $D_T$ 为只在所有 $v\in T$ 都不整除 $I$ 时保留 $F(I)$ 的级数之和。对 $v\notin T$，满足原限制且被 $v$ 整除的理想，恰是 $I=vJ$ 且 $J$ 满足原限制的理想。这里用非零素理想的乘法消去，以及对不同素理想的整除条件。由范数及 $\chi$ 的乘法性，这部分和为 $\chi(v)q_v^{-s}D_T$。扣除它便得 $D_{T\cup\{v\}}=(1-\chi(v)q_v^{-s})D_T$。从 $T=\varnothing$ 作有限归纳，$D_T=D_\varnothing\prod_{v\in T}(1-\chi(v)q_v^{-s})$。

令 $T$ 在有限处集的包含方向上增大。单位理想始终给出 $1$；任意其他非零理想有素理想因子，故对应项最终被去掉。由绝对收敛给出的共同控制族，支配收敛使 $D_T\to1$。另一方面，由 `hasProd_eulerProd`，$D_T\to D_\varnothing/\operatorname{eulerProd}(\chi,s)$。后者分母非零，由极限唯一性得 $D_\varnothing=\operatorname{eulerProd}(\chi,s)$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=251#L237)

### L253 HasPrimeDensity.sum

对每个 $i$ 取密度定义中的有界余项 $R_i(s)$。由于指标有限，可在同一个右邻域同时使用各个收敛级数。将它们乘 $w_i$ 后相加，由 `hasSum_sum` 得到新系数的级数，其对数系数是 $\sum_i w_i\ell_i$，余项是 $\sum_i w_iR_i(s)$，仍然有界。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=256#L253)

### L258 HasPrimeDensity.re_le_re

在足够靠近 $1$ 的右侧，分别取 $a,b$ 的级数并相减。对每个素数范数的处，权重 $q_v^{-s}$ 为正。由假设，差级数 $b-a$ 的实部除有限例外外逐项非负。有限例外项的和在 $s\downarrow1$ 时有界，故差级数实部有下界。另一方面按两个密度公式，其实部为
\[
(\operatorname{Re}\ell'-\operatorname{Re}\ell)(-\log(s-1))+O(1).
\]
若 $\operatorname{Re}\ell'<\operatorname{Re}\ell$，此量趋向 $-\infty$，矛盾。所以 $\operatorname{Re}\ell\le\operatorname{Re}\ell'$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=264#L258)

### L266 hasPrimeDensity_const

对恒 $1$ 系数用 `hasSum_eulerProd`，将理想 Dirichlet 级数按绝对范数分组，得到 Dedekind zeta $\zeta_K(s)$。其简单极点极限 `tendsto_sub_one_mul_dedekindZeta_nhdsGT` 给出 $(s-1)\zeta_K(s)$ 趋向非零留数。因此 `hasPrimeDensity_of_tendsto` 给出恒 $1$ 系数的密度为 $1$。最后以单个权重 $c$ 应用 `HasPrimeDensity.sum`，得到恒 $c$ 的密度为 $c$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=270#L266)

### L274 frequently_prime_q

若只有有限多个素数范数的处，则在余有限多个处，「范数是素数」推出常数 $1$ 的实部不超过常数 $0$ 的实部，因为这个前提在那里不成立。用 `hasPrimeDensity_const` 和 `HasPrimeDensity.re_le_re` 将得到 $1\le0$，矛盾。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=275#L274)

### L279 hasPrimeDensity_card_degree_one

在 $L$ 中取恒 $c$ 系数的密度公式（`hasPrimeDensity_const`），将级数按 $w\mapsto w|_K=v$ 分组。由剩余次数的范数公式 $q_w=q_v^{f(w/v)}$，若 $q_w$ 是素数，则 $q_v$ 是素数且 $f(w/v)=1$。反之 $q_v$ 为素数且 $q_w=q_v$ 时，$w$ 正好被计入原级数。故对每个素数范数 $v$，其纤维贡献为
\[
c\,\#\{w:w|_K=v,\ q_w=q_v\}\,q_v^{-s}.
\]
其他纤维的贡献为零。同范数的纤维有限，分组保持级数的和（`HasSum.tsum_fiberwise`），所以对数系数仍为 $c$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean&view=source&end=286#L279)
