# 全复数域的类域存在定理与 Hecke 特征的 $p$ 进实现

### L15 adeleNorm_adeleNorm

两边都是有限 adele 环上的连续映射。在对角嵌入的 $y\in M$ 上，adele 范数化为域范数，由 `Algebra.norm_norm` 两边相同。由 `denseRange_algebraMap_finAdele`，$M$ 的像稠密，故两边处处相同。 [数域在有限阿代尔环中稠密的证明](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l134-denserange_algebramap_finadele) · [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean&view=source&end=17#L15)

### L21 idelesPowAt

对每个 $v\in S$，把 $K_v^\times$ 中 $n'$ 次幂的子群沿分量映射 `ideleAt` 拉回。取这些拉回子群的交，得到恰好在 $S$ 的各处取 $n'$ 次幂的有限伊代尔群。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean&view=source#L21)

### L23 index_range_pow_eq

令 $I=[Y:Y^n]$、$k=|Y[n]|$。在把乘法群写成加法群后，乘以 $n$ 的余核和核恰对应幂映射的余核和核，所以 `cokerKerIndex` 是有理数 $I/k$。其非零保证 $I$ 与 $k$ 非零，特别是 $Y^n$ 有有限指数。由 $I/k=t$ 乘以 $k$，得 $I=tk$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean&view=source&end=25#L23)

### L29 index_pow_local_le

取 $K_v$ 的完备化嵌入，记其整数环为 $\mathcal O_v$。令 $a$ 为素理想 $v$ 在 $(n)$ 中的重数。由 `v.intValuation_eq_exp_neg_multiplicity`，$n$ 与一致化元的 $a$ 次幂有相同归一化赋值；完备化嵌入诱导同一个赋值环，保持这条等式。于是由一致化元给出的商环基数公式，有 $|\mathcal O_v/n\mathcal O_v|=(v.q)^a=N(v^a)$。由 `cokerKerIndex_local_units` 与 `index_range_pow_eq`，幂指数有限且等于
\[
[K_v^\times:(K_v^\times)^n]=n\,|\mathcal O_v/n\mathcal O_v|\,|\mu_n(K_v)|.
\]
最后由 `card_rootsOfUnity`，$|\mu_n(K_v)|\le n$，遂得上界。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean&view=source&end=40#L29)

### L44 index_pow_at_places_le

$\operatorname{ideleAt}_v$ 满射，因为可取只在 $v$ 处有指定分量的伊代尔。所以拉回 $n$ 次幂子群保持指数（`index_comap_of_surjective`）。用 `index_pow_local_le` 和有限交的指数界（`index_iInf_ne_zero`、`index_iInf_le`），得到有限指数，并有上界 $n^{2|S|}\prod_{v\in S}N(v^{a_v})$，其中 $a_v$ 是 $v$ 在 $(n)$ 中的重数。不同 $v$ 的这些幂两两互素，各自整除 $(n)$，故其乘积也整除 $(n)$。取绝对理想范数，利用 $N((n))=n^{[K:\mathbb Q]}$，即得所求上界。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean&view=source&end=50#L44)

### L58 QZChar.sup_le_ker_abelianLift_artinMap

对主伊代尔，结论直接来自 `char_artinMap_principalIdele_eq_one` 和复共轭上的假设。对于交子群中的伊代尔 $a$，用 `abelianLift_artinMap_eq_finprod` 逐处计算。若 $v\in S$，写 $a_v=b_v^n$；由 `IsPlaceOver.range_abelianLift_artinAt`，$\chi(\operatorname{Art}_v(b_v))$ 来自选定分解群。乘以 $n$ 后为零，故 $a_v$ 的乘法特征值为 $1$。若 $v\notin S$，$a_v$ 为整单位，且 $\chi$ 在选定惯性群上平凡，由 `IsPlaceOver.artinAt_units_trivial_iff_unramified` 得相同结论。于是全局特征值为 $1$，两个子群生成的群也包含在核中。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean&view=source&end=67#L58)

### L72 QZChar.eq_zero_of_unramified_off

任取加法同态 $u:V\to\mathbb Q/\mathbb Z$，则 $\chi=u\circ z$ 是连续特征，因为 $V$ 离散。它继承对复共轭、$S$ 处的分解群和 $S$ 外的惯性群的消失条件。用 `QZChar.sup_le_ker_abelianLift_artinMap` 取 $n=1$，再用主伊代尔与 $S$ 外单位伊代尔生成全群的假设，得 $\chi$ 杀掉 Artin 映射的整个像。`artinMap_surjective` 给出 $\chi(g)=0$。对每个 $u$ 都如此，由 `eq_zero_of_forall_hom_eq_zero` 得 $z(g)=0$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean&view=source&end=78#L72)

### L83 sum_ord_smul_frob_eq_zero

若 $v$ 不在 $j\mapsto w_j$ 的像中，且局部特征值已为 $1$，该因子平凡。否则取假设中的 $r$。由 `IsPlaceOver.ordRat_int_of_inertia_fixed`，惯性固定的 $r$ 有整数阶 $k$。因 $x/r^n$ 为单位，`ordRat_eq_zero_iff` 和 `ordRat_ofBase` 给出 $\operatorname{ord}_v(x)=nk$。取该处的算术 Frobenius $\phi$，由无分歧公式 `IsPlaceOver.abelianLift_artinAt_of_unramified`，局部值的加法写法为 $-nk\chi(\phi)=0$，因为 $n\chi=0$。

所以主伊代尔的全局特征值只由 $w_j$ 的局部因子决定（`abelianLift_artinMap_eq_finprod`）。$j\mapsto w_j$ 单射，故可按 $j$ 恰好计算一次。对每个 $w_j$，同一无分歧公式给出的加法值是 $-\operatorname{ord}_{w_j}(x)\chi(s_j)$。全局值为 $1$ 意味着这些加法值之和为零，取其相反数即为所求。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean&view=source&end=100#L83)

### L104 IsPlaceOver.smul_root_eq_of_local_pow

取 $z\in K_v^\times$ 使 $z^n=x$，再取 `IsPlaceOver.exists_isCompletionEmb` 给出的等变嵌入 $j:\Omega\to\overline{\mathbb Q}_p$。在目标中用 $K_v$ 的嵌入写 $z$；因为两嵌入在 $K$ 上相容，$(j(r)/z)^n=1$。分解群中的 $g$ 固定 $K_v$，而由 `cycCharMod_eq_of_equivariant`，$g$ 在目标上也固定全部 $n$ 次单位根。因此 $g$ 固定 $j(r)/z$ 和 $z$，从而固定 $j(r)$。由等变性和 $j$ 单射，$g(r)=r$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean&view=source&end=111#L104)

### L116 exists_kummer_chars

**构造 Kummer 同态。** 由 `exists_kummer_cocycle`，每个不变量 $x$ 有一个 Kummer 余循环 $\kappa_x$，对任一个 $n$ 次根 $r$ 都满足 $\zeta^{\kappa_x(g)}=g(r)/r$，这里 $\zeta$ 是 `rootPowHom` 选定的本原根。对 $xy$ 用 $x,y$ 的根之积作根；对应的两个商相乘。根幂映射 $\mathbb Z/n\to\mu_n$ 单射，故 $\kappa_{xy}=\kappa_x+\kappa_y$。同一单射性说明 $\kappa_x(g)=0$ 当且仅当 $g$ 固定所用根。

以下设 $K$ 全复、$S$ 有限且满足所述生成条件并包含所有整除指数的素处。记 $E$ 为 $S$-单位群、$P$ 为主伊代尔子群、$J=\operatorname{idelesUnitOff}(S)$，$D=\operatorname{idelesPowAt}(S,n)$，$W=P(D\cap J)$。对 $u\in E$，在 $v\notin S$ 时，$n,u$ 在该处都是单位。由 `inertia_fixes_root_of_unit`，惯性固定 $u$ 的 $n$ 次根，所以 $\kappa_u$ 在 $S$ 外无分歧。若 $u$ 在 $S$ 各处都是局部 $n$ 次幂，则 `IsPlaceOver.smul_root_eq_of_local_pow` 给出 $\kappa_u$ 在这些处选定的分解群上也为零。全复性使基域没有实处，故由 `QZChar.eq_zero_of_unramified_off` 得 $\kappa_u=0$。此时 $u$ 的根被整个 $\Gamma$ 固定，由 `ofBase_bijective` 知它来自 $K^\times$。该根仍是 $S$-单位，因为其 $n$ 次幂在指定集合外阶为零且 $n\ne0$。所以 $E$ 中在指定各处为局部 $n$ 次幂的元素都在 $E^n$ 中。同样的固定根论证表明，Kummer 特征为零的每个 $E$ 中元素也都在 $E^n$ 中。 [局部幂条件下分解群固定根的证明](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean#l104-isplaceoversmul_root_eq_of_local_pow) · [由局部消失条件推出特征为零的证明](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean#l72-qzchareq_zero_of_unramified_off)

**比较指数。** 令 $a_E=[E:E^n]$、$k=|E[n]|$，其中 $E[n]$ 是幂映射的核。$\zeta$ 被 $\Gamma$ 固定，故来自 $K$，且作为单位根属于 $E[n]$。因其阶为 $n$，有 $n\mid k$。由 `dirichlet_unit_theorem` 和 `cokerKerIndex_eq_pow_finrank`，$a_E=n^r k>0$，其中 $r+1=|S|+r_\infty$，$r_\infty$ 是 $K$ 的无限处数。令 $U_D=E\cap\operatorname{principalIdele}^{-1}(D)$。由上一步 $U_D\le E^n$，故 $a_E$ 整除 $[E:U_D]$。由 $PJ=I_{K,f}$ 与 `relIndex_mul_index_sup`，$[E:U_D][I_{K,f}:W]=[J:J\cap D]$，后者整除 $[I_{K,f}:D]$。由 `index_pow_at_places_le` 和全复性给出的 $[K:\mathbb Q]=2r_\infty$，得到
\[
[I_{K,f}:D]\le n^{2|S|+[K:\mathbb Q]}=(n^{r+1})^2\le a_E^2 .
\]
由 $[I_{K,f}:D]>0$、$a_E[I_{K,f}:W]\mid[I_{K,f}:D]$ 和 $a_E>0$，得 $[I_{K,f}:W]$ 有限且至多 $a_E$。

**特征分离。** 将 $\kappa_u$ 经 $\mathbb Z/n\hookrightarrow\mathbb Q/\mathbb Z$ 视为连续特征。它被 $n$ 杀掉，且在 $S$ 外无分歧，由 `QZChar.sup_le_ker_abelianLift_artinMap`，复合 Artin 映射后杀掉 $W$。它对 $u$ 按乘法相容且在 $E^n$ 上为平凡特征，故给出从 $E/E^n$ 到 $I_{K,f}/W$ 的特征群的映射。若两类产生同一特征，由 `artinMap_surjective` 及 $\mathbb Z/n$ 的嵌入单射，其商的 Kummer 特征为零；上面已证这样的商在 $E^n$ 中。因此此映射单射。有限交换群的特征群与自身等势（`card_hom_QZ`），而 $[I_{K,f}:W]\le a_E$，所以映射也是满射。假设中的伊代尔 $a$ 被所有这些特征杀掉，因而其在 $I_{K,f}/W$ 中的类被全部特征杀掉。由 `eq_zero_of_forall_hom_eq_zero`，该类为单位元，即 $a\in W$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean&view=source&end=154#L116)

### L161 exists_comp_artinMap

由 `artinMap_surjective`，一旦 $\ker(\operatorname{Art}_K)\le\ker\theta$，$\theta$ 就通过 $\Gamma^{\mathrm{ab}}$ 分解。`isOpenMap_of_sigmaCompact` 使连续满射 $\operatorname{Art}_K$ 成为开商映射，因此诱导同态连续；再沿 $\Gamma\to\Gamma^{\mathrm{ab}}$ 复合即得 $\mu$ 和要求的取值公式。 [全局 Artin 映射满射的证明](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FNormTheorems.lean#l17-artinmap_surjective)

为证核的包含，设 $\operatorname{Art}_K(a)=1$。若 $\theta(a)\ne1$，因为 $C$ 为 $T_1$ 空间，$\ker\theta$ 闭。对商映射按 `QZChar.exists_apply_ne_zero_of_notMem_ker` 分离，得有限伊代尔上的连续特征 $\psi$，在 $\ker\theta$ 上为零、在 $a$ 上非零。它杀掉主伊代尔。由 `finiteIndex_idele_subgroup_of_isOpen`，$\ker\psi$ 有有限正指数 $n$。每个伊代尔的 $n$ 次幂都入此核，所以 $n\psi=0$。以下证这样的 $\psi$ 必杀掉 $\ker\operatorname{Art}_K$，便会矛盾。

对模 $n$ 分圆特征之核在 $\Gamma$ 中的指数作强归纳。若 $\Gamma$ 固定所有 $n$ 次单位根，取有限 $S$ 包含 $n$ 的素因子所在处和 $\psi$ 的分歧处，再扩大到主伊代尔与 $S$ 外单位伊代尔生成全群（`exists_sup_idelesUnitOff_eq_top`）。因 $a$ 的 Artin 像为 $1$，所有 $S$-单位的 Kummer 特征都杀掉该像。应用 `exists_kummer_chars`，$a$ 是主伊代尔乘一个在 $S$ 处为 $n$ 次幂、在 $S$ 外为整单位的伊代尔。对后一个因子，在 $S$ 的单处分量被 $\psi$ 杀掉，因为 $n\psi=0$；在 $S$ 外被杀掉，因为该处无分歧。由 `mem_of_locIdele_mem` 和核闭，整个因子被杀掉。主因子也被杀掉，所以 $\psi(a)=0$。

否则用 `QZChar.exists_apply_ne_zero_of_notMem_ker` 取非零特征 $\chi$，使 $U=\ker\chi$ 包含模 $n$ 分圆特征的核。其固定域 $L$ 仍全复。$U$ 是有限正指数的真子群，故由指数乘法，模 $n$ 分圆核在 $U$ 中的指数严格小于原指数。因 $\chi(\operatorname{Art}_K(a))=1$，由 `char_artinMap_eq_one_iff` 写 $a=xN_{L/K}(y)$，其中 $x$ 是全正主伊代尔。令 $\rho=\psi\circ N_{L/K}$，则 $\rho$ 连续、被 $n$ 杀掉且杀掉 $L$ 的主伊代尔（范数保持主伊代尔）。由归纳假设，$\rho$ 杀掉 $\ker\operatorname{Art}_L$。利用开商映射与满射性，$\rho$ 诱导 $U^{\mathrm{ab}}$ 上的连续特征，将它拉到 $U$ 得 $\nu$。

特征 $\nu$ 在 $\Gamma$ 的共轭下不变。给定 $k\in U$，由满射性写 $[k]=\operatorname{Art}_L(z)$，其中 $z$ 为有限伊代尔。对 $g\in\Gamma$，用 $g^{-1}|_L$ 作为 $L\to L$ 的代数结构。相应的次数 $1$ 范数沿 $g$ 作用于 $z$，其符号由 `artinMap_adeleNorm` 等于 $[gkg^{-1}]$。再取到 $K$ 的范数与原范数相同，因为复合的代数结构在 $K$ 上相同（`adeleNorm_adeleNorm`）。故 $\nu(gkg^{-1})=\nu(k)$，于是 $\nu$ 杀掉 $[\Gamma,U]$。又 $\Gamma/U$ 是有限循环群（由 $\chi$ 嵌入 $\mathbb Q/\mathbb Z$），$U$ 在 $\Gamma/[\Gamma,U]$ 中的像居于中心。其关于这个中心子群的商为循环群，故它是交换群，得到 $[\Gamma,\Gamma]\le[\Gamma,U]$。$\nu$ 的核在闭子群 $U$ 中相对闭，因而在 $\Gamma$ 中闭，故还包含交换子群的闭包。 [全局 Artin 映射和范数相容的证明](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean#l169-artinmap_adelenorm)

取 $u\in U$ 代表 $\operatorname{Art}_L(y)$。范数相容性使 $[u]$ 在 $\Gamma^{\mathrm{ab}}$ 中等于 $\operatorname{Art}_K(Ny)$。$x$ 全正，故由 `artinMap_principalIdele`，后者等于 $\operatorname{Art}_K(a)=1$。所以 $u$ 在交换子群的闭包内，$\rho(y)=\nu(u)=0$。$\psi$ 在主因子 $x$ 上也为零，得 $\psi(a)=0$，完成归纳及所需分解。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean&view=source&end=204#L161)

### L213 exists_detecting_points_hom

记 $I$ 为有限伊代尔群、$P$ 为主伊代尔子群、$J=\operatorname{idelesUnitOff}(S)$、$D=\operatorname{idelesPowAt}(S,m)$，令 $A=P(D\cap J)$，$H=\operatorname{Art}(A)$。由 `exists_idele_classGroup_hom`，$AJ$ 包含从伊代尔到理想类群的同态的核，所以 $[I:AJ]$ 整除类数 $h_K$。又 $A\cap J$ 包含 $D\cap J$，故 $[J:A\cap J]\mid [J:D\cap J]\mid[I:D]$。结合指数乘法及 Artin 满射下的指数整除性，得
\[
[\Gamma^{\mathrm{ab}}:H]\mid [I:A]=[I:AJ][J:A\cap J]\mid h_K[I:D].
\]
右端有限正，故 $\Gamma^{\mathrm{ab}}/H$ 为有限交换群。用 `CommGroup.equiv_prod_multiplicative_zmod_of_finite` 分解成阶 $n_i\ge2$ 的循环因子，选 $p_i\in\Gamma$ 提升第 $i$ 个因子的标准生成元。各 $n_i$ 之积等于该商的阶，满足整除式。

对给定的局部常值同态 $x$，任取加法同态 $f:B\to\mathbb Q/\mathbb Z$。$f\circ x$ 是连续特征，仍被 $m$ 杀掉且在 $S$ 外惯性上平凡。由全复性和 `QZChar.sup_le_ker_abelianLift_artinMap`，它在 $\Gamma^{\mathrm{ab}}$ 上的导出特征杀掉 $H$。在商群中，$p_i^{n_i}$ 的像为 $1$，故 $f(n_i x(p_i))=0$，由 `eq_zero_of_forall_hom_eq_zero` 得 $n_i x(p_i)=0$。若所有 $x(p_i)=0$，则对每个 $f$，商群的生成元都被 $f\circ x$ 杀掉，故该特征处处平凡。再由相同的点分离结论，$x=0$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean&view=source&end=235#L213)

### L242 exists_avatar

对代数 Hecke 特征 $(\theta,n)$，定义有限伊代尔上的同态
\[
\psi_\theta(a)=\iota(\theta(a))\prod_\sigma
   \operatorname{adeleExtension}(\iota\circ\sigma)(a)^{n_\sigma}.
\]
第一因子的核含 $\theta$ 的开核，所以连续。其余因子是连续的局部分量嵌入再取整数次幂，由 `continuous_adeleExtension` 与有限乘积的连续性，整个同态连续。对主伊代尔 $x$，局部分量嵌入还原为 $(\iota\circ\sigma)(x)$，而 $\theta(x)=\prod_\sigma\sigma(x)^{-n_\sigma}$，所以各因子相消并得 $1$。对 $\psi_\theta$ 用 `exists_comp_artinMap`，取连续同态 $\mu_\theta$，其在 $g$ 上的值由任何 Artin 像为 $[g]$ 的 $a$ 按上述公式给出。 [全复数域类域存在定理的证明](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean#l161-exists_comp_artinmap)

对 $\theta,\theta'$ 的乘积，无穷型逐项相加，由整数幂的加法律，$\psi_{\theta\theta'}=\psi_\theta\psi_{\theta'}$。给定任意 $g$，用 `artinMap_surjective` 选同一个 $a$ 计算这三个特征。得到 $\mu_{\theta\theta'}(g)=\mu_\theta(g)\mu_{\theta'}(g)$，所以 $\theta\mapsto\mu_\theta$ 是所求同态。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean&view=source&end=252#L242)

### L256 AlgHeckeChar.avatar

从 `exists_avatar` 选择一个满足连续性和 Artin 取值公式的同态，作为 `AlgHeckeChar.avatar`。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean&view=source#L256)

### L258 AlgHeckeChar.continuous_avatar

`AlgHeckeChar.avatar` 选自 `exists_avatar`。该存在结论的第一项性质正是每个 $\theta$ 的实现连续。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean&view=source#L258)

### L263 AlgHeckeChar.avatar_localArtin

令 $a=\operatorname{locIdele}(v,x)$。由 `artinMap_locIdele` 和 `IsPlaceOver.artinAt_eq_of_localArtin_eq`，其全局符号为 $[g]$，可代入 `exists_avatar` 的取值公式。对每个嵌入 $\sigma$，若其诱导处不同于 $v$，$a$ 在该处的分量为 $1$，故修正因子为 $1$。若诱导处等于 $v$，则 $v$ 必在 $p$ 上方，由假设 $n_\sigma=0$，相应因子也为 $1$。所以只剩 $\iota(\theta(a))$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean&view=source&end=267#L263)
