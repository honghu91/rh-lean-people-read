# 全局 Artin 互反律与范数符号

### L16 artin_reciprocity_cyclotomic

先在 $\mathbb Q$ 上证明。模 $q$ 分圆特征有开核，核的商嵌入循环群 $(\mathbb Z/q\mathbb Z)^\times$。由 `exists_ker_eq_of_isCyclic`，取连续特征 $\xi$，使其核等于该分圆核。记 $v$ 为 $q$ 的处、$A$ 为其上方选定处，$F(y)=\xi(\operatorname{Art}_{\mathbb Q}(y))$，其中 $y$ 取主伊代尔。

先计算 $q$ 处的整单位符号。令 $\zeta$ 为本原 $q$ 次单位根。由 `Rat.associated_zeta_sub_one_pow_prime`，有 $q=(\zeta-1)^{q-1}\varepsilon$，其中 $\varepsilon\in A^\times$。取 $\eta^{q-1}=\varepsilon$，则 $\eta$ 的赋值为 $1$；而 $q$ 的赋值小于 $1$，故 $\zeta\equiv1$ 于剩余域。令 $z=(\zeta-1)\eta$，则 $z^{q-1}=q$。若整数 $k$ 是 $v$ 处的单位，取其局部符号的惯性代表 $s$（`IsPlaceOver.exists_inertia_eq_localArtin`）。由驯分歧符号公式，$s(z)/z\equiv k$。写 $s(\zeta)=\zeta^a$，其中 $a$ 代表 $s$ 的模 $q$ 分圆值。惯性在剩余域上平凡，所以 $s(\eta)/\eta\equiv1$，而 $(\zeta^a-1)/(\zeta-1)=\sum_{i=0}^{a-1}\zeta^i\equiv a$，得 $s(z)/z\equiv a$。比较得整数 $k-a$ 落在 $v$ 的素理想中，故 $k\equiv a\bmod q$（`Ideal.absNorm_dvd_norm_of_mem`）。$\xi$ 与模 $q$ 分圆特征同核，故该局部符号的 $\xi$ 值等于 $\xi(g)$，当且仅当 $g$ 的模 $q$ 分圆值为 $k\bmod q$。 [局部 Artin 映射的驯分歧符号公式](/proof/notes?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean#l192-isplaceoverlocalartin_tame_symbol)

对 $w\ne v$，$q$ 在 $w$ 处为单位，惯性固定 $q$ 次单位根。因此 $\xi$ 在 $w$ 无分歧，局部值由 `IsPlaceOver.abelianLift_artinAt_of_unramified` 算出。全局公式 `abelianLift_artinMap_eq_finprod` 表明，当有理数 $y$ 除 $w$ 外处处为单位，只有 $v,w$ 可能贡献。对任意有理素数 $r$，取它的处 $w$。若 $w=v$，$r=q$ 是 $\xi$ 切出的分圆域中 $1-\zeta$ 的范数（也等于 $\zeta-1$ 的范数，因为 $q-1$ 为偶数）。由 `abelianLift_artinAt_of_mem_closure`，其唯一局部值为 $1$。若 $w\ne v$，取 $w$ 处的算术 Frobenius $\phi_w$。它在 $q$ 次单位根上作用为 $r$ 次幂。上面的整单位计算给出 $v$ 处的值为 $\xi(\phi_w)$，而 $w$ 处的值为其逆，故乘积仍为 $1$。对 $-1$，只有 $v$ 可能贡献，其分圆值 $-1$ 模奇素数 $q$ 非平凡，故 $F(-1)\ne1$。

由素因数分解，$F$ 在每个正整数上为 $1$。任意非零有理数乘其正分母等于符号乘正的分子绝对值，故 $F(y)=1$ 当且仅当 $y>0$。沿 $\Gamma\to\operatorname{Gal}(\Omega/\mathbb Q)$ 拉回 $\xi$ 得 $\chi$，分圆特征的同核关系也沿该映射拉回。由 Artin 映射的范数相容性和 `map_adeleNorm_principalIdele`，$\chi$ 在 $x$ 的主伊代尔符号上的值是 $F(N_{K/\mathbb Q}x)$。这给出范数的符号判据。 [Artin 映射与阿代尔范数](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean#l169-artinmap_adelenorm) · [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FArtinReciprocity.lean&view=source&end=61#L16)

### L66 artin_reciprocity

记 $\alpha=(\xi,x)$，$s_v=\xi(\operatorname{Art}_v(x))$（用乘法记号），$n_v=\operatorname{ord}(s_v)$。利用 `abelianLift_artinMap_eq_finprod`，目标是 $\prod_v s_v=1$。由特征仅在有限多个处有分歧、主伊代尔几乎处处为整单位及 `IsPlaceOver.artinAt_units_trivial_iff_unramified`，此积有有限支撑。各 $n_v$ 都正，因为特征值属于 $\mathbb Q/\mathbb Z$。固定各处选定分解群中的算术 Frobenius $\sigma_v$。

令 $G$ 为所有在主伊代尔的 Artin 符号上平凡的连续特征所成的加法群。对每个 $s_v\ne1$ 及每个素因子 $\ell\mid n_v$，令 $H_{v,\ell}$ 为 $G$ 中那些存在与 $\ell$ 互素的 $a$、使 $a n_v\chi(\sigma_v)=0$ 的特征。它是子群，因为被某个与 $\ell$ 互素的整数杀掉的元素构成子群，而 $\chi\mapsto n_v\chi(\sigma_v)$ 是同态。

证明 $H_{v,\ell}$ 具有无限指数。若指数 $d$ 有限，则 $d>0$，且每个特征的 $d$ 倍属于该子群。取 $b=(v.q)^{2n_v d}>1$，$M=\ell(\ell+1)$。由 `sub_one_lt_natAbs_cyclotomic_eval`，$|\Phi_M(b)|> b-1$，可取其素因子 $q$。模 $q$，`isRoot_cyclotomic_prime_pow_mul_iff_of_charP` 表明 $b$ 是本原 $M_{q'}$ 次单位根，其中 $M_{q'}$ 是 $M$ 的与 $q$ 互素部分。因此 $b$ 可逆，且 $M_{q'}<q$。若 $q\mid\ell$，则 $q$ 不整除 $\ell+1$，进而 $\ell+1\mid M_{q'}$，与 $M_{q'}<q\le\ell$ 矛盾。所以 $\ell\mid M_{q'}$，特别地 $q>2$。

用 `artin_reciprocity_cyclotomic` 取与模 $q$ 分圆特征同核的 $\psi$。因为 $N(y^2)>0$，$2\psi$ 属于 $G$。于是 $d(2\psi)\in H_{v,\ell}$，存在与 $\ell$ 互素的 $a$ 使 $2a n_v d\,\psi(\sigma_v)=0$。由于 $q$ 与 $v.q$ 互素，$q$ 在 $v$ 处为单位，$\sigma_v$ 的模 $q$ 分圆值为 $v.q$。由同核性得到 $b^a=1\bmod q$，故 $\ell\mid M_{q'}\mid a$，矛盾。

这里只涉及有限多个 $(v,\ell)$。由 B. H. Neumann 的覆盖引理 `AddSubgroup.exists_finiteIndex_of_leftCoset_cover`，这些无限指数子群不能覆盖 $G$。取其并集外的 $\chi$，令 $U_\chi=\ker\chi$。在 $U_\chi$ 的固定域上对 $\alpha$ 的限制应用 Albert–Brauer–Hasse–Noether 定理。在无限处，用 $U\cap U_\chi$ 作开子群。它包含 $U_\chi$ 中的所有复共轭，且类在其上为零。 [Albert–Brauer–Hasse–Noether 定理](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean#l229-albert_brauer_hasse_noether)

对于该固定域的任意有限处及其上方的 $A$，令 $v$ 是下方的 $K$ 的处，$D=\operatorname{Dec}_\Gamma(A)$，$i=[D:D\cap U_\chi]$。由 `IsPlaceOver.range_abelianLift_artinAt`，不论 $v$ 上选哪个 $A$，$\chi(D)$ 都等于同一个局部特征像，因此含 $\chi(\sigma_v)$。于是 $\chi(\sigma_v)$ 的阶整除 $i$。若 $n_v\nmid i$，写 $n_v=b_0g$、$i=a_0g$，其中 $g=\gcd(n_v,i)$、$\gcd(a_0,b_0)=1$、$b_0>1$。取素数 $\ell\mid b_0$，则 $\ell\mid n_v$、$\ell$ 与 $a_0$ 互素，但 $a_0 n_v\chi(\sigma_v)=b_0 i\chi(\sigma_v)=0$，违背所选的 $\chi$。故 $n_v\mid i$。由 `IsPlaceOver.abelianLift_artinAt_principal`，$\alpha|_D$ 的不变量是 $s_v$ 的加法值的相反数；再限制到 $D\cap U_\chi$ 时，不变量乘以 $i$（`resH2_classOfInv_eq_zero`），因而为零。由 `DiscreteModule.resH2_swap`，这正是 $U_\chi$ 中对应分解群上的限制为零。因此 Albert–Brauer–Hasse–Noether 定理给出 $\alpha|_{U_\chi}=0$。

用 `QZChar.cyclicClass_spec` 写 $\alpha=(\chi,y)$。在每个有限处，由 `IsPlaceOver.abelianLift_artinAt_principal` 和局部不变量同构，$s_v=\chi(\operatorname{Art}_v(y))$，因为两者来自同一限制类。逐项替换乘积并用全局乘积公式，于是 $\prod_v s_v=\chi(\operatorname{Art}(y))=1$，最后一步来自 $\chi\in G$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FArtinReciprocity.lean&view=source&end=115#L66)

### L122 char_artinMap_principalIdele_eq_one

取 $U=\ker\chi$，它因 $\chi$ 连续而开，且按假设包含所有复共轭。由 `QZChar.cyclicClass_spec`，$(\chi,x)$ 在这个核上限制为零。再应用 `artin_reciprocity`。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FArtinReciprocity.lean&view=source&end=124#L122)

### L127 artinMap_principalIdele

任取连续特征 $\chi$。全正性和 `IsTotallyPositive.exists_resH2_cyclicClass_eq_zero` 给出包含所有复共轭的开子群，使 $(\chi,x)$ 在其上限制为零。由 `artin_reciprocity`，$\chi$ 在 $x$ 的主伊代尔符号上取 $1$。由 `QZChar.abelianization_ext`，该符号等于 $1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FArtinReciprocity.lean&view=source&end=129#L127)

### L134 char_artinMap_principalIdele_eq_one_iff

对 $q=3$ 应用 `artin_reciprocity_cyclotomic`，取给出范数符号的特征 $\xi$。每个复共轭 $c$ 满足 $c^2=1$，且由 `IsComplexConj.cycCharMod_eq_neg_one`，其模 $3$ 分圆值为 $-1\ne1$，故 $\xi(c)\ne0$。假设也给出 $\chi(c)\ne0$；两个值都被 $2$ 杀掉，所以同为 $\mathbb Q/\mathbb Z$ 中唯一的非零二阶元素。因而 $\chi-\xi$ 杀掉每个复共轭。由 `char_artinMap_principalIdele_eq_one`，差特征在 $b$ 的主伊代尔符号上取 $1$，即 $\chi$ 与 $\xi$ 在那里同值。最后对 $\xi$ 应用既得的范数符号判据。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FArtinReciprocity.lean&view=source&end=141#L134)
