# 有限处 Artin 符号、范数指数与 Albert–Brauer–Hasse–Noether 定理

### L20 类型类实例 L20

`FinPlace.below` 按定义把 $w$ 的素理想沿整数环之间的映射收缩。`Ideal.LiesOver` 所要求的收缩等式因此由自反性得到。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=21#L20)

### L27 FinPlace.ncard_above_mul_ef_eq_finrank

记 $v=w|_K$。用 `Ideal.liesOver_iff` 与有限处的外延性，把 $v$ 上方的有限处对应到 $\mathcal O_L$ 中位于 $v$ 的理想之上的素理想。对后者应用 `ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn`，其乘积是 $\lvert\operatorname{Gal}(L/K)\rvert$。Galois 假设让其中的共同分歧指数、剩余次数分别等于 $e(w/v),f(w/v)$（`Ideal.ramificationIdxIn_eq_ramificationIdx`、`Ideal.inertiaDegIn_eq_inertiaDeg`）。再用 `card_aut_eq_finrank` 得 $g e f=[L:K]$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=34#L27)

### L38 exists_mul_prod_eq_one

对每个 $x\in G$，若某个 $c_i(x)=-1$，则 $\prod_i(1+c_i(x))=0$；否则由假设 $\psi(x)=1$。因此在整个 $G$ 上有
\[
\prod_i(1+c_i)=\psi\prod_i(1+c_i).
\]
把两边按指标子集展开，就得到 $\sum_T\prod_{i\in T}c_i=\sum_T\psi\prod_{i\in T}c_i$。由 `linearIndependent_monoidHom`，每个不同的幺半群同态在两边出现的重数相同。左边的平凡同态至少出现一次，因为空积等于 $1$。所以右边存在 $T$，使 $\psi\prod_{i\in T}c_i=1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=43#L38)

### L48 exists_hasPrimeDensity_ray_char

记 $\varpi_v$ 为只在 $v$ 处分量为一致化元的伊代尔。若 $f$ 是平凡特征，则 $f(\bar\varpi_v)=1$，用 `hasPrimeDensity_const` 取 $m=0$。否则把 $f$ 沿商映射拉回为 $\psi$；它在 $W$ 上平凡，故核开。对每个无限处 $w$，令 $c_w(x)=\Phi_w(x)/|\Phi_w(x)|$，这是 $K^\times$ 上的乘法特征。若所有 $c_w(x)\ne-1$，则每个实嵌入下 $x$ 的值都为正。确实，实嵌入给出的非正值因 $x\ne 0$ 必为负，对应 $c_w(x)=-1$。因此 $\psi$ 在这样的主伊代尔上取 $1$。

用 `exists_mul_prod_eq_one`，取一组无限处 $T$，使 $\psi$ 在主伊代尔上的值乘 $\prod_{w\in T}c_w$ 恒为 $1$，于是 $\psi$ 满足 `IsHeckeOfType`，无穷型在 $T$ 上为 $1$、其他处为 $0$。商映射满射，所以 $f$ 非平凡保证 $\psi$ 非平凡。对这支 Hecke 特征应用 `IsHeckeOfType.exists_hasPrimeDensity`，取空的附加坏处集。其均值是某个 $-m$，而 `heckeCoeff` 在这里正是 $f(\bar\varpi_v)$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=59#L48)

### L64 second_inequality

记 $d=[L:K]$、$G=(\mathbb A_{K,f}^\times)/W$、$n=|G|$。由 `finiteIndex_idele_subgroup_of_isOpen`，开性和包含全正主伊代尔的假设给出 $0<n<\infty$。由 `exists_hasPrimeDensity_ray_char`，每个复特征 $f$ 在 $\bar\varpi_v$ 处的均值为 $\mathbf 1_{f=0}-m_f$，其中 $m_f\ge 0$。

设 $b_v$ 是 $L$ 中位于 $v$ 上方且与 $v$ 同范数的处数。由 `hasPrimeDensity_card_degree_one`，$b_v$ 的均值是 $1$。Galois 群在 $v$ 上方的处上传递，所以 $b_v\le d$。由 `eventually_unramified`，除有限多个 $v$ 外，$W$ 含 $v$ 处的整单位嵌入。对这样的 $v$，若 $b_v>0$，取一个被计数的 $w$；同范数给出 $f(w/v)=1$。由 `v_localNorm`，$\pi_v/N_{L_w/K_v}(\pi_w)$ 为整单位；由 `adeleNorm_locIdele`，$N(\varpi_w)$ 是把这个局部范数放在 $v$ 的伊代尔。$W$ 包含这两个因子，故 $\varpi_v\in W$。特征正交性 `sum_apply_eq_ite` 给出 $\sum_f f(\bar\varpi_v)=n$。若 $b_v=0$，同一个和为 $0$ 或 $n$。综上，在余有限个处有
\[
n b_v\le d\operatorname{Re}\!\sum_f f(\bar\varpi_v).
\]
由 `HasPrimeDensity.re_le_re` 比较均值，$0<n\le d(1-\sum_f m_f)$。所有 $m_f$ 都是自然数，所以它们全为零，同时 $n\le d$。

固定余类 $\bar a$。把各特征函数乘上常数 $f(\bar a^{-1})$ 再相加，由 `HasPrimeDensity.sum`，$v\mapsto\sum_f f(\bar\varpi_v\bar a^{-1})$ 的均值是 $1$，因为只有平凡特征贡献均值。若只有有限多个素数范数的 $v$ 满足 $\varpi_v/a\in W$，特征正交性会使这个和在其余素数范数处为零。按 `HasPrimeDensity.re_le_re` 与常零函数比较便得 $1\le0$。所以每个余类都含无穷多个所求的伊代尔。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=82#L64)

### L91 IsPlaceOver.ncard_above_mul_relIndex

由 `IsPlaceOver.exists_above`，取 $A$ 下方且位于 $v$ 之上的 $L$ 的处 $u$。令 $D=\operatorname{Dec}_\Gamma(A)$。`IsPlaceOver.ramification_in_tower` 给出 $[D:D\cap U]=e(u/v)f(u/v)$。代入 `FinPlace.ncard_above_mul_ef_eq_finrank`，即得所需乘积。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=93#L91)

### L100 IsPlaceOver.split_completely

由 $D\le U$，$[D:D\cap U]=1$，所以 `IsPlaceOver.ncard_above_mul_relIndex` 给出 $v$ 上方恰有 $d=[L:K]$ 个处。对任意给定的 $u|v$，代入 `FinPlace.ncard_above_mul_ef_eq_finrank` 并约去 $d>0$，得 $e(u/v)f(u/v)=1$。因而 $f(u/v)=1$，由 `absNorm_pow_inertiaDeg` 得 $u.q=v.q$。另一方面，`FinPlace.exists_gal_comap_eq` 给出满射 $\sigma\mapsto u.\mathrm{comap}(\sigma)$ 到这 $d$ 个处；`card_aut_eq_finrank` 给出其定义域也有 $d$ 个元素。这个满射是双射，所以唯一固定 $u$ 的自同构是 $1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=106#L100)

### L110 IsPlaceOver.range_abelianLift_artinAt

记 $D=\operatorname{Dec}_\Gamma(A)$，并用乘法记号写特征值。对 $x\in K_v^\times$，在 $D$ 内选一个代表局部 Artin 类的 $g$。由 `IsPlaceOver.artinAt_eq_of_localArtin_eq`，全局交换化中的 $v$ 处符号也由 $g$ 代表，因此取值是 $\chi(g)$。反过来，给定 $g\in D$，$D$ 的拓扑交换化中限制特征取值为 $\chi(g)$ 的纤维含 $[g]$，又因特征连续且值域离散而为开集。由 `IsPlaceOver.denseRange_localArtin`，局部 Artin 像与此纤维相交。用 `IsPlaceOver.abelianLift_artinAt` 将该取值传到 `artinAt`，便得到反向包含。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=114#L110)

### L116 IsPlaceOver.artinAt_trivial_iff_decompGroup_le

所有 $x$ 的特征值等于 $1$，等价于局部符号与特征复合后的像是平凡子群。由 `IsPlaceOver.range_abelianLift_artinAt`，该像正是分解群的特征像。再用 `Subgroup.map_eq_bot_iff`，此像平凡当且仅当分解群包含于 $\ker\chi$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=118#L116)

### L120 IsPlaceOver.artinAt_units_trivial_iff_unramified

若整局部单位的符号都被 $\chi$ 杀掉，取惯性元素 $g$；$g^{-1}$ 对剩余域作用恒等。以 $n=0$ 应用 `IsPlaceOver.exists_localArtin_eq`，得到赋值为 $1$ 的 $x$，其局部符号由 $g$ 代表。经 `IsPlaceOver.artinAt_eq_of_localArtin_eq`，假设给出 $\chi(g)=1$。反过来，若 $\chi$ 在惯性群上平凡，`IsPlaceOver.exists_inertia_eq_localArtin` 为每个整局部单位给出惯性群中的符号代表，故对应特征值为 $1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=124#L120)

### L128 IsPlaceOver.abelianLift_artinAt_of_unramified

以 $g=\phi^{-1}$、$n=1$ 用 `IsPlaceOver.exists_localArtin_eq`，取归一化阶为 $1$ 且符号为 $[\phi^{-1}]$ 的 $z$。设 $k=\operatorname{ord}_v(x)=-(v.\mathrm{valuation}(K,x)).\log$，并把 $x$ 视作其局部像。$xz^{-k}$ 的阶是 $0$；由 `IsPlaceOver.artinAt_units_trivial_iff_unramified`，它的特征值是 $1$。由乘法性，$x$ 的特征值等于 $z^k$ 的特征值，即加法记号下的 $-k\chi(\phi)$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=133#L128)

### L138 QZChar.eventually_artinAt_eq_one

由 `finite_ramified`，在有限集 $R$ 外，$v$ 上方每个惯性群都包含于 $\ker\chi$。对 $v\in R$，`continuous_hom_locField_units` 与 `continuous_abelianLift` 使 $a\mapsto\chi(\operatorname{Art}_v(a_v))$ 的核开，因为值域离散。取这些核的交，再与处处为整单位的开子群 `idelesUnitOff ∅` 相交，得到 $1$ 的开邻域。在其中，$R$ 上各值按构造为 $1$，$R$ 外各值由 `IsPlaceOver.artinAt_units_trivial_iff_unramified` 为 $1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=143#L138)

### L147 abelianLift_artinMap_eq_finprod

固定 $a,\chi$。除 $\chi$ 有分歧的有限多个处和 $a_v$ 非整单位的有限多个处外，每一局部特征值都由 `IsPlaceOver.artinAt_units_trivial_iff_unramified` 等于 $1$。所以右边有有限支撑。记其乘积为 $P(a,\chi)$。由每个局部 Artin 映射的乘法性、特征相加在交换化上对应取值相乘，以及 `finprod_mul_distrib`，$P$ 在 $a$ 与 $\chi$ 中分别为同态。对这个双加性配对应用 `QZChar.exists_hom_abelianLift_eq`，得到一个到拓扑交换化的同态，其全部特征值都满足所给公式。`artinMap` 由选择满足该性质的同态定义，所以公式对它成立。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=154#L147)

### L157 continuous_artinMap

由 `QZChar.continuous_iff_isOpen_ker`，只需对每个 $\chi$ 证明 $\chi\circ\operatorname{Art}$ 的核开。`QZChar.eventually_artinAt_eq_one` 给出 $1$ 的一个邻域，在其中全部局部特征值为 $1$；由 `abelianLift_artinMap_eq_finprod`，全局特征值也是 $1$。核含这个邻域，所以是开子群。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=158#L157)

### L162 artinMap_locIdele

由 `QZChar.abelianization_ext`，对每个 $\chi$ 比较两边。用 `abelianLift_artinMap_eq_finprod` 展开，除 $v$ 外所有分量为 $1$，特征值也为 $1$。`finprod_eq_single` 留下唯一可能非平凡的项，即 $\chi(\operatorname{Art}_v(x))$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=163#L162)

### L169 artinMap_adeleNorm

用 `exists_galois_restrict` 取连续同态 $\phi:\Gamma'\to\Gamma$，使 $j(\phi(s)z)=s\,j(z)$。这是因为 $j$ 把 $K$ 的像送进 $L$ 的像，后者被 $\Gamma'$ 固定。由 $j$ 单射和 $\Gamma$ 作用忠实，给定的等变关系推出 $\phi(g')=g$。

固定 $\Gamma$ 上的连续特征 $\chi$。比较 $a\mapsto\chi(\operatorname{Art}_K(Na))$ 与 $a\mapsto(\chi\circ\phi)(\operatorname{Art}_L(a))$。二者都是连续同态，所以相等处是闭子群。对只在 $w$ 处分量为 $x$ 的伊代尔，取 $w$ 上方的选定处 $A$，以 $s$ 代表其局部符号。$j^{-1}(A)$ 位于 $w|_K$ 之上，因为 $j$ 延拓底域嵌入。由 `IsPlaceOver.localArtin_adeleNorm`，$N_{L_w/K_{w|_K}}(x)$ 的局部符号由 $\phi(s)$ 代表。配合 `adeleNorm_locIdele`、`artinMap_locIdele` 和 `IsPlaceOver.artinAt_eq_of_localArtin_eq`，二者在该伊代尔上的值都是 $\chi(\phi(s))$。由 `mem_of_locIdele_mem`，二者在所有有限伊代尔上一致。 [局部 Artin 映射与范数的相容性](/proof/notes?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean#l76-isplaceoverlocalartin_adelenorm)

取 $a=y$ 并代入 $\operatorname{Art}_L(y)=[g']$，得到 $\chi(\operatorname{Art}_K(Ny))=\chi([\phi(g')])=\chi([g])$。用 `QZChar.abelianization_ext` 即得所求等式。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=179#L169)

### L181 map_adeleNorm_principalIdele

取两边在有限 adele 环中的值。主伊代尔由对角嵌入得到；adele 范数在对角元素上等于域范数的对角嵌入（`adeleNorm_algebraMap`）。所以底层值相同，由单位的外延性即得原等式。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=183#L181)

### L185 adeleNorm_mem_closure

用 `denseRange_algebraMap_finAdele`，$y$ 位于 $L$ 在其有限 adele 环内的对角像的闭包中。映射 $y\mapsto(\operatorname{adeleNorm}_{L/K}y)_v$ 是连续的，由 `map_mem_closure`，其值属于对角像在该映射下的像的闭包。这个像由 $z\in L$ 的域范数在 $v$ 处的嵌入组成，因为范数与对角嵌入相容。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=188#L185)

### L196 abelianLift_artinAt_of_mem_closure

记 $F=\chi\circ\operatorname{Art}_v$。由于单位到 $K_v$ 的取值映射是开映射，由 `preimage_closure_subset_closure_preimage`，$u$ 位于那些底层值来自全局范数的局部单位的闭包内。任取其中一个范数值 $w=N_{L/K}(z)$；$w$ 在 $K_v$ 非零，所以 $z\ne0$，可取作 $L^\times$ 的元素。由 `cyclicClass_eq_zero_iff_norm`，与 $N_{L/K}(z)$ 对应的循环类为零，限制类也为零。于是 `IsPlaceOver.abelianLift_artinAt_eq_one_iff` 给出 $F(w)=1$。$F$ 连续且 $\{1\}$ 闭，所以相等延及所述闭包，特别有 $F(u)=1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=202#L196)

### L204 abelianLift_artinMap_adeleNorm

由 `adeleNorm_mem_closure`，范数伊代尔每一分量的底层值都在全局范数嵌入局部域所得的像的闭包中。由 `abelianLift_artinAt_of_mem_closure`，每个局部符号经 $\chi$ 后为 $1$。`abelianLift_artinMap_eq_finprod` 于是把全局值写成全为 $1$ 的有限支撑乘积。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=206#L204)

### L210 exists_localNorm_of_abelianLift_artinAt

令 $v=w|_K$，取 $w$ 上方的选定处，并同时视为 $v$ 上方的处。$L$ 的绝对 Galois 群是 $\ker\chi$，其到 $\Gamma$ 的映射为包含；此处 $\Omega$ 上取恒等嵌入，域嵌入相容性由标量塔给出。由 `IsPlaceOver.abelianLift_artinAt`，假设也就是 $\chi$ 的限制在分解群局部符号 $[\,\operatorname{localArtin}(x)\,]$ 上取 $1$。`IsPlaceOver.localArtin_adeleNorm` 的逆向范数结论便给出 $y$，使 $\operatorname{localNorm}_{L_w/K_v}(y)=x$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=213#L210)

### L217 relIndex_mul_index_sup

设 $F=f(E)$、$M=N\cap J$、$A=F\cap J$。由 $G=FJ$ 以及 $J\cap FM=AM$，$[G:FM]=[J:AM]$。又因为 $U=f^{-1}(J)$，$f$ 把 $U$ 满射到 $A$，且 $U\cap f^{-1}(N)$ 是 $A\cap M$ 的原像。因此 $[U:U\cap f^{-1}(N)]=[A:A\cap M]=[AM:M]$。最后由 `relIndex_inf_mul_relIndex`，$[J:AM][AM:M]=[J:M]$。这里各指数按源码的自然数约定，无限指数记成 $0$；所用商对应与指数乘法也适用于这个约定。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=221#L217)

### L229 albert_brauer_hasse_noether

**化到素指数。** 令 $W$ 是 $U$ 的正规核。它闭且有限指数，因而开；沿 $W\le U$ 限制，$\alpha$ 在 $W$ 上为零。对零子群应用 `mem_of_prime_step`。在其一步中，取含 $W$ 的开子群 $U'$ 及正规素指数子群 $V\le U'$，其中 $V$ 含 $W$，并假定 $\alpha|_V=0$。在 $U'$ 的固定域上，有限处的分解群是原分解群与 $U'$ 的交；由限制的传递性（`resH2_swap`），$\alpha|_{U'}$ 在这些分解群上仍为零。若 $g$ 在 $U'$ 中是复共轭，则任意 $bgb^{-1}$ 仍是 $\Gamma$ 中的复共轭：若 $j$ 实现 $g$ 的复共轭作用，就以 $j\circ b^{-1}$ 实现该共轭元的作用。故每个 $bgb^{-1}\in U$，从而 $g\in W\le V$。所以把素指数情形用于 $\alpha|_{U'}$ 和 $V$，就得到 $\alpha|_{U'}=0$。这验证归约引理的一步，以下可设 $U$ 正规且指数 $\ell$ 为素数。

**循环类与有限处。** $\Gamma/U$ 为素数阶循环群，由 `exists_ker_eq_of_isCyclic` 取 $\chi$ 使 $\ker\chi=U$。设 $L=\Omega^U$，则 $[L:K]=\ell$。由 `QZChar.cyclicClass_spec`，可写 $\alpha=(\chi,x)$，其中 $x\in K^\times$。目标变为 $x\in N_{L/K}(L^\times)$（`cyclicClass_eq_zero_iff_norm`）。有限处限制为零，经 `IsPlaceOver.abelianLift_artinAt_eq_one_iff` 得到每个 $v$ 的局部特征值 $\chi(\operatorname{Art}_v(x))$ 为 $1$。 [循环类为零的范数判据](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCyclicNorm.lean#l164-cyclicclass_eq_zero_iff_norm)

**选取有限集与伊代尔指数。** 用 `exists_idele_classGroup_hom` 为 $L$ 取从有限伊代尔到理想类群的映射，其核是主伊代尔乘处处为整单位的伊代尔。对每个达到的理想类取一个代表。选取有限集 $S$，包含 $\chi$ 的分歧处、$x$ 非整单位的处，以及上述代表的范数非整单位的处。这些集合有限，因为类群有限且每个伊代尔几乎处处为整单位。用 `exists_sup_idelesUnitOff_eq_top` 扩大 $S$，使 $K$ 的主伊代尔子群 $P$ 和 $J=\operatorname{idelesUnitOff}(S)$ 生成整个有限伊代尔群。令 $T$ 是 $S$ 在 $L$ 中的原像，$E_S,E_T$ 是两域的 $S,T$-单位群；$T$ 也有限。由于 $S$ 外惯性被 $\chi$ 杀掉，`IsPlaceOver.ramification_in_tower` 给出 $T$ 外分歧指数为 $1$。所以这些处的归一化赋值在底域上相同。

设 $\tau$ 为 $v\in S$ 的局部特征值组成的同态，取值于各局部像的直积。所有范数伊代尔都被 $\tau$ 杀掉，由 `adeleNorm_mem_closure` 与 `abelianLift_artinAt_of_mem_closure` 逐处分量得到。令 $W_S=P(\ker\tau\cap J)$。由 `QZChar.eventually_artinAt_eq_one`，它含 $1$ 的一个邻域，故开，也含所有主伊代尔。任一 $L$ 的有限伊代尔可写成理想类代表、主伊代尔、处处为整单位的伊代尔之积。主因子的范数是主伊代尔；代表的范数在 $S$ 外为整单位，整单位因子的范数也为整单位（`v_adeleNorm_eq_one`）。后两个范数又都被 $\tau$ 杀掉。因此 $W_S$ 含全部范数伊代尔。由 `second_inequality`，$[I_{K,f}:W_S]\le\ell$，其中 $I_{K,f}=\mathbb A_{K,f}^\times$。

**两种计数。** 置 $A=[E_S:N_{L/K}E_T]$、$B=[J:J\cap\ker\tau]$。先对 $E_T,E_S$ 应用 `tate_index_formula_norm`。底域单位的原像条件由 $T$ 外分歧指数为 $1$ 和每处都有上方处得到。Galois 群置换 $T$ 外的处，故 $E_T$ 稳定。若 $z\in L^\times$ 满足每个 $\sigma(z)/z\in E_T$，则在每个 $w\notin T$，所有 $\sigma(z)$ 与 $z$ 的阶相同。因此 $N(z)$ 在 $v=w|_K$ 的阶等于 $\ell\operatorname{ord}_w(z)$。取一个有限伊代尔，在每处的阶为 $\operatorname{ord}_v(N(z))$ 除以 $\ell$ 的整数商。这族指标只有有限支撑，而在 $S$ 外除法恰好整除。由 $PJ=I_{K,f}$，有主伊代尔 $a$ 在 $S$ 外取这些阶。归一化赋值在底域上的相容性给出 $a/z\in E_T$，验证 Tate 公式的最后一个群论条件。

由 `cokerKerIndex_eq_pow_finrank`，两单位群在乘以 $\ell$ 时的余核与核的基数之比为 $\ell$ 的秩次幂，尤其非零。用 `dirichlet_unit_theorem` 将两秩分别写为 $|S|+r_K-1$ 和 $|T|+r_L-1$，其中 $r_F$ 是 $F$ 的无限处数。Tate 公式遂等价于
\[
(A\ell)^{\ell-1}\ell^{|T|+r_L}=\ell^{\ell(|S|+r_K)}.
\]
另一方面，$\tau|_J$ 满射到各局部像的直积，因为可以用只在一个 $v\in S$ 处非平凡的伊代尔实现每个坐标，再取积。故 $B=\prod_{v\in S}b_v$，其中 $b_v$ 是该处特征的像大小。令 $g_v$ 为 $v$ 上方的 $L$ 的处数。由 `IsPlaceOver.range_abelianLift_artinAt`、`relIndex_ker` 和 `IsPlaceOver.ncard_above_mul_relIndex`，有 $g_v b_v=\ell$。素数性给出两种情形 $(g_v,b_v)=(\ell,1)$ 或 $(1,\ell)$，均使 $b_v^{\ell-1}\ell^{g_v}=\ell^\ell$。对 $S$ 相乘，得到
\[
B^{\ell-1}\ell^{|T|}=\ell^{\ell|S|}.
\]
每个实处保持为实处：取延拓到 $\Omega$ 的复嵌入 $j$，若 $j$ 在 $K$ 上为实，则 $j$ 和共轭嵌入在 $K$ 上相同。用 `exists_smul_emb_eq` 取实现该共轭的 $g\in\Gamma$。它因假设在 $\ker\chi$ 中，故固定 $L$，于是 $j$ 在 $L$ 上也为实。因此 `IsUnramifiedAtInfinitePlaces.card_infinitePlace` 给出 $r_L=\ell r_K$。在两个指数公式中约去相同的非零幂，因 $\ell-1>0$，得 $A\ell=B$。局部计数同时给出 $B>0$，所以 $A$ 有限。

**推出全局范数。** 令 $Q$ 为 $E_S$ 中主伊代尔被 $\tau$ 杀掉的元素所成的子群。把 `relIndex_mul_index_sup` 用于主伊代尔映射、$J$ 和 $\ker\tau$，得到 $B=[I_{K,f}:W_S][E_S:Q]$。与 $A\ell=B$ 和 $[I_{K,f}:W_S]\le\ell$ 合并得 $A\le[E_S:Q]$。$N_{L/K}E_T\le Q$ 已由范数伊代尔被 $\tau$ 杀掉及主伊代尔的范数相容性得到。因为 $A$ 有限，严格包含会由 `index_strictAnti` 给出 $A>[E_S:Q]$。故两群相等。$S$ 的选取保证 $x\in E_S$，有限处的假设保证 $\tau(x)=1$，所以 $x\in N_{L/K}E_T$。最终由 `cyclicClass_eq_zero_iff_norm` 得 $\alpha=0$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=294#L229)
