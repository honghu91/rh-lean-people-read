# 复共轭与分解群、惯性群及 Artin 映射

### L17 star_mem_placesDividing

共轭有限处的素理想是原素理想的共轭。共轭固定自然数 $T$ 在整数环中的像，故共轭素理想包含该像当且仅当原素理想包含它。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source&end=18#L17)

### L21 idOrConjInv

布尔值为真时取 $g$，为假时取 $(cgc^{-1})^{-1}$。这里 $c$ 是选定的复共轭。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source#L21)

### L23 conjGal_conjGal

由 $c^2=1$，两次共轭给 $c(cgc^{-1})c^{-1}=g$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source#L23)

### L25 cmConj_conjGal_smul

由共轭的定义和 $c^2=1$，$c((cgc^{-1})x)=g(c(x))$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source&end=26#L25)

### L28 continuous_conjGal

取环嵌入 $c:\Omega\to\Omega$，L25 给出它与共轭自映射所需的等变式。由等变嵌入的连续性判据，共轭自映射连续。 [等变嵌入给出 Galois 映射的连续性](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean#l55-continuous_of_equivariant_emb) · [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source&end=29#L28)

### L31 cycChar_conjGal

在各个 $\ell$ 幂阶单位根上用 L25。环嵌入 $c$ 保持幂与单位根的阶，故共轭前后作用的指数在每层相同，$\ell$ 进圆分特征相等。 [等变嵌入保持圆分特征](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean#l120-cycchar_eq_of_equivariant) · [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source&end=32#L31)

### L36 artinMap_star

将 $E$ 到自身的共轭视为标量映射，$\Omega$ 上的 $c$ 延拓它。L25 说明 $g$ 与 $cgc^{-1}$ 在这个嵌入下相容。对该次数为 $1$ 的扩张用 `artinMap_adeleNorm`。把两侧看回原来的伊代尔群，此范数是共轭，因为在共轭标量结构下原标量嵌入是共轭且范数与该嵌入复合为一次幂。于是 $\operatorname{Art}(\bar x)$ 由 $cgc^{-1}$ 代表。 [Artin 映射的范数相容性](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean#l169-artinmap_adelenorm) [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source&end=40#L36)

### L44 conjPlace

沿 $c$ 拉回赋值环 $A$，即取所有满足 $c(x)\in A$ 的 $x$。它是共轭处。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source#L44)

### L48 conjPlace_conjPlace

两次拉回等于沿 $c^2=1$ 拉回，故得到原赋值环。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source#L48)

### L53 IsPlaceOver.conjPlace_star

整数 $x$ 在 $\bar A$ 的极大理想内，当且仅当 $c(x)$ 在 $A$ 的极大理想内。$c$ 在 $E$ 上限制为原有的共轭，故由 $A$ 在 $v$ 上方，该条件等价于 $\bar x\in v$，也就等价于 $x\in\bar v$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source&end=54#L53)

### L56 IsFrob.conjPlace_conjGal

$g$ 保持 $A$，因而 $cgc^{-1}$ 保持 $\bar A$。用 L25 将 $\bar A$ 上的剩余关系拉回 $A$，且 $c$ 保留 $q$ 次幂，故 $cgc^{-1}$ 在 $\bar A$ 上也诱导 $q$ 次幂 Frobenius。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source&end=57#L56)

### L62 conjGal_mem_inertiaGroup_iff

惯性是剩余作用为恒等的分解群元素。共轭经 $c$ 搬运赋值环及其剩余域，因而把惯性送到共轭处的惯性。用 L23 和 L48 再共轭一次给反向。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source&end=63#L62)

### L66 cycChar_eq_one_of_mem_inertiaAbove

成员关系给出某个不在 $\ell$ 上方的有限处 $v$ 及其上方的 $A$，使 $g$ 属于该处惯性群。因此 $\ell$ 在 $A$ 的乘法赋值为 $1$。惯性在全部 $\ell$ 幂阶单位根上作用平凡，故 $\ell$ 进圆分特征为 $1$。 [惯性在相关单位根上作用平凡](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean#l113-cycchar_of_mem_inertiagroup) · [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source&end=68#L66)

### L75 IsFromU1.apply_idOrConjInv

真值分支按定义成立。假值分支由全局 Artin 满射，取 $\operatorname{Art}(x)=[g]$。由 L36 和乘法性，$\operatorname{Art}(\bar x^{-1})=[(cgc^{-1})^{-1}]$。又 $\bar x^{-1}/\overline{\bar x^{-1}}=x/\bar x$，故对两者应用同一个 $\operatorname{IsFromU1}$ 的伊代尔特征，得 $\chi((cgc^{-1})^{-1})=\chi(g)$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source&end=77#L75)

### L81 IsFromU1.eq_one_of_mem_decompGroup

在分解群中，$\chi$ 取值为 $\chi(g)$ 的纤维是开集，因为 $\chi$ 局部常值。它在拓扑阿贝尔化中的像开且非空。由 `denseRange_localArtin`，某个 $x\in E_v^\times$ 的局部 Artin 像落在该像中，故可取同纤维的 $s$ 代表它。全局映射把单处伊代尔 $a$ 的 Artin 像写成 $[s]$。由 $\operatorname{IsFromU1}$，$\chi(s)=\eta(a/\bar a)$。这个比值只可能在 $v,\bar v$ 有非平凡分量，且二处均在 $S$ 的共轭闭包内。因此它满足该 $\eta$ 的单位与同余条件，给出 $\chi(g)=\chi(s)=1$。 [局部 Artin 像的稠密性](/proof/notes?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean#l124-isplaceoverdenserange_localartin) [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source&end=86#L81)

### L91 IsFromU1.eq_one_of_mem_inertiaAbove

取见证 $g$ 属于 $I\cup\bar I$ 外某处 $v$ 的惯性群。对 $g^{-1}$ 的剩余恒等作用应用 `exists_localArtin_eq` 的指数 $0$ 情形，得到单位 $x\in E_v^\times$，其局部 Artin 像由 $g$ 代表。令 $a$ 为对应单处伊代尔，则 $\chi(g)=\eta(a/\bar a)$。比值处处为单位，且在 $I$ 的每个处均有分量 $1$，因为 $v,\bar v$ 都在 $I$ 外。满足 $\eta$ 的全部平凡性条件，故 $\chi(g)=1$。 [`exists_localArtin_eq`](/proof/notes?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean#l146-isplaceoverexists_localartin_eq) [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source&end=95#L91)
