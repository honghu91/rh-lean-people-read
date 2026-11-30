# 主单位与完全分裂时的分解群

### L14 galUnitsRep

Galois 元素在 $\Omega^\times$ 上作用为群自同构。把乘法改写为加法后，群自同构可与任意整数倍交换，因此给出 $\mathbb Z$-线性表示。这里沿用已有的 `unitsRep`。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalBasics.lean&view=source#L14)

### L18 principalUnits

把赋值环 $B$ 中模极大理想同余于 $1$ 的非零元素视为 $\Omega^\times$ 的主单位群。它是单位约化映射的核，因而对乘积与取逆封闭。改用加法记号后得到所定义的加法子群。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalBasics.lean&view=source&end=19#L18)

### L21 exists_isPlaceOver_prime

由 `exists_rat_place_of_prime` 取 $\mathbb Q$ 上与 $q$ 对应的处 $v$。因 $B(q)<1$，$B$ 在 $v$ 上方，且 $v$ 的剩余域大小为 $q$。在 $v$ 处 $q$ 是均匀元，其规范化加法赋值为 $1$。由 `ordRat_ofBase`，沿 $B$ 计算的有理赋值在底域元素上仍是该值。 [有理素数对应的位点](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean#l97-exists_rat_place_of_prime) · [底域元素的有理赋值](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean#l156-isplaceoverordrat_ofbase) · [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalBasics.lean&view=source&end=23#L21)

### L25 decompGroup_le_cycloGalGroup

设 $q$ 为素数、模数非零，且 $B(q)<1$。由 $q\equiv1\pmod m$ 得 $q$ 与 $m$ 互素，在 $B$ 有 $B(m)=1$。所以 $B$ 的惯性群固定 $m$ 次单位根。由 L21 在该处取算术 Frobenius，其模 $m$ 圆分特征是 $q\equiv1\bmod m$，也属于圆分核。由 `IsPlaceOver.decompGroup_le`，任何同时包含惯性与该 Frobenius 的开子群都包含分解群。模 $m$ 圆分核是这样的开子群。 [惯性群上的模圆分特征](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean#l84-cyccharmod_of_mem_inertiagroup) · [由惯性群和 Frobenius 控制分解群](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean#l193-isplaceoverdecompgroup_le) · [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalBasics.lean&view=source&end=29#L25)
