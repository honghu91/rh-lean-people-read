# 数域素处理想与代数闭包的赋值环

### L16 algebraMap_ringOfIntegers_mem

$x\in\mathcal O_K$ 对 $\mathbb Z$ 整，故其在 $\Omega$ 中的像对包含整数的赋值环 $A$ 整。赋值环在其分式域中整闭，故该像属于 $A$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=17#L16)

### L21 centrePrime

由 L16 将 $\mathcal O_K$ 映到 $A$，然后取 $A$ 的极大理想在此映射下的逆像。这就是 $A$ 在 $K$ 上的中心。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=22#L21)

### L24 mem_centrePrime

按定义，$x$ 属于中心当且仅当它在 $A$ 中的像属于极大理想。赋值环中的极大理想正是赋值严格小于 $1$ 的元素，得到所求。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source#L24)

### L26 类型类实例 L26

沿塔 $K\subseteq k\subseteq\Omega$ 两次限制赋值，等于沿两嵌入的复合一次限制。复合正是 $K\to\Omega$，故两个限制相同，给出赋值延拓实例。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=27#L26)

### L29 isUniformiser_iff_of_isEquiv

设 $w$ 与限制赋值等价，且存在元素的 $w$ 值为 $\exp(-1)$。统一化元判据由赋值等价改写成对所有 $x$ 都有 $w(x)<1$ 当且仅当 $w(x)\le w(\pi)$。在离散值群中，严格小于 $1$ 等价于小于等于 $\exp(-1)$，故 $w(\pi)=\exp(-1)$ 给出该判据。反之，将判据用于 $\pi$，得 $w(\pi)\le\exp(-1)$。再对取到该离散值的元素应用判据，得 $\exp(-1)\le w(\pi)$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=32#L29)

### L35 类型类实例 L35

$A$ 的极大理想为素理想，环同态下素理想的逆像仍为素理想，故中心为素理想。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source#L35)

### L42 IsPlaceOver.of_le_centrePrime

$v$ 是极大理想，且中心是适当理想。题设的包含迫使两者相等，再用 L24 便得 $A$ 在 $v$ 上方。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=43#L42)

### L46 IsPlaceOver.isPlaceOver_below

对 $x\in\mathcal O_K$，先映入 $\mathcal O_L$，其落在 $u$ 中当且仅当 $x\in u.\mathrm{below}(K)$。它在 $\Omega$ 的像与从 $K$ 直接映入的像相同。将 $A$ 在 $u$ 上方的条件用于这个元素，就得到下推断言。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=47#L46)

### L52 IsPlaceOver.centrePrime_liesOver

对每个 $x\in\mathcal O_K$，其像属于 $\operatorname{centrePrime}(\Omega,A)$，当且仅当它在 $A$ 下的赋值小于 $1$。由 $A$ 在 $v$ 上方，这等价于 $x\in v$，所以中心在 $\mathcal O_K$ 上的收缩是 $v$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=53#L52)

### L57 IsPlaceOver.isEquiv

$\mathcal O_K$ 映入 $A$，而 $\mathcal O_K\setminus v$ 的元素在 $A$ 中为单位，因为它们的赋值不小于 $1$ 且至多为 $1$。故 $A$ 在 $K$ 上的限制包含 $\mathcal O_{K,v}$。这个局部离散赋值环在 $K$ 中唯一严格更大的赋值环是 $K$ 本身。$v$ 中任一非零元素在 $A$ 下的赋值小于 $1$，其逆不在限制环中，因此限制环是 $\mathcal O_{K,v}$。由 `isEquiv_iff_valuationSubring`，两赋值等价。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=61#L57)

### L63 IsPlaceOver.valuationVia_eq_one_iff

应用 L57 的赋值等价。等价保留与 $1$ 的比较，故两边赋值等于 $1$ 的条件相同。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=64#L63)

### L70 IsPlaceOver.unique

由 L52，$v$ 和 $v'$ 都等于 $A$ 在 $\mathcal O_\Omega$ 上的中心收缩到 $\mathcal O_K$ 的理想。理想相同给有限处相等。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=71#L70)

### L73 IsPlaceOver.valuation_natCast_lt_one_iff

把 $A$ 在 $v$ 上方的定义应用于 $\mathcal O_K$ 中的整数 $n$。通过代数映射进入 $\Omega$ 的仍是同一整数，故得到所求等价。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source#L73)

### L75 IsPlaceOver.valuation_natCast_eq_one_iff

$n$ 的像属于 $A$，所以赋值至多为 $1$。L73 说明严格小于 $1$ 恰好在 $n\in v$ 时成立，故等于 $1$ 恰好在 $n\notin v$ 时成立。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source#L75)

### L79 IsPlaceOver.valuation_q_lt_one

有限处的剩余域基数 $v.q$ 即素理想 $v$ 的绝对范数。这个整数属于 $v$，由 L73，$A(v.q)<1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source#L79)

### L81 IsPlaceOver.isUniformiser_iff

用 L57 把 $A$ 限制到 $K$ 的赋值与 $v$ 的离散赋值等同。后者存在值为 $\exp(-1)$ 的元素，所以 L29 正好给出此判据。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=82#L81)

### L85 IsPlaceOver.smul

$g$ 固定 $K$，故把赋值环从 $A$ 搬到 $gA$ 后，$\mathcal O_K$ 元素赋值小于 $1$ 的条件不变，因而仍落在同一底处 $v$ 上方。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=86#L85)

### L90 FinPlace.isPlaceOver_placeOver

对 $\mathcal O_{K,v}\to\Omega$ 用 `exists_factor_valuationRing` 选一个支配 $\mathcal O_{K,v}$ 的赋值环，使其极大理想在局部环上的逆像包含局部极大理想。因而 $v$ 包含在该赋值环的中心中。L42 给它在 $v$ 上方。`placeOver` 从所有这样的见证中作选择，故所选的环也满足该性质。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=93#L90)

### L97 exists_rat_place_of_prime

在 $\mathcal O_{\mathbb Q}$ 中，$(p)$ 的绝对范数为 $p$，所以它是素理想。令 $v$ 为对应的有限处，则 $v.q=p$。由单生成素理想的归一化离散赋值公式，$p$ 在 $v$ 的值为 $\exp(-1)$。若 $w\ne v$，则极大理想 $w$ 不含 $p$，否则它包含并等于 $(p)$。所以 $p$ 在 $w$ 的值为 $1$。若 $A(p)<1$，L24 说明 $p$ 在中心中，故 $(p)$ 包含于中心，L42 给 $A$ 在 $v$ 上方。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=105#L97)

### L109 类型类实例 L109

$K$ 是 $\mathcal O_K$ 的分式域。由 `IsFractionRing.comap_isAlgebraic_iff`，$\Omega$ 对 $K$ 的代数性沿分式域映射限制到 $\mathcal O_K$，给出所需实例。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source#L109)

### L111 类型类实例 L111

$\mathcal O_\Omega$ 是 $\mathcal O_K$ 在代数扩张 $\Omega$ 中的整闭包，且其分式域是 $\Omega$。作用保持整性，故限制到这两个整数环。由 `IsGaloisGroup.of_isFractionRing`，分式域上的 Galois 群作用给整数环上的 Galois 群作用实例。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=112#L111)

### L114 exists_isPlaceOver_of_val_ne_one

设 $x\in\Omega$ 非零且 $A(x)\ne1$。若 $\operatorname{centrePrime}(K,A)=0$，每个非零 $\mathcal O_K$ 元素的赋值都为 $1$，取商可知 $K^\times$ 上赋值平凡。平凡赋值在代数扩张上仍然平凡。具体地，若非零代数元的赋值大于 $1$，它的最小多项式在该元素处的最高次项赋值严格大于其他项。若赋值小于 $1$，则非零常数项赋值严格大于其他项。超度量性在两种情形下都禁止各项之和为零。这与给定 $A(x)\ne1$ 矛盾。故中心是非零素理想，给出 $\mathcal O_K$ 的一个有限处，L42 说明 $A$ 在它上方。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=117#L114)

### L123 finite_ramified

对每个 $g\notin U$，由整数环上的 Galois 作用忠实，取 $x\in\mathcal O_\Omega$ 使 $gx\ne x$。作用在每个元素上局部常值，故有 $g$ 的开邻域，邻域中每个 $\sigma$ 都满足 $\sigma x=gx$。若这样的 $\sigma$ 属于 $A$ 的惯性群，因 $x$ 整且属于 $A$，$gx-x=\sigma x-x$ 落在 $\operatorname{centrePrime}(\Omega,A)$。若 $A$ 在 $v$ 上方，L52 说明 $v$ 包含非零理想 $(gx-x)$ 在 $\mathcal O_K$ 的收缩。这个收缩非零，因为非零整元素 $gx-x$ 所满足的非零常数项首一多项式给出属于该主理想的非零整数。因此只有有限个 $v$ 可以出现。$G\setminus U$ 在紧群 $G$ 中是闭集，可从上述邻域选有限覆盖。取各邻域对应的有限例外之并，便知其余处的任何上方惯性群都包含在 $U$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=130#L123)

### L136 IsPlaceOver.exists_above

$v$ 的绝对范数是非零整数，且在 $A$ 的赋值小于 $1$。把它视作 $L$ 中的元素，用 L114 得到 $L$ 的一个有限处 $u$ 使 $A$ 在其上方。L46 将该处下推到 $K$，再由 L70 的唯一性得 $u.\mathrm{below}(K)=v$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=138#L136)

### L142 IsPlaceOver.exists_smul

由 L52，$A,A'$ 在 $\mathcal O_\Omega$ 上的中心都收缩到 $v$。对离散的 $\mathcal O_\Omega$，元素稳定群开，故作用连续。用 `IsInvariant.exists_smul_of_under_eq_of_profinite`，取 $g\in\Gamma$ 把前一个中心搬到后一个。搬运赋值环也搬运其中心，所以 $gA$ 与 $A'$ 的中心相同。

对任意 $x\in\Omega$，取其开稳定群的固定域 $F$，这是含 $x$ 的有限扩张。由 L136，$A'$ 在 $F$ 的某个有限处 $w$ 上方。把两中心收缩到 $\mathcal O_F$，它们相同，故 $gA$ 也在 $w$ 上方。由 L57，两个赋值环在 $F$ 上的限制都是 $w$ 的赋值环，因此 $x\in gA$ 当且仅当 $x\in A'$。对所有 $x$ 得 $gA=A'$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=150#L142)
