# Galois 群、赋值、惯性和 Frobenius 的基本构造

### L15 Ω

取 $\mathbb Q$ 的一个固定代数闭包。域结构、代数闭性和特征零结构都由代数闭包的已有实例派生。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L15)

### L17 类型类实例 L17

固定的 $\Omega$ 是 $\mathbb Q$ 的代数闭包，故其每个元素代数于 $\mathbb Q$，直接用 `AlgebraicClosure.isAlgebraic`。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L17)

### L21 ClosurePlace

把 $\Omega$ 的处表示为赋值子环。平凡赋值也允许，此时赋值环是整个 $\Omega$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L21)

### L25 IsComplexConj

要求存在嵌入 $j:\Omega\to\mathbb C$，使 $c$ 的作用在此嵌入下与 $\mathbb C$ 中的复共轭一致，即 $j(cx)=\overline{j(x)}$ 对每个 $x$ 成立。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L25)

### L31 DiscreteUnits

取 $\Omega$ 的单位群，采用加法记号，其中和对应原单位的乘积。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L31)

### L33 类型类实例 L33

在加法记号的单位群上取离散拓扑。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L33)

### L35 类型类实例 L35

L33 的拓扑按定义就是离散拓扑，实例的等式用自反性。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L35)

### L39 IsProGalois

该类型类给出 $\Gamma$ 对 Galois 扩张 $\Omega/K$ 的 Galois 群作用，含忠实性、固定域条件以及标量相容。还要求拓扑群紧且完全不连通，每个域元素的稳定子群开。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source&end=41#L39)

### L44 类型类实例 L44

把赋值环 $A$ 作为函数使用时，取其附带的乘法赋值 $A(x)$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L44)

### L50 decompGroup

取 $\Gamma$ 作用在赋值环集合上时 $A$ 的稳定子群，即将 $A$ 映到自身的群元素。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L50)

### L54 valuationVia

先将 $x\in K$ 嵌入 $\Omega$，再取 $A$ 的乘法赋值。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L54)

### L57 valRingBelow

把赋值沿 $K\to\Omega$ 拉回并取赋值环。识别 $K$ 与其像时，这就是 $A\cap K$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L57)

### L61 IsLocalGalois

保留 `IsProGalois` 的结构，要求 $\Omega$ 代数闭且特征零。再要求 $\Gamma$ 保持 $A$，$A\cap K$ 为离散赋值环，且其剩余域有限。这些是后续局部论证的假设。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source&end=65#L61)

### L71 unitsRep

群元素经域自同构作用于 $\Omega^\times$。自同构保持乘法及整数幂，因此在单位群的加法记号下给 $\mathbb Z$ 线性表示。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source&end=72#L71)

### L76 IsFrob

要求 $\sigma$ 保持 $A$，并对每个 $x\in A$ 有 $\sigma x-x^q$ 属于其极大理想，即剩余作用为取 $q$ 次幂。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L76)

### L80 IsPlaceOver

要求 $A$ 的极大理想收缩到 $K$ 的整数环后恰为 $v$。逐点写即 $A(x)<1$ 与 $x\in v$ 等价。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L80)

### L85 mem_decompGroup_iff

$\sigma$ 为域自同构。它把 $A$ 映到自身，当且仅当 $\sigma x\in A$ 与 $x\in A$ 对全部 $x$ 等价。用赋值环的集合外延性得结论。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source&end=86#L85)

### L88 smul_eq_comap

元素属于 $gA$ 当且仅当其 $g^{-1}$ 像在 $A$ 中。该判据就是沿 $g^{-1}$ 拉回赋值环的成员条件。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L88)

### L90 conj_mem_decompGroup_smul

若 $\sigma A=A$，则 $(g\sigma g^{-1})(gA)=g(\sigma A)=gA$，所以共轭元素属于搬运后处的分解群。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source&end=91#L90)

### L93 isEquiv_comap

$(j^{-1}A')$ 的附带赋值与 $A'$ 赋值沿 $j$ 的拉回定义同一个赋值环。由 `Valuation.isEquiv_of_val_le_one`，它们给同一赋值比较次序。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source&end=94#L93)

### L96 val_comap_lt_one

等价赋值的严格单位界相同。应用 L93，将拉回赋值在 $x$ 上的值写为 $A'(j(x))$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L96)

### L100 val_smul_lt_one

由 L88 将 $gA$ 写成沿 $g^{-1}$ 的拉回，再用 L96，化为 $A(g^{-1}gx)<1$，即 $A(x)<1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L100)

### L104 decompGroup.map

$x$ 属于拉回赋值环等价于 $j(x)\in A'$。以等变关系将 $j(\varphi(s)x)$ 写成 $s\,j(x)$。当 $s$ 保持 $A'$ 时，前后的两个成员条件相同，故 $\varphi(s)$ 保持拉回赋值环。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L104)

### L106 IsFrob.map

L104 给分解群的成员条件。若 $x$ 在拉回赋值环中，则 $j(x)\in A'$。由等变性及环同态保幂，$j(\varphi(s)x-x^q)=s\,j(x)-j(x)^q$，后项在 $A'$ 的极大理想内。L96 将此性质拉回。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L106)

### L111 IsFrob.conj

由 L88，$gA$ 是沿 $g^{-1}$ 的拉回。对 $g^{-1}$ 与共轭映射应用 L106，等变式是 $g^{-1}(g\sigma g^{-1}x)=\sigma(g^{-1}x)$，从而得到搬运后的 Frobenius。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L111)

### L115 IsFrob.mul_iff

因 $\sigma$ 在分解群中，$\sigma\tau$ 属于分解群当且仅当 $\tau$ 属于。对每个 $x\in A$，$\sigma(x^{q'})-x^{q q'}$ 已在极大理想内。将 $\sigma\tau(x)-x^{q q'}$ 写成 $\sigma(\tau(x)-x^{q'})$ 加这一项。$\sigma$ 保持极大理想，故前一差在理想内当且仅当 $\tau(x)-x^{q'}$ 在理想内。这恰是 $\tau$ 的 $q'$ 次 Frobenius 条件。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source&end=117#L115)

### L119 IsFrob.pow

$n=0$ 时单位元诱导恒等剩余作用，对应指数 $1$。由 L115，乘上一次 $\sigma$ 使指数乘以 $q$，故对 $n$ 归纳得到结论。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L119)

### L124 inertiaGroup

取指数 $1$ 的 Frobenius，即在剩余域上作用恒等的分解群元素。单位元满足该条件。L115 在两个指数均为 $1$ 时给乘法封闭，又因 $\sigma\sigma^{-1}=1$ 满足条件，给取逆封闭。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source&end=125#L124)

### L127 IsFrob.inv_mul

若 $\sigma,\tau$ 为同指数 $q$ 的 Frobenius，把 $\tau$ 写作 $\sigma(\sigma^{-1}\tau)$。由 L115 的反向判据，$\sigma^{-1}\tau$ 的剩余指数为 $1$，所以在惯性群中。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L127)

### L133 cycChar

将 $\Gamma$ 的作用写为到 $\Omega$ 环自同构群的同态，再复合 $\ell$ 进圆分特征。结果记录各 $\ell$ 幂阶单位根上的兼容作用指数。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L133)

### L137 cycCharIn

从 L133 的 $\mathbb Z_\ell^\times$ 值出发，沿标量环映射 $\mathbb Z_\ell\to O$ 取单位的像，得到 $O^\times$ 值的同态。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L137)
