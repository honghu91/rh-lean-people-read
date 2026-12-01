# 由嵌入诱导的素处、完备化与非分歧特征

### L20 norm_le_one_of_isIntegral

把 $x$ 的首一整系数方程沿 $\iota$ 映到 $F$。整数的像在 $F$ 的赋值环内，因此 $\iota(x)$ 整于该赋值环。赋值环整闭，故 $\iota(x)$ 仍在其中，即范数至多 $1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean&view=source&end=21#L20)

### L24 norm_ringOfIntegers_le

$x$ 是整数环的元素，故整于 $\mathbb Z$。把 L20 用于 $\sigma$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean&view=source#L24)

### L28 placeOfEmb

沿 $\sigma$ 拉回 $F$ 的赋值环，再将其极大理想收缩到 $E$ 的整数环，得到中心素理想。它包含非零整数 $p$，因 $\|\sigma(p)\|<1$，故是非零素理想，在数域整数环给一个有限处。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean&view=source&end=29#L28)

### L31 isEquiv_placeOfEmb

$\sigma$ 的拉回赋值与其赋值环的赋值相等价。该赋值环以 L28 的素处为中心，故 `IsPlaceOver.of_le_centrePrime` 给后者与该素处标准赋值的等价。传递得到结论。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean&view=source&end=32#L31)

### L36 mem_placeOfEmb

由 L28 的收缩，$x$ 在素理想中恰当且仅当 $\sigma(x)$ 在赋值环的极大理想内，也就是 $\|\sigma(x)\|<1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean&view=source#L36)

### L44 complexToCp

先由 $\iota$ 把复数送入 $\mathbb Q_p$ 的代数闭包，再用代数映射送入其完备化 $\mathbb C_p$。复合给所需环同态。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean&view=source#L44)

### L48 inducedPrime

将 $E$ 的复嵌入与选定同构 $\iota_\ell$ 复合，然后用 L28 得到其诱导的有限处。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean&view=source#L48)

### L53 natCast_mem_placeOfEmb

用 L36 并代入 $\|\sigma(p)\|=\|p\|<1$，即得 $p$ 属于诱导素理想。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean&view=source#L53)

### L55 instFiniteDimensionalPadicSubtypeMemIntermediateFieldAdjoinRangeCoeRingHom_new

$\sigma(E)$ 在 $\mathbb Q$ 的像上有限维。用 `adjoin_rank_le_of_isAlgebraic_right`，将底域扩为 $\mathbb Q_p$ 后，由该像生成的域的秩至多原来的有限秩，因此有限维。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean&view=source&end=58#L55)

### L63 exists_placeOfEmb_extension

令 $v$ 为 L28 的处，$B=\mathbb Q_p(\sigma(E))$。由 L55，$B$ 在完备域 $\mathbb Q_p$ 上有限维，因此完备。L31 的赋值等价给某个 $c>0$，使 $\|\sigma(a)\|$ 是 $a$ 在 $E_v$ 中的范数的 $c$ 次幂。故把 $\sigma$ 的值域限于 $B$ 后，它对 $v$ 的拓扑一致连续，尤其从零处的估计可推出全部差值的估计。$E$ 稠密嵌入 $E_v$，因此有连续环同态延拓到 $B$。再包含到 $F$，得到 $\varphi$ 及其在 $E$ 上的等式。范数的 $c$ 次幂等式由连续性在稠密子集的等式延拓得到，因 $c>0$，两边范数给相同的大小比较，即所需赋值等价。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean&view=source&end=75#L63)

### L79 adeleExtension

先取有限阿代尔在诱导处 $v$ 的分量，再应用 L63 所选的完备化延拓。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean&view=source#L79)

### L81 adeleExtension_algebraMap

对角嵌入的阿代尔在 $v$ 的分量就是原元素在 $E_v$ 的像。L63 的延拓等式把它送为 $\sigma(x)$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean&view=source&end=82#L81)

### L84 continuous_adeleExtension

有限阿代尔的分量投影连续，L63 选出的完备化延拓也连续。两者复合仍连续。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean&view=source&end=85#L84)

### L87 norm_adeleExtension_eq_iff

L63 给延拓的拉回赋值与 $v$ 的赋值等价，故二元素有相同的延拓范数当且仅当其 $v$ 分量赋值相同。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean&view=source&end=89#L87)

### L91 norm_adeleExtension_le_one

$x\in\widehat O_E$ 保证 $v$ 分量的赋值至多 $1$。用 L63 赋值等价的单位界，得到 $\|\operatorname{adeleExtension}(\sigma)(x)\|\le1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean&view=source&end=92#L91)

### L98 placeOfEmb_comp_star

由 L36，一个整数属于 $\sigma\circ c$ 的诱导素理想，当且仅当其共轭属于 $\sigma$ 的诱导素理想。这就是共轭素理想的成员判据。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean&view=source#L98)

### L102 adeleExtension_star

两映射都连续。对角像中的元素 $a$ 上，两者都等于 $\sigma(\bar a)$，由 L81。有限阿代尔中对角像稠密，所以两映射处处相等。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean&view=source&end=103#L102)

### L109 weightEmbedding

按次序复合 $E$ 的共轭、CM 型在 $v$ 的复嵌入以及 $\iota:\mathbb C\to F$。这给出所定义的权嵌入。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean&view=source&end=110#L109)

### L114 exists_openNormalSubgroup_apply_eq

令 $B=\{(g,y):f(g,y)\ne f(1,y)\}$。由于 $X$ 离散，互异关系是闭集，而两个取值映射连续，故 $B$ 闭。$Y$ 紧，所以 $B$ 在 $\Gamma$ 中的投影也是闭集，且不含 $1$。其补集是 $1$ 的开邻域。profinite 群的开正规子群构成单位元的邻域基，取 $U$ 包含于这个开邻域，便对所有 $u\in U$ 和 $y$ 有所求等式。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean&view=source&end=119#L114)

### L124 existsUnique_unramified_char

令 $q$ 为剩余域基数，$d$ 为给定值 $r\in\mathbb Q/\mathbb Z$ 的加法阶。取 $N=q^d-1>0$。$q$ 在 $A$ 中赋值小于 $1$，故 $N$ 的赋值为 $1$。所以模 $N$ 圆分特征在惯性上平凡，并将算术 Frobenius $\phi$ 送至 $q\bmod N$。设这个像的阶为 $a$，则 $q^a\equiv1\pmod N$。将 $a$ 除以 $d$，余数 $b$ 满足 $0\le b<d$，并由 $q^d\equiv1\pmod N$ 得 $q^b\equiv1\pmod N$。若 $b>0$，则 $0<q^b-1<q^d-1$，矛盾。故 $d\mid a$。所以在该像生成的循环子群上有将其生成元送到 $r$ 的同态。由 $\mathbb Q/\mathbb Z$ 的可除性，用 `QZ.exists_extend` 延拓到整个单位群。与连续的模 $N$ 圆分特征复合，得到惯性上平凡且在 $\phi$ 处取 $r$ 的连续特征。 [圆分特征在惯性上平凡](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean#l84-cyccharmod_of_mem_inertiagroup) · [Frobenius 在圆分特征下的像](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean#l81-isfrobmem_ker_cyccharmod_iff)

若两个连续非分歧特征在 $\phi$ 相同，则在 $\phi$ 的幂及惯性上也相同。这些元素由 Frobenius 的生成性质生成稠密子群。目标离散，因此两特征的等值集闭，故它们处处相同。 [Frobenius 与惯性的生成性质](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean#l81-islocalgaloisfrobenius_spec) · [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean&view=source&end=136#L124)
