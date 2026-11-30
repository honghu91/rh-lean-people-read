# 分解群、惯性群和圆分特征

### L17 isClosed_decompGroup

分解群由对每个 $x\in\Omega$ 都满足 $\sigma x\in A\iff x\in A$ 的元素组成。作用在固定 $x$ 上局部常值，所以每个条件定义一个闭集。取交得到分解群闭。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=18#L17)

### L23 decompGroup.val_smul

若 $\sigma$ 稳定 $A$，沿 $\sigma$ 拉回的赋值与原赋值具有相同的赋值环，故等价，保留所有值的次序与相等关系。分解群在 $x$ 上的轨道有限，对其赋值组成的有限全序集，$\sigma$ 因而诱导一个保序双射。有限全序集的保序双射固定每个元素，所以 $A(\sigma x)=A(x)$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=27#L23)

### L29 isClosed_inertiaGroup

惯性群是闭的分解群再与条件 $\sigma x-x\in\mathfrak m_A$ 的集合相交，这些条件逐个对 $x\in A$ 施加。每个条件由 $x$ 的作用局部常值而闭，故任意交仍闭。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=30#L29)

### L34 eq_of_pow_eq_one_of_val_sub_lt

令 $a=x-y$。由 $A(a)<A(N)\le1$，得 $a\in A$，且 $N$ 在域中的像非零，特别地 $N>0$。又 $y^N=1$，所以 $y$ 是 $A$ 的单位。二项式展开给 $0=(y+a)^N-y^N=Ny^{N-1}a+a^2Q$，其中 $Q\in A$。若 $a\ne0$，约去 $a$ 并取赋值，得到 $A(N)=A(a)A(Q)\le A(a)$，矛盾，故 $a=0$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=38#L34)

### L40 eq_of_val_sub_lt_one

在 L34 中代入 $A(N)=1$，其严格不等式恰成为 $A(x-y)<1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=41#L40)

### L49 cycCharMod_spec

把 $\zeta^N=1$ 的 $\zeta$ 视为 $\mu_N$ 的一个单位。模 $N$ 圆分特征的定义给出 $g$ 在该群上的作用是按其剩余类代表作幂。取回 $\Omega$ 中的值，即为所写等式。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=50#L49)

### L52 cycCharMod_eq_of_isPrimitiveRoot

写 $\chi_N(g)$ 为模 $N$ 圆分特征值。L49 与题设给 $\zeta^{\operatorname{val}(\chi_N(g))}=\zeta^a$。$\zeta$ 的阶恰为 $N$，故两个指数模 $N$ 同余，从而 $\chi_N(g)=a$ 在 $\mathbb Z/N$ 中成立。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=54#L52)

### L56 cycCharMod_eq_iff

若 $\chi_N(g)=a$，对任一 $N$ 次单位根，L49 的幂指数可用同余的 $a$ 代替。反之，在代数闭域中选一个原始 $N$ 次单位根，将假设用于该根，再用 L52。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=58#L56)

### L60 cycCharMod_eq_of_dvd

若 $N=Md$，每个 $M$ 次单位根也是 $N$ 次单位根。将模 $N$ 的作用公式限制到这些根，再用 L56 的逆向，得到模 $M$ 的等式。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=61#L60)

### L63 cycCharMod_eq_one_of_dvd

在 L60 中令 $a=1$。单位之间的等式等价于它们在底环中的值相等，故得到所需的单位等式。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=64#L63)

### L66 cycCharMod_eq_iff_unitsRep

$N u=0$ 在单位的加法记号下等价于 $u^N=1$。同样，作用等式 $\operatorname{unitsRep}(g)u=a u$ 等价于 $g(u)=u^a$。每个 $N$ 次单位根都是单位，故用 L56 的两方向即可。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=68#L66)

### L70 cycCharMod_eq_one_iff

在 L66 取 $a=1$，整数 $1$ 的倍乘为恒等映射，再用单位的底值判相等。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=71#L70)

### L74 IsFrob.cycCharMod_eq

任取 $\zeta^N=1$，它属于 $A$。由 Frobenius 条件，$\sigma\zeta$ 与 $\zeta^q$ 在剩余域中相同，故其差的赋值小于 $1$。两者也都是 $N$ 次单位根。因为 $A(N)=1$，L40 得 $\sigma\zeta=\zeta^q$。由 L56，$\chi_N(\sigma)$ 是 $q$ 的剩余类。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=76#L74)

### L81 IsFrob.mem_ker_cycCharMod_iff

在 L74 已求得底环中的 $\chi_N(\sigma)=q$。属于核等价于此值为 $1$，即 $q\equiv1\pmod N$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=82#L81)

### L84 cycCharMod_of_mem_inertiaGroup

惯性元素在剩余域上作恒等作用，可视为指数为 $1$ 的 Frobenius。以 $q=1$ 用 L81，得模 $N$ 圆分特征为 $1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=85#L84)

### L87 zmod_eq_natCast_val

$\operatorname{val}(g)$ 是 $\mathbb Z/N$ 元素 $g$ 的标准自然数代表。其自然数嵌入 $\mathbb Z/N$ 的像就是 $g$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source#L87)

### L89 map_cycCharMod_mul

$\mu:\mathbb Z/N\to\Omega^\times$ 按加法写。因 $N a=0$，有 $N\mu(a)=0$。由 L66，$g$ 对 $\mu(a)$ 的作用是乘以 $\chi_N(g)$ 的自然数代表。将此倍乘移入加法同态 $\mu$，用 L87 得所需等式。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=91#L89)

### L93 cycCharMod_prime_pow_eq

逐个计算 $\sigma$ 的值。`cyclotomicCharacter.toZModPow` 给出 $\ell$ 进圆分特征在 $\mathbb Z/\ell^r$ 的投影就是模 $\ell^r$ 圆分特征，单位的底值相同便给单位值相同。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=94#L93)

### L96 pow_dvd_cycChar_sub_iff

$\mathbb Z_\ell\to\mathbb Z/\ell^r$ 的核由 $\ell^r$ 生成。所以 $\ell^r$ 整除 $\chi_\ell(\sigma)-q$ 当且仅当投影后两值相等。用 L93 识别投影。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=97#L96)

### L102 map_cycChar_smul

令 $b$ 为模 $\ell^r$ 圆分特征值的标准自然数代表。由 L96，$\chi_\ell(\sigma)=b+\ell^r t$，其中 $t\in\mathbb Z_\ell$。因此 $f(\chi_\ell(\sigma)x)=b f(x)+\ell^r f(tx)$。第二项由假设为零，留下所需的 $b f(x)$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=106#L102)

### L110 IsFrob.cycChar_eq

若 $A(\ell)=1$，则每个 $A(\ell^r)=1$。由 L74，$\sigma$ 的模 $\ell^r$ 圆分特征都等于 $q$ 的相应投影。L93 将这些投影识别为其 $\ell$ 进圆分特征的各层投影，而所有投影共同分离 $\mathbb Z_\ell$ 的元素，故该特征的底值为 $q$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=111#L110)

### L113 cycChar_of_mem_inertiaGroup

惯性元素是指数 $1$ 的 Frobenius。对这样的元素用 L110，取底值相等得 $\chi_\ell(\sigma)=1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=114#L113)

### L116 cycCharMod_eq_of_equivariant

令 $a$ 为 $g'$ 之模 $N$ 特征的自然数代表。任取 $\zeta^N=1$，同态 $j$ 将它送到 $N$ 次单位根，所以 $g'j(\zeta)=j(\zeta)^a$。由等变性与 $j$ 的单射性，$g\zeta=\zeta^a$。L56 与 L87 给两个特征的底值相同，因此单位特征相同。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=118#L116)

### L120 cycChar_eq_of_equivariant

对每个 $N=\ell^r$ 应用 L116。L93 将结果读成两 $\ell$ 进特征在所有有限层相同。由 $\mathbb Z_\ell$ 的投影共同单射，特征相同。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=122#L120)

### L125 continuous_cycChar

沿 $\Gamma\to\operatorname{Gal}(\Omega/K)$ 的自然同态搬运作用。它对恒等域嵌入等变，故由 `continuous_of_equivariant_emb` 连续。通常 $\ell$ 进圆分特征由 `cyclotomicCharacter.continuous` 连续，两连续映射的复合就是这里的特征。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=127#L125)

### L129 isOpen_ker_cycCharMod

选原始 $N$ 次单位根 $\zeta$。其稳定子开，因为作用在每个代数元素上局部常值。由 L52，稳定 $\zeta$ 的元素都在模 $N$ 特征的核中。核是包含开子群的子群，因而也开。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=131#L129)

### L137 rootPowHom

选原始 $N$ 次单位根 $\zeta$，定义加法同态 $a\mapsto\zeta^a$，右侧用单位的加法记号。它从整数指数下降到 $\mathbb Z/N$，因为 $\zeta^N=1$。$\zeta$ 阶为 $N$ 使映射单射，而全部 $N$ 次单位根正是 $\zeta$ 的幂，故像恰为被 $N$ 消去的单位。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=140#L137)

### L142 isPrimitiveRoot_rootPowHom_one

$\mathbb Z/N$ 的元素 $1$ 的加法阶为 $N$。L137 的单射保持阶，所以它的像作为乘法单位的阶也是 $N$，即为原始 $N$ 次单位根。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=143#L142)

### L147 cycloGalGroup

定义为 $\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)$ 的模 $N$ 圆分特征的核。L70 将其识别为逐个固定所有 $N$ 次单位根的自同构。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source#L147)

### L150 cycloField

取 L147 的子群在 $\overline{\mathbb Q}$ 中的固定域。由下一条证明，该定义给出通常的 $N$ 阶圆分域。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source#L150)

### L152 类型类实例 L152

取原始 $N$ 次单位根 $\zeta$。模 $N$ 特征的核正是固定 $\zeta$ 的自同构，因为 $\zeta$ 生成全体 $N$ 次单位根。固定 $\zeta$ 等价于逐点固定 $\mathbb Q(\zeta)$。由固定域与固定子群的 Galois 对应，$\operatorname{cycloField}(N)=\mathbb Q(\zeta)$。它由原始 $N$ 次单位根生成，故为所述圆分扩张。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=156#L152)

### L158 cycCharMod_surjective

用核的指数等于像的阶，并由 Galois 对应识别为 $[\operatorname{cycloField}(N):\mathbb Q]$。L152 及 `Rat.finrank` 给该次数为 $\varphi(N)$，也就是 $(\mathbb Z/N)^\times$ 的阶。因此像这个子群与整个有限目标群等势，故为全群，特征满射。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=159#L158)
