# 有理数模整数与有限群的特征标

### L12 Continuous.of_isOpen_ker

开核是单位元的邻域，$f$ 在此邻域恒为 $1$，故在单位元连续。由群同态在单位元连续时处处连续的引理，得到结论。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean&view=source&end=13#L12)

### L15 QZ.isAddTorsion

在商的每个代表有理数上证明。任一有理数写成整数除以非零正整数，其分母乘该代表得到整数，所以商类为挠元。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean&view=source&end=16#L15)

### L18 QZ.addOrderOf_mk_inv

$n>0$ 时，$1/n+\mathbb Z$ 的加法阶为 $n$。应用 `addOrderOf_period_div` 于周期 $1$ 即得。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean&view=source&end=19#L18)

### L23 QZ.expUnit

先将有理代表映到 $\mathbb R/\mathbb Z$，再沿单位圆的指数同态映到圆群，最后视为 $\mathbb C^\times$ 的元素。每一步保持从加法到乘法的相应群运算，合成在代表 $x$ 处即 $e^{2\pi ix}$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean&view=source&end=24#L23)

### L26 QZ.expUnit_eq_one_iff

取有理代表 $x$。由 `Complex.exp_eq_one_iff`，$e^{2\pi ix}=1$ 恰当 $x$ 为整数，亦即该加法商类为零。改用乘法记号后就是给定元素为 $1$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean&view=source&end=27#L26)

### L31 QZ.exists_extend

核的包含使 $u$ 先下降到 $A/\ker f$，而这个商沿 $f$ 的核提升单射进入 $B$。可除阿贝尔群满足 Baer 扩张原理，故商上的同态延拓到 $B$。在 $a$ 的商类上代入延拓等式即得 $v(f(a))=u(a)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean&view=source&end=33#L31)

### L35 QZ.eq_zero_of_forall_hom_eq_zero

应用 `CharacterModule.eq_zero_of_character_apply`。它断言群到 $\mathbb Q/\mathbb Z$ 的加法特征标分辨元素，故所有特征标在 $a$ 处为零即 $a=0$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean&view=source&end=36#L35)

### L40 QZ.ofZMod

先定义整数上的加法同态，令 $1$ 映到 $1/n+\mathbb Z$。其 $n$ 倍为零，故由 $\mathbb Z/n\mathbb Z$ 的商泛性质下降。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean&view=source&end=41#L40)

### L43 QZ.ofZMod_apply

取 $b$ 的标准整数代表 $b.\mathrm{val}$。由 L40 的下降公式，像为这个整数倍的 $1/n$ 的商类，即 $b.\mathrm{val}/n+\mathbb Z$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean&view=source#L43)

### L45 QZ.ofZMod_injective

由 L18，像生成元的阶正好为 $n$，所以从整数出发的映射的核恰为 $n\mathbb Z$。通过该核取商后，L40 的映射单射。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean&view=source&end=46#L45)

### L48 QZ.exists_ofZMod

若 $na=0$，由 `AddCircle.nsmul_eq_zero_iff`，$a$ 有 $k/n$ 型代表，且可选 $0\le k<n$。取该 $k$ 的模 $n$ 类，用 L43 得它映到 $a$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean&view=source&end=49#L48)

### L51 QZ.bijective_ofZMod_comp

设 $A$ 的每个元素都被非零自然数 $n$ 杀掉。对同态后复合 L40 是单射，因为 L45 可逐点消去。给定加法同态 $f:A\to\mathbb Q/\mathbb Z$，有 $nf(a)=f(na)=0$。由 L48，每个 $f(a)$ 有 L40 的原像，且由 L45 唯一。把 $a$ 送到此原像。保持零和加法的等式在复合 L40 后成立，由单射性也在原像中成立，故得到所需的加法同态。 [被模数杀掉的元素都有原像](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean#l48-qzexists_ofzmod) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean&view=source&end=53#L51)

### L59 card_hom_QZ

令 $n$ 为有限阿贝尔群 $A$ 的指数，每个元素被 $n$ 杀掉。由 L51，$\mathbb Q/\mathbb Z$ 值同态和 $\mathbb Z/n\mathbb Z$ 值同态一一对应。将后者改写为到阶 $n$ 的循环群的乘法同态。这个群含有阶 $n$ 的元素，满足 `CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity` 的根条件。该计数引理给出同态数等于 $|A|$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean&view=source&end=63#L59)

### L65 类型类实例 L65

由 L59，同态空间的自然基数等于有限群 $A$ 的基数，后者非零。用 `finite_of_card_ne_zero` 取得同态空间的有限性实例。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean&view=source#L65)
