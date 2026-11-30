# 测试环的积、商、局部化与赋值子环

### L15 类型类实例 L15

代数闭域是局部整环，且每个正次数首一多项式有根。这三个性质给 `IsAICLocal`。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean&view=source#L15)

### L17 类型类实例 L17

赋值子环是局部整环，且在其分式域 $K$ 中整闭。每个正次数首一多项式在代数闭域 $K$ 中有根，而该根对赋值子环整，所以已在子环中。由 `of_isIntegrallyClosedIn` 得所需性质。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean&view=source#L17)

### L21 locallyConstant_mem_of_indicator

局部常值函数 $y$ 的像有限，因为谱准紧。每个纤维 $y^{-1}(a)$ 既开又闭，由 `PrimeSpectrum.isClopen_iff` 可写 $D(e_a)$，其中 $e_a$ 幂等。逐点把 $y$ 写成有限和，每项在该纤维上等于 $a$、外面为零。题设使每项都属于 $S$，所以 $y$ 属于 $S$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean&view=source&end=26#L21)

### L30 exists_map_dvd_of_mem_map

对 $x$ 在 $f(J)B$ 的归属作生成元、零、加法及标量倍的归纳。生成元 $f(i)$ 由自身整除，零可用 $i=0$。若两项分别被 $f(i)$、$f(j)$ 整除，$A$ 中 $i,j$ 可比，较小的整除因子经 $f$ 后整除两项，因而整除和。乘 $B$ 标量保持同一个因子的整除性。这样每步都保留某个原理想中元素作为见证。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean&view=source&end=32#L30)

### L34 isTest_of_preValuationRing

整环给约化性，绝对整闭的取根条件已假设。对任意 $a,b$，若 $a\mid b$ 取幂等元 $1$，若 $b\mid a$ 取 $0$。由全可比性，这给出 `IsComparableRing`。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean&view=source&end=35#L34)

### L38 IsTest.pi

积环约化，因为幂为零可逐分量检验。对首一多项式在各测试环因子取根，并将各根装成积中的元素，逐坐标求值得零。对一对积元素，在每个因子选取可比性见证，将这些幂等元装成一个幂等元，两条整除条件逐坐标成立。因而积仍为测试环。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean&view=source&end=42#L38)

### L44 IsTest.isComparableRing_of_associated

取 $x,z\in A$，使 $f(x),f(z)$ 分别与给定的 $y,w\in B$ 相伴。由 $A$ 的测试条件取幂等元 $e\in A$，使 $x\mid ez$、$z\mid(1-e)x$。经 $f$ 得相应整除，再用相伴元素可互换的整除性，得到 $y\mid f(e)w$、$w\mid(1-f(e))y$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean&view=source&end=47#L44)

### L49 IsComparableRing.id

把 `IsComparableRing` 对 $f$ 给出的见证 $e$ 换成 $B$ 中的 $f(e)$。环映射保持幂等，余下的两条整除正好是 $B$ 自身的条件。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean&view=source&end=50#L49)

### L52 exists_associated_localization

在局部化中将 $y$ 写为 $x/s$。$s$ 的像可逆，所以 $y$ 与 $x$ 的像相伴。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean&view=source&end=53#L52)

### L55 IsTest.localization

`of_isLocalization` 把绝对整闭的取根性质传给局部化，约化性也由局部化保持。每个局部化元素与某个原环元素的像相伴，因此 L44、L49 将幂等可比性传给局部化。三项合起来得到测试环。 [局部化元素与原环的像相伴](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean#l52-exists_associated_localization) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean&view=source&end=56#L55)

### L58 IsTest.quotient

商映射满射，故绝对整闭的取根性质传给商；用每个商元素的原像，L44、L49 也把可比性传给商。$J$ 为根理想使商约化。三项合起来给测试环。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean&view=source&end=60#L58)

### L65 IsTest.exists_valuationSubring_atPrime

令 $L=A_{\mathfrak p}$。由 L55，$L$ 仍是测试环，且它是局部环。比较任意 $x,y\in L$ 时，见证幂等元 $e$ 和 $1-e$ 至少一个可逆。若 $e$ 可逆，$x\mid ey$ 给 $x\mid y$。若 $1-e$ 可逆，另一条给 $y\mid x$。因此 $L$ 为预赋值环。

若 $xy=0$ 且 $x\mid y$，写 $y=xz$，则 $y^2=xyz=0$。若 $y\mid x$，同理 $x^2=0$。$L$ 约化且为素理想处的非零局部环，故它是整环。测试条件给 $L$ 的绝对整闭性。其分式域也是局部化，继承首一正次数多项式取根性质，故代数闭。取该域中对应的赋值子环，由 `equivInteger`，它与 $L$ 同构。沿同构传递 $A$ 代数及局部化结构，得到所需的赋值子环。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean&view=source&end=76#L65)

### L78 类型类实例 L78

剩余域映射满射，故正次数首一多项式有根的性质传到剩余域。这个域由该性质代数闭。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean&view=source&end=79#L78)
