# p 进测试环的一般纤维及平方零加厚

### L19 EmbeddedInQpBar

该结构给定素数 $p$、特征零域 $k$，以及把 $\overline{\mathbb Q}_p$ 作为 $k$-代数的结构映射。域的保单位同态单射，故这给出指定嵌入。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source&end=20#L19)

### L29 PadicTest.algebraGenericRing

对测试环 $R$，将 $O_C\to R$ 在两边反演 $p$，由局部化的泛性质得到 $\mathbb C_p\to R[1/p]$。对每个测试对象选取由该映射确定的代数结构。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source&end=30#L29)

### L33 PadicTest.structMap

取泛纤维环 $R[1/p]$ 的 $\mathbb C_p$-代数结构映射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source#L33)

### L35 PadicTest.structMap_coe

在原环元素上，局部化映射等于原结构映射后合目标的局部化映射。因此对 $x\in O_C$，$\operatorname{structMap}(x)$ 等于 $x$ 经过 $O_C\to R\to R[1/p]$ 的像。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source&end=36#L35)

### L38 PadicTest.类型类实例 L38

对每个 $x\in O_C$，structMap_coe 比较经 $\mathbb C_p$ 和直接经 $R$ 到 $R[1/p]$ 的两条结构映射，两者相等即给出标量塔。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source#L38)

### L42 PadicTest.thetaGeneric

将 Fontaine 映射 $\theta:W(R^\flat)\to R$ 局部化。它送 $p$ 到 $p$，因而诱导 $W(R^\flat)[1/p]\to R[1/p]$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source&end=43#L42)

### L45 PadicTest.thetaGeneric_algebraMap_ainf

对来自 $A_{\inf}$ 的元素，用局部化的取值公式，先在整环上施加 Fontaine 映射，再进入泛纤维。Fontaine 映射在倾斜映射下自然，故得到 $a$ 的像为 $\operatorname{structMap}(\theta(a))$。 [Fontaine 映射与倾斜函子相容](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean#l43-fontainetheta_map_tiltmap) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source&end=46#L45)

### L48 PadicTest.thetaGeneric_mu

由 thetaGeneric_algebraMap_ainf，$\mu$ 的像是 $\operatorname{structMap}(\theta(\mu))$。因 $\mu=[\epsilon]-1$ 且 $\theta([\epsilon])=1$，其像为零。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source&end=49#L48)

### L53 PadicTest.Thickening

令 $J=\ker(\theta_{\mathrm{gen}})$，定义加厚环为 $W(R^\flat)[1/p]/J^2$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source#L53)

### L56 PadicTest.thickeningProj

$J^2\subseteq J$，故 $\theta_{\mathrm{gen}}$ 经 $W(R^\flat)[1/p]/J^2$ 唯一分解，得到到 $R[1/p]$ 的投影。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source#L56)

### L58 PadicTest.isLocalization_generic

给定 $f:S\to R$，$S$ 中 $p$ 的幂在 $R$ 的像恰是 $R$ 中 $p$ 的幂。将其像作为乘法子集，$R[1/p]$ 仍是对该集合的局部化。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source&end=59#L58)

### L61 PadicTest.thetaGeneric_spec

测试环的绝对整闭性保证整的 Fontaine 映射满射，反演 $p$ 后仍满射。因此经平方核取商所得的投影也满射。局部化后的核是整核的扩张。整核公式给出其生成元为 $\xi$ 的像。 [绝对整闭测试环上的 Fontaine 映射满射](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean#l62-fontainetheta_surjective_of_isaic) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source&end=63#L61)

### L67 PadicTest.ker_thickeningProj_sq

商投影到 $R[1/p]$ 的核是 $J$ 在除以 $J^2$ 后的像。它的平方等于 $J^2$ 的像，故为零。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source&end=68#L67)

### L72 PadicTest.existsUnique_lift_thickening

局部化 $\mathbb Z_p\to\mathbb Q_p$ 与可分代数扩张 $\mathbb Q_p\to\overline{\mathbb Q}_p$ 都形式 étale，故复合也形式 étale。加厚投影是 $\mathbb Z_p$-代数映射，因为其在 $A_{\inf}$ 上的复合经 Fontaine 映射，而 Fontaine 映射保持基环 $\mathbb Z_p$ 的结构。加厚投影满射，核平方为零。因此形式光滑性将 $\overline{\mathbb Q}_p\to\mathbb C_p\to R[1/p]$ 沿投影提升，形式非分歧性保证该提升唯一。 [投影满射及 Fontaine 核的生成元](/proof/notes?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean#l61-padictestthetageneric_spec) · [加厚投影的核平方为零](/proof/notes?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean#l67-padictestker_thickeningproj_sq) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source&end=78#L72)

### L83 PadicTest.uniqueLift

把 existsUnique_lift_thickening 中的存在唯一等价地写成提升所成子类型有唯一元素，并取其带有提升方程及唯一性证明的元素。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source#L83)

### L89 PadicTest.mapGeneric

对测试态射 $f:R\to R'$ 在两端反演 $p$，生成局部化映射。$f$ 与 $O_C$ 结构映射交换，局部化的复合定律遂给它 $\mathbb C_p$-代数映射的性质。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source&end=92#L89)

### L94 PadicTest.mapGeneric_algebraMap

局部化的提升方程说，先送 $x\in R$ 入 $R[1/p]$ 再用 mapGeneric，等于先取 $f(x)$ 再入 $R'[1/p]$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source&end=95#L94)

### L99 PadicTest.mapThickening

由 $f$ 在 tilt 上诱导映射，再取 Witt 向量并反演 $p$。该映射保持 $A_{\inf}$ 的结构像，将原 Fontaine 核的生成元 $\xi$ 送到目标的 $\xi$，由 thetaGeneric_spec 因而把核平方送入核平方。取商得到所述 $A_{\inf}$-代数映射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source&end=102#L99)

### L104 PadicTest.thickeningProj_mapThickening

在加厚源中用商代表元计算。两条复合一条先取 tilt 的 Witt 映射再用 Fontaine 映射，另一条先用 Fontaine 映射再用 $f$。整的 Fontaine 映射与 $f$ 相容，局部化后等式仍成立。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source&end=107#L104)

### L110 PadicTest.genericAlg

对象取 $R[1/p]$ 带 $\mathbb C_p$-代数结构，箭头取 mapGeneric。恒等与复合律由局部化映射的相应定律验证。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source&end=111#L110)

### L114 PadicTest.genericTest

忘掉一般纤维的 $\mathbb C_p$-代数结构，把它视为交换环函子。测试环的性质在局部化下保持，所以该函子取值于测试环范畴。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source&end=115#L114)

### L120 genericCoeff

将 genericAlg 视为 $\mathbb C_p$-模的函子，再用 moduleCoeff 取其底层加法群及诱导箭头。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source#L120)

### L125 exists_periodAlg_iso_genericAlg

先用 Fontaine 自然同构，将 $O_C\otimes_{A_{\inf}}W(R^\flat)$ 的 $p$-进完备化识别为 $R$ 的完备化，再由 $R$ 本身 $p$-进完备，识别为 $R$。在此识别下 $1\otimes w$ 映到 $\theta(w)$。最后作换基 $\mathbb C_p\otimes_{O_C}R$，由局部化的推出性质得到 $R[1/p]$。这个同构的自然性可在纯张量上验证，所用的是泛纤维映射的线性及其在原环元素上的取值公式。复合三步，$a\otimes(1\otimes w)$ 的像是 $\operatorname{structMap}(a)\,\theta(w)$，其中第二因子取其在局部化中的像。 [Fontaine 自然同构](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean#l120-padictestthetaiso) · [泛纤维映射在原环元素上的取值](/proof/notes?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean#l94-padictestmapgeneric_algebramap) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source&end=134#L125)

### L140 类型类实例 L140

将 $\mathbb C_p$ 的 $\overline{\mathbb Q}_p$-代数结构通过指定的 $k\to\overline{\mathbb Q}_p$ 限制标量。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source#L140)

### L142 类型类实例 L142

先把 $k$ 中标量由代数映射送入 $\mathbb C_p$，再用 genericCoeff 的 $\mathbb C_p$-作用，得到系数的 $k$-作用。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source#L142)

### L146 genericOver

在 genericAlg 之后复合限制标量函子，将对象和箭头都视为 $k$-代数上的。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source#L146)

### L148 类型类实例 L148

复合 $k\to\overline{\mathbb Q}_p$ 与 uniqueLift 所选的提升，所得环同态给出加厚环的 $k$-代数结构。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source#L148)

### L152 thickeningOver

对象取加厚环及其 $k$-结构，箭头取 mapThickening。对每个测试态射，先作源的 $\overline{\mathbb Q}_p$ 提升再映到目标，投影后由 thickeningProj_mapThickening 给出目标的泛纤维结构映射。因此由目标的提升唯一性，所得等于目标所选提升，进而箭头在 $k$ 上线性。恒等和复合在商代表元上化为 Witt 向量及局部化映射的恒等和复合律。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source&end=156#L152)

### L158 hasZariskiDescent_genericOver

应用分割给出 Zariski 下降的引理。逐对象的自然映射是 $R\to R[1/p]$，自然性由泛纤维映射的取值公式给出。它单射，因为若 $x$ 局部化为零，则某个 $p$ 幂杀掉 $x$，而测试环上 $p$ 正则。局部化中的元素与某个原环元素相伴，故测试环中用幂等元切分实现的整除比较传到局部化。三项均成立，因此 $F$ 对泛纤维满足 Zariski 下降。 [由分割推出 Zariski 下降](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FPartitions.lean#l142-haspartitionshaszariskidescent) · [测试环嵌入其泛纤维](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FTestGenericFibre.lean#l123-padictesteq_zero_of_algebramap_genericring) · [沿相伴元传递整除比较](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean#l44-istestiscomparablering_of_associated) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source&end=161#L158)

### L166 thickeningOver.proj

各分量为 thickeningProj。提升选取的方程保证它们与 $k$-结构映射相容，thickeningProj_mapThickening 保证与测试态射交换，因此组成自然变换。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source&end=167#L166)

### L171 thickeningOver.mulMu

在加厚环中考虑乘 $\mu$ 的加法映射。$\mu$ 属于投影的核，而这个核平方为零，所以乘 $\mu$ 杀掉整个核。由投影满射，该映射唯一下降到加法商 $R[1/p]$，把 $\pi(b)$ 送到 $\mu b$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source&end=173#L171)

### L175 thickeningOver.mulMu_thickeningProj

将下降映射与满射投影复合，由 liftOfRightInverse_comp_apply 恢复原先的乘 $\mu$ 映射，故在 $b$ 上取值为 $\mu b$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source&end=176#L175)

### L178 thickeningOver.proj_mulMu

用投影满射写 $t=\pi(b)$。其经两映射的像是 $\pi(\mu b)=\pi(\mu)\pi(b)=0$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source&end=179#L178)

### L181 thickeningOver.mulMu_proj_mul

写 $t=\pi(x)$。则 $\pi(b)t=\pi(bx)$，经 mulMu 的像为 $\mu bx=b(\mu x)$，即 $b\,\operatorname{mulMu}(t)$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source&end=183#L181)

### L185 thickeningOver.map_mulMu

用投影满射写 $t=\pi(x)$。thickeningProj_mapThickening 使自然性两边成为目标中的 $f(\mu x)$ 与 $\mu f(x)$。加厚映射与 $A_{\inf}$ 的结构相容，故两值相等。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source&end=187#L185)

### L191 thickeningOver.exact_mulMu_proj

记 $A=W(R^\flat)[1/p]$，$\theta=\theta_{\mathrm{gen}}$，$K=R[1/p]$，$J=(\xi)=\ker\theta$。投影 $A/J^2\to K$ 已知满射。由 $\mu=\xi\tau$，且 $\theta(\tau)$ 是来自 $\mathbb C_p$ 的非零元素的像，令 $t=\theta(\tau)\in K^\times$。

乘 $\xi$ 在 $A$ 上是单射。先在 Witt 环中验证。若 $\xi$ 杀掉非零向量，将此向量写成 $V^j(y)$，其中 $V$ 是 Verschiebung，$y_0\ne0$，而 $j$ 是首个非零坐标的下标。乘积的第 $j$ 个坐标为 $\xi_0^{p^j}y_0$。因 $\xi_0$ 是 $p^\flat$ 的结构像，在测试环的倾斜中正则，乘积不为零，矛盾。反演 $p$ 是平坦局部化，保持乘 $\xi$ 的单射性。

取 $a=\theta(x)\in K$ 和 $y\in A$。由定义，$\operatorname{mulMu}(a)=[\xi y]$ 当且仅当 $\xi(\tau x-y)\in(\xi^2)$。消去正则元 $\xi$，得 $\tau x-y\in(\xi)$，等价于 $\theta(\tau x-y)=0$，即 $ta=\theta(y)$。取 $y=0$，由 $t$ 为单位得单射性。投影核中的任意类写成 $[\xi y]$，按等价式它是 $t^{-1}\theta(y)$ 的像。反向包含由投影杀掉乘 $\mu$ 的映射，故序列正合。 [投影杀掉左端映射](/proof/notes?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean#l178-thickeningoverproj_mulmu) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source&end=204#L191)

### L208 thickeningOver.teichmullerLift

先取 tilt 元素的 Teichmüller 提升到 Witt 环，再经反演 $p$ 和商映射送入加厚环。两步都保乘法与单位。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGenericFibreTests.lean&view=source&end=209#L208)
