# 测试环与局部常值系数的上同调

### L15 IsAICLocal

类的数据同时要求 $A$ 为整环、局部环且绝对整闭，这里的绝对整闭包含正次数首一多项式在 $A$ 中有根。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source#L15)

### L19 IsTest

测试环要求绝对整闭和约化，并且任意 $a,b$ 可用一个幂等元 $e$ 分开比较整除性，使 $a\mid eb$ 且 $b\mid (1-e)a$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source&end=20#L19)

### L24 TestRing

以满足 `IsTest` 的交换环为对象，保留这些环之间的全部环同态，得到交换环范畴的满子范畴。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source#L24)

### L28 testIncl

将测试环及其同态送到底层交换环及同一环同态，得到满子范畴的包含函子。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source#L28)

### L32 PointFunctor

点函子从交换环范畴协变地取值于指定宇宙中的集合，态射为自然变换。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source#L32)

### L39 locConstSpec

把环 $A$ 送到 $\operatorname{Spec}(A)$ 上取值于 $\Lambda$ 的局部常值函数的加法群。环同态诱导逆向的连续谱映射，沿此谱映射预合成保持局部常值性与逐点加法。谱映射反转复合，预合成再反转一次，故给出协变函子。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source&end=40#L39)

### L44 locConstCoeff

先把测试环包含到交换环，再用 L39 取其谱上的局部常值函数。通过 `liftCoeff` 将这一函子置于上同调所用的系数范畴。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source#L44)

### L48 mapOnTests

沿测试环的包含函子限制自然变换 $u$。在测试环 $A$ 上，它仍是原来的分量 $u_A$，自然性随限制保留。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source#L48)

### L52 HV.map

先对限制后的自然变换取自由阿贝尔群，随后在固定系数 `locConstCoeff` 的上同调中取拉回。每个次数得到从 $Y$ 的上同调到 $X$ 的上同调的同态。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source#L52)

### L56 Components

在 L44 的局部常值系数下，要求 L52 所给拉回在全部次数为同构，即为这里的 `Components` 条件。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source#L56)

### L60 HasCohomDenseImage

在测试环上取 $u$ 的逐点像子函子，要求它对 L44 的局部常值系数满足 `IsCohomDense`。也就是沿每个可表点映射取像子函子的原像，要求原像的包含在取自由阿贝尔群后诱导逐次上同调双射。 [上同调稠密的定义](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean#l149-iscohomdense) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source#L60)

### L64 pointsToBase

一个 $A$-点给出从 $\operatorname{Spec}(A)$ 到 $X$ 的态射。先与 $s$ 复合得到到 $\operatorname{Spec}(R)$ 的态射，再用仿射谱的反变对应取得 $R\to A$。该对应与复合相容，故这些构造在 $A$ 上自然。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source&end=65#L64)

### L69 baseRingMap

在环 $B$ 上计算 $s$ 的分量并作用于 $x$。所得表示函子的点本身包含环同态 $R\to B$，取其底层同态。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source#L69)

### L71 baseRingMap_map

由 $s$ 的自然性，先沿 $f:B\to B'$ 推送 $x$ 再取结构环映射，等于先取 $R\to B$ 再与 $f$ 复合。因此恰为所列等式。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source&end=72#L71)

### L76 zeroPoints

在每个 $B$ 上选取结构映射把 $I$ 中每个元素都送为零的点。由 L71，沿环同态推送时在原来的零后再取像，仍是零，故这些点形成子函子。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source#L76)

### L80 unitPoints

在每个 $B$ 上选取结构映射把 $I$ 中每个元素都送到单位的点。环同态保持单位，由 L71，推送后的点仍满足条件，故得到子函子。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source&end=81#L80)

### L84 baseChangeOf

利用 $s:X\to h_R$ 及 $\varphi:R\to B$ 诱导的 $h_B\to h_R$ 取纤维积。在任意环上的点，由一个 $X$ 的点和一个来自 $B$ 的环映射组成，并要求二者诱导的 $R$-映射相同。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestCohomology.lean&view=source#L84)
