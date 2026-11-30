# 晶体比较的测试代数与商约化

### L15 pdIdeal

令 $\mathfrak d(S)$ 由满足对每个 $n$ 有 $n!\mid x^n$ 的 $x$ 组成。若 $x,y$ 满足条件，二项展开的第 $i$ 项被 $\binom ni i!(n-i)!=n!$ 整除，因此 $(x+y)^n$ 被 $n!$ 整除。零满足条件，其中 $n=0$ 时除数为 $1$。乘任意 $s$ 时 $(sx)^n=s^nx^n$，故条件仍成立。这给出理想。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineTests.lean&view=source&end=17#L15)

### L19 pdIdeal_le_comap

若 $n!\mid x^n$，施环同态 $f$ 得 $n!\mid f(x)^n$，因为 $f$ 保持自然数及幂。逐个 $n$ 应用即得理想的包含。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineTests.lean&view=source&end=20#L19)

### L24 pdQuotientMk

取理想 $\mathfrak d(S)$ 的标准商环投影 $S\to S/\mathfrak d(S)$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineTests.lean&view=source#L24)

### L28 pdQuotientMap

L19 保证 $f$ 将 $\mathfrak d(B)$ 送入 $\mathfrak d(k)$。因而 $f$ 沿两边的商投影下推，得到 $B/\mathfrak d(B)\to k/\mathfrak d(k)$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineTests.lean&view=source#L28)

### L31 IsCompleteTorsionFree

这个结构要求乘 $p$ 在底环上是单射，且底环在 $(p)$-进拓扑下完备。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineTests.lean&view=source&end=32#L31)

### L36 CrysTest

在交换 $S$-代数范畴中取底环满足 L31 的对象，态射沿用原范畴的全部 $S$-代数同态。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineTests.lean&view=source#L36)

### L40 pdReduction

对测试 $B$-代数 $A$，取商环 $A/\mathfrak d(A)$，以 $k\xrightarrow{r}B/\mathfrak d(B)\to A/\mathfrak d(A)$ 作结构映射。对 $B$-代数同态 $f:A\to A'$，L28 给出商同态，它与 $k$ 的结构映射相容，因为 $f$ 保持 $B$ 的像。在商类代表上计算，恒等态射下推为恒等，复合的下推等于下推后复合，故形成函子。 [下推到整除幂理想的商](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineTests.lean#l28-pdquotientmap) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineTests.lean&view=source&end=43#L40)

### L47 CrysTest.restrictScalars

沿 $S\to B$ 限制标量，忘掉额外的 $B$-代数结构。底环和其中的元素 $p$ 保持原样，故原有的乘 $p$ 单射与 $(p)$-进完备性仍成立。于是限制标量函子落在指定的满子范畴。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineTests.lean&view=source&end=48#L47)

### L51 PadicCompletion

以主理想 $(p)$ 作进完备化，取 $B$ 对该理想各幂的商的逆极限。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineTests.lean&view=source#L51)

### L53 isCompleteTorsionFree_completion

对乘 $p$ 为单射的 $B$，由 `isSMulRegular_completion`，在 $(p)$-进完备化上乘 $p$ 仍是单射。完备化的进完备性由 `isAdicComplete` 给出。两项一起构成 L31 的数据。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineTests.lean&view=source&end=54#L53)
