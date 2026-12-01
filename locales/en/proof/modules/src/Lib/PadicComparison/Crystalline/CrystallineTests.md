# Test algebras and quotient reduction for crystalline comparison

### L15 pdIdeal

Let $\mathfrak d(S)$ consist of those $x$ for which $n!\mid x^n$ holds for every $n$. If $x,y$ satisfy the condition, the term indexed by $i$ in the binomial expansion is divisible by $\binom ni i!(n-i)!=n!$. Hence $(x+y)^n$ is divisible by $n!$. Zero satisfies the condition, including $n=0$ when the divisor is $1$. For multiplication by arbitrary $s$, the identity $(sx)^n=s^nx^n$ preserves the condition. Thus this set is an ideal. [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineTests.lean&view=source&end=17#L15)

### L19 pdIdeal_le_comap

If $n!\mid x^n$, applying the ring homomorphism $f$ gives $n!\mid f(x)^n$ because $f$ preserves natural number casts and powers. Applying this argument for every $n$ gives the ideal inclusion. [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineTests.lean&view=source&end=20#L19)

### L24 pdQuotientMk

Take the usual quotient projection $S\to S/\mathfrak d(S)$ for the ideal $\mathfrak d(S)$. [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineTests.lean&view=source#L24)

### L28 pdQuotientMap

L19 ensures that $f$ maps $\mathfrak d(B)$ into $\mathfrak d(k)$. Thus $f$ descends through the two quotient projections to give $B/\mathfrak d(B)\to k/\mathfrak d(k)$. [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineTests.lean&view=source#L28)

### L31 IsCompleteTorsionFree

The structure requires multiplication by $p$ on the underlying ring to be injective and the ring to be complete for the $(p)$-adic topology. [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineTests.lean&view=source&end=32#L31)

### L36 CrysTest

Take the full subcategory of commutative $S$-algebras whose underlying rings satisfy L31. The morphisms are all the original $S$-algebra homomorphisms between these objects. [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineTests.lean&view=source#L36)

### L40 pdReduction

For a test $B$-algebra $A$ take the quotient ring $A/\mathfrak d(A)$ with structure map $k\xrightarrow{r}B/\mathfrak d(B)\to A/\mathfrak d(A)$. For a $B$-algebra homomorphism $f:A\to A'$, L28 supplies the quotient map. This respects the $k$-structure maps because $f$ preserves the image of $B$. On quotient representatives, identity maps descend to identity maps and descent commutes with composition, giving a functor. [The induced quotient map](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineTests.lean#l28-pdquotientmap) · [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineTests.lean&view=source&end=43#L40)

### L47 CrysTest.restrictScalars

Restrict scalars along $S\to B$ by forgetting the additional $B$-algebra structure. The underlying ring and its element $p$ are unchanged, so multiplication by $p$ remains injective and $(p)$-adic completeness still holds. The restriction of scalars therefore takes values in the stated full subcategory. [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineTests.lean&view=source&end=48#L47)

### L51 PadicCompletion

Complete with respect to the principal ideal $(p)$ by taking the inverse limit of the quotients of $B$ by its powers. [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineTests.lean&view=source#L51)

### L53 isCompleteTorsionFree_completion

Suppose multiplication by $p$ is injective on $B$. By `isSMulRegular_completion`, multiplication by $p$ remains injective on the $(p)$-adic completion. The theorem `isAdicComplete` gives adic completeness of the completion. Together these are the two fields of L31. [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineTests.lean&view=source&end=54#L53)
