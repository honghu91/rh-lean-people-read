# Finite coset sums and denominators for Bessel periods

In the finite adelic group, let $S$ act on the coset space, let $A$ be the compact open subgroup used for truncation, and let $J$ be the level of the integrand. For a finite set $T\subset G_f/J$, let $\nu(t)$ count the cosets in $S/(S\cap A)$ represented by $r\in S$ satisfying $r^{-1}t\in T$. When $T$ is stable under $S\cap A$, the reciprocal weights $1/\nu(t)$ normalize the covering multiplicities. [Definition of the covering multiplicity](#l17-covermultiplicity)

## Compact truncation and covering multiplicities

### L17 coverMultiplicity

For a coset point $t$, take all $r\in S$ satisfying $r^{-1}t\in T$ and count their image in $S/(S\cap A)$. Each image coset is counted once. The natural-number cardinality is zero if the image is infinite. [Lean source · Passing to the quotient before counting](/?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean&view=source&end=17#L15)

### L19 coverMultiplicity_smul

For $p\in S$, the condition $r^{-1}(pt)\in T$ is equivalent to $(p^{-1}r)^{-1}t\in T$. Left multiplication by $p^{-1}$ induces a bijection on $S/(S\cap A)$ and preserves the cardinality of the counted set, giving $\nu(pt)=\nu(t)$. [Lean source · Reindexing by $p^{-1}$](/?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean&view=source&end=21#L19)

### L26 exists_cut_coverMultiplicity_dvd

Let $J\le A\le B$ with $J,A$ compact open. Let $D_0\subset B$ be compact and suppose that every relevant point $x$ has an $S$-orbit meeting $D_0$. From the image of $D_0$ in $G_f/J$, select a set $C$ with one representative of each $S$-orbit that meets that image. Set $T=(S\cap A)C$. This is stable under $S\cap A$ and its representatives lie in $B$. The set is finite because it lies in the image of the compact set $A D_0$ in the discrete quotient $G_f/J$. [Lean source · Choosing orbit representatives and applying compactness](/?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean&view=source&end=37#L23)

For $t\in T$ or the image of a relevant point, invariance along the $S$-orbit lets us compute the multiplicity at the representative $t_0=xJ\in C$ with $x\in D_0$. Put $U=\operatorname{Stab}_S(t_0)=S\cap xJx^{-1}$ and $L=S\cap A$. On this orbit the truncation $T$ is exactly $Lt_0$. Thus $r^{-1}t_0\in T$ is equivalent to $r\in UL$. The image of this set in $S/L$ has cardinality $[U:U\cap L]$. The index is finite since $U\subseteq xAx^{-1}$ and intersecting the compact subgroup $xAx^{-1}$ with the open subgroup $A$ gives a finite-index subgroup of the compact group. [Lean source · Computing the multiplicity as a relative index](/?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean&view=source&end=47#L38)

For $x\in D_0$, assume there is an $n$ such that $(x u x^{-1})^{q^n}\in A$ for every $u\in J$. Each $z\in U$ and each of its conjugates within $U$ therefore has its $q^n$th power in $U\cap L$. Hence $z^{q^n}$ lies in the normal core $H$ of $U\cap L$ in $U$, the intersection of its conjugates in $U$. This has finite index because $H$ is the kernel of the $U$-action on $U/(U\cap L)$. If $q\ne0$, the order of every element of $U/H$ divides $q^n$. By Cauchy's theorem each prime factor of the group order divides $q$, and therefore $\lvert U/H\rvert$ divides some power of $q$. Since $[U:U\cap L]\mid\lvert U/H\rvert$, we get $\nu(t)\mid q^j$. If $q=0$, the finite multiplicity divides $q^1=0$. [Lean source · Passing to the finite quotient by the normal core](/?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean&view=source&end=51#L44)

[Lean source](/?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean&view=source&end=51#L26)

### L55 measure_union_cosets

Let $J$ be measurable, $\mu$ left invariant, and $T$ a finite nonempty set of cosets. The cosets $tJ$ are disjoint, each of measure $\mu(J)$. Finite additivity gives

$$
\mu\!\left(\bigcup_{tJ\in T}tJ\right)=|T|\mu(J).
$$

[Lean source · Summing the single-coset measures](/?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean&view=source&end=59#L53)

## Replacing the Bessel integral by a finite truncation

### L67 Grading.exists_integral_eq_sum_over_cut

Let $Y$ be the graded unitary space, $\mathcal B$ its Bessel group, and $S=\mathcal B_f$. Normalize Haar measure on $S$ so $L=S\cap A$ has measure $1$. On $G_f/J$ put $\psi(t)=\mathbf 1_T(t)/\nu(t)$, extended by zero off $T$. At a point $t$ with $\nu(t)>0$, the elements $r$ satisfying $r^{-1}t\in T$ form exactly $\nu(t)$ left cosets of $L$. Whole cosets occur since $T$ is stable under $L$. The multiplicity is constant along the $S$-orbit, so the weight on each coset is $1/\nu(t)$. Consequently

$$
\int_S\psi(r^{-1}t)\,dr=1.
$$

The hypothesis requires the integrand to vanish wherever $\nu(t)=0$. [Lean source · Integrating the truncation weight on the finite group](/?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean&view=source&end=107#L97)

Choose a cutoff $\beta$ for the action of the full Bessel group. Integrate it over $S$ to obtain the archimedean weight $\alpha$, depending only on $A$ and $Y$. The finite weight has orbit integral one on the support of the original integrand $F$. Thus $\alpha(g_\infty)\psi(g_f)$ is a cutoff for integration in stages. Integrate first along Bessel orbits and then over the remaining archimedean parameters and finite cosets. When $t_f\in T$, the hypothesis gives the inner Bessel integral as

$$
[\mathrm K_f:J]\,a(t_\infty)b(t_f).
$$

The normalized finite Haar measure gives each $J$ coset mass $[\mathrm K_f:J]^{-1}$, canceling the index factor. The outer integral then factors as the archimedean integral $\kappa=\int a\,\alpha$ times the finite sum, giving

$$
\int F=\kappa\sum_{t\in T}\frac{b(t)}{\nu(t)} .
$$

Thus $\kappa$ is independent of $J,T,b$. [Cutoffs for a proper action](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l43-hascutoff_of_proper) · [Integration in stages on quotient spaces](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean#l41-integral_quotmeasure_stages) · [Lean source · The archimedean cutoff and integration in stages](/?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean&view=source&end=96#L61) · [Lean source · Factoring the integral using the covering identity](/?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean&view=source&end=107#L94)

[Lean source](/?file=src%2FNew%2FSeesaw%2FIntegralAsCosetSum.lean&view=source&end=107#L67)
