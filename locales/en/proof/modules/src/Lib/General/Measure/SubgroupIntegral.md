# Quotient measures for subgroups and integrals over cosets

A weight of mass one on each orbit lets the original measure compute quotient integrals. In additive groups, translation invariance also gives character orthogonality and a sum over finitely many cosets.

### L21 Subgroup.Cocpt

A subgroup $N\subseteq G$ is cocompact if there is a compact set $C\subseteq G$ such that every $g\in G$ has a left translate by some $\gamma\in N$ in $C$. Equivalently, $C$ meets every orbit of the left action of $N$. [Lean source · cocompactness by a compact set of representatives](/?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean&view=source&end=21#L19)

### L25 Subgroup.FixesLeft

Left invariance of $F$ under $N$ means $F(\gamma g)=F(g)$ for every $\gamma\in N$ and $g\in G$. [Lean source · invariance under the left action](/?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean&view=source&end=25#L23)

### L28 IsCutoff

Let $H$ act on $X$ and let $\nu$ be a measure on $H$. A measurable function $\beta:X\to[0,\infty]$ is a cutoff if $\int_H\beta(hx)\,d\nu(h)=1$ for every $x$, using the nonnegative integral. [Lean source · normalization on every orbit](/?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean&view=source&end=28#L27)

### L32 orbitMeasure

Choose a normalized cutoff $\beta$ and use $\beta$ as a density for the original measure $\mu$. This defines the orbit measure $\beta\mu$. For a function constant on orbits it is used to compute the quotient integral. [Lean source · weighting the original measure by the chosen cutoff](/?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean&view=source&end=33#L30)

### L37 HasCutoff

This condition asserts existence of a measurable cutoff, allowing a valid cutoff to be chosen in the subsequent constructions. [Lean source · the existence hypothesis for cutoffs](/?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean&view=source&end=38#L35)

### L40 Multiplicative action of the subgroup on the group

View $n\in N$ as an element of $G$ and act on $G$ by $g\mapsto ng$. The inclusion respects multiplication and the identity, so the action axioms hold. Lean inherits the subgroup action. [Lean source · the inherited multiplicative action](/?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean&view=source#L40)

### L42 Left multiplication by a subgroup element

The scalar action by a subgroup element is left multiplication by the underlying group element. Thus for the action of $N$ on $G$, the element $n\cdot g$ is $ng$. [Lean source · inherited scalar action by left multiplication](/?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean&view=source#L42)

### L46 Subgroup.qms

In the orbit measure take $H=N$ and let $\nu$ be counting measure. Normalization becomes $\sum_{n\in N}\beta(ng)=1$, giving the measure used to compute integrals over $N\backslash G$. [Lean source · the orbit measure for counting measure](/?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean&view=source&end=47#L44)

### L53 setIntegral_add_mem

If $m\in M$, additive translation $x\mapsto m+x$ maps $M$ bijectively to itself and preserves the measure of the full group. The change of variables on $M$ gives $\int_MF(m+x)\,d\nu(x)=\int_M F(x)\,d\nu(x)$. [Lean source · translation preserves the measure and the subgroup](/?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean&view=source&end=55#L53)

### L60 setIntegral_char

Let $M$ be open, let $\nu$ be a translation-invariant Borel measure, and suppose $\chi(x+y)=\chi(x)\chi(y)$. If $\chi$ is constantly one on $M$, the integral is the real-valued measure $\nu(M)$, read as zero for infinite measure under Lean's integral convention. Otherwise choose $m\in M$ with $\chi(m)\ne1$. Translation on the subgroup gives $I=\int_M\chi$ equal to $\int_M\chi(m+x)=\chi(m)I$. As $\chi(m)-1\ne0$, this forces $I=0$. [Translation invariance of the integral over the subgroup](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean#l53-setintegral_add_mem) · [Lean source · comparing the two integrals by translation](/?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean&view=source&end=63#L57)

### L65 setIntegral_eq_finsum

In a Hausdorff topological additive group let $M$ be compact and $L$ open. Suppose $F$ takes values in a real Banach space and is constant on every coset of $L\cap M$ in $M$. The quotient $M/(L\cap M)$ is compact and discrete, hence finite. Choose a representative $q$ for each coset. The integrand has value $F(q)$ on that coset and its measure is $\nu(L\cap M)$ by translation invariance. Adding the finitely many integrals gives

$$
\int_M F\,d\nu=\nu_{\mathbb R}(L\cap M)\cdot\sum_{q\in M/(L\cap M)}F(q).
$$

Here $\nu_{\mathbb R}$ is the real-valued measure and multiplication is real scalar multiplication. Each coset is a measurable subset of $M$. Since $\nu$ is finite on compact sets, each constant term is integrable. [Lean source · decomposing into cosets and translating to $L\cap M$](/?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean&view=source&end=75#L65)
