# Lattice covering radii and quotient measures for discrete groups

The lattice results compare Euclidean lattices, their duals, and covering radii. The measure results express summation along discrete-group orbits as integration and compare quotient measures with Haar measures. Write $\overline\mu$ for the orbit measure obtained from counting measure on $\Gamma$ and Haar measure $\mu$ on $G$. For $\Gamma$-invariant functions it gives integration on $\Gamma\backslash G$. [Unfolding for a discrete group](#l92-integral_quotmeasure_tsum)

## Counting measure and unfolding

### L30 measurePreserving_count

A bijection $e:I\to H$ sends each Dirac mass $\delta_i$ to $\delta_{e(i)}$. Counting measure is the sum of these masses, and reindexing by the bijection gives counting measure on $H$. [Lean source · Pushing counting measure forward along a bijection](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=31#L30)

### L35 integral_count_eq_tsum

Integration against counting measure sums the Dirac integrals at each point, with each Dirac integral giving the value there. Thus the integral is $\sum_i f(i)$. If the complex-valued function is not integrable for counting measure, its family of values is not absolutely summable and hence not summable. The total integral and the total sum are both zero by their conventions. [Lean source · Expressing the counting integral as a sum](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=36#L35)

### L38 tsum_toReal_smul_of_tsum_eq_one

If the extended nonnegative real numbers $f_i$ sum to $1$, each is finite and the sum of the real values of the $f_i$ remains $1$. Factor out the fixed complex number $z$ to get $\sum_i f_i z=(\sum_i f_i)z=z$. [Lean source · Taking real values in the finite nonnegative total and factoring out the scalar](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=40#L38)

### L43 hasCutoff_of_proper

Suppose the action of $H$ on a countable union of compact sets $X$ is proper, and $\nu$ is right invariant and nonzero. Cover $X$ by compact sets $K_m$ and put $a_m(x)=\nu\{h:h x\in K_m\}$. These functions are measurable by measurability of integrals of sections. Properness of the action makes the preimage of each compact set under an orbit map compact, so $a_m(x)<\infty$. For every $x$ at least one $a_m(x)>0$ because the preimages cover $H$ and $\nu$ is nonzero. Choose the least such index $m(x)$. Right invariance makes each $a_m$ and hence $m(x)$ constant on the orbits. [Lean source · Selecting the first compact set with positive finite orbit measure](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=50#L42)

Define $\beta(x)=1_{K_{m(x)}}(x)/a_{m(x)}(x)$. The function is measurable by splitting into the measurable pieces for the countably many indices. On an orbit the index and denominator are fixed, and the orbit integral of the indicator is $a_{m(x)}(x)$. Thus $\int_H\beta(hx)\,d\nu(h)=1$, giving the cutoff. [Lean source · Normalizing the orbit integral of the indicator](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=54#L51)

[Lean source](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=54#L43)

### L56 Counting measure on a discrete group is Haar

Left translations are bijections and preserve counting measure. A nonempty open set in a discrete group contains a point and has positive counting measure. A compact set in a discrete space is finite and has finite counting measure. This gives the Haar measure conditions. [Lean source · Verifying the Haar conditions using finiteness on compact sets](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=57#L56)

### L61 cosetProdEquiv

Choose a representative $r_q$ for each coset $q\in G/N$. The inverse to $(q,u)\mapsto u r_q^{-1}$ is explicit. Given $g$, take $q=[g^{-1}]$. Then $r_q\in g^{-1}N$, so $u=g r_q\in N$ and $u r_q^{-1}=g$. Conversely, for the image of $(q,u)$ we have $g^{-1}=r_q u^{-1}$ in the same coset, so this procedure recovers $u$. [Lean source · Giving the bijection between the group and the product of cosets and subgroup](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=62#L59)

### L64 Subgroup restriction inherits the discrete topology

Take the subgroup of $N$ consisting of elements of $\Gamma$. It maps continuously and injectively to the discrete group $\Gamma$. Each singleton is the preimage of an open singleton in $\Gamma$, giving discreteness. [Lean source · Pulling back discreteness along a continuous injection](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=65#L64)

### L67 Discreteness of the intersection of subgroups

The intersection $\Gamma\cap N$ is a subset of the discrete subspace $\Gamma$ in the ambient group. It is discrete in the subspace topology. [Lean source · Inheriting the discrete subspace topology](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source#L67)

### L74 Countability of a discrete subgroup

Since $G$ is second countable, its subspace $\Gamma$ is second countable and therefore Lindelöf. The cover by open singletons has a countable subcover, so the discrete space $\Gamma$ is countable. [Lean source · Countability of a discrete Lindelöf space](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source#L74)

### L76 Second countability of a subspace

Intersect each element of a countable basis of the ambient space with the subspace. These intersections form a countable basis for the subspace. [Lean source · Passing second countability to a subspace](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=77#L76)

### L79 Local compactness of a closed subspace

At a point of the closed subspace, intersect an ambient compact neighborhood with the subspace. The intersection is compact and is a neighborhood in the subspace. Thus the closed subspace is locally compact. [Lean source · Inheriting local compactness from the ambient space](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=80#L79)

### L82 hasCutoff_count

The discrete subgroup $\Gamma$ is closed in the locally compact Hausdorff group. The map of its left action, $(\gamma,g)\mapsto(\gamma g,g)$, identifies $\Gamma\times G$ with the closed subset of $G\times G$ given by $xy^{-1}\in\Gamma$. Thus the action is proper. Counting measure is right invariant, nonzero, and finite on compact sets, so the cutoff construction for proper actions applies. [Lean source · Applying the cutoff construction to a discrete subgroup](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source#L82)

### L84 quotMeasure_bot

The trivial subgroup contains only the identity, so its counting measure is the Dirac mass there. The sum along an orbit has just the original function, hence the quotient integral equals the original integral for $\mu$. Thus the orbit measure is $\mu$. [Lean source · Evaluating the orbit product for the trivial subgroup](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=85#L84)

### L92 integral_quotMeasure_tsum

The unfolding theorem sends the product of counting measure and orbit measure to $\mu$ by $(\gamma,g)\mapsto\gamma g$. If $f$ is integrable for $\mu$, then $f(\gamma g)$ is integrable for this product measure. Integrate first in $\gamma$ by Fubini, using that the counting integral is $\sum_{\gamma\in\Gamma} f(\gamma g)$. It follows that the sum is integrable for the orbit measure and its integral is $\int_G f\,d\mu$. [Lean source · Unfolding with the orbit product measure and Fubini](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=95#L92)

## Dual lattices and covering radii

### L100 minkowski_pow_le_abs_det

In real dimension $m\ge1$, suppose every nonzero lattice vector has length at least $\rho>0$. Use the open cube $|x_i|<\rho/\sqrt m$ in orthonormal coordinates. Every vector in it has Euclidean length less than $\rho$. It is a centrally symmetric convex body of volume $(2\rho/\sqrt m)^m$. If the covolume $|\det B|$ were below $(\rho/\sqrt m)^m$, the cube would have volume above $2^m|\det B|$. Minkowski's convex body theorem would produce a nonzero lattice vector in the cube, contradicting the length bound. Therefore

$$
|\det B|\ge(\rho/\sqrt m)^m.
$$

[Lean source · Applying Minkowski's convex body theorem in orthonormal coordinates](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=108#L97)

### L112 weak_transference

Suppose each nonzero element of $\Lambda^*$ has length at least $\rho>0$. Assume for contradiction that $\Lambda$ has no nonzero vector of length strictly less than $2m/\rho$. This positive separation gives discreteness of $\Lambda$. The orthogonal complement of its span lies in $\Lambda^*$. If that complement contained a nonzero vector, scaling it to arbitrarily small positive length would contradict the dual lower bound. Hence $\Lambda$ is full rank and is a lattice. [Lean source · Obtaining a full-rank lattice from the two lower bounds on vector lengths](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=119#L110)

In orthonormal coordinates the lattice basis matrix and its dual basis matrix are inverse transposes, so the product of their covolumes is $1$. Apply Minkowski's lower bound to $\Lambda$ and $\Lambda^*$. Their covolume product is at least

$$
\left(\frac{2m}{\rho\sqrt m}\right)^m
\left(\frac{\rho}{\sqrt m}\right)^m=2^m>1.
$$

This contradiction gives the required nonzero short vector. [Lean source · Contradicting the dual determinant identity with the Minkowski bounds](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=127#L120)

[Lean source](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=127#L112)

### L135 weak_transference_covering_radius

Induct on dimension $m$. In dimension zero take the zero vector. If $m\ge1$, weak transference gives nonzero $b\in\Lambda$ with $\|b\|<2m/\rho$. Project $\Lambda$ orthogonally to $b^\perp$. For $y\in b^\perp$, integral pairings with the projected subgroup imply integral pairings with the original subgroup, since the projection differences are perpendicular to $y$. Thus the dual of the projected subgroup in $b^\perp$ has the same lower bound $\rho$ on nonzero lengths. By induction the projection of the given $u$ is within $(m-1)^2/\rho$ of the projection of some $x\in\Lambda$. [Lean source · Projecting to the orthogonal complement of a short vector and applying induction](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=143#L135)

Along $b$, round the coefficient of $u-x$ to the nearest integer, giving $k b$. The remaining error in that direction is at most $\|b\|/2<m/\rho$. Hence

$$
\|u-(x+k b)\|\le\frac{(m-1)^2+m}{\rho}\le\frac{m^2}{\rho}.
$$

Since $x+k b\in\Lambda$, this proves the covering-radius bound. [Lean source · Adjusting the remaining direction by an integer multiple of the short vector](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=145#L144)

[Lean source](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=145#L135)

## Quotient measures and right invariance

### L153 identDistrib_orbitMeasure_comp

Suppose $T$ and $\sigma$ preserve the respective measures and $T(hx)=\sigma(h)T(x)$. Let $\beta'$ be a target cutoff. Its pullback $\beta'\circ T$, whose integral on each source orbit is $1$ by pushing the orbit integral forward along $\sigma$. For any nonnegative measurable test function $\Phi(F)$ of an invariant function, quotient integration can be written as ambient integration with the corresponding cutoff. Since $T$ preserves measure,

$$
\int \beta'(T x)\Phi(F(Tx))\,d\mu(x)
=\int \beta'(y)\Phi(F(y))\,d\mu'(y).
$$

Thus $F\circ T$ and $F$ have the same distribution under their respective quotient measures. [Lean source · Compatibility of measure-preserving maps with orbit unfolding](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=160#L150)

### L168 identDistrib_orbitMeasure_mul_right

Use $T(x)=xg$ and take $\sigma$ to be the identity. Right invariance makes $T$ measure-preserving. Right multiplication commutes with the action, so $T$ is equivariant. By the preceding result, $F(xg)$ and $F(x)$ have the same distribution for the quotient measure. [Lean source · Applying the equivariant measure-preserving identity to right translation](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=171#L165)

### L173 The quotient measure is nonzero

If the quotient measure were zero, its product with counting measure would be zero. Unfolding pushes that product forward to Haar measure, forcing $\mu$ to be zero. Haar measure is nonzero, so the quotient measure is nonzero. [Lean source · Using measure preservation under orbit unfolding to prove nonvanishing](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=174#L173)

### L179 isMulRightInvariant_of_finite_covolume

Suppose $\overline\mu(\Gamma\backslash G)$ is finite. Right multiplication by $g$ pushes left Haar measure to $\Delta_g\mu$, with $\Delta_g>0$ the corresponding modular factor. Right multiplication commutes with the left $\Gamma$-action, so it scales the quotient measure by $\Delta_g$ as well. Compare the integrals of the constant function $1$ to obtain $\overline\mu(\Gamma\backslash G)=\Delta_g\overline\mu(\Gamma\backslash G)$. The total quotient measure is finite and positive, so $\Delta_g=1$. This holds for every $g$, giving right invariance of $\mu$. [Lean source · Canceling the finite positive measure of the quotient](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=183#L176)

### L185 Right Haar invariance for a compact group

For the trivial subgroup the quotient measure is $\mu$. When $G$ is compact the total Haar measure is finite. The finite-covolume lemma gives right invariance of $\mu$. [Lean source · Taking the trivial subgroup of a compact group](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=186#L185)

### L188 Inversion invariance of bi-invariant Haar measure

Inversion interchanges left and right translations. Thus if $\mu$ is bi-invariant, its inverse measure is again left Haar. By uniqueness of Haar measure it is a positive multiple of $\mu$. Applying inversion twice recovers $\mu$, so the square of the factor is $1$ and the factor is $1$. [Lean source · Comparing the Haar normalizations before and after inversion](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=190#L188)

### L197 isFiniteMeasure_quotMeasure_of_cocompact

Let the compact set $C$ meet every $\Gamma$-orbit. For each $g$ we have $\sum_{\gamma\in\Gamma}1_C(\gamma g)\ge1$. Integrate with the orbit measure and use unfolding to get $\overline\mu(\Gamma\backslash G)\le\mu(C)$. The right side is finite, proving that the quotient measure is finite. [Lean source · Bounding quotient volume by the volume of a compact set meeting all orbits](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=201#L194)

### L205 exists_eq_smul_haar

Let $\mu$ be bi-invariant Haar measure and $\nu$ be right invariant and a countable sum of finite measures. Choose a nonnegative function $\phi$ with $\int\phi\,d\mu=1$, for example by normalizing the indicator of a measurable set of positive finite Haar measure. For nonnegative measurable $f$, insert $\int \phi(yx^{-1})\,d\mu(x)=1$ into the integral for $\nu$. This identity follows from inversion and left invariance of $\mu$. Apply Tonelli and then use $y=zx$ in the $\nu$ integral for each $x$ to obtain

$$
\int f(y)\,d\nu(y)
=\int\!\!\int f(zx)\phi(z)\,d\mu(x)\,d\nu(z)
=\left(\int\phi\,d\nu\right)\int f\,d\mu .
$$

The last equality uses left invariance of $\mu$. For $f$ an indicator of a measurable set, this gives $\nu=d\,\mu$, where $d=\int\phi\,d\nu$ is allowed to be infinite. Lean obtains the equality by the corresponding change of variables for the orbit integral. [Lean source · Computing the Haar multiple using orbit integration and right translation](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean&view=source&end=208#L203)
