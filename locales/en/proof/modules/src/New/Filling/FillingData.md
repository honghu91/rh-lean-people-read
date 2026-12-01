# Constructing archimedean Bessel systems from the arithmetic data

The global scales, split primes, and positive-definite column type supply the filling data. At each archimedean place we need a full Bessel function and a cut version with the specified column type, formal degree, Schur bound, and bandwidth control. [Conditions on the Bessel system](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l102-besselsystem) · [Fields of the filling data](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l22-filling)

The congruence condition on the initial column level can be read directly from the designated column of the lattice basis. [Proof · Equivalence of the row congruence and full lattice stabilization](/proof/notes?file=src%2FNew%2FFilling%2FLatticeChart.lean#l57-inclhfin_mem_latstabilizer)

Normalize the full archimedean function using its peak. The cutoff preserves the Bessel transformation law, and extra decay of the matrix coefficient controls the squared error. [Proof · Full function, cutoff, and error](/proof/notes?file=src%2FNew%2FRealPlace%2FBesselCut.lean#l72-haspeakatexists_cut_iscutpair)

## Determinant expansions and the archimedean frame

### L26 Data.stdClassSum_carrierXi_eq_lineMultiplier

Let $D_{\rm row}$ be the product of determinants formed from the given stacked rows. The coordinate identity gives $\mathrm{inFirstCols}(D_{\rm row})=\mathrm{toPoly}(Q)$, where $Q_l$ is entry $l$ of $\mathrm{linePolyCoords}$. By definition, $\mathrm{toPoly}$ sums each coefficient $Q_l$ times the polynomial of the $l$th Weyl basis vector. Use $f$ for the first set of column variables and $g$ for the second set within the coefficients, substituting both into the target polynomial ring. This is an algebra homomorphism that preserves the finite sums and coefficient products, giving

$$
D_{\rm row}(f,g)=\sum_l \mathrm{letterPoly}_l(f)\,Q_l(g).
$$

The substitution still preserves the identity when the images of $f,g$ overlap. [Weyl coordinate identity for the determinant product](/proof/notes?file=src%2FNew%2FRows%2FLineCoordinates.lean#l240-datatopoly_linepolycoords) · [Lean source · Rename both sets of column variables](/?file=src%2FNew%2FFilling%2FFillingData.lean&view=source&end=36#L26)

### L42 Data.card_X₀

The dimension of $X_j$ at stage $j$ is $k+j(t+1)$. Taking $j=0$ gives $\dim X_0=k$, so there are $k$ basis indices at stage zero. [Lean source · Specialize the dimension formula at stage zero](/?file=src%2FNew%2FFilling%2FFillingData.lean&view=source#L42)

### L45 Data.unitarySignFrameY

Each hyperbolic block of the standard archimedean form has eigenvalues $1,-1$, with orthonormal eigenvectors $(e_a+e_a^*)/\sqrt2$ and $(e_a-e_a^*)/\sqrt2$. The middle block has value $1$ on $X_0$ and $-1$ on $z$. The sign counts in the data match these positive and negative directions, so reorder the basis by $\mathrm{signsY}$. The change of basis is unitary for the usual positive-definite inner product, and it diagonalizes the archimedean Hermitian Gram matrix with the required signs. [Lean source · Count the signs and construct the frame](/?file=src%2FNew%2FFilling%2FFillingData.lean&view=source&end=49#L44)

## Construct and truncate the archimedean function

### L56 Data.exists_besselSystem

Fix an archimedean place $v$. Set $l=\mathrm{paramW}(v)$ and column weight $w=\kappa(v)$. Let $r$ be the full rank, $k$ the middle positive-definite column rank, and $A=3a$ the parameter bound. The lattice weight estimates give $|l_i|\le A$ and gaps $r^7$ for $l$. For the column type, use the one-row Schur module and its Harish–Chandra parameter $u$ on the compact group $U(k)$. Its lowest type has a single nonzero weight coordinate $w$, and each parameter at index $i$ is bounded by $A$. The formal degree $d=\deg(l)>0$ is the product of Weyl differences divided by a factorial product by Harish–Chandra's formula. [Lean source · The two parameters, lowest type, and formal degree](/?file=src%2FNew%2FFilling%2FFillingData.lean&view=source&end=74#L58) · [Harish–Chandra formal-degree formula](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean#l265-orbitalharish_chandra_degree_and_orbital)

Write the positive-definite Weyl Gram matrix as $C^*C$. Schur matrices preserve it, so the change to orthonormal coordinates by $C$ gives a continuous unitary representation. The highest-weight vector in these coordinates has matrix coefficient equal to the discrete-series coefficient for the compact parameter $u$. Both are the weighted product of principal minors prescribed by the lowest type. Irreducibility also passes through the change of basis, since an operator commuting with the unitary representation conjugates back to one commuting with every Schur matrix and hence is scalar. [Lean source · Orthogonal coordinates, the principal-minor coefficient formula, and irreducibility](/?file=src%2FNew%2FFilling%2FFillingData.lean&view=source&end=100#L78)

The steep parameters at stage zero allow the two-factor lemma to give a point $x_0$ with $\mathrm{besselSize}(x_0)\le b^{5(\varrho+1)}$. The Laplace estimate on the Bessel graph group with $\beta=b^3$ compares the measure with the phase integral by factor $\beta^{20(r+k)^2}=b^{60(r+k)^2}$. Its hypotheses follow from the gaps and common bound for the two parameters. In particular $10^{30}((r+k)^2\log(b^3))^3\le r^7$ follows from $k\le r$, $r\ge x^5$, $\log b\le x^{1/100}$, and $\log x\ge100$. The second component is unitary with operator norm $1$, and the first projection is proper. The matrix coefficient identity then gives a Bessel function with peak-bound exponent $8r^2+1+60(r+k)^2$. [A two-factor point from steep parameters](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean#l108-issteepexists_istwofactor_besselpairhom) · [Laplace main-term estimate](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean#l134-istwofactorlaplace_method) · [Construct a Bessel function from a peak bound](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean#l185-exists_isbesselfunction) · [Lean source · Insert the chosen frames and scales](/?file=src%2FNew%2FFilling%2FFillingData.lean&view=source&end=93#L69)

Apply the cutoff lemma to obtain the full $F$ and truncated $F_{\rm cut}$ satisfying $\mathrm{IsCutPair}$, with $F$ fixed by convolution with the discrete-series kernel. Adding $99r^2$ to the peak exponent gives at most $347r^2+1\le r^3$. The bounds $r\ge x^5$ and $f\le x^{12}$ yield $3r^3 f\le r^7$. The remaining scale conditions $b\ge2000$ and $r+A+1\le b^4$ follow from $B=\log b\ge10^{12}\log x$ and $a\le2xb$. The squared integral of the full function is normalized to the coordinate count $|I|$. For the convolution-fixed $F$, the Schur lemma gives constant $d^{-1}|I|$ at scales at least $b^5$, since $(r+1)^4(A+r+1+2(\varrho+1)^2)\le b^5$. Indeed $A\le b^2$, and $r+1$ and $2(\varrho+1)^2$ are both at most $b^{1/8}$, which gives the inequality directly. [Normalization and cutoff](/proof/notes?file=src%2FNew%2FRealPlace%2FBesselCut.lean#l72-haspeakatexists_cut_iscutpair) · [Schur bound for a convolution-fixed function](/proof/notes?file=src%2FNew%2FRealPlace%2FBesselCut.lean#l27-isbesselfunctionhasschurbound_of_convolve_eq) · [Lean source · Construct the cut pair and compute the Schur constant](/?file=src%2FNew%2FFilling%2FFillingData.lean&view=source&end=101#L94)

Check the numerical hypotheses of the bandwidth lemma. Put $h=r-k=2\varrho+1$ and $P_l=\prod_{l_i>l_j}\bigl((l_i-l_j)/2\bigr)$. The volume formula for the compact unitary group gives

$$
d\,\mathrm{bandConst}
=\frac{P_l}{2^h\pi^{h(h+1)/2}\prod_{i=0}^{k-1}i!}.
$$

Each difference factor is at most $A\le b^3$, there are at most $r^2$ factors, and the denominator is at least $1$. Hence $d\,\mathrm{bandConst}\le b^{4r^2}$. Use archimedean scale $\rho=b^{6(\varrho+1)+2}$ and $s=k-3(\varrho+1)-2$. The required rank lower bound follows from $k\ge1000(2\varrho+2)^9$ and $\varrho\ge10^8$. Thus the bandwidth lemma applies. The orthonormal change of coordinates and its inverse give the local Weyl coordinate isomorphism, and convolution fixedness applied coordinatewise gives the kernel integral identity. Together with the formal degree, cut pair, and irreducibility, this gives the Bessel system. [Bandwidth conditions](/proof/notes?file=src%2FNew%2FRealPlace%2FBandLimits.lean#l43-hasbandlimits_of_iscutbessel) · [Archimedean numerical hypotheses](/proof/notes?file=src%2FNew%2FRealPlace%2FComplexGauge.lean#l18-realplacesizes) · [Lean source · Bandwidth, equivariant coordinates, and kernel fixedness](/?file=src%2FNew%2FFilling%2FFillingData.lean&view=source&end=118#L100)

[Lean source](/?file=src%2FNew%2FFilling%2FFillingData.lean&view=source&end=118#L56)

## Assemble the local objects into filling data

### L122 Data.instLbHPowRealNatOfNatϱHMulLb

Since $m=2(\varrho+1)\ge x^{1/2}$ and $\log x\ge100$, one has $\varrho\ge x^{1/2}/3$. Hence

$$
\log(2^\varrho)=\varrho\log2\ge x^{1/2}/6\ge10\log b,
$$

The last inequality uses $\log b\le x^{1/100}$. Exponentiation gives $b^{10}\le2^\varrho$. [Lean source · Compare $2^\varrho$ and $b^{10}$ on the logarithmic scale](/?file=src%2FNew%2FFilling%2FFillingData.lean&view=source&end=123#L122)

### L127 Data.filling

Use the selected $N$ and $\pi$, with $\pi\bar\pi=N$. At each place where $\pi$ is a nonunit, the place lies above $N$ and its conjugate has unit component. The element $\pi$ is integral everywhere. The auxiliary primes $g_0,g_1$ come from the original data and lie in $[b^{10},b^{11}]$, distinct from $N$. For each prime take its $f$ chosen places. They are disjoint from their conjugates and together with them cover all places over that prime. Choose $\varpi$ as the purely imaginary generator of the different, the initial column level with trivial stabilizers, and the constructed Bessel system at each archimedean place. [Proof · The split-level prime and places](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l157-datalog_n_mem_window) · [Lean source · Supply the primes, different generator, and Bessel systems](/?file=src%2FNew%2FFilling%2FFillingData.lean&view=source&end=140#L125)

For the divisibility criterion for $g=g_0g_1$, each $g_i$ splits completely and is unramified in $E$. Thus $g_i$ divides an integral adele $a$ if and only if $a$ reduces to zero at every $w\mid g_i$. Checking $a$ and $\bar a$ at the chosen places covers all places. Since the primes are coprime, their individual divisibilities are equivalent to divisibility by their product. [Proof · The chosen and conjugate places partition both sets above the primes](/proof/notes?file=src%2FNew%2FData%2FChosenPlaceLevels.lean#l46-dataischosen_star_iff) · [Lean source · Two reductions characterize divisibility by the product](/?file=src%2FNew%2FFilling%2FFillingData.lean&view=source&end=138#L131)

Check the remaining ranks and scales. Put $n=\varrho+1=m/2$. The bounds $x^{1/2}\le m\le2x^{1/2}$, $x^5/e^2\le k\le r\le3x^5$, and $x^{11}\le f\le x^{12}$ give $k\le f$, $\varrho\ge10^5$, and $1000m^9\le k$. The latter two imply $10^{10}n^4\le n^6$ and $3n^6+12\le n^7\le k$. From $2^\varrho\ge b^{10}$, one has $2^{-\varrho}\le b^{-6}$ and $n[E:\mathbb Q]=2nf\le2^{2\varrho}$. The bound $d_E\le x^{12}$ gives $(200fk d_E)^{1000}\le (600 x^{29})^{1000}\le b$, yielding $f\le b/1000$ and $k,d_E,n\le b$. Also $b\ge1000$, $b^{19}\le g\le b^{23}$, and $N\ge5$. This verifies the remaining numerical fields. [Proof · Rank and archimedean scale bounds](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l143-k-的界) · [Other numerical conditions](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l22-filling) · [Lean source · Verify the numerical fields of the filling data](/?file=src%2FNew%2FFilling%2FFillingData.lean&view=source&end=140#L139)

### L144 Data.columnLevel_zero_eq_comap

The embedding $\mathrm{inclHFin}$ sends a unitary matrix on $X_0$ to the full space in lattice coordinates. Its image stabilizes the full lattice exactly when the matrix preserves the original standard lattice and the designated last row reduces to the identity row modulo $\pi$. Membership in the full principal congruence level also requires identity reduction at the chosen auxiliary places. At these places $\pi$ is a unit. Entrywise change of basis identifies this extra condition with the same reduction condition on $X_0$. These are the defining conditions of the initial column level, which is therefore the preimage of the full principal level. [Lattice stabilization and reduction under the embedding](/proof/notes?file=src%2FNew%2FFilling%2FLatticeChart.lean#l57-inclhfin_mem_latstabilizer "Starts at the first subsection for these definitions or lemmas") · [Lean source · Compare the two level definitions](/?file=src%2FNew%2FFilling%2FFillingData.lean&view=source&end=149#L142)
