# The real-place Bessel system used in the filling argument

Write $o=\varrho$, $n=o+1$, $k=\dim X_0$, and $r=k+2o+1$. Let $I$ be the finite coordinate set of the Bessel vectors, $\deg$ the formal degree, $b$ the scale, and $f$ the natural number parameter controlling the cutoff error. The formulas below specify the cutoff, mean-square, and band-limit conditions. [Construction of the cutoff and the Schur bounds for derivatives](/proof/notes?file=src%2FNew%2FRealPlace%2FBesselCut.lean)

### L18 Shape.openCellConst

Let $V_j=\prod_{i=0}^{j-1}2\pi^{i+1}/i!$ be the compact unitary volume constant. Define the normalization constant for the open cell by

$$
c_G=\frac{V_k}{V_r}\frac{2\pi^k}{(k-1)!}.
$$

The last factor is the surface area of the unit sphere in $\mathbb C^k$, which is also $V_k/V_{k-1}$. [Compact unitary volume and sphere density](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l39-spheredensity "Starts at the first subsection for these definitions or lemmas") · [Lean source · The open-cell normalization constant](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=18#L16)

### L20 Shape.openCellConst_pos

Since $k\ge1$ and $\pi>0$, the sphere has positive area. The volume constants $V_k,V_r$ are finite products of positive factors, so $c_G>0$. [Lean source · Positivity of the volume and sphere density](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source#L20)

### L24 Shape.bandConst

The band-limit estimate uses the normalization $\Theta=\pi^{(2o+1)k}V_k/V_r$. [Lean source · Definition of the band-limit constant](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=24#L22)

### L29 besselSize

Let $\mathcal S$ be the Bessel subgroup. Define $s(y)=\inf_{h\in\mathcal S}(\|hy\|+1)$, using the matrix operator norm. This measures the size of $y$ through its left orbit. [Lean source · Infimum of the norm along the left orbit](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=29#L28) · [Invariance of size under left Bessel translations](/proof/notes?file=src%2FNew%2FRealPlace%2FFrameNorm.lean#l44-besselsize_bessels_mul)

### L33 InCut

The cutoff region consists of the points $y$ with $s(y)\le b^{6n+2}$. The cut vector vanishes outside this region. [Lean source · Radius of the cutoff region](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=33#L31)

### L36 frameBox

For a given $\rho$, the frame box requires each frame vector $f_a$ after application of $y^{-1}$ to satisfy $\|y^{-1}f_a\|\le\rho$. Use the Euclidean norm of each individual vector. [Lean source · Bounding the norms of the moved frame vectors](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=36#L35)

### L40 gramDiscReal

Let $Z$ be an order-$n$ frame Gram matrix, and $D_o(Z)$ its leading principal minor of order $o$. The real discriminant is $\mathfrak g(Z)=|\det Z|^2-|D_o(Z)|^2$. It is positive in the open cell. [Lean source · The frame discriminant with splitting parameter one](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=40#L38) · [Characterization of the open cell by a positive discriminant](/proof/notes?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean#l60-mem_opencell_iff)

### L44 cellMass

For a group element $y$ of frame Gram discriminant $\mathfrak g$, let $\rho$ be the frame scale and $d_0$ the supplied scale factor. In the open cell, where $\mathfrak g>0$, the coefficient used in the mass estimate is

$$
\left(\frac{\rho^{9n}}{\mathfrak g}\right)^{10^5 n^4}
\frac{d_0^2}{\deg\,c_G\,(\mathfrak g/2)^{k-1}}.
$$

The first factor records the loss in controlling the section near a vanishing discriminant. The second incorporates the formal degree, the cell measure constant, and the squared scale. [Lean source · Formula for the cell mass bound](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=45#L42) · [The open-cell mean-square estimate from the section and support](/proof/notes?file=src%2FNew%2FRealPlace%2FOpenCellBound.lean)

### L49 besselCorrelation

For a vector-valued function $W$ on the group and a measure $\mu$, the correlation tensor has value at the coordinate $(i,j)$ given by

$$
\mathcal J_W(\gamma)_{ij}
=\int W_i(y)\overline{W_j(\gamma^{-1}y)}\,d\mu(y).
$$

This is the integral of the outer product of the two Bessel vectors, with conjugation in the second factor. [Lean source · Definition of the correlation tensor in paired coordinates](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=50#L47)

### L54 SchurLe

A Schur bound with constant $D$ means that for every integrable scalar weight $\phi$,

$$
\int^-\left\|\int_{G_1}\phi(y)W(\gamma y)\,dy\right\|^2
\,d\nu(\gamma)\le D\int_{G_1}^-|\phi(y)|^2\,dy ,
$$

Here $\nu$ is the measure used after quotienting by the unipotent subgroup. For left $\mathcal U$-invariant functions, it gives integration over $\mathcal U\backslash G_1$. [Definition of the Bessel quotient measure](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean#l244-besselquotmeasure) · [Lean source · Schur bound for the weighted integral](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=55#L52)

### L59 HasSchurBound

There must be continuous Bessel vectors $W_w$ indexed by words $w$ of matrix indices, with $W_\varnothing=W$. For a curve satisfying $\gamma'(t)=\gamma(t)X$, require

$$
\frac{d}{dt}W_w(\gamma(t))
=\sum_{a,b}X_{ab} W_{(a,b)w}(\gamma(t)).
$$

For $|w|\le2n^2$, require the preceding Schur inequality for $W_w$ with constant $B^{2|w|}D$. [Lean source · Empty word, curve derivatives, and Schur bounds up to the required order](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=62#L57)

### L67 normCorrelation

For a sequence of nonzero complex coordinates $p=(p_0,p_1,\ldots)$, let $w_o(p)$ be the corresponding Weyl element. Define the normalized correlation vector by multiplying $\mathcal J_W(w_o(p)y)$ by

$$
\frac{\sqrt{c_G}\bigl(\sqrt{|p_o|^2-1}\bigr)^{k-1}}{|I|}
\prod_{a<o}|p_a|^{k+1+2(o-a-1)} .
$$

The correlation tensor uses Haar measure. The scalar factor accounts for the cell normalization and the coordinate powers. [Lean source · Translation by the Weyl element and multiplication by the weight](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=69#L64)

### L74 HasBandLimits

For the cut vector $W$, the band-limit condition requires the forms $J_i(p,q)$ to be a sieve system over the complex numbers, with the standard additive character and the coordinate inversion map. The bottom bound for every pair $(p,q)$ is $|J_0(p,q)|\le(1+b^{-10})/\deg$. Use $\ell_m(t)=t^m\min(1,t)^6$ for the damped power. The head weight at level $i$ is $\Lambda_i(p)=\prod_{j<i}\ell_{n^6}(|p_0\cdots p_j|^{-1})$, and the frequency factor is $\Theta b^{2000n^9}\ell_{k-n^7}(|\xi|^{-1})$, where the subtraction in the subscript is in the natural numbers. If the last entry of the frame Gram matrix of a single $\sigma\in U(X_0\oplus\mathbb C z)$ equals the final coordinate of both $p$ and $q$, the top form $J_n(p,q)$ is the inner product of the normalized correlation vectors for $p,q$, both evaluated at $y=\sigma$. [Recursion, positivity, and off-diagonal bounds in a sieve system](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l81-sievesystem) · [Lean source · Frequency weight and top-level Gram inner product](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=77#L71)

### L80 Side

The two values distinguish the full Bessel function and the cut function. [Lean source · Full and cut values](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=80#L79)

### L85 IsCutPair

Let $F,V$ be the full and cut continuous Bessel functions, respectively. Require $F$ to be integrable with respect to $\nu$ and

$$
\|F\|_{L^2(\nu)}^2=|I|,\qquad
\|V\|_{L^2(\nu)}^2\le |I|,\qquad
\|V-F\|_{L^2(\nu)}^2\le b^{-10r^2}|I|.
$$

Each point where $V$ is nonzero must belong to the cutoff region. Also require a measurable left $\mathcal U$-invariant majorant $A(y)$ and a finite measure $m$. If the two functions coincide at $y$, their norms are bounded by $A(y)$. If $V(y)\ne F(y)$, require the bound for each norm after multiplication by $b^{3r^3 f}$. Let $O_y=\{g:s(yg)\le b^{6n+2}\}$ and require

$$
A(y)\le m(O_y),\qquad
m(G_1)\int^- A\,d\nu\le b^{2r^3}|I|.
$$

These conditions turn pointwise decay into a bound that can be integrated uniformly. [Lean source · Squared norms, support, and common majorant of a cutoff pair](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=96#L82)

### L102 BesselSystem

The system consists of a nonempty finite coordinate set $I$, a full and a cut function, a positive formal degree $\deg$, and a unitary representation of the compact unitary subgroup. The commutant of the representation must consist of scalar matrices, and the two functions must form a cutoff pair. For every $P\ge b^5$ the full function satisfies the Schur bounds for derivatives with base constant $D=|I|/\deg$ and growth factor $P^{2|w|}$. Require also $8r\le b$ and a band-limit sieve system for the cut function. [Conditions for a cutoff pair](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l85-iscutpair) · [Schur bounds at each derivative order](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l59-hasschurbound) · [Band-limit conditions](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l74-hasbandlimits) · [Lean source · All fields of a real-place Bessel system](/?file=src%2FNew%2FFilling%2FBesselSystem.lean&view=source&end=109#L100)
