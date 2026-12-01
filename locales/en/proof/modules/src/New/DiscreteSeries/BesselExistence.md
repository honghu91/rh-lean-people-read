# Constructing an archimedean Bessel function with a controlled peak

Write $G_1$ for the archimedean unitary group, $J_1$ for its Hermitian form matrix, $o=\varrho$, $n=o+1$, and $r$ for the full rank. Let $\mathcal U$ be the unipotent group and let $H=U(\kappa)$ act on the positive-definite complement $X_0$, with embedding $\iota$ into $G_1$. First construct a point where the phases cancel exactly. Then use an integral of discrete-series coefficients to construct a Bessel vector nonzero at that point. [Normalizing and truncating a Bessel function from its peak](/proof/notes?file=src%2FNew%2FRealPlace%2FBesselCut.lean#l72-haspeakatexists_cut_iscutpair)

The phase construction uses the leading coefficient identity for interpolation polynomials. [Lagrange weights at decreasing integer nodes](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean#l106-exists_lagrange_weights)

### L16 Frame

The frame $p$ is invertible and satisfies $p^*J_1p=\operatorname{diag}(\varepsilon)$. The matrix $p$ is also unitary for the Euclidean inner product. Thus conjugation $g\mapsto p^{-1}gp$ identifies $G_1$ with the isometry group of the diagonal form and preserves the matrix operator norm. [Lean source · The diagonalizing frame and Euclidean unitarity](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=17#L14)

### L21 Filling.IsBessel

The condition relates the Bessel system $B$ to parameter $\ell$ and compact-group weight $k_w$. The formal degree must be the Weyl dimension polynomial of $\ell$. An invertible change of basis must identify the transformation of the full function under $H$ with the Schur representation of weight $k_w$. Each coordinate of the full function must also be fixed by right integration against the discrete-series kernel. [Lean source · Degree, change of basis, and reproduction by the kernel](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=26#L19)

### L34 Shape.besselGraph

In $G_1\times H$ take

$$
S=\{(g,h):\iota(h)^{-1}g\in\mathcal U\}
=\{(\iota(h)u,h):u\in\mathcal U,\ h\in H\}.
$$

Since $\iota(H)$ normalizes $\mathcal U$, multiplying two such pairs leaves the first component written as a compact factor followed by a unipotent factor, with the compact factor corresponding to the second component. Inverses have the same property. Thus $S$ is a subgroup. [Lean source · Closure using normalization of the unipotent group by $H$](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=37#L32)

### L39 The Bessel graph is closed

The group $\mathcal U$ is defined by closed equations on matrix entries. The inverse image of $\mathcal U$ under the continuous map $(g,h)\mapsto\iota(h)^{-1}g$ is $S$, so $S$ is closed. [Lean source · Taking the inverse image of the matrix equations](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=40#L39)

### L45 Shape.besselGraphChart

The map $(u,h)\mapsto(\iota(h)u,h)$ has inverse $(g,h)\mapsto(\iota(h)^{-1}g,h)$. Both use continuous group operations and give a homeomorphism from $\mathcal U\times H$ onto $S$. [Lean source · The coordinate map and its continuous inverse](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=47#L44)

### L51 Shape.besselGraphMeasure

Use the chosen Haar measure on $\mathcal U$ and normalized measure on the compact group $H$. Push their product forward by the homeomorphism to obtain graph measure $\lambda$. [Lean source · Pushing product measure to the graph](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=51#L49)

### L53 Nonempty open subsets of the graph have positive measure

A nonempty open subset of the graph pulls back to a nonempty open set under the coordinate homeomorphism and contains a nonempty open rectangle in those coordinates. Haar measure on each factor is positive on nonempty open sets. The rectangle has positive product measure, so the graph measure of the original set is positive. [Lean source · Positivity under the homeomorphism](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=54#L53)

### L56 Shape.besselGraphMeasure_finiteOnCompacts

A compact subset of the graph pulls back to a compact subset of the product. Its two projections are compact. The measures of both projections are finite, so the product of the projections has finite measure and bounds the measure of the subset. [Lean source · Finiteness on compact subsets](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=57#L56)

### L59 Shape.besselGraphMeasure_isMulRightInvariant

In $(u,h)$ coordinates, right multiplication by $(\iota(h_0)u_0,h_0)$ becomes

$$
(u,h)\longmapsto
\bigl(\iota(h_0)^{-1}u\iota(h_0)u_0,\ hh_0\bigr).
$$

Conjugation by the compact factor preserves the Haar measure of the unipotent group. Right translations on the unipotent and compact groups preserve their respective measures. The coordinate transformation preserves product measure and pushes forward to right invariance of the graph measure. [Bessel conjugation preserves unipotent Haar measure](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean#l54-measurepreserving_conj_bessel) · [Lean source · The factors of right translation in graph coordinates](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=63#L59)

### L67 besselGraph_fst_mem_besselS

We have $g=\iota(h)u$ and $\iota(h)$ normalizes $\mathcal U$. Thus it can also be written $u'\iota(h)$ with $u'\in\mathcal U$, placing $g$ in the Bessel subgroup $\mathcal S$. [Lean source · Moving the compact factor to the right](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=68#L67)

### L73 lintegral_unfold_besselGraphMeasure

Let $f\ge0$ be measurable and let $\nu$ be the orbit quotient measure for $\mathcal U$. In graph coordinates, expand

$$
\int\!\int_S f(xgy)\,d\lambda(g,h)\,d\nu(y)
$$

Expand as an integral over $u,h,y$. Fix $h$ and combine the integrals in $u,y$ by the orbit integral formula to get $\int_{G_1} f(x\iota(h)z)\,dz$. Left Haar invariance gives $\int_{G_1} f(z)\,dz$. This is independent of $h$, and $H$ has measure one, so the outer integral also equals $\int_{G_1}f(z)\,dz$. [Orbit integral formula for nonnegative functions](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l91-lintegral_orbitmeasure_lintegral) · [Lean source · Unfolding in graph and orbit coordinates](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=77#L70)

### L83 besselGraph_trace_mul_sub_eq_zero

For $(g,h)\in S$, write $g-\iota(h)=\iota(h)(u-1)$. In blocks ordered by the frame levels, $u-1$ is strictly upper triangular and $\iota(h)$ preserves the levels. Thus $g-\iota(h)$ is strictly upper triangular by levels. If $M$ is upper triangular by levels, the product $M(g-\iota(h))$ has zero diagonal blocks. Consequently $\operatorname{tr}(Mg)=\operatorname{tr}(M\iota(h))$. [Lean source · The trace from the level conditions](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=87#L81)

### L91 besselPairHom

Put $\pi(g)=p^{-1}gp$. At the point $x$, send a graph element by the two-factor map

$$
(g,h)\longmapsto \bigl(\pi(x^{-1}gx),h\bigr).
$$

The two conjugations are group homomorphisms and the second component is a projection. This gives a homomorphism into the product of unitary groups. [Lean source · Conjugating and changing frame in the first factor, projecting in the second](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=93#L89)

### L98 HasPeakAt

Write $\psi=\ell.\mathrm{psiInFrame}$, let $d$ be the formal degree, and set $M=8r^2+1$. A Bessel function $W$ has a peak at $x$ with parameter $P$ if $W*(d\psi)=W$, $W(x)\ne0$, and for every $y$ it satisfies

$$
\begin{aligned}
\|W(y)\|&\le\int_S|\psi(x^{-1}gy)|\,d\lambda(g,h),\\
\int_S\left(\frac{2}{\|\pi(x^{-1}gy)\|}\right)^M d\lambda(g,h)
&\le P\|W(x)\|.
\end{aligned}
$$

The first inequality bounds the function pointwise. The second controls the decay envelope on the same orbit relative to the peak value. [Lean source · Reproduction, nonvanishing, and the two peak bounds](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=103#L95)

### L108 IsSteep.exists_isTwoFactor_besselPairHom

On the left assume that the lowest $K$-type weight is zero on a block $X$ with positive signs. The remaining $2o+2$ weights strictly decrease in $[-3B,-B]$, with signs $(-1)^i$. Identify $X\oplus\{*\}$ with $\kappa$ and take the compact factor's only possibly nonzero weight to be $a\ge0$ at $*$. Assume $B\ge1$, $3B+a\le2b^2$, and $8n\le b$. We seek $x$ with $\operatorname{besselSize}(x)\le b^{5n}$ for which the two-factor map has linear phase $\sigma(g)-\overline{\sigma(g)}$ and satisfies the trace comparison and common compact subgroup conditions. [Steep weights and the two-factor conditions](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean#l19-hcparamphase "Starts at the first subsection for these definitions or lemmas") · [Lean source · The size and phase required of the point](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=112#L105)

**Interpolation moments for the frame.** Set $t_i=\Lambda_i-a$, with $\Lambda_i$ the $i$th weight of the decreasing block. The integer nodes $0,t_0,\ldots,t_{2o+1}$ are strictly decreasing. Take Lagrange weights $c_j\ge1$, whose squares are the moduli of the corresponding products of node differences. Applying the leading coefficient identity to $T^h$ gives

$$
\sum_{i=0}^{2o+1}(-1)^i\frac{t_i^h}{c_{i+1}^2}
=\frac{0^h}{c_0^2}-{\bf1}_{h=2o+2}
\qquad(0\le h\le2o+2),
$$

Here $0^0=1$. Define the $i$th entry of the $j$th column $v_j$ on the decreasing block as $s_j t_i^j/c_{i+1}$, with $s_0=c_0$ and $s_j=1$ for $j\ge1$. Keep the standard columns of the zero-weight block $X$. The Hermitian signs on the decreasing block are $(-1)^i$, so the moment identity gives the pairings of $v_j,v_k$. For $j+k\le2o+2$, the pairing is one for $j=k=0$, minus one for $j+k=2o+2$, and zero otherwise. [Lagrange's leading coefficient identity](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean#l106-exists_lagrange_weights) · [Lean source · Interpolation moments as Hermitian pairings](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=127#L113)

Take the standard columns of $X$ and $v_0,v_1,\ldots,v_n$ and multiply by the frame $p$. They are independent because in the decreasing block the columns are Vandermonde columns scaled by nonzero row and column factors. Their Gram matrix agrees with that of the target columns. The correspondence sends $X$ and $v_0$ to the coordinate columns of $X_0$ and sends $v_1,\ldots,v_n$ to the standard frame $f_0,\ldots,f_o$. Witt extension gives $x\in G_1$ realizing this correspondence. [Extending a Gram-preserving map on columns](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l140-witt) · [Lean source · Constructing the correspondence of frames](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=137#L128)

**Bounding the size by the remaining columns.** Put $V_j=pv_{j+1}$ for $0\le j\le2o$. The first $o+1$ terms are $x^{-1}f_j$. The moment calculations give $\langle V_j,J_1V_k\rangle=-{\bf1}_{j+k=2o}$ for $j+k\le2o$. Since $|t_i|^2\le b^5$, $c_{i+1}\ge1$, and $p$ is Euclidean unitary, we have

$$
\|V_j\|^2\le 2n\,b^{5(j+1)}\le b^{2(5n-1)} .
$$

Substitute the antidiagonal pairings of the short columns into the size bound, obtaining $\operatorname{besselSize}(x)\le8n b^{5n-1}\le b^{5n}$. [Bessel size from antidiagonal pairings of short columns](/proof/notes?file=src%2FNew%2FRealPlace%2FFrameNorm.lean#l97-besselsize_le_of_dual) · [Lean source · Column norm bounds and their use in the size estimate](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=144#L138)

**The phases of the two factors.** Write $Q=xp$ and $D=Q\operatorname{diag}(\Lambda)Q^{-1}$, with $\Lambda'$ the compact-factor weight. From $t_i=\Lambda_i-a$, multiplication by $\Lambda_i$ on the decreasing block sends $v_j$ to $av_j+v_{j+1}$ for $j\ge1$. For $v_0$ the extra coefficient is $c_0$. Thus $D$ vanishes on the zero-weight block, takes the last column $d_0$ of $X_0$ to $ad_0+c_0f_0$, and takes $f_j$ for $j<o$ to $af_j+f_{j+1}$.

Let $C$ be the simple-root chain matrix. It sends each $f_j$ for $j<o$ to $f_{j+1}$ and includes the dual terms given by the $J_1$-adjoint, so both $C$ and $D$ are self-adjoint for $J_1$. The difference $D-C$ sends each lower-level column $f_j$ to $af_j$. By self-adjointness the paired higher-level rows also have only the corresponding diagonal terms, with the remaining rows and columns in the same middle level. Thus $D-C$ is block upper triangular by levels. For $(g,h)\in S$, L83 allows replacing $g$ by $\iota(h)$ in $\operatorname{tr}((D-C)(g-1))$. Only the block on $X_0$ contributes, giving $\operatorname{tr}(\operatorname{diag}(\Lambda')(h-1))$. This cancels the compact factor's contribution, leaving $\operatorname{tr}(C(g-1))$. The trace formula for the chain matrix yields

$$
\operatorname{tr}(C(g-1))=\sigma(g)+\overline{\sigma(g^{-1})}
=\sigma(g)-\overline{\sigma(g)}.
$$

This phase is purely imaginary and additive on $S$. [Trace of the simple-root chain matrix](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l88-fillingbesselcharmatrix "Starts at the first subsection for these definitions or lemmas") · [Lean source · Action of the weight matrix and cancellation of the common compact block](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=166#L145)

**The remaining two-factor conditions.** Take $M=1$ in L83 to get equal traces of the two increments from the identity. The compact factor has positive signs and weights zero or $a\ge0$, as required. For any $u\in U(X)$, take $h$ acting by $u$ on the $X$ block of $X_0$ and by the identity on the last column. Use the graph element $(\iota(h),h)$. By the column correspondence for $Q$ on $X$, both factors act by this same $u$ and are the identity on the complements. This supplies the required diagonal $U(X)$. [Lean source · Equal traces and the common embedding of $U(X)$](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=173#L167)

[Lean source](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=173#L108)

### L177 isProperMap_fst_besselPairHom

The graph subgroup $S$ is closed in $G_1\times H$, and $H$ is compact. The inverse image of a compact set $K\subset G_1$ under the graph projection is closed in $K\times H$ and hence compact. The first-factor map further composes with conjugation and the frame homeomorphism, both of which preserve compactness of inverse images. Thus it is proper. [Lean source · A closed graph projection followed by homeomorphisms](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=179#L177)

### L185 exists_isBesselFunction

Let $\rho$ be a continuous unitary representation of $H$ on $\mathbb C^I$ with $\langle v,\rho(h)v\rangle=\psi_u(h)$, where $\psi_u$ is the compact factor's coefficient. Take $M=8r^2+1$, assume the left factor has a sufficiently large gap, and let $b\ge16$. At the given $x$ the measure of

$$
D_x=\{(g,h)\in S:\|\pi(x^{-1}gx)-1\|\le1\}
$$

is bounded by $b^a$ times the modulus of the two-factor Laplace integral. We seek a Bessel function with peak parameter $b^{M+a}$ at $x$. [Lean source · The coefficient, gap, and Laplace integral hypotheses](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=190#L181) · [Lower bound for the two-coefficient Laplace integral](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean#l134-istwofactorlaplace_method)

**The vector integral and integrability.** Since $\psi_u(1)=1$, we have $\|v\|=1$. Put $\phi(g)=\sigma(g)-\overline{\sigma(g)}$ and take

$$
W(y)=\int_S
\psi(x^{-1}gy)e^{-\phi(g)}\rho(h^{-1})v\,d\lambda(g,h).
$$

The integrand has norm $|\psi(x^{-1}gy)|$. Coefficient decay bounds it by $(2/\|\pi(x^{-1}gy)\|)^M$. Apply the integrated decay estimate to the proper homomorphism $(g,h)\mapsto\pi(x^{-1}gx)$. Because $\pi(x^{-1}gy)=\pi(x^{-1}gx)\pi(x^{-1}y)$, for every $y$ we have

$$
\int_S\left(\frac{2}{\|\pi(x^{-1}gy)\|}\right)^M d\lambda
\le16^M\lambda(D_x).
$$

The set $D_x$ has finite measure and contains an open neighborhood of the identity, so its measure is positive. The integral exists at each point and is uniformly bounded. Joint measurability of the integrand gives strong measurability of $W$. [Uniform integral decay for a proper homomorphism](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean#l66-integral_decay_le "Starts at the first subsection for these definitions or lemmas") · [Lean source · Integrand norm and strong measurability](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=203#L191)

**Transformation and convolution reproduction.** For $(g_0,h_0)\in S$, use right invariance of graph measure in $W(g_0y)$ to replace the integration variable by $(g,h)(g_0,h_0)^{-1}$. Additivity of the phase and the representation law give $W(g_0y)=e^{\phi(g_0)}\rho(h_0)W(y)$. Specialize to unipotent elements and compact unitary elements to get the two Bessel transformation laws. Let $e=d\psi$ and expand $W*e$. The uniform integral bound and $e\in L^1$ permit switching the integrals. The inner convolution is $\psi*e=\psi$ because $e$ is idempotent and $d>0$. Thus $W*e=W$. [The discrete-series idempotent convolution kernel](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean#l142-isidempotentkernel_psiinframe) · [Lean source · Right translations and the vector transformation](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=215#L204) · [Lean source · Fubini and the reproducing identity](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=222#L216)

**The peak from the Laplace integral.** At $y=x$ take $\langle v,W(x)\rangle$. Unitarity gives $\langle v,\rho(h^{-1})v\rangle=\overline{\psi_u(h)}$, so this inner product is exactly the two-factor Laplace integral. By $\|v\|=1$ and the hypothesis,

$$
0<\lambda(D_x)\le b^a|\langle v,W(x)\rangle|
\le b^a\|W(x)\|.
$$

Therefore $W(x)\ne0$. The integral triangle inequality gives the first peak bound. Substituting the preceding inequality into the uniform decay bound and using $16^M\le b^M$ gives the second bound with parameter $b^{M+a}$. [Lean source · The scalar Laplace integral as the peak inner product](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=211#L207) · [Lean source · Positivity, nonvanishing, and the two bounds](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=225#L223)

[Lean source](/?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean&view=source&end=225#L185)
