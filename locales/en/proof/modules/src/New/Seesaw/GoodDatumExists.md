# Constructing admissible lift data from paired constant terms

Group the $m=2(\varrho+1)$ lifts into consecutive pairs. In each pair take the constant term of the finite data on $Y_{2i},Y_{2i+1},Y_{2i+2}$ to obtain paired data on $X_{2i},X_{2i+1},X_{2i+2}$. Write $K_*=g^{f n_m^2}$ for the truncation bound, $q=\prod_{w\in Q}q_w$ for the twist level, and $\mathcal P_N$ for the places selected by $\pi$. Set $X=\log x$ and $B=\log b$. A good datum is a finite family of coefficients controlling support, integrality, size, and level invariance for the entire positive-definite lift chain. [Paired evaluation and the truncation bound](/proof/notes?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean#l206-datapairevaly "Starts at the first subsection for these definitions or lemmas") · [Definition of a good datum](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l275-dataisgooddatum)

The general evaluation constructs a neighboring lattice from rank-one matrices at split places and carries the sum of its translates to the paired finite constant term. [Proof · Construct the neighboring lattice and sum its translates](/proof/notes?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean#l81-exists_isadmissibleeval_std) · [Proof · Transfer the standard neighboring lattice to the pair](/proof/notes?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean#l167-isadmissibleeval_fineval)

## Integrality conditions for paired evaluation

### L21 Data.isAdmissibleEval_pairEvalY

Set $\beta=\bar\pi_G$ and let $\gamma$ be the idèle of local generators of its finite ideal. Put $\delta=\gamma/\bar\gamma$. Write $a=\alpha/\bar\gamma$ and $A=a/\bar a$, where $\alpha$ comes from the Weil data. Then

$$
\delta\bar\delta=1,\qquad (\bar\alpha/\alpha)A=\delta.
$$

Both $\gamma$ and $\bar\gamma$ equal $1$ above $N$ because their support is over the two auxiliary primes $g_i$. The element $\beta$ is a unit there, and $\delta=1$ above $N$. The valuations of $\pi$ verify the split-level condition for $N=\pi\bar\pi$. For $i<\varrho$ take coordinate weight correction $\kappa=1$ everywhere. For $i=\varrho$, use the factor $\delta$ only on the added right endpoint coordinate. There, $\bar\beta\delta$ has the same valuations as $\beta$ because $\gamma$ and $\beta$ have the same valuations at every place. Hence the required $\bar\beta\kappa$ and the corresponding left and right expressions $\beta\kappa$ or $\bar\beta\kappa$ are integral. [Generator idèle, lattice scales, and the split level](/proof/notes?file=src%2FNew%2FTrace%2FGoodIdempotent.lean#l54-datachosenidele "Starts at the first subsection for these definitions or lemmas") · [Lean source · Choose $\delta,\kappa$ and check the units at the level](/?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean&view=source&end=32#L21)

Apply the general constant-term evaluation lemma to the two types of pairs. The embedding of the degree-zero parts must preserve the weight valuations on the left and right and must send neighboring-lattice vectors into the appropriate lattices. An interior pair sends both original degree-zero blocks back to their respective sides with the same valuations. In the last pair, the new right coordinate goes to the old left middle vector. Its right weight is $\bar\beta\delta$, whose valuation equals that of the left weight $\beta$. This proves the weight condition. [Weight and lattice hypotheses for paired evaluation](/proof/notes?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean#l167-isadmissibleeval_fineval) · [The degree-zero inclusions for interior and terminal pairs](/proof/notes?file=src%2FNew%2FSeesaw%2FEdgePair.lean#l237-middlepair "Starts at the first subsection for these definitions or lemmas")

For a neighboring-lattice vector, denote the two special coordinates by $x_e,x_{e''}$. Write $c$ for the corresponding parameter and let $\epsilon$ be a finite integral unit with $\bar\epsilon\epsilon=-1$. The assumptions give $\delta c=c$, integrality of $\bar\pi x$, integrality of all coordinates outside the two special ones, and

$$
r_L=c-\pi^{-1}x_e\in\widehat{\mathcal O}_E,\qquad
r_R=\bar\epsilon c-\pi^{-1}x_{e''}\in\widehat{\mathcal O}_E .
$$

Write $u_L=A^{\varrho-i+1}$ and $u_R=A^{\varrho-i}$ for the lattice scales of the left and right odd strings. The middle lattice also has scale $u_L$. The evaluation lemma has left factor $\eta^{-1}$ with $\eta A=\bar\epsilon\delta$. In an interior pair, the hyperbolic vector $z+z''$ contributes to both sides. After dividing by $\eta$, the left middle component is $u_L c$. The right middle component is $\eta u_L c=u_R\bar\epsilon c$. Write the two as

$$
u_L(\pi^{-1}x_e+r_L),\qquad
u_R(\pi^{-1}x_{e''}+r_R).
$$

The odd-string lattice basis allows these middle components and requires integrality of the last coordinate after multiplying by $\bar\pi$, with the other degree-zero coordinates integral. By the lattice basis lemma, both sides lie in their required lattices. [Conditions on the neighboring-lattice vector](/proof/notes?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean#l60-isneighbourvector) · [Read integrality from the odd-string lattice basis](/proof/notes?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean#l32-inv_xfin_mulvec_mem_of_spanslattice) · [Lean source · Integrality for both sides of an interior pair](/?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean&view=source&end=34#L29)

The right side of the last pair has no string and uses the standard lattice. Send its extra coordinate to the left along $z/\pi$, multiply by the correction $\delta$, and multiply by the left factor $\eta^{-1}$. Since $\eta^{-1}\delta=-\epsilon A$, the left middle component is $-A\epsilon\pi^{-1}x_{e''}$. Rewrite it as

$$
A\bigl(\pi^{-1}x_e+r_L+\epsilon r_R\bigr),
$$

This follows from $\epsilon\bar\epsilon=-1$. Since $r_L+\epsilon r_R$ is integral, the odd-string lattice basis proves integrality on the left. The remaining right coordinates are integral coordinates of the original vector. The general lemma now gives admissibility of $\operatorname{pairEvalY}(i)$. [Integral unit of norm $-1$](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l180-weilnormnegone "Starts at the first subsection for these definitions or lemmas") · [Lean source · Use $r_L+\epsilon r_R$ to verify the terminal neighboring-lattice condition](/?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean&view=source&end=38#L34)

[Lean source](/?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean&view=source&end=38#L21)

## Denominator and size bounds along the tensor chain

### L43 Data.exists_isAdmissibleComb_reducedVacuum

Assume each translating point $y_j$ is integral and invertible outside $q$. A finite datum on an edge of $Y$ is the indicator of the block inclusion in the residue ring, together with the vacuum. The indicator has coefficients $0$ or $1$ with sum of absolute values $1$. Its modulus is the product of $(\beta)$ and the twist ideals. Since $q$ belongs to the product of the twist ideals, $\beta q$ belongs to the modulus ideal. Fourier expansion gives translates that are integral outside $q$ after scaling by $\pi_G$, with denominator bound $\mathrm N(\beta)^{|Y_k||Y_{k+1}|}$. Since $\mathrm N(\beta)=g^f$ and $\dim Y_j\le n_m$, the denominator bound divides $K_*$. [The block-inclusion indicator on each edge](/proof/notes?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean#l30-datalevely "Starts at the first subsection for these definitions or lemmas") · [Proof · Denominator control by Fourier expansion modulo an ideal](/proof/notes?file=src%2FNew%2FCurve%2FIntegralVacuum.lean#l19-isadmissiblecomb_name) · [Lean source · Expand the initial data on the edges](/?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean&view=source&end=56#L49)

Apply the Weil action of the translating points. The resulting Hom matrix is integral outside $q$, so it sends $x+\widehat{\mathcal O}_E^n$ to allowed weighted translates. The vacuum averaging coefficient is $\Delta_f(g)/|\Delta_f(g)|^2=1/\overline{\Delta_f(g)}$. The multiplier and its counterpart for the inverse matrix are units at primes coprime to $q$, so this step needs denominator bound $1$. The determinant character from twisting is also a local unit. If $Q=\varnothing$, the moving matrix is integral everywhere, its multiplier is $1$, and the determinant character has absolute value $1$ under every complex embedding. Hence the size bound in this case is $1$. [Proof · Admissible averaging of a translated vacuum](/proof/notes?file=src%2FNew%2FSeesaw%2FMovedVacuumComb.lean#l12-isadmissiblecomb_weil_vacelem) · [Proof · Multipliers and determinant characters at integral places](/proof/notes?file=src%2FNew%2FSeesaw%2FIntegralAway.lean) · [Lean source · Translation and characters introduce no denominator outside the level](/?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean&view=source&end=66#L55)

Pair adjacent edges bilinearly. The denominator bounds multiply, and conjugation exchanges the integrality conditions on the left and right weights. The phases have finite order, preserving the size bound $1$ when the twist is trivial. Now use admissibility of the paired evaluation. Its denominator bound is another power of $g^f$. The exponent is the product of the row count in the paired degree-zero blocks and the column count in the middle block, at most $2n_m^2$, so it divides $K_*^2$. The two edge data and the evaluation therefore give denominator bound $K_*^4$ per pair. Replacing ordinary vacua in the output by scaled integral vacua costs only a fixed scalar per pair, since the rescaling uses nonzero powers of $\kappa_0$. Multiply these scalars to get $C$ depending only on the original data. [Proof · Bilinearity and tensor products of combinations](/proof/notes?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean#l56-isadmissiblecombmap_bilinear) · [Lean source · Pairing, phases, the evaluation denominator, and scaling](/?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean&view=source&end=82#L67)

Tensor the $\varrho+1$ pairs. The denominator bound is $K_*^{4(\varrho+1)}=K_*^{2m}$. Their translates give a single admissible tuple $t$, with generator $C\,\mathrm{reducedVacuum}(t)$. For $Q=\varnothing$ the size bound is $1^{\varrho+1}=1$. [Proof · Multiply the denominator and size bounds along the tensor chain](/proof/notes?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean#l71-isadmissiblecombpure) · [Lean source · Take the tensor product of the paired evaluations](/?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean&view=source&end=70#L67)

[Lean source](/?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean&view=source&end=82#L43)

### L84 Data.projOnFinPart_pairTranslates

Take $t$ admissible for $q$. Since $q$ is coprime to $N$ and $\pi_G$ is a unit above $N$, each $t_j$ is integral at $\mathcal P_N$ and its conjugate. The datum $\operatorname{pairTranslates}$ sums the two vacuum translates by $-y/N$ in the last column and $-\bar y/N$ in the last row over residue vectors $y$ at $\mathcal P_N$. The two vacuum projections keep a summand precisely when both new translates are integral at these places. The original translates are already integral, and $N$ has valuation one at the level, so this holds precisely when all residue classes of $y$ are zero. Only $y=0$ survives, giving the pure tensor of the two original $\mathrm{translateDatum}$ vectors. [Proof · Integrality above $N$ and vacuum projection](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l294-dataprojon_translatedatum) · [Lean source · Only the zero residue survives at a split squarefree level](/?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean&view=source&end=97#L84)

### L101 Data.isAdmissibleComb_reducedVacuum

For $t$ admissible outside $q$, expand $\operatorname{pairTranslates}$ for each pair. Its term count is $N^{|\mathcal P_N|\,n_{2i+1}}\le N^{f n_m}$, since $\mathcal P_N$ has $f$ places. Combining the new translations with the original ones contributes only finite-order phases. The new translations are supported at $N$, so all resulting translates satisfy the original weight integrality outside $qN$. The coefficients remain integral after clearing the original denominators, and this expansion uses denominator bound $1$. Each phase has absolute value $1$ under every complex embedding, so the size bound per pair is $N^{f n_m}$. Tensoring gives a finite combination of pure translated tensors admissible for $qN$ of size at most $N^{f n_m(\varrho+1)}$. [Residue-class translations on the last coordinates](/proof/notes?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean#l345-translatesum) · [Lean source · Bound the support and number of terms before tensoring](/?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean&view=source&end=113#L99)

### L121 Data.exists_isGoodDatum_of_invariant

Let $w$ be a combination of $\mathrm{reducedVacuum}(t)$ with denominator bound $1$ and size bound $K_*^{2m}K_*^{2\varrho+2}=K_*^{3m}$, fixed by the paired action of the level elements in the columns. Expand each term as in the preceding result to obtain coefficients $\Psi$ of pure translated tensors. Their support is admissible for $qN$, and their coefficients are integral outside $q$. If $Q=\varnothing$, the size is at most

$$
K_*^{3m}N^{f n_m(\varrho+1)}.
$$

Its logarithm is at most $66m f n_m^2 B+15 f n_m m^2 B$, by $\log g\le22B$ and $\log N\le30mB$. Now use $B\le e^{X/100}$, $f\le e^{12X}$, $n_m\le e^{6X}$, $m\le2e^{X/2}$, and the lower scale bound on $X$. The logarithm is less than $x^{60}$, as required for good data. [Proof · Scales of the rank, archimedean places, and auxiliary primes](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean) · [Proof · Logarithmic bound on the level prime](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l161-datalog_n_mem_icc) · [Lean source · Expand $w$ and verify the coefficient conditions](/?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean&view=source&end=130#L117)

Pairing consecutive factors of a pure tensor is linear, and the grouped action is the tensor action of the two successive kernels. Thus invariance of $w$ gives joint invariance of $\Psi$. For compatibility with level $N$, first apply the two projections in each pair and then $\tau_N$. By the zero-residue result the composite fixes every $\mathrm{reducedVacuum}(t)$, hence fixes $w$. Apply linearity of the lift chain in its tensor data to the expansion of $w$. This identifies the positive-definite chain represented by $\Psi$ with the paired lift applied to $w$. It also gives the required identity at level $N$. [Definition of joint invariance](/proof/notes?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean#l300-isjointlyinvariant) · [Lean source · Pass invariance and the projection identity to the lift chain](/?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean&view=source&end=136#L130)

[Lean source](/?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean&view=source&end=136#L121)
