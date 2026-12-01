# Coordinate changes and action at split places in the Weil representation

### L24 Std

The change of coordinates consists of the adelic additive isomorphism $\phi$, its archimedean part $A$, and its finite part $B$. In the real and finite decomposition, $\phi$ acts by $(A,B)$. The complex ring homomorphism $\sigma$ twists the characters. The twisted archimedean Heisenberg character and twisted finite character must agree with their original values. In addition, $A$ preserves the archimedean Gaussian, while $B$ preserves the finite integral lattice and negates the finite self-pairing $x^*x$. [Lean source · Compatibility at the archimedean and finite places](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=36#L21)

### L46 Std.beta_phi

Factor the adelic Heisenberg character into its archimedean and finite parts. The map $\phi$ acts on these parts by $A,B$ respectively. Apply the two character identities of the coordinate change and use multiplicativity of $\sigma$ to get $\sigma(\beta_1(\phi x,\phi y))=\beta(x,y)$. [Lean source · Factoring the character and applying the two component identities](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=48#L44)

### L52 Std.vacuumFn_apply

The adelic vacuum coefficient is the product of the archimedean Gaussian and the finite vacuum coefficient. The former is preserved by $A$. The latter is supported on the integral lattice, which $B$ preserves. On that lattice, negating the self-pairing inverts the finite phase. The phase squares to $1$, so inversion leaves it fixed. Hence $e(\phi x)=e(x)$. [The vacuum semicharacter squares to one on the integral lattice](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean#l59-stdlatticesemichar_mul_self) · [Lean source · Comparing the archimedean and finite vacuum factors](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=55#L50)

### L57 Std.apply_finVec

The embedding of a purely finite vector has archimedean component zero and finite component $x$. The coordinate change acts separately on the components, so it preserves the zero component and gives the purely finite embedding of $B x$. [Lean source · Compatibility of the coordinate decomposition at $(0,x)$](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=58#L57)

### L64 Std.map

On coefficient functions, transport the data from $V_1$ to $V$ by $c\mapsto[x\mapsto\sigma(c(\phi x))]$. The character and vacuum identities satisfy the hypotheses of transport for vacuum models. This gives a continuous $\sigma$-semilinear map. [Vacuum-preserving transport of models](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean#l133-heisenbergisvacuumtransport "Starts at the first subsection for these definitions or lemmas") · [Lean source · Applying transport to the adelic model](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=64#L62)

### L69 Std.map_ϱ

Evaluate the Heisenberg action pointwise as translation times a character. By additivity of $\phi$, the shift by $\phi x$ becomes a shift by $x$ after pulling back the coordinates. Applying $\sigma$ identifies the character factors. Thus transport intertwines the corresponding Heisenberg translations. [Lean source · Pointwise compatibility of the pairings](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=71#L66)

### L75 Std.map_vacElem

The vacuum vector has the vacuum function as its coefficient function. The coordinate change preserves that function, and $\sigma$ fixes its real values. Hence transport gives the vacuum vector of $V$ pointwise. [Lean source · Pointwise equality of the vacuum vectors](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=76#L73)

### L80 Std.ω_map

Assume $\phi g=g_1\phi$ and $\sigma(\Delta(g_1))=c\,\Delta(g)$. Expand the two Weil operators as integrals with their vacuum-normalized multipliers. The vacuum-preserving additive isomorphism preserves the normalized Haar measure, so change variables by $\phi$. The map $\sigma$ commutes with the resulting integral and converts the character to that of the original model. Since $\phi g=g_1\phi$, the arguments of the data in the two integrands agree. The remaining scalar is the multiplier ratio $c$. This gives $(\omega(g_1)f)^\phi=c\,\omega(g)(f^\phi)$. [The integral formula under a coordinate change and complex twist](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean#l126-heisenbergisvacuummap_integral_and_map_vacuum) · [Lean source · Expanding the Weil integral and extracting the multiplier ratio](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=85#L78)

### L89 Std.realMap

Transport the archimedean Fock coefficient function by $v\mapsto\sigma\circ v\circ A$. Compatibility with the archimedean character and Gaussian gives a continuous semilinear map. [Lean source · Transport on the archimedean component](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=89#L87)

### L91 Std.map_integrated

For archimedean data $v$ and adelic data $f$, write the integrated operator as an integral of Heisenberg translations with weight $v(y)$ in the archimedean variable. Change variables by $A$. Applying $\sigma$ transforms the weight into $\mathrm{realMap}(v)$. The Heisenberg identity in L69 sends the integrand vector to the corresponding translate of $\mathrm{map}(f)$. Integrating before transport therefore has the same result as integrating with the two transported inputs. [Lean source · Changing variables and transporting the Heisenberg operator](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=96#L91)

### L100 Std.starCoordEquiv

Let a bar denote the continuous involution of a topological ring. Given an index bijection $e$ and units $u_i$, define $x\mapsto (u_i\,\overline{x_{e(i)}})_i$. The inverse recovers the $i$th coordinate via the inverse reindexing, multiplies by $u_i^{-1}$, and applies the involution. Both maps are continuous and additive by their coordinate formulas. The inverse laws hold at each coordinate. [Lean source · Coordinate isomorphism using unit factors and the involution](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=102#L98)

### L112 finVec_zero

The zero vector of the finite space has both components zero after adelic embedding, so its image is zero. [Lean source · The finite embedding at zero](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=112#L111)

### L117 Std.map_name

Assume both sets of places are disjoint from their conjugates and that $\Psi$ is Schwartz–Bruhat. The component map $B$ intertwines the coordinate projections onto $S'$ and $S'\cup\bar S'$ with those onto $S$ and $S\cup\bar S$, respectively. Expand the function as a finite linear combination of Schrödinger translates of the indicator of the integral box at $S$. Pullback by $B$ takes the box indicator at $S$ to the one at $S'$ and changes the translation parameter from $y$ to $B^{-1}y$. The twist $\sigma$ transforms the character, and $\sigma$ also acts on the coefficients of the finite sum. Thus $\sigma\circ\Psi\circ B$ has the corresponding translation expansion. Transport of the vacuum and compatibility with the Heisenberg action identify the terms pairwise, giving

$$
(\Psi\otimes v_1)^\phi=(\sigma\circ\Psi\circ B)\otimes v .
$$

[Expansion of a finite Schrödinger function in integral-box translates](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l218-spaceexists_schrodingercomb_eq) · [Lean source · Transporting the vacuum and finite character in each translated term](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=125#L114)

### L129 Space.boxProd_projOn

In the coefficient function, the finite vacuum projection keeps only vectors integral at the indicated places and removes the free parameters at those places. Integrality at those places for a direct-sum vector is equivalent to integrality for both components. Since the coefficients of product data multiply pointwise, projecting the product agrees with the product of the projected factors. [Lean source · Product coefficients and the two integrality conditions](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=132#L127)

### L136 Space.name_mem_finitePart

The local replacement operator applies a finite vacuum projection followed by a linear combination of finitely many Heisenberg translations at finite places. Both operations preserve the finite subspace, so the whole operator preserves it. [Lean source · Stability of the finite part term by term](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=138#L134)

### L142 Space.boxProd_name

Suppose the set of places is disjoint from its conjugate and the two test functions are Schwartz–Bruhat there. Expand $\Psi,\Psi'$ as finite linear combinations of translates of the integral-box indicator. By bilinearity it suffices to compare a single pair of translates. The product of the two vacua is the vacuum of the direct sum. The simultaneous Heisenberg translations on the two sides are the translation by the concatenated vector. The product of the two indicators is the indicator for the direct sum, and the character amounts to the product from the two summands. This gives the local replacement with $\Theta(x)=\Psi(x_1)\Psi'(x_2)$. [Local replacement for one Schrödinger translate of the integral box](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean#l85-spacename_schrodingeract_boxindicator) · [Lean source · Combining the two finite expansions term by term](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=150#L140)

### L164 Space.name_union

Let $S,T$ be disjoint and assume that $S\cup T$ is disjoint from its conjugate. Expand the Schwartz–Bruhat functions $\Psi,\Psi'$ into finite linear combinations of translates of the corresponding integral-box indicators. For one pair of translates, the two supports, each enlarged by its conjugate, are disjoint. The character pairing has no cross terms. The product of the indicators is the integral-box indicator for the union. The projections satisfy $P^{S\cup T}=P^SP^T$, and each translation commutes with the projection for the other support. Hence replacement at $T$ by $\Psi'$ followed by replacement at $S$ by $\Psi$ is replacement on the union by $\Psi\Psi'$. Linearity gives the general case. [Composition of projections on disjoint supports](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l164-spaceprojon_union) · [Lean source · Combining translations and projections on disjoint supports](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=173#L161)

### L180 Space.omega_name

Suppose $S$ is disjoint from its conjugate. Let $1_S$ be the indicator of vectors integral at $S$, and set $u=\omega(g)((1_S\circ g_f)\otimes f)$. Consider the linear operation that first precomposes a local function with $g_f$, then replaces the local data, and finally applies $\omega(g)$. It sends the integral-box indicator to $u$. For a Schrödinger translate of the indicator, Weil covariance moves the original Heisenberg translation through $\omega(g)$. This gives the corresponding local Heisenberg action supported on $S\cup\bar S$ applied to $u$.

Integral translations of the relevant coordinates fix the indicator, so $u$ satisfies the vacuum projection condition $P^Su=u$. Expand the Schwartz–Bruhat function $\Psi\circ g_f^{-1}$ in finitely many translates of the integral box and apply the same identity to each translate. Thus

$$
\omega(g)(\Psi\otimes f)=(\Psi\circ g_f^{-1})\otimes u .
$$

[Lean source · Translating the vacuum, checking the projection, and extending by linearity](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=190#L177)

### L194 Space.ω_name_on

Let $g$ be a finite unitary element supported on $S\cup\bar S$, and let $a$ retain the components of $g$ on $S$ and be the identity elsewhere. The preceding result writes the action as replacement of the local data of $u$ by $\Psi\circ g^{-1}$, where $u=\omega(g)((1_S\circ g)\otimes f)$ and $P^Su=u$. Apply the matrix coefficient formula for the vacuum projection to $\omega(g^{-1})u$. This gives

$$
u=\Delta_f(g)\,P^S((1_S\circ g)\otimes f).
$$

To compute the right-hand side, use the self-adjointness of the projection to pair against an arbitrary test vector. The inner-product formula for local replacement gives the volume of the intersection of the standard integral lattice with its image under $a^{-1}$, namely $|\Delta_{\rm GL}(a)|^{-2}$. Thus the projected vector is this factor times $P^Sf$. The unitary condition determines the conjugate components of $g$, and the finite multiplier formula gives

$$
\Delta_f(g)=|\Delta_{\rm GL}(a)|^2\overline{\chi_f(\det a)}.
$$

The volume and multiplier factors cancel to give $u=\overline{\chi_f(\det a)}P^Sf$. Local replacement already applies $P^S$, so $\omega(g)(\Psi\otimes f)=\overline{\chi_f(\det a)}(\Psi\circ g^{-1})\otimes f$. [Matrix coefficients for the finite vacuum projection](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l194-spaceprojon_%CF%89) · [The volume of the intersection of the integral lattices](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean#l44-spacelocalinner_boxindicator_mulvec) · [The finite multiplier on a split support](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean#l195-finmultiplier_eq_of_supportedon) · [Lean source · Extracting and simplifying the scalar](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=202#L192)
