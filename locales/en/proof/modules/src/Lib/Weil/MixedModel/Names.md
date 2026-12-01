# Embedding Schrödinger data at finite split places

Write $1_S$ for the indicator of finite vectors integral at the places in $S$, and $P^S$ for the vacuum projection at $S\cup\bar S$. Write $\Psi\otimes f$ for the application of the local replacement operator to the data. [Definition of the local replacement operator](#l19-spaceheisenbergcomb "Starts at the first subsection for these definitions or lemmas")

When $S\cap\bar S=\varnothing$, a Schwartz–Bruhat function at the places in $S$ is a finite linear combination of Schrödinger translates of the standard box indicator. In coefficient coordinates, the finite vacuum projection keeps precisely the coefficients whose finite arguments are integral at the selected places. [Proof of the finite expansion of a local Schwartz–Bruhat function](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l218-spaceexists_schrodingercomb_eq) · [Proof of the coefficient formula for the projection](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l157-spaceprojon_val)

### L19 Space.heisenbergComb

Take finitely supported complex coefficients $c_y$. For each $y$, apply the Heisenberg translation by the component of $y$ on $S\cup\bar S$ to $P^S f$. Multiply each resulting operator by $c_y$ and sum. This finite sum is a continuous linear operator on the data, and it depends linearly on the coefficients. [Lean source · Sending finitely supported coefficients to a sum of translation operators](/?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean&view=source&end=20#L17)

### L24 Space.name

For a function $\Psi$, choose coefficients $c_y$ by a linear generalized inverse of the Schrödinger expansion map. If $\Psi$ belongs to the image of that map, the chosen coefficients give an expansion of $\Psi$. Apply the Heisenberg operator sum to these coefficients. This defines a linear map on the full function space. The inner product comparison below establishes independence of the choice of expansion on the image when the places and their conjugates are disjoint. [Lean source · Composing the generalized inverse with the operator sum](/?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean&view=source&end=24#L22)

### L32 Space.integrated_name

Integration against the real Fock data commutes with pure finite Heisenberg translations, since the real and finite translations act on disjoint factors. Thus it also commutes with the finite vacuum projection, which averages finite translations. It then commutes with the local replacement, a finite linear combination of the compositions of these two operators. [Lean source · Commuting the real and finite operations](/?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean&view=source&end=33#L30)

### L35 Space.name_projOn

Each term of the local replacement first applies $P^S f$. Since $P^S$ is idempotent, an additional initial projection leaves the replacement unchanged. [Lean source · Using $P^SP^S=P^S$](/?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean&view=source#L35)

### L37 Space.smul_name

The generalized inverse that selects the coefficients of $\Psi$ and the map from coefficients to an operator sum are both linear. Hence multiplying the output by $c$ has the same effect as applying the replacement for $c\Psi$. [Lean source · Compatibility with scalar multiplication](/?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean&view=source#L37)

### L41 Space.projOn_name_vacElem

If $T$ is disjoint from the conjugation-invariant set $S\cup\bar S$, then so is $T\cup\bar T$. Therefore $P^T$ commutes with all Heisenberg translations used in the replacement at the places in $S$, as well as with $P^S$. It fixes the original vacuum, so it fixes $\Psi\otimes v$. [Lean source · Disjoint support gives invariance under the projection](/?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean&view=source&end=42#L39)

### L44 Space.localInner_boxIndicator_mulVec

Compute the local inner product of $1_S(x)$ and $1_S(gx)$. The integration domain requires $x$ to be integral outside $S$, so the first indicator further requires $x$ to be integral everywhere. Let $a$ agree with $g$ on $S$ and be the identity matrix elsewhere. Where the first indicator is nonzero, the second requires exactly that $ax$ be integral everywhere. Thus the integral is the volume of $\widehat{\mathcal O}^{\,n}\cap a^{-1}\widehat{\mathcal O}^{\,n}$. The volume formula for the finite multiplier gives $|\Delta_{\rm GL}(a)|^{-2}$. [Lattice intersection volume formula](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean#l156-latticemeasure_inter_eq_glmultiplier) · [Lean source · Recognizing the integral of the indicators as a lattice intersection volume](/?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean&view=source&end=49#L44)

### L54 Space.fourier_boxIndicator

Fix a shift $m$, a parameter $z$, and a constant $c$. Let $e_S$ be the adelic idempotent equal to one on $S$ and zero elsewhere. Set the new variable equal to the old $x$ plus $e_S m$. This preserves Haar measure and the domain condition of integrality outside $S$, and turns $1_S(x+m)$ into the box indicator of the new variable. The domain and this indicator restrict integration to the standard integral lattice. In the character, only the new variable's components on $S$ are paired with the conjugate parameter. The character average over the integral lattice is therefore the indicator of integrality of $z$ on $\bar S$. The external factor $1_S(z)$ additionally requires integrality on $S$. Thus the integral equals $c\,1_{S\cup\bar S}(z)$. [Character integral over the standard lattice](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean#l66-integral_psi%E2%82%80_stdlattice) · [Lean source · Combining the integrality conditions after translation](/?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean&view=source&end=60#L51)

### L65 Space.dataInner_heisenbergComb

From here on assume $S\cap\bar S=\varnothing$. Expand the inner product in the two finite families of coefficients and compare one pair of shifts $y,y+z$ at a time. Apply the shift $-y$ to both arguments of the data inner product. The first argument becomes the projected data. The second becomes the projected data translated by $z$ and multiplied by the character factor from composing the shifts. If $z$ is integral on $S\cup\bar S$, the corresponding normalized finite shift fixes the projected data. The inner product is then the corresponding character factor times $\langle P^Sf,P^Sf'\rangle$. If $z$ fails this integrality condition, self-adjointness moves the projection to the second argument, where the integrality indicator formula makes the inner product zero.

Compute the local inner product of the same pair of Schrödinger translates using the Fourier integral of the translated box. It has the same integrality indicator. In the integral case the remaining factor is the value of the composed local Schrödinger action on the box at zero. The composition law and the box identity for normalized integral shifts give the same character factor as for the data. Summing the pairwise identities gives

$$
\langle \operatorname{HComb}(c)f,\operatorname{HComb}(c')f'\rangle
=\langle \operatorname{SchComb}(c),\operatorname{SchComb}(c')\rangle_S
\langle P^Sf,P^Sf'\rangle .
$$

[Integral shifts fix projected data](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l122-spacefinheisop_projon) · [Integrality indicator for projected translates](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l149-spaceprojon_finheisop) · [Composition law for Schrödinger shifts](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l182-schrodingeract_schrodingeract) · [Normalized integral shifts fix the box](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l188-schrodingeract_boxindicator) · [Fourier integral of the translated box](#l54-spacefourier_boxindicator) · [Lean source · Comparing each pair of translates in the local and data inner products](/?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean&view=source&end=79#L65)

### L81 Space.name_schrodingerComb

Suppose $\Psi$ has an expansion with coefficients $c$. Let $c'$ be the coefficients chosen by the generalized inverse. Their difference represents the zero Schrödinger function. The inner product factorization shows that the difference of the associated Heisenberg operator sums, applied to arbitrary data $f$, has zero inner product with itself. Positive definiteness of the data inner product gives equality of the operators on each $f$. Hence any given expansion computes the local replacement. [Lean source · Independence of the coefficients via the inner product](/?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean&view=source&end=83#L81)

### L85 Space.name_schrodingerAct_boxIndicator

For a single Schrödinger translate of the box indicator, choose coefficients supported at that shift with value $1$. The preceding comparison computes the replacement by a one-term Heisenberg sum, namely the corresponding finite translation of $P^S f$. [Lean source · Choosing a one-term expansion](/?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean&view=source&end=87#L85)

### L91 Space.name_boxIndicator

Take the zero shift in the preceding formula. The Schrödinger side is the original box indicator, and the Heisenberg shift is the identity. Thus the operator associated with $1_S$ is $P^S$. [Lean source · Setting the single shift to zero](/?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean&view=source&end=92#L89)

### L98 Space.ϱ_name

Expand $\Psi$ in finitely many translates of the box indicator. Apply the additional finite shift to each term, using only its components on $S\cup\bar S$. The Heisenberg and local Schrödinger composition laws give the same character and combined shift. Linearity and the one-term replacement formula therefore identify the shift of the data with the replacement by $\operatorname{SchAct}(y)\Psi$. [Lean source · Reducing equivariance to the composition law for each translate](/?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean&view=source&end=99#L96)

### L103 Space.dataInner_name

Choose finite expansions of both local Schwartz–Bruhat functions. Compute the replacements with the associated Heisenberg sums and apply the inner product factorization. Substituting $\Psi,\Psi'$ for the two Schrödinger sums gives the local inner product times $\langle P^Sf,P^Sf'\rangle$. [Lean source · Applying the inner product factorization to the two expansions](/?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean&view=source&end=105#L101)
