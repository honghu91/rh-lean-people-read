# Finite vacuum projections and the Weil action

Put $K=\widehat{\mathcal O}_E^{\,n}$ and $S^+=S\cup\bar S$, and let $e_{S^+}$ be the corresponding finite-coordinate projection. Write $\rho_f(y)$ for the finite Heisenberg translation multiplied by the unit-modulus normalizing factor $\operatorname{semichar}(y)$. Define $P^S$ by averaging $\rho_f(e_{S^+}y)$ over $y\in K$ with Haar probability measure. Write $v\otimes f$ for the Heisenberg integral with real Fock coefficient $v$. [Finite translations, vacuum projections, and the real integral](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l136-spaceintegrated "Starts at the first subsection for these definitions or lemmas")

The integrality indicator comes from character self-duality of the standard lattice. The real and finite integrals separate by the Heisenberg orthogonal sum. [Character average over the integral lattice](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean#l66-integral_psi₀_stdlattice) · [Integral decomposition for the orthogonal sum](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean#l109-heisenbergrepintegrated_tmul)

### L18 Space.heisRep_left_rho

The real subrepresentation comes from inclusion of the real factor in the orthogonal sum. The action at real coordinate $y$ is the original Heisenberg action at $\operatorname{realVec}(y)$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=19#L18)

### L26 Space.heisRep_right_rho

Take the element of the orthogonal sum with real coordinate zero and finite coordinate $y$. Its image is $\operatorname{finVec}(y)$, so the finite subrepresentation is the original action at that finite translation. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=27#L26)

### L29 Space.rho_finVec

Apply Heisenberg multiplication to two purely finite vectors. Their translation parameters add. The finite character gives the multiplication factor $\psi_0(y^*x/2)$, so

$$
\varrho(\operatorname{finVec}x)\varrho(\operatorname{finVec}y)
=\psi_0(y^*x/2)\varrho(\operatorname{finVec}(x+y)).
$$

[Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=30#L29)

### L32 Space.finHeisOp_finHeisOp

Use the preceding product of ordinary translations and multiply by the two normalizing factors. The semicharacter addition law with trace-one element $\tau$ combines them with the original phase into the new normalizing factor and the remaining factor $\psi_0(\bar\tau\,y^*x)$. Thus $\rho_f(x)\rho_f(y)=\psi_0(\bar\tau\,y^*x)\rho_f(x+y)$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=33#L32)

### L35 Space.dataInner_finHeisOp

Ordinary Heisenberg translations preserve the data inner product. The normalizing factor has modulus $1$, and its values on the two sides of the inner product are conjugate, giving product $1$. Thus the normalized finite translations also preserve the inner product. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=36#L35)

### L38 Space.semichar_ne_zero

The semicharacter takes values on the unit circle. Its complex modulus is $1$, so it is nonzero. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source#L38)

### L40 Space.ϱ_swap

Both orders of the Heisenberg product have translation parameter $x+y$. Their phases are $\beta(x,y)$ and $\beta(y,x)=\beta(x,y)^{-1}$. Interchanging the operators thus contributes $\beta(x,y)^2$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=41#L40)

### L43 Space.rho_integrated

The bicharacter between a purely finite translation and each purely real translation in the integral is trivial, so the operators commute. Finite translation is a bounded linear operator and can pass through the integral. Hence $\varrho(y)(v\otimes f)=v\otimes\varrho(y)f$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=44#L43)

### L46 Space.integrated_realHeisOp

First apply a real Heisenberg translation to $v$ in the Fock space. Its coefficient in the integral is translated and multiplied by the character. After changing variables with real Haar measure, the character is exactly that of Heisenberg multiplication in the original representation. The result is the real translation of the integrated datum. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=47#L46)

### L49 Space.rho_integrated_realCoord

Split any adelic translation into its normalized real part and its purely finite part. Their bicharacter is trivial, so the resulting translation is their operator product. Move the real action to $v$ and the finite action to $f$ to obtain the integrated expression. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=51#L49)

### L53 Space.exists_rho_integrated_eq

Replace the ordinary purely finite translation in that expression by $\rho_f(\operatorname{finCoord}y)$. They differ by a nonzero semicharacter. Multiply the translated real vector by its reciprocal to obtain $w$, which is independent of $f$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=55#L53)

### L58 mulVec_finVec

Applying an adelic matrix to a purely finite vector leaves its infinite component zero. The normalizing scalar commutes with the finite matrix. The result is therefore the finite embedding of the product by the finite matrix. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=59#L57)

### L61 Space.omega_finHeisOp

The Weil action sends the Heisenberg parameter to its image under $g$. For a finite vector this gives the embedding of $g_f x$. The matrix $g_f$ preserves the finite Hermitian self-pairing, so it preserves the normalizing semicharacter. Hence $\omega(g)\rho_f(x)=\rho_f(g_fx)\omega(g)$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=62#L61)

### L65 Space.idem_univ

Every finite place belongs to the full set, so its coordinate projection takes the value $1$ everywhere and equals the identity. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=65#L64)

### L68 Gf.mulVec_mem_integralBox

If $g_w$ is in the integral general linear group for each $w\in S$, its matrix and inverse both preserve integral vectors. Thus $g_w x_w$ is integral exactly when $x_w$ is. Combining this over $w\in S$ gives the equivalence for the integral box. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=71#L67)

### L73 Space.map_projOn

The finite vacuum projection is the strong integral of a continuous family of operators over the compact integral lattice. With $f$ fixed, the vector-valued integrand is integrable there. Move the continuous linear operator $L$ into the integral and substitute the given values of $L$ on the integral lattice. This gives $L(P^Sf)=\int_K F(y)\,dy$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=77#L73)

### L79 Space.projOn_ϱ

If the finite component of the translation $y$ vanishes on $S^+$, its support is disjoint from those of the finite translations in the projection. Their commutator character is $1$. Move $\varrho(y)$ through the projection integral to get commutation. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=81#L79)

### L83 Space.projOn_integrated

The finite Heisenberg translations in the projection commute with each real translation used in the integral. Compatibility of bounded operators with integration shows that $P^S$ commutes with $v\otimes\cdot$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=84#L83)

### L86 Space.integrated_integrated

In the real Fock model, the reproducing identity makes the Heisenberg integral with coefficient $v$ send a real vector $w$ to $w(0)v$. Applying first the integral for $w$ and then that for $v$ to an adelic datum combines into this real-model operation. Thus

$$
v\otimes(w\otimes f)=w(0)(v\otimes f).
$$

[Rank-one formula for the integrated Heisenberg action in the model](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l213-heisenbergisvacuumintegrated_eq_smul) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=87#L86)

### L91 Space.omega_integrated

Under the orthogonal sum of the real and finite parts, the adelic Weil action factors into the two actions because the group elements and vacuum multipliers factor. Verify the identity on arbitrary Heisenberg translates of the full vacuum. These data are external products of a real and a finite vacuum translate. The rank-one formula for the real integral multiplies $v$ by the value at zero of the original real vector and keeps the finite factor. Applying $g$ changes the real vector to $\omega_\infty(g_\infty)v$ and acts on the finite factor by $\omega_f(g_f)$. This finite action can be applied to the original datum first, since it commutes with taking the original real value at zero. Both sides are bounded linear in $f$, so determination by vacuum translates gives

$$
\omega(g)(v\otimes f)=\bigl(\omega_\infty(g_\infty)v\bigr)
\otimes \omega_f(g_f)f .
$$

[Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=96#L89)

### L100 Space.dataInner_vacElem_smul_vacElem

In the full model, integrating the Heisenberg action with vacuum coefficient sends $f$ to $\langle v_{\rm vac},f\rangle v_{\rm vac}$, a rank-one operator. The full vacuum is the product of the real and finite vacua. Separating the integral by real and finite variables gives $P^\infty$ from the real integral, while the finite lattice indicator and semicharacter give $P^{\rm all}$. Thus the full vacuum projection is $P^\infty P^{\rm all}$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=104#L98)

### L106 Space.integrated_finHeisOp

A normalized finite translation is an ordinary finite translation times a scalar. The ordinary translation commutes with the real integrated action, and linearity lets the scalar pass through the integral. The normalized translation therefore commutes too. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=107#L106)

### L111 Space.finHeisOp_comm

Compare the product formulas for $\rho_f(x)\rho_f(y)$ and $\rho_f(y)\rho_f(x)$. Both have the same translation $\rho_f(x+y)$. The finite character changes to its inverse on conjugation, and $\tau+\bar\tau=1$, so the quotient of the phases is $\psi_0(y^*x)$. Interchanging the translations thus introduces this factor. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=113#L111)

### L115 Space.finHeisOp_add

If $x,y$ are integral, so is the pairing $y^*x$. Multiplication by the integral element $\bar\tau$ preserves integrality. Thus the factor $\psi_0(\bar\tau\,y^*x)=1$ in the product formula, and normalized finite translations satisfy the additive representation law on the integral lattice. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=117#L115)

### L119 Space.map_projOn_eq_const

If every integrand vector on the integral lattice has value $c$ after applying $L$, move $L$ into the integral and integrate the constant $c$. The lattice has volume $1$, so the result is $c$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=120#L119)

### L122 Space.finHeisOp_projOn

Take $y\in K$ and apply $\rho_f(e_{S^+}y)$ to the left of the integral defining $P^S f$. Both parameters are integral, so the normalized translations obey the additive law. The integration parameter changes from $z$ to $y+z$. The translation $z\mapsto y+z$ preserves the integral lattice and its Haar probability measure, so the result remains $P^Sf$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=124#L122)

### L126 Space.dataInner_projOn

Expand the projection in the second argument of $\langle P^Sf,P^Sf'\rangle$. Each translation in the integral fixes the first argument $P^S f$. The same translation in both arguments preserves the inner product, so the integrand always equals $\langle P^S f,f'\rangle$. This is therefore the value of the integral. Swapping arguments and conjugating gives the same value as $\langle f,P^S f'\rangle$. Hence $P^S$ is self-adjoint. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=129#L126)

### L131 Space.finHeisOp_vacElem

For the projection at all finite places, an integral translation fixes $P^{\rm all}v_{\rm vac}$. Apply the real vacuum projection, which commutes with the finite translation. Since $P^\infty P^{\rm all}v_{\rm vac}=\langle v_{\rm vac},v_{\rm vac}\rangle v_{\rm vac}=v_{\rm vac}$, every integral finite translation fixes the vacuum. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=134#L131)

### L136 Space.projOn_vacElem

Every normalized integral finite translation fixes the vacuum. The integrand defining $P^S$ is therefore constant at the vacuum on this input. The lattice has volume $1$, so the projection fixes the vacuum. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=137#L136)

### L139 Space.projReal_vacElem

The full vacuum projection fixes the vacuum, and $P^{\rm all}$ already acts as the identity on it. Since the full projection is $P^\infty P^{\rm all}$, the real projection also fixes the vacuum. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=140#L139)

### L142 Space.dataInner_omega_left

Write $f'$ as $\omega(g)\omega(g^{-1})f'$. Invariance under $\omega(g)$ in both arguments then gives $\langle\omega(g)f,f'\rangle=\langle f,\omega(g^{-1})f'\rangle$. [Lean source · Moving $\omega(g)$ to the other argument by inner-product invariance](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=143#L142)

[Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=145#L142)

### L149 Space.projOn_finHeisOp

Suppose $P^Sf=f$. In the integral for $P^S\rho_f(y)f$, move $\rho_f(y)$ to the left of each translation in the integrand. The commutator factor is $\psi_0(y^*e_{S^+}z)$, and the remaining integral translation fixes $f$. As $S^+$ is stable under conjugation, we have $y^*e_{S^+}z=(e_{S^+}y)^*z$. Thus the integral is $\rho_f(y)f$ times the mean of this character over $K$. Self-duality of the integral lattice makes the mean $1$ when $y$ is integral on $S^+$, and zero otherwise. [Character average over the integral lattice](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean#l62-stdlatticemem_stdlattice_iff_psi%E2%82%80 "Starts at the first subsection for these definitions or lemmas") · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=152#L148)

### L157 Space.projOn_val

Read the reproducing-model coefficient by pairing with the Heisenberg translate of the vacuum, so $c_{P^S f}(y)=\langle\varrho(y)v_{\rm vac},P^S f\rangle$. Move the self-adjoint $P^S$ onto the test vector. Since the real vacuum projection fixes the vacuum, L53 writes this test vector as a real integrated action on a normalized finite translate of the vacuum, with finite parameter $\operatorname{finCoord}(y)$. The projection $P^S$ commutes with real integration and multiplies that finite translate by the integrality indicator by L149. The indicator is real, so it stays fixed when extracted from the first argument of the inner product. Hence each model coefficient is multiplied by $1_{S^+}(\operatorname{finCoord}(y))$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=160#L154)

### L162 Space.projOn_empty

Integrality on the empty set holds everywhere. Hence the projection multiplies every model coefficient by $1$. These coefficients determine the datum, so $P^\varnothing$ is the identity. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source#L162)

### L164 Space.projOn_union

Integrality on $(S\cup S')^+$ is equivalent to integrality on both $S^+$ and $(S')^+$. Multiplying their indicators is precisely coefficientwise composition of the projections. Thus $P^{S\cup S'}=P^SP^{S'}$, which also gives idempotence. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=165#L164)

### L169 Space.ω_projOn

Suppose $g$ is integrally invertible at every finite place in $S$. Unitarity gives the inverse conjugate transpose at the paired places, making $g$ integrally invertible on $S^+$ as well. By Weil covariance, moving an integral normalized translation supported in $S^+$ from the left of $\omega(g)$ to the right gives an integral translation on the same support, which fixes $P^Sf$. Thus every translation in the projection fixes $\omega(g)P^Sf$. Taking the normalized mean shows that $\omega(g)P^Sf$ belongs to the image of $P^S$. The same argument applies to $\omega(g^{-1})$.

The operator $P^S$ is a self-adjoint projection and $\omega(g^{-1})$ is the inner-product adjoint of $\omega(g)$. Thus $\omega(g)$ preserves the orthogonal complement of the image as well, by pairing with every vector in the image. Preservation of the image and its complement gives commutation of the two operators. [Lean source · Transporting integral invariance by $g$ and using the adjoint and idempotence](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=175#L167)

### L182 Space.ext_integrated

Suppose $P^Sf=f$. To test whether a bounded operator $L$ kills $f$, test $L P^S$ on arbitrary Heisenberg translates of the vacuum. Such a translate factors into a real Fock integrated action and a normalized finite translation. If the finite parameter is nonintegral on $S^+$, the projection kills it. If it is integral there, delete its integral part on $S^+$, since the corresponding finite translation fixes the vacuum and the product law introduces only a scalar. The remaining finite parameter vanishes on $S^+$.

For such a fixed finite parameter, approximate the real Fock vector by polynomial vectors. If $L$ kills all generators with polynomial real vector, continuity makes it kill every real integrated vector at that finite parameter. Thus $L P^S$ kills all vacuum translates and must be zero. Using $P^Sf=f$ gives the result. [Vacuum translates determine continuous operators](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l227-spaceext_of_vacelem) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=188#L179)

### L194 Space.projOn_ω

Suppose the finite-adelic element $g$ is supported on $S^+$ and $P^S f=f$. Begin with the vacuum $v$. The datum $\omega(g)v$ is fixed by the vacuum projection away from $S^+$, since $g$ is the identity at those places. It is also fixed by the real vacuum projection because $g$ is purely finite. Applying $P^S$ to $\omega(g)v$ therefore equals applying the full vacuum projection. This gives $\langle v,\omega(g)v\rangle v$. The vacuum matrix coefficient makes the scalar $\overline{\Delta_f(g)}^{-1}=\Delta_f(g^{-1})^{-1}$.

On the generating data of the preceding result, the real integrated action and finite translations supported away from $S^+$ commute with $\omega(g)$ and $P^S$. Thus the same scalar identity holds on these generators. Testing on them as above proves $P^S\omega(g)f=\Delta_f(g^{-1})^{-1}f$. [Vacuum matrix coefficient of a Weil operator](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l208-spacedatainner_omega_of_vacelem) · [The finite multiplier is conjugated at the inverse](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean#l172-finmultiplier_inv) · [Lean source · Extending the vacuum formula to all data fixed on $S^+$](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=201#L192)

### L205 Space.ω_of_mem_Kf

For an integral unitary element supported on $S^+$, the action $\omega(g)$ commutes with $P^S$. If $P^S f=f$, then $P^S\omega(g)f=\omega(g)f$. The finite multiplier on the standard compact subgroup is $1$, so the preceding formula gives $P^S\omega(g)f=f$ and hence $\omega(g)f=f$. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=206#L203)

### L210 Space.omega_vacElem

Use the matrix coefficient formula for the projection at all finite places with element $g^{-1}$. This gives $P^{\rm all}\omega(g^{-1})v=\Delta_f(g)^{-1}v$. Multiply by $\Delta_f(g)$ and apply $\omega(g)$ to get the desired identity. [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=211#L208)

### L215 Space.omega_vacElem_sum

Expand $P^{\rm all}$ in the preceding identity. Weil covariance replaces the integration translation $y$ by $gy$, so

$$
\omega(g)v=\Delta_f(g)\int_K \rho_f(gy)v\,dy .
$$

Let $H=K\cap g^{-1}K$. If $h\in H$, then $gh$ is integral, so $\rho_f(gh)$ fixes the vacuum. For $y\in K$ the pairing $(gh)^*gy=h^*y$ in the product phase is integral as well. Hence $\rho_f(g(y+h))v=\rho_f(gy)v$. The integral is thus the sum over representatives of the finite quotient $K/H$, each with weight $\operatorname{vol}(H)$. The lattice intersection formula gives $\operatorname{vol}(H)=|\Delta_f(g)|^{-2}$. Substitution yields

$$
\omega(g)v=\frac{\Delta_f(g)}{|\Delta_f(g)|^2}
\sum_{q\in K/H}\rho_f(gq)v .
$$

[Lattice-intersection volume and the finite multiplier](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean#l156-latticemeasure_inter_eq_glmultiplier) · [Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=220#L213)
