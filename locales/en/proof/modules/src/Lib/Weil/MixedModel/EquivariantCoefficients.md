# Cone integrals, adapted finite slices, and central coefficients

First separate archimedean and finite data in an isotropic splitting. Then use local equivariance to determine how central Fourier coefficients transform under matrix shears. [Proof · The real mixed model of an adapted splitting](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean#l44-spacesplittingisadaptedmixedmodel)

### L29 coneIntegrand

Let $K$ be the maximal compact subgroup for $V'$ and $a=(a_w)_w$ an archimedean idèle with nonzero components. Apply the archimedean part of $k\in K$ to the real datum $v$. Take the real slice of the chosen line model $\beta$ at $a$. Using the archimedean weight $\mu$ and the real exponent $\sigma$, multiply the slice by

$$
\prod_w(a_w/|a_w|)^{2\mu_w}
\left(\prod_w|a_w|^2\right)^{\sigma}.
$$

The resulting datum is the integrand of the cone integral at $(k,a)$. [Lean source · The product of the phase, norm power, and real slice](/?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean&view=source&end=31#L27)

### L37 integrable_coneIntegrand

Assume $\sigma\ge1$ and every weighted moment of $v$ is finite. Write $M_N$ for the moment of order $N$. The modulus of the Weil multiplier and the matrix operator norms are uniformly bounded on the archimedean compact group. For every integer $M\ge0$, apply the moment bound for the Weil action and then the real-slice bound to get

$$
M_N\bigl(\operatorname{coneIntegrand}_{\beta,\sigma}(v)(k,a)\bigr)
\le C_{N,M}\,
\frac{\prod_w|a_w|^{2\sigma}}{(1+\max_w |a_w|)^M}.
$$

The phase character has modulus one. Let $d$ be the number of archimedean places and take integers $P>2\sigma$ and $M\ge dP$. Each $1+|a_w|$ is at most $1+\max_w|a_w|$, so the denominator dominates $\prod_w(1+|a_w|)^P$. Put $r=|a_w|$. For $0<r\le1$, the product $r^{2\sigma}(1+(\log r)^2)$ is bounded. For $r\ge1$, the product $(1+r)^{-P}r^{2\sigma}(1+(\log r)^2)$ is bounded. Thus each moment of order $N$ has an integrable majorant of the form

$$
C_N\prod_w(1+(\log |a_w|)^2)^{-1}
$$

Integrability follows by pushing multiplicative Haar measure forward to the logarithmic radius and using the finite volume of the compact group factor. The vector-valued integrand is continuous, with integrable norm by the order-zero bound. For each $N$, the moment of its integral is bounded by the integral of the moment majorant. Therefore the integrated datum is rapidly decreasing. [Proof · Moment bound for the Weil action](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean#l120-weightednorm_realweil_le) · [Proof · Moment bound for an adapted real slice](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean#l143-mixedmodelexists_weightednorm_slice_le) · [Proof · An integrable majorant in logarithmic radius](/proof/notes?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean#l140-integrable_prod_inv_one_add_log_sq) · [Lean source · High moments and their bounds after integration](/?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean&view=source&end=61#L33)

### L72 ReadsAt.ψ

Let $\pi:\mathbb A_{E,f}\to F$ read the finite components at $S$, and let $\sigma:F\to\mathbb A_{E,f}$ be the continuous additive section supported at $S$. Define the additive character on $F$ by $\psi_F(y)=\psi_0(\sigma(y))$, where $\psi_0$ is the normalized finite character from the Weil data. [Lean source · Pulling the character back through the finite section](/?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean&view=source&end=72#L70)

### L74 ReadsAt.psi_apply

The section satisfies $\sigma(\pi z)=e_S z$, where $e_S$ is the finite support idempotent. Substituting into the definition gives $\psi_F(\pi z)=\psi_0(e_Sz)$. [Lean source · Compatibility of the section and component projection](/?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean&view=source&end=75#L74)

### L77 ReadsAt.hasIntegralConductor_psi

Continuity follows from continuity of the section and of the global finite character. Fix $y\in F$ and use its representative supported at $S$. Reading the components equates integrality at $S$ with membership in the integer ring of $F$. For any $x\in\mathcal O_F$, the character $\psi_F(xy)$ can be written as $\psi_0(\sigma(x)\sigma(y))$ because the section after projection multiplies by $e_S$. Coordinates outside the support contribute zero to the product. Thus $\psi_F(xy)=1$ for all integral $x$ exactly when $\sigma(y)$ is orthogonal to the full finite integral lattice for $\psi_0$. Character self-duality makes this equivalent to $\sigma(y)$ being integral, or $y\in\mathcal O_F$. [Proof · Character self-duality of the finite integral lattice](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l43-forall_psi₀_mul_eq_one_iff) · [Lean source · Transferring the conductor through the section](/?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean&view=source&end=81#L77)

### L86 mixedTerm_localDatum

Suppose the splitting $D$ is adapted at the change of basis $u$. Write $b$ for the normalizing scale and $u^{-*}b\,x$ for the slice parameter. In the finite coordinates of the adapted frame, fix the first block at $\pi(x_f)$. Assume the finite function on the remaining blocks $(z,y)$ factors as $\Psi(y)\prod_i\mathbf1_{\mathcal O_F}(z_i)f_i(z_i)$.

The real and finite separation gives the archimedean factor $\operatorname{slice}(x_\infty,v)$ because $b$ cancels the normalization of the real coordinates. The local formula in the adapted model gives a partial Fourier slice in the finite variables, multiplied by the vacuum constant $c_D\ne0$ of the splitting. Outside $S\cup\bar S$ the vacuum retains the integral-lattice indicator, so it contributes only when $e_{(S\cup\bar S)^c}x_f$ is integral. On the variables at $S$, reading through $\pi$ transports normalized Haar measure of the integral box to product probability measure on $\mathcal O_F$. Multiplicativity of the additive character and finite product integration give the scalar

$$
c_D\prod_i\int_{\mathcal O_F}
\psi_F\bigl(\pi(\overline{x_{i,f}})t\bigr)f_i(t)\,dt .
$$

The remaining function is $\Psi$. Combine the scalar, the real slice, and the finite function to obtain the result. [Proof · Slice factorization of the archimedean integral](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean#l64-mixedterm_integrated) · [Proof · Finite datum transform for an adapted splitting](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l504-spacesplittingisadaptedomega_name_of_ismixedlaw) · [Lean source · Transporting the finite Fourier integral and separating coordinates](/?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean&view=source&end=108#L83)

### L112 adaptedFrame

Take the adelic frames $k,\iota,l$ and the dual coordinates $k^\flat,\iota^\flat,l^\flat$ of the adapted splitting and read the finite components at $S$. The frame components are integral. The dual coordinates use conjugate transpose and the standard form, which is the identity at finite places, so they are integral as well. The inverse relation survives applying $\pi$, giving two mutually inverse integral matrices from the blocks. [Lean source · Reading the finite adapted frame and its inverse](/?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean&view=source&end=119#L110)

### L127 ReadsAt.sourceTerm_localDatum

Write the source mixed parameter as $b\,x$, with normalizing scale $b$, and put $y=x_f$. At the finite places let $(K,I,L)$ be the adapted source frame and $(K',I',L')$ its dual row blocks. Assume on the section $Y K=\pi(y)$ that the finite function is $G(YK\mid YI)$ for integral $Y$, and zero otherwise.

Use the dual frame to express the matrix on the section as $\pi(y)K'+ZI'+BL'$. Here $Z$ is the complementary parameter and $B$ the integrated coordinate. Since both frame and inverse are integral, integrality is equivalent to integrality of all three blocks. The slice thus requires $\pi(y)$ and $Z$ integral, and the only dependence on $B$ in the datum is its integral-ring indicator. Its Fourier integral is $1$ when the corresponding character parameter is integral and zero otherwise. By L77 this is equivalent to integrality of $y$ at $\bar S$. L86 also requires $y$ integral outside $S\cup\bar S$, so the conditions together say that $y$ is integral at every finite place.

Under this condition the finite function becomes $Z\mapsto\mathbf1_{\mathrm{int}}(Z)G(\pi(y)\mid Z)$, the archimedean part is the real source slice, and the scalar is the vacuum factor. If $y$ has a nonintegral finite component, the slice is zero. [Proof · Mixed slice in the normalized adapted basis](#l86-mixedterm_localdatum) · [Lean source · Matching integral section coordinates to the Fourier indicator](/?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean&view=source&end=149#L123)

### L154 SplitTameChar.invOnUnits_mul_div_star

If the finite idèle $u$ is an integral unit everywhere, $\nu^{\rm bc}_f(u)$ is determined by the $S$-part of $u/\bar u$ and equals $\chi(u_S/\bar u_S)$. On integral units $\operatorname{invOnUnits}(\chi,x)=\chi(x)^{-1}$. Thus the numerator factor $\chi(u_S)^{-1}\chi(u_S/\bar u_S)$ equals $\chi(\bar u_S)^{-1}$ and cancels with the denominator. [Lean source · The base-change character on integral units](/?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean&view=source&end=158#L154)

### L160 exists_idele_star_eq_unif

At each $w\in S$, choose a local uniformizer and extend it to an idèle with value $1$ elsewhere. Multiply these idèles and conjugate to get $c$, supported at $\bar S$, such that the components of $\bar c$ at $S$ are the required uniformizers. A local uniformizer has norm $(\mathrm Nw)^{-1}$ and conjugation preserves norms. Hence $|c^{-1}|_f=\prod_{w\in S}\mathrm Nw$. [Lean source · Assembling the uniformizers and taking the product of their norms](/?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean&view=source&end=165#L160)

### L174 IsEquivariantLift.centreCoeff_shear

Let $\mathcal D$ be a lift equivariant at $S$, with $\Psi$ in its local datum subspace $M$, and suppose $kc=0$. Let the shear element $\nu$ have matrix $1+ck$ at $S$, the corresponding transformation on conjugate places, and the identity elsewhere. At a group point $x$ put $g=x^{-1}\nu x$. It remains supported at $S\cup\bar S$ and reads at $S$ as $1+CD$, where $C=(x^{-1}c)_S$ and $D=(kx)_S$. Since $DC=0$, Sylvester's determinant identity gives $\det(1+CD)=\det(1+DC)=1$.

Precomposition of $\Psi$ with $Y\mapsto(1+CD)Y$ therefore gives $\Psi'\in M$. Equivariance under right multiplication by $g$ has trivial character factor. In the central average apply the equivariance at $n(Z)\nu^{-1}x$, whose right product with $g$ is $n(Z)x$. It follows that the central coefficient of $\mathcal D\Psi'$ at $x$ equals that of $\mathcal D\Psi$ at $\nu^{-1}x$. [Lean source · The conjugated shear and the determinant identity](/?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean&view=source&end=186#L174)

### L191 IsEquivariantLift.exists_linear_centreCoeff

Fix $x$. For $\Psi\in M$, the central coefficient is linear in $\mathcal D\Psi$, since it is a compact quotient integral with a fixed character. Hence $\Psi\mapsto C_T(\mathcal D\Psi)(x)$ is a linear functional on $M$ and extends linearly to a functional $L$ on the full function space.

For a shear parameter $z$ at $S$, take an adelic lift $Z$ supported at $S$. The central element $n(Z)$ has matrix $1+k_H(Z-Z^*)l_H^\flat$, with $l_H^\flat k_H=0$. Since $S$ is disjoint from its conjugate, the components of $Z^*$ at $S$ vanish. By L174, the sheared $L\Psi'$ is the original central coefficient at $n(Z)^{-1}x$. The character under central translation therefore gives $\psi(\operatorname{tr}(TZ))L\Psi$. The definition uses a positive sign in its character and the point is multiplied on the left by the inverse central element, giving the positive sign in this factor.

Put $\delta=\operatorname{invDifferentIdele}$. The normalized finite character satisfies $\psi_0(t)=\psi_f(\delta_f t)$. Using the support of $Z$ and reading through $\pi$ rewrites the character factor as

$$
\psi_F\left(\operatorname{tr}\bigl((\delta^{-1}T)_S z\bigr)\right).
$$

The shear therefore stays in $M$ and acts on $L$ by this character. [Proof · Equivariance for the local shear](#l174-isequivariantliftcentrecoeff_shear) · [Proof · Character of the central coefficient under translation](/proof/notes?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean#l103-spacesplittingcentrecoeff_radicalcentre_mul) · [Lean source · Lifting at S and using the normalized finite character](/?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean&view=source&end=205#L188)

### L208 IsEquivariantLift.comp_mul_mem_ker

For $g\in\operatorname{GL}_m(F)$, use the split-place unitary lifting to find a finite unitary element $k$ supported at $S\cup\bar S$ and reading as $g$ at $S$. If $\Psi\in M$ and $\mathcal D\Psi=0$, equivariance gives $\Psi(g\,\cdot)\in M$. At any right-translated point $xk$, its lift equals the character factor times $\mathcal D\Psi(x)=0$. Since right multiplication by $k$ is bijective, the lift vanishes everywhere. [Lifting a local invertible matrix to a finite unitary element](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLocalCharacters.lean#l32-splittamecharexists_atplaces_eq) · [Lean source · Equivariance preserves the kernel of the lift](/?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean&view=source&end=210#L207)
