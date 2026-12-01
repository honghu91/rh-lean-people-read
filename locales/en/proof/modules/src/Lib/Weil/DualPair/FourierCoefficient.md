# Fourier coefficients of theta lifts and stabilizer periods

Write $f[\xi]$ for the mixed coefficient along the isotropic frame in the source. Separate the archimedean and finite variables in an adapted frame, and establish termwise integrability of the mixed terms. Averaging against the central character picks out rational frames with the specified Gram matrix. In the nondegenerate case, Witt's theorem reduces the coefficient to a single stabilizer period. [Proof · Source mixed coefficients and theta summation](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l280-spacesplittinghassum_theta_sourceterm)

### L24 scaleIdele_ne_zero

The archimedean normalizing scale comes from an adelic unit. Its value at an infinite place $w$ is a unit in the coordinate field and therefore nonzero. [Lean source · Invertibility of the scale at each place](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=24#L24)

### L28 vacuumFactor

Suppose $D$ is adapted at $1$ in basis $t$. The vacuum slice formula gives a nonzero constant $c$ such that the slice equals $c$ times the specified Gaussian and the vacuum of the smaller space. Package the chosen $c$ and its nonvanishing as an element of $\mathbb C^\times$. [The slice formula for an adapted vacuum](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l615-spacesplittingisadaptedmixedterm_omega_vacelem) · [Lean source · Choosing the nonzero vacuum factor](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=28#L26)

### L32 eq_of_integrated_zeroTerm_eq

Let $I_0$ be archimedean integration for the smaller space, $Z$ the zero-term operator, and $P^\infty$ the real vacuum projection. Suppose $I_0(v,ZP^\infty f)=I_0(u,ZP^\infty f)$ for every $f$. Use the original vacuum for $f$. Then $ZP^\infty f$ is a nonzero multiple of the smaller-space vacuum $e_0$. Cancel that multiple by linearity to get $I_0(v-u,e_0)=0$. The self-pairing and the inner-product formula for archimedean integration give $\langle v-u,v-u\rangle\langle e_0,e_0\rangle=0$. Vacuum normalization and positive definiteness of the model inner product give $v=u$. [Lean source · Comparing on the vacuum and taking the self-pairing](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=37#L32)

### L44 Space.Splitting.IsAdapted.mixedModel

The three real column blocks of the adapted frame are $L=\operatorname{real}(l_Dt^{-*})$, $K=\operatorname{real}(k_Dt)$, and $I=\operatorname{real}(\iota_D)$. Their coordinates are $\operatorname{real}(t^*l_D^\flat)$, $\operatorname{real}(t^{-1}k_D^\flat)$, and the coordinates on the smaller space. Taking the archimedean component of the adelic inverse identities gives the real decomposition into these three blocks.

The adapted zero-term lemma gives a real Fock operator $T$ such that taking the zero term after archimedean integration equals smaller-space integration with $Tv$. Define the real slice at parameter $x$ to be $T\varrho_\infty(Lx)$. To check its Heisenberg law, apply the smaller-space integration operator. The adelic mixed formula at purely real parameters gives the character and displacement. The adapted vacuum projection formula gives the Gaussian rule for the vacuum slice. The preceding lemma lets us cancel smaller-space integration in these equalities, verifying the real mixed-model conditions. [Proof · Existence of the real zero-term operator](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l395-spacesplittingisadaptedexists_real_zeroterm) · [Lean source · The real frame and mixed-slice axioms](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=56#L42)

### L60 zeroTerm_integrated

The slice in the real mixed model at parameter zero is the chosen $T$, since displacement by zero is the identity. Its defining property gives

$$
Z(I(v,f))=I_0\bigl(\operatorname{slice}(0,v),Z(P^\infty f)\bigr).
$$

[Proof · Construction of the adapted real mixed model](#l44-spacesplittingisadaptedmixedmodel) · [Lean source · The defining zero-term property](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=62#L58)

### L64 mixedTerm_integrated

Split the adelic parameter $x$ into the purely archimedean vector from the normalized parameter $\operatorname{realCoord}(x)$ and the purely finite vector $(0,x_f)$. The cross pairing between the two Heisenberg displacements along $l_Dt^{-*}$ is zero. Move the archimedean displacement to the $v$ factor of the integration and keep the finite displacement on the $f$ factor. By the zero-term identity, the former becomes the real slice at $\operatorname{realCoord}(x)$. The finite displacement and $P^\infty$ enter the adelic mixed term on the remaining data. [Proof · Zero terms and archimedean integration](#l60-zeroterm_integrated) · [Lean source · Splitting the displacement into archimedean and finite parts](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=67#L64)

### L80 Space.Splitting.thetaTerm

Fix a source point $g$ and rational matrix $\xi$. Use the target frame $x_T$ to express $\xi$ in standard coordinates $x_T^{-1}\xi$. Evaluate the source mixed term of the transformed datum $\omega_{a,b}(g,h)f$ at this parameter, then apply the theta functional of the smaller space. Denote the result by $T_\xi(h)$. [Lean source · The theta term for a rational frame](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=81#L78)

### L85 Space.Splitting.HasIntegrableTerms

For a complex weight $y$, require the nonnegative function $h\mapsto\sum_{\xi\in M_{n',p}(E)}|T_\xi(h)y(h)|$ to have a finite integral on the rational target quotient. The default is $y=1$. This is the absolute integrability condition for integrating the series of weighted mixed terms. [Lean source · Finite integral of the nonnegative absolute-value series](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=86#L83)

### L91 Space.Splitting.thetaTerm_ratEmbed_mul

For a rational target unitary element $\gamma$, write the acting group element as $(1,\gamma)(g,h)$. The source mixed-term Levi formula with source Levi identity left-multiplies the parameter by $\gamma^{-1}$ in target coordinates and leaves the Weil action of $\gamma$ on the smaller-space datum. The initial parameter is from $\gamma\xi$, so the inverse action returns it to $x_T^{-1}\xi$. The smaller-space theta functional is rationally invariant, yielding $T_{\gamma\xi}(\gamma h)=T_\xi(h)$. [Proof · The Levi formula for the source mixed term](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l325-spacesplittingsourceterm_levi) · [Lean source · Transforming the frame and canceling the rational action](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=94#L88)

### L98 Space.Splitting.exists_tsum_thetaTerm_le

Fix $g$. The operator bound after rational translation gives $\gamma$ with $\|\omega_{a,b}(g,\gamma h)\|\le C_0\operatorname{ht}_T(h)^B$. Use L91 to replace $T_\xi(h)$ by the coefficient at $\gamma h$ for $\gamma\xi$. The map $\xi\mapsto\gamma\xi$ is injective, and vectorization sends the matrices to rational indices of the Hom mixed model. Apply the operator norm of the smaller-space theta functional and the sum of mixed-term norms to obtain

$$
\sum_\xi|T_\xi(h)|
\le \|\Theta\|\,M\,\|\omega_{a,b}(g,\gamma h)f\|
\le C\|f\|\operatorname{ht}_T(h)^B .
$$

[Proof · Operator norm bound after rational translation](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean#l61-thetakernelexists_rat_norm_le_height) · [Proof · The sum of mixed-term norms](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l592-spacesplittingtsum_enorm_mixedterm_le) · [Lean source · Injective reindexing and substitution of the bound](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=106#L96)

### L111 Space.Splitting.hasIntegrableTerms_integrated_name

Let $f=I(v,\operatorname{name}_P(\Psi)e)$, with $P$ disjoint from its conjugate and $\Psi$ Schwartz–Bruhat at $P$. Assume all moments of $v$ are finite. Put $C_0=(k_D,\iota_D)$ and $C_g=g^{-1}x_S^{-1}C_0$. Assume that for $\Psi(y)\ne0$ the matrix $\operatorname{mat}(y)(C_g)_f$ has a right inverse after applying a ring homomorphism to a nonzero ring. To integrate the absolute values on $[U(T)]$, fix a finite index set $F$. For each $\xi\in F$ choose a scalar $u_\xi$ of modulus one with $u_\xi T_\xi(h)=|T_\xi(h)|$. The finite sum of absolute values is the value at $\omega_{a,b}(g,h)f$ of the complex-linear functional

$$
\ell_F=\sum_{\xi\in F}u_\xi\,\Theta\circ
 \operatorname{sourceTerm}_{x_T^{-1}\xi}.
$$

L98 holds for all data, so the norm of $\ell_F\circ\omega_{a,b}(g,h)$ is at most $C\operatorname{ht}_T(h)^B$, with constant independent of $F$ and the phases. [Lean source · Expressing the finite absolute sum as a functional value](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=124#L115)

Apply short-vector decay to each such functional with order $N=0$ and $\rho=1$. If the target height is greater than $2$, choose a short nonzero isotropic target column $d$. Take the source matrix to be a nonzero integer multiple $c$ of $C_0$, clearing the denominators of $(C_g)_f$ in advance. Its archimedean column norms are uniformly bounded for the fixed source point. Hence the product of the short column norms has the required $O(1/\operatorname{ht}_T(h))$ bound.

The rational displacement direction is $z c^*J_S$. Since $c^*J_Sk_D=0$, the source mixed parameter stays fixed. Both the smaller-space displacement and the character parameter in the source mixed-term formula are rational, so the theta value is unchanged. Write $d',c'$ for the moved coordinates. At a support point $y$, the image of $\operatorname{mat}(y)c'_f$ is right invertible because the nonzero integer scaling factor in $c$ is an adelic unit at finite places. The rational short column is nonzero, so the matrix nonvanishing lemma gives $(d'_f)^*\operatorname{mat}(y)c'_f\ne0$. The short-vector estimate now gives a uniform constant bound on the finite absolute sums. Taking the supremum over $F$ gives the same bound for the nonnegative series. The target quotient has finite measure, hence the series is integrable. [Matrix nonvanishing from right invertibility](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean#l34-spacecoordmatrix_mul_ne_zero) · [Proof · Short-vector decay](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean#l80-exists_norm_name_le) · [Proof · Displacement formula for the source mixed term](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l284-spacesplittingsourceterm_varrho) · [Lean source · Short columns, rational invariance, and finite nonvanishing](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=132#L125)

[Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=132#L111)

### L139 The action on matrix columns

Regard an $m\times p$ matrix as a family of $p$ columns of dimension $m$. Apply the given monoid action separately to each column and reconstruct the matrix. The identity and composition laws hold in every column. [Lean source · Transporting the monoid action by reindexing](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=140#L138)

### L147 Space.Splitting.centreCoeff_integral_eq_tsum

Let $y$ be continuous and assume the products of the mixed terms with $y$ satisfy the absolute integrability condition of L85. At a central element $z(M)$, the source mixed formula multiplies the term for a rational frame $\xi$ by

$$
\psi\!\left(\operatorname{tr}\bigl((-j\,\xi^*J_V\xi)M\bigr)\right).
$$

The central Fourier coefficient is defined by multiplying by $\psi(\operatorname{tr}(j\beta M))$ and taking the quotient mean. Expand the theta series in mixed terms. The central action adds only unit-modulus factors, so L85 still controls the sum and integral over the rational quotient for $V$. This permits integrating termwise and then averaging over $M$. Character orthogonality for the dual family of rational matrices leaves precisely $-j\,\xi^*J_V\xi+j\beta=0$. Since $j\ne0$, the coefficient is

$$
\sum_{\xi:\,\xi^*J_V\xi=\beta}\int_{[U(V)]}T_\xi(h)y(h)\,dh .
$$

[The sign convention for the central Fourier coefficient](/proof/notes?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean#l48-spacesplittingcentrecoeff) · [Lean source · Character orthogonality selects the rational Gram matrix](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=158#L144)

### L166 Space.Splitting.centreCoeff_eq_integral_stabilizer

Suppose $\beta=\xi_0^*J_V\xi_0$ is invertible. Let $S$ be the image in the adelic group of the rational unitary stabilizer of $\xi_0$, and let $y$ be continuous and left rationally invariant. By L91, $T_{\xi_0}(h)y(h)$ is left $S$-invariant. If $\xi^*J_V\xi=\beta$, invertibility of $\beta$ gives a left inverse for each frame. The linear map taking the columns of $\xi_0$ to those of $\xi$ is an isometry of their images. Witt extension gives a rational unitary element inducing it. Conversely, a unitary element preserves Gram matrices, so the indexing set in L147 is the orbit of $\xi_0$.

Apply quotient-measure unfolding to the absolutely integrable orbit series. It combines the sum over all frames of integrals over the rational group quotient into a single integral over the stabilizer quotient, and establishes integrability of that term there. Thus the Fourier coefficient equals $\int_{S\backslash U(V)(\mathbb A)}T_{\xi_0}(h)y(h)\,dh$. [Proof · The Fourier coefficient selects equal Gram matrices](#l147-spacesplittingcentrecoeff_integral_eq_tsum) · [Unfolding an integral over a discrete orbit](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean#l132-integral_tsum_orbit) · [Lean source · Identifying the orbit and stabilizer by Witt extension](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=175#L160)
