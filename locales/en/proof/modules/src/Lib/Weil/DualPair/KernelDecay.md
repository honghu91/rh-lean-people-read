# Short isotropic vectors and decay of theta kernels

Let $S,T$ be Hermitian spaces with frames $X_S,X_T$. The standard adelic form has the designated diagonal signature at infinity and is the identity at finite places. The finite function $\Psi$ depends only on coordinates at $P$, a set of places disjoint from its conjugate. A finite character first annihilates a suitable mean. Short vectors then bound the remaining small displacement at infinity. [Definition · Standard adelic form](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l126-stdform) · [Proof · The adelic Heisenberg character](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FAdelicHeisenberg.lean#l20-adelicheis)

### L20 Space.coordMatrix

Embed the rational matrix $c$ entrywise in the adeles, apply $X_S^{-1}$ to pass to standard coordinates, and then apply $g^{-1}$ to enter the moved coordinates. The result is $c'=g^{-1}X_S^{-1}c$. [Lean source · Rational matrix in coordinates moved by the group element](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=20#L18)

### L27 Space.mul_coordMatrix_ne_zero

Suppose $c\ne0$, $X$ is an invertible adelic matrix, and the image of the finite matrix $M$ under a ring homomorphism $\phi$ into a nonzero ring has a left inverse. If $X_f^*M c'_f=0$, first apply $\phi$ entrywise. The image of $X_f^*$ remains invertible. Cancel the image of $M$ with its left inverse to see that the image of $c'_f$ is zero. Multiply back by the images of $g$ and the frame. It follows that all the rational entries of $c$ map to zero under $E\to R$. This is a unital map from a field to a nonzero ring, hence injective, a contradiction. [Lean source · Canceling in the target ring](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=32#L24)

### L34 Space.coordMatrix_mul_ne_zero

Suppose the transpose of the image of $M$ has a left inverse. If $(c'_f)^*M X_f=0$, take the conjugate transpose to obtain $X_f^*M^*c'_f=0$. Apply the homomorphism $\phi\circ\operatorname{conj}$ to $M^*$. Its image is $\phi(M)^{\mathsf T}$, which has a left inverse. The preceding lemma now gives a contradiction. [Lean source · Absorbing conjugation into the ring homomorphism](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=37#L34)

### L41 Space.exists_short_isotropic

Let $H=\operatorname{ht}_S(g)>2$. The truncated first minimum of the moved lattice is $\lambda_1=1/H$, with $2\lambda_1<1$. Since $2\lambda_1$ strictly exceeds the positive minimum, its ball contains a nonzero lattice vector $x$. Its archimedean coordinate norm is at most $2/H<1$. The finite coordinates are integral and the product of the two archimedean norms is less than $1$. Apply the short-vector pairing lemma to $x$ paired with itself to get $x^*J_Sx=0$. Form a one-column matrix from $x$. [Proof · Vanishing of the pairing of two short lattice vectors](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean#l65-form_eq_zero_of_norm_mul_lt_one) · [Lean source · Selecting a short isotropic vector from the height](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=47#L39)

### L52 apply_vecAtPoint

For the rational displacement $\gamma'=X_S^{-1}\gamma$, the quasi-periodicity of theta evaluation gives $\beta(\gamma',x)\widetilde f(\gamma'+x)=\widetilde f(x)$. At $x=0$ the bicharacter factor is $1$, so $\widetilde f(\gamma')=\widetilde f(0)$. [Proof · Quasi-periodicity under rational displacement](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l175-spaceapply_vecatpoint_add) · [Lean source · Specializing the quasi-period formula at zero](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=53#L52)

### L60 name_eq_zero_of_invariant

Suppose the continuous linear functional $\ell$ is invariant under every Heisenberg displacement of the form $XzY^*\varepsilon_S$. Suppose also that $\Psi(y)\ne0$ implies that $X_f^*(\operatorname{mat}y)Y_f$ is nonzero. Fix such a $y$ and a nonzero $(i,j)$ entry $a$ in this matrix. Let $K$ be the finite matrix formed by multiplying column $i$ of $X$ by the conjugate transpose of column $j$ of $Y$. Then $a=K^*\cdot y$, using the pairing after vectorizing the matrices. [Lean source · Writing the nonzero entry as a character pairing](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=66#L57)

Since $a$ is nonzero, some finite adele $u$ makes $ua$ nonintegral. Character self-duality of the integral lattice gives an integral $v$ with $\psi_0(uv a)\ne1$. The map $y'\mapsto\psi_0(uv K^*\cdot y')$ is locally constant, so on a neighborhood of $y$ it takes this same nontrivial value $\lambda$.

Take the indicator of any $P$-coset whose projections to $P$ lie in this neighborhood. In the Schrödinger model the normalized finite direction $\overline{uv}\,e_{\bar P}K$, supported on $\bar P$, multiplies the indicator by $\lambda$. This displacement is obtained by putting the purely finite parameter $\alpha\,e_{\bar P}\overline{uv}$ in the $(i,j)$ entry of $z$, since the finite standard form is the identity. Invariance of $\ell$ therefore makes the value of the functional on the coset contribution equal to its $\lambda$ multiple. As $\lambda\ne1$, the value vanishes. [Proof · Character self-duality of the standard integral lattice](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l43-forall_psi₀_mul_eq_one_iff) · [Proof · A conjugate-supported Schrödinger displacement acts by modulation](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l207-isschwartzbruhatschrodingeract_star) · [Lean source · Annihilation on cosets by a nontrivial phase](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=72#L66)

Choose such a neighborhood at every point where $\Psi$ is nonzero. The Schwartz–Bruhat coset criterion puts the function in the span of such indicators, each of which gives zero under the corresponding action followed by $\ell$. Linearity gives $\ell(\operatorname{name}_P(\Psi)f)=0$. [Proof · Testing subspace membership on integral cosets](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l151-isschwartzbruhatmem_of_cosets)

[Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=72#L60)

### L80 exists_norm_name_le

Let $f_0$ lie in the finite part and put $f_P=\operatorname{name}_P(\Psi)f_0$. Fix $g,h$ and set $L=\ell\circ\omega_{a,b}(g,h)$. Assume $\|L\|\le Y(\rho H)^A$ with $\rho\ge1,H>0$. Define the archimedean Fock functional $J(v)=L(I(v,f_P))$, where $I$ is the archimedean integration operator. Its operator norm bound gives $\|J\|\le C_0(\rho H)^A$. To apply the small-displacement estimate of order $N+A$ to $J$, choose radius $t=C_1\rho/H$ with $C_1\ge2$. The estimate asks for a displacement bound only when $t<1$. In that case $H>2$, so the assumed short matrices $d,c$ are available. [Proof · Bounds from small displacements and moments](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean#l19-exists_enorm_le_mul_weightednorm_of_sub) · [Lean source · Reduction to a Fock functional at a shrinking radius](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=99#L74)

Let $d',c'$ denote the moved standard coordinates and put $K(z)=d' z(c')^*\varepsilon_S$. The columns of at least one of $d,c$ span a totally isotropic subspace, so the image of $K$ is totally isotropic for the Hom form. The Heisenberg factor between $K(z)$ and $K(w)$ is $1$. Hence $z\mapsto\varrho(K(z))$ is an additive action. By Weil covariance, a displacement with rational parameter $z$ conjugates under $\omega_{a,b}(g,h)$ to one of the assumed rational directions. Thus $z\mapsto L(\varrho(K(z))f)$ is periodic under rational matrices, and it has a Haar mean on the compact quotient. [Lean source · Periodicity from isotropy and rational invariance](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=108#L100)

In the case where the finite nonvanishing condition holds, the averaged functional

$$
\bar L(f)=\operatorname{mean}_{z\bmod M_{p,q}(E)}L(\varrho(K(z))f)
$$

is invariant under all $\varrho(K(z))$ by translation invariance of the compact quotient mean. Heisenberg operators are isometries, giving an operator norm bound for this continuous functional. By L60, $\bar L$ annihilates the image of $\operatorname{name}_P(\Psi)$. Since archimedean integration commutes with the finite action, it annihilates $I(v,f_P)$ in particular. Therefore if the differences $L(f)-L(\varrho(K(z))f)$ are bounded for all $z$ by $B$ in absolute value, averaging at $f=I(v,f_P)$ gives $|L(f)|\le B$. The other branch of the hypothesis supplies the same implication directly. [Proof · Translation invariance of the quotient mean](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPeriodicMean.lean#l54-quotmean_translate) · [Lean source · Turning displacement differences into a coefficient bound](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=116#L109)

Next reduce the difference for arbitrary $z$ to an archimedean displacement of norm at most $t$. Since $f_P$ lies in the finite part, it is fixed on a neighborhood of the zero finite displacement. Compactness of the standard integral lattice and the integer scaling lemma give a positive integer $m$ such that $m\alpha^{-1}\widehat{\mathcal O}_E^{n'n}$ lies in that neighborhood and therefore fixes $f_P$. Subtract a rational matrix from $z/m$ to obtain a representative $z_0$ in the fundamental domain, with uniformly bounded archimedean coordinates and integral finite coordinates. Periodicity permits replacing $z$ by $m z_0$.

The finite coordinates of $d',c'$ are integral, so the normalized finite component of $K(m z_0)$ is in the chosen neighborhood and fixes $f_P$. The archimedean and finite parts are orthogonal. The remaining archimedean displacement acts on the $v$ factor of $I(v,f_P)$. Each Fock coordinate is bounded by the product of $m$, the radius of the fundamental domain, a fixed scale, and the short column norms. The column-norm product is at most $2Z\rho/H$, so a uniform choice of $C_1$ bounds the archimedean displacement by $C_1\rho/H=t$. The bound on differences for archimedean displacements of radius at most $t$ therefore controls the differences for all adelic parameters above. [Proof · A bounded fundamental domain for rational points in the adeles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l104-exists_hasfunddomain_toadele) · [Proof · Local constancy of finite displacements](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean#l36-spaceislocallyconstant_rho_finvec) · [Lean source · Reduction to an archimedean displacement](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=132#L117)

The small-displacement lemma now gives $|J(v)|\le C_2(\rho H)^A t^{N+A}M_{N+A}(v)$, where $M_{N+A}(v)$ is the finite weighted moment. Substitute $t=C_1\rho/H$ and multiply by $H^N$. The powers of $H$ cancel, yielding $|J(v)|H^N\le C M_{N+A}(v)\rho^{N+2A}$. [Lean source · Combining the radius, moderate growth, and moment bounds](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=98#L94)

[Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=132#L80)

### L141 pairTheta_decay_of_onto

Assume that wherever $\Psi$ is nonzero the associated finite matrix has a right inverse after a fixed homomorphism of finite adelic rings, so its transpose has a left inverse. Take $H=\operatorname{ht}_T(h)$ and $\rho=\operatorname{ht}_S(g)$. Moderate growth of the theta kernel gives the operator bound of L80. If $H>2$, choose a short nonzero isotropic column $d$ in the target lattice with norm at most $2/H$. Choose a rational basis $c$ for the source lattice whose column norms are bounded by a constant times $\rho$. Their products satisfy the short-column bound, and invariance of theta evaluation under rational shifts supplies the required rational invariance for maps that factor through $c$.

The moved coordinates $c'$ of the source basis form an invertible matrix. At any point where the finite function is nonzero, apply L34 with this invertible matrix and the short target column to get $(d'_f)^*(\operatorname{mat}y)c'_f\ne0$. Hence L80 applies. Set $M=N+A$ and $B=N+2A$. When the moment of order $M$ is finite this gives

$$
|\theta_{a,b}(I(v,\operatorname{name}_P(\Psi)e))(g,h)|\,\operatorname{ht}_T(h)^N
\le C M_M(v)\operatorname{ht}_S(g)^B .
$$

[Proof · Bounding the columns of a rational basis by the first minimum](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l126-spaceexists_short_basis_matrix) · [Lean source · Decay at the target from right-invertible finite support](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=148#L136)
