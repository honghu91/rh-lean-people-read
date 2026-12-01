# Conjugate Weyl representations and weights of algebraic forms

Choose tableau data $\kappa_\tau$ and a determinant exponent $e_\tau$ for each archimedean place. The conjugate Weyl representation takes entrywise complex conjugates of the group matrices and acts by the Schur matrix and determinant powers of this weight. The rational-point formula, Gram pairing, and integrality conditions describe this action and its finite components. [Multiplication and change of coefficients for Schur matrices](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l155-schur_map)

The Gram pairing comes from the expansion of the Weyl kernel in both bases. [Construction of the Gram matrix](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l91-topoly_weyleval) · [Proof of positive definiteness](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l177-weylgram_posdef)

After a finite level is fixed, double-coset representatives can be used to specify the values of an algebraic form. [Evaluation isomorphism with trivial stabilizers](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean#l109-freelevelequiv)

### L20 conjWeylMatrix

For a tuple $g=(g_\tau)$, first view each unitary element in the underlying general linear group, then take entrywise complex conjugates. Forming the Weyl matrix of weight $(\kappa,e)$ gives $\rho(g)=\rho_{\mathrm{Weyl}}(\bar g)$. Each operation respects group multiplication. [Lean source · Composing entrywise conjugation with the Weyl action](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=21#L18)

### L25 conjWeylRep

Interpret the matrix from L20 as the linear map of left multiplication on column vectors of tableau coordinates. Matrix multiplication corresponds to composition of linear maps, giving a complex linear representation. [Lean source · From a matrix homomorphism to a linear representation](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=26#L23)

### L29 decrPosition

For an integer vector $l$, the decreasing position of coordinate $i$ is the number of coordinates strictly greater than $l_i$. When the values are distinct, this is its position in decreasing order, counted from zero. [Lean source · Counting the strict inequalities](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=29#L28)

### L33 highestVector

At each place form a $0,1$ array with a $1$ in row $i$ exactly at the column specified by L29. The tableau coordinate vector obtained by evaluating the basis polynomials on these arrays is the highest vector for the given parameter. [Lean source · Using decreasing positions to construct the evaluation array](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=33#L31)

### L37 hcParameter

At rank $N$, archimedean place $w$, and position $p$, the determinant exponent $e_w$ and diagram weight $\sum_{p<h<N}\kappa_w(h)$ give the highest-weight component. Adding the half-sum of positive roots and multiplying by $2$ gives the parameter $2(e_w+\sum_{p<h<N}\kappa_w(h))+N-1-2p$. [Lean source · Twice the parameter after adding the half-sum of positive roots](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=37#L35)

### L41 IsHCParam

At each place require $l_w$ to be injective and each value to be a parameter from L37 at some $0\le p<N$. The diagram weight is nonincreasing in the position and the root correction strictly decreases, so the allowed parameter values strictly decrease. There are as many positions as coordinates. Injectivity therefore gives a permutation of these parameters. [Lean source · Injectivity and the allowed parameter positions](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=41#L39)

### L47 gramForm

Let $G_\kappa$ be the integer Gram matrix of the tableau basis. The complex pairing is $(u,v)\mapsto u^*G_\kappa v$, given by conjugation in the first argument followed by matrix multiplication and the dot product. It is conjugate linear in the first argument and linear in the second. [Lean source · Composing conjugation, the Gram matrix, and the dot product](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=48#L45)

### L50 gramForm_apply

Expanding the three maps in L47 gives the matrix formula $u^*G_\kappa v$. [Lean source · Evaluating the Gram form](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source#L50)

### L54 nablaBasis_eq_one

If $\kappa$ is supported on full-rank height, all columns at the smaller heights used to define the basis polynomial contribute empty products. Thus every basis polynomial is the empty product $1$. [Lean source · All column multiplicities below full rank are zero](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=55#L54)

### L57 schur_eq_one

In the situation of L54, every equal-rank row substitution fixes the constant basis polynomials. The identity matrix gives their expansion, so uniqueness of the Schur coefficients gives the identity Schur matrix. [Lean source · Applying expansion uniqueness to the constant basis](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source#L57)

### L66 Space.weightRep

For a rational unitary element $\gamma$, use the rational embedding of the framed space, take its archimedean components, and act on the weight space by L25. This gives the complex linear weight representation of the rational group. [Lean source · Composing the rational embedding, archimedean projection, and Weyl representation](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=67#L64)

### L72 AlgForm

An algebraic form for the standard positive definite space is a function from the finite adelic unitary group to the weight space. Its right stabilizer must be open, and it must satisfy $\phi(\gamma_f g)=\rho(\gamma)\phi(g)$ at rational points. Here $\gamma_f$ is the finite component of the rational point and $\rho(\gamma)$ is the weight action of L66. [Lean source · Smooth equivariant functions for the finite rational embedding](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=72#L70)

### L76 algFormRep

A finite adelic group element $h$ sends $\phi$ to $g\mapsto\phi(gh)$. Right translation preserves the rational left covariance and conjugates the open right stabilizer, so it preserves the space of algebraic forms. [Lean source · Right translation on smooth forms](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=76#L74)

### L81 weylGauge

At $g$, take the local matrices of $g^{-1}$ first. The matrix for $\tau$ is read at the place determined by the complex embedding, CM conjugation, and the $p$-adic embedding, and is mapped to a $p$-adic matrix. The Weyl matrix of weight $(\kappa,e)$ acts on the entrywise image of $\xi$. The largest $p$-adic absolute value of its coordinates is the gauge. [Lean source · Applying the $p$-adic Weyl action and taking the coordinate norm](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=82#L78)

### L88 integralAbove

Take all finite places $w$ whose corresponding prime ideals contain the integer $p$. Require the component matrix and its inverse to be integral there. The elements satisfying this condition form the local level above $p$. [Lean source · Restricting integral local level to the places above $p$](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=89#L86)

### L95 weylRep_map

A Weyl matrix is a Schur matrix multiplied by integer powers of invertible determinants. The Schur matrix respects change of coefficients, and a ring homomorphism preserves determinants and integer powers of units. Thus mapping the underlying matrices and then forming the Weyl matrix agrees with mapping that matrix entrywise. [Lean source · Changing coefficients in the Schur matrix and the determinant twist](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=97#L95)

### L99 weylRep_entry_mem

If the matrix at every place is integral and invertible over the subring $A$, view them as invertible matrices with entries in $A$. Form the Weyl matrix over $A$. The inclusion $A\to R$ maps it to the original Weyl matrix by L95, so the entries belong to $A$. [Lean source · Constructing the Weyl matrix over the subring](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=100#L99)

### L102 stdSpace_ratEmbed_apply

The standard space has frame $I$, so the rational embedding requires no change of frame by conjugation. The archimedean component at $w$ is obtained by applying the complex embedding $\Phi_w$ to the rational matrix entries. [Lean source · Rational embedding in the identity frame](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=103#L102)

### L105 stdSpace_weightRep_apply

Insert L102 into L66. The archimedean matrix is evaluated at $\Phi_\tau$ and then conjugated entry by entry. A complex embedding intertwines CM involution with complex conjugation, so this amounts to mapping the original rational matrix along $\Phi_\tau\circ\mathrm{conj}$. Finally apply the Weyl matrix to $v$. [Lean source · Moving entrywise conjugation to the CM involution](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=107#L105)

### L111 gramForm_conjWeylRep

When the $x_\tau$ are ordinary unitary matrices, the $\bar x_\tau$ are unitary as well. Compatibility of the Schur matrices with the Gram form gives $S_\kappa(\bar x)^*G_\kappa S_\kappa(\bar x)=G_\kappa$. The determinant twist has modulus one, and its factors cancel in the pairing. Hence $\rho(x)$ preserves the Gram form. [Lean source · The Schur adjoint identity and unit-modulus determinant twist](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=115#L109)

### L117 map_weightRep

Apply the coefficient map $\sigma$ to the formula of L105. Matrix action and formation of the Weyl matrix both commute with it, by the ring homomorphism laws and L95. Thus the complex embeddings become $\sigma\circ\Phi_\tau$ and the input vector is mapped entrywise. [Lean source · Applying the coefficient map to the rational weight action](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=119#L117)

### L121 gramForm_map_weightRep

For a rational unitary element $\gamma$, each $\sigma\circ\Phi_\tau$ is still a complex embedding of the CM field. It intertwines the field involution with complex conjugation, and the image of $\gamma$ is still unitary. By L117, the mapped weight action is the conjugate Weyl action of these unitary matrices. Apply L111 to the entrywise images of $u,v$ to obtain the Gram invariance. [Lean source · Applying Gram invariance to the unitary matrices under the new embeddings](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=124#L121)
