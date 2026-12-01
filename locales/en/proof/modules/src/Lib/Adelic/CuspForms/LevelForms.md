# Pairings, integrality, and covolumes of level forms on definite unitary groups

Write $K_H=\mathrm{levelOf}(S.\mathrm{placeAt},H)$ and let $K_1$ be the level for the trivial subgroup $H=\{1\}$. Let $G_\kappa$ be the positive definite integral Gram matrix of the weight space and set $B_\kappa(u,v)=u^*G_\kappa v$. The class sum at level $K_H$ weights each double coset representative $g$ by $1/\#\mathrm{classAut}(g)$.

### L23 LevelPlaces

Use two finite index sets for the chosen finite places and the finite places used in the twist. The combined family is injective, and the conjugate of any of its places is distinct from every place in the family. [Distinctness and the condition on conjugate places](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l107-isconjapart) · [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=27#L23)

### L29 maxCompactAt_le_levelOf

If $w$ lies outside the conjugation closure of the family $u$, then every element supported at $\{w,\bar w\}$ has component $1$ at each $u_i$. The local maximal compact subgroup at $w$ is contained in $K_f$, and its reduction at each place in the family is the identity. Hence it is contained in $\mathrm{levelOf}(u,H)$. [Identity components give membership in the level](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l130-inf_trivialon_le_levelof) · [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=31#L29)

### L35 fockLetters

Send each polynomial variable $X_{\tau,i,h}$ to $\sum_{\{a:s(a)=c,\ \mathrm{ord}(a)=h\}} X_{\tau,i,a}$. The universal property of a multivariate polynomial ring extends this assignment uniquely to a complex algebra homomorphism. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=36#L35)

### L40 letterPoly

Apply $\mathrm{toPoly}$ to turn the weight vector into a polynomial. Then perform the substitution from L35. The two maps are complex linear, so their composition is complex linear. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source#L40)

### L48 stdClassSum

In the general class sum take the left subgroup to be the finite adelic image $\Gamma_f$ of the rational points of the standard definite space. The level and the summand are the remaining arguments. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source#L48)

### L58 LevelPlaces.isConjApart_chosenPlace

Restrict the injectivity and conjugate-place condition to the left summand of the disjoint union. The inclusion of the left index set is injective, and the conjugate-place condition holds for every pair of its indices. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=59#L58)

### L62 LevelPlaces.placeAt

An index in the left summand selects a chosen place. An index in the right summand selects a twist place. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source#L62)

### L65 LevelPlaces.places

Take the range of the family in L62. It consists of all the finite places listed in the two families. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source#L65)

### L74 LevelPlaces.LevelForm

Pull back $\chi$ along the reduction homomorphism $K_H\to H$. In the space of algebraic forms of weight $(\kappa,e)$, take the subspace on which $K_H$ acts by this character. It inherits addition, complex scalar multiplication, and rational scalar multiplication by restriction. [Reduction homomorphism to the specified subgroup](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l127-levelofreduction) · [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=75#L74)

### L77 LevelPlaces. Typeclass instance L77

Forget the two subspace conditions to obtain the underlying function. At a finite adelic group element $g$ it takes values in the weight space, with coordinates indexed by the Weyl basis. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source#L77)

### L83 LevelPlaces.LevelForm.algFormRep_eq_self_of_mem

If $k\in K_1$, it reduces to the identity. Thus it lies in $K_H$ and the pulled-back character takes the value $\chi(1)=1$. The level character condition then says that $k$ fixes the form. [Action formula for an element of the level subgroup](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l182-levelspace_levelof_apply) · [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=84#L83)

### L86 LevelPlaces.LevelForm.mem_sphericalAt

If both $w$ and its conjugate lie outside the family of level places, L29 with $H=\{1\}$ gives containment of the local maximal compact subgroup in $K_1$. By L83 this subgroup fixes the form, so the form is spherical at $w$. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=87#L86)

### L90 evalForm

For fixed $g$, send the level form to its weight vector $\phi(g)$. The pointwise addition and scalar multiplication make evaluation complex linear. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source#L90)

### L92 apply_eq_evalForm

The evaluation map of L90 is the value at $g$ of the underlying function by definition. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source#L92)

### L96 LevelPlaces.LevelForm.toSmoothForm

Level forms are a subspace of smooth algebraic forms. Forgetting the level character condition is therefore the complex-linear subspace inclusion. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=97#L96)

### L101 LevelPlaces.LevelForm.innerAt

Given an automorphism $\sigma$ of the complex field, use the pairing
$$
B_\sigma(u,v)=\sigma^{-1}\!\bigl(B_\kappa(\sigma u,\sigma v)\bigr).
$$
It is semilinear in the first argument with respect to $\sigma^{-1}\circ\mathrm{conj}\circ\sigma$ and complex linear in the second. Invariance of the Gram form after applying the coefficient automorphism gives invariance under the simultaneous rational group action. Use L96 to view both level forms as smooth forms, integrate using this weight pairing, and multiply by the index $[K_f:K_H]$. [Invariance of the Gram form after applying the coefficient automorphism](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean#l121-gramform_map_weightrep) · [Construction of the smooth pairing](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FSmoothFormPairing.lean#l54-smoothpairing) · [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=104#L101)

### L108 LevelPlaces.LevelForm.innerAt_eq_stdClassSum

Right translation by $k\in K_H$ multiplies both forms by the same $\chi(\bar k)$. Since $H$ is finite, $\chi(\bar k)$ and its image under $\sigma$ are roots of unity. Multiplying both weight vectors by $\sigma(\chi(\bar k))$ therefore preserves $B_\kappa$. Thus the integrand in L101 is invariant under $K_H$. The class integral is the class sum divided by $[K_f:K_H]$, which cancels the index in the definition. The class weights are rational, so $\sigma^{-1}$ can be moved outside the entire sum, giving
$$
\mathrm{innerAt}_\sigma(\phi,\phi')
=\sigma^{-1}\!\left(\sum_{[g]} \frac{B_\kappa(\sigma\phi(g),\sigma\phi'(g))}
{\#\mathrm{classAut}(g)}\right).
$$
[Integral as a class sum at a sublevel](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l158-classintegral_eq_of_le) · [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=114#L108)

### L116 LevelPlaces.LevelForm.conj_innerAt

Apply complex conjugation to the class sum in L108 with the two forms exchanged. The weights are real, and Hermitian symmetry of $B_\kappa$ exchanges the arguments back in every term. Then apply $\sigma^{-1}$ to obtain symmetry with respect to $\sigma^{-1}\circ\mathrm{conj}\circ\sigma$. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=117#L116)

### L122 LevelPlaces.LevelForm.eq_zero_of_innerAt_self

Suppose $\mathrm{innerAt}_\sigma(\phi,\phi)=0$. After applying $\sigma$, L108 becomes a finite sum of nonnegative real numbers with positive weights. If $\phi(g)\ne0$ at some representative, then $\sigma\phi(g)\ne0$, and positive definiteness of the Gram matrix makes its contribution strictly positive. This contradicts the vanishing of the sum. The form therefore vanishes at every representative. Left equivariance under rational points and the right level character propagate those zero values across each double coset, giving $\phi=0$. [Positive definiteness of the Gram matrix](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l177-weylgram_posdef) · [A nonnegative class sum with a positive term is positive](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l138-classsum_pos) · [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=125#L122)

### L127 LevelPlaces. Typeclass instance L127

Take $\sigma=\mathrm{id}$. The pairing in L101 is conjugate linear in the first argument and linear in the second. L116 gives Hermitian symmetry, L108 gives nonnegative diagonal values, and L122 gives definiteness. The standard inner product space construction gives the norm $\|\phi\|=\sqrt{\langle\phi,\phi\rangle}$ and the corresponding normed additive group. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=130#L127)

### L132 LevelPlaces. Typeclass instance L132

Use the pairing in L127 and the norm it induces to obtain the complex inner product space structure. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source#L132)

### L134 LevelPlaces. Typeclass instance L134

Finiteness of the family of places makes $K_H$ open. Apply the finite-dimensionality lemma for smooth algebraic level forms to this open level and the pulled-back character. [Openness of the level subgroup](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l138-isopen_levelof "Starts at the first subsection for these definitions or lemmas") · [Finite-dimensionality of the space of smooth level forms](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FFormRepresentation.lean#l29-spacefinite_formtranslation_levelspace) · [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source#L134)

### L138 LevelPlaces.isOfFinOrder_level_char

The reduction of a level element lies in the finite group $H$, so some positive power is the identity. Applying $\chi$ gives the same power of the pulled-back character value equal to $1$. Thus that value has finite multiplicative order. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=139#L138)

### L143 LevelPlaces. Typeclass instance L143

The subgroup $K_1$ is open and contained in $K_H$. In the subspace topology of $K_H$, the subgroup $K_1$ is a neighborhood of the identity. Every element of this neighborhood reduces to $1$, so the pulled-back character is identically $1$ there. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=145#L143)

### L150 LevelPlaces.map_inner_self_eq

Write $\sigma'=\mathrm{conj}\circ\sigma\circ\mathrm{conj}$. Apply $\sigma$ to the usual inner product of $\phi$ with itself. The Gram entries are integers and the class weights are rational, so the new class sum uses $B_\kappa(\sigma'\phi(g),\sigma\phi(g))$ at each representative. By hypothesis, the second vector is $c\,a(g)$ times the reindexed $B(g)$, and the first is $c'\,a'(g)$ times the same reindexed vector. Under the permutation $p$, the Gram rows and columns are transported by the same bijection. The resulting pairing is
$$
\overline{c'}c\,\overline{a'(g)}a(g)\,B_{\mathrm{transported}\ \kappa}(B(g),B(g)).
$$
The middle two factors multiply to $1$. Summing over the classes gives $\sigma(\langle\phi,\phi\rangle)=\overline{c'}c\langle B,B\rangle$. [Gram matrix under reindexing of infinite places](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l101-polyrepweylgram_eq_submatrix) · [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=156#L150)

### L164 LevelPlaces.LevelForm.normSqAt

At each double coset representative, take the squared Gram norm of the weight vector after applying $\sigma$ coordinatewise. Sum these squares with the class weights at $K_H$. The result is a nonnegative real number, since the weights are positive and each squared norm is nonnegative. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source#L164)

### L168 LevelPlaces.LevelForm.norm_map_inner_le

Write $\sigma'=\mathrm{conj}\circ\sigma\circ\mathrm{conj}$. Move $\sigma$ inside the usual inner product's class sum. As the Gram matrix has integer entries, the summand at each representative uses the mixed pairing $B_\kappa(\sigma'\phi'(g),\sigma\phi(g))$. The triangle inequality and Cauchy–Schwarz in each weight space bound the absolute value by
$$
\sum_{[g]} w_g\,\|\sigma'\phi'(g)\|_{G_\kappa}\,\|\sigma\phi(g)\|_{G_\kappa}.
$$
Multiply the two sequences of norms by $\sqrt{w_g}$ and apply Cauchy–Schwarz for finite sums. The result is $\sqrt{\mathrm{normSqAt}_\sigma(\phi)}\sqrt{\mathrm{normSqAt}_{\sigma'}(\phi')}$. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=173#L168)

### L177 gramForm_mem_embValRing

Choose a rational point $\gamma$ to move $g$ to $g'=\operatorname{embFin}(\gamma)g$, which is integral at every place above $\ell$. Transform $u,v$ into $u',v'$ by the weight representation. Covariance preserves both gauge bounds, and Gram invariance gives $B_\kappa(u',v')=B_\kappa(u,v)$. At $g'$ the gauge bound of $1$ is equivalent to a bound of $1$ on each coordinate's $\ell$-adic absolute value. The first vector uses $j\circ\mathrm{conj}$ and the second uses $j$, so every $\overline{u'_i}$ and $v'_i$ lies in $O_j$. The entries of $G_\kappa$ are integers and also lie in $O_j$. Hence $\sum_{i,k}\overline{u'_i}(G_\kappa)_{ik}v'_k\in O_j$. [Making a group element integral above a specified prime](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean#l21-exists_mul_mem_integralabove) · [Left equivariance of the gauge](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean#l29-weylgauge_embfin) · [Coordinate criterion at an integral group element](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean#l44-weylgauge_le_one_iff) · [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=182#L177)

### L186 LevelPlaces.LevelForm.integralForms

In the space of smooth forms take the $O_j$-submodule with gauge at most $1$ at shift $1$. Pull it back along the inclusion of L96. This gives the level forms satisfying $\mathrm{weylGauge}(g,\phi(g))\le1$ for every $g$. [Integral submodule of smooth forms](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean#l54-gaugele "Starts at the first subsection for these definitions or lemmas") · [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=188#L186)

### L192 LevelPlaces.LevelForm.norm_inner_le_one

Suppose $\phi$ is integral under $j\circ\mathrm{conj}$ and $\phi'$ under $j$. By L177 the Gram pairing at each double coset representative belongs to $O_j$. Multiply the class sum in L108 at $\sigma=\mathrm{id}$ by $A$. Each new weight $A/\#\mathrm{classAut}(g)$ is an integer by the divisibility hypothesis. The valuation ring is closed under multiplication by integers and finite sums, so $A\langle\phi,\phi'\rangle\in O_j$, equivalently its image under $j$ has absolute value at most $1$. [Clearing class sum denominators by an integer multiple](/proof/notes?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean#l108-smul_classsum_mem) · [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=195#L192)

### L201 LevelPlaces.LevelForm.pairingMatrix

The $(i,l)$ entry is the standard class sum of $B_\kappa(\sigma_i y_i(g),\sigma_l y_l(g))$. The pairing conjugates the first argument and is linear in the second. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=202#L201)

### L206 LevelPlaces.LevelForm.covolumeSq

Use the same $\sigma$ for every $\sigma_i$ in L201. The squared covolume of the family at $\sigma$ is the absolute value of the determinant of the resulting matrix. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source#L206)

### L211 LevelPlaces.LevelForm.posSemidef_pairingMatrix

Fix a representative $g$. Let column $i$ of $T_g$ be $\sigma_i y_i(g)$. The pointwise pairing matrix is $T_g^*G_\kappa T_g$. Positive definiteness of $G_\kappa$ makes $v^*T_g^*G_\kappa T_gv$ nonnegative for every column vector $v$. Thus the pointwise matrix is positive semidefinite. The class sum is a finite sum of such matrices with nonnegative weights and remains positive semidefinite. [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=215#L211)

### L219 LevelPlaces.LevelForm.norm_map_det_gram_le

Suppose the squared covolume of $y$ is at most $e^V$ at every complex field automorphism. Fix $\sigma$ and put $\sigma'=\mathrm{conj}\circ\sigma\circ\mathrm{conj}$. Form the L201 matrix for two copies of $y$, using $\sigma'$ on the first and $\sigma$ on the second. The resulting block matrix is positive semidefinite by L211. Since $\sigma(\bar v)=\overline{\sigma'v}$ and $\sigma$ fixes the class weights and the entries of $G_\kappa$, the upper right block $A$ is the original Gram matrix with $\sigma$ applied entrywise. Therefore $\det A=\sigma(\det\operatorname{Gram}(y))$. The absolute determinants of the diagonal blocks are the values of $\mathrm{covolumeSq}$ at $\sigma'$ and $\sigma$. The determinant Cauchy–Schwarz inequality for positive semidefinite block matrices gives
$$
|\det A|^2\le \mathrm{covolumeSq}(y,\sigma')\,
                          \mathrm{covolumeSq}(y,\sigma)\le e^{2V}.
$$
Take the nonnegative square root to obtain the bound. [Determinant Cauchy–Schwarz inequality for a positive semidefinite block matrix](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean#l78-norm_det_sq_le_of_possemidef) · [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=223#L219)

### L229 LevelPlaces.LevelForm.covolumeSq_le

Suppose the $k$ forms in $z$ have squared norm at most $e^\beta$ at $\sigma$. By L211 the pairing matrix is positive semidefinite. Its diagonal entry at $a$ is $\mathrm{normSqAt}_\sigma(z_a)\ge0$. Hadamard's inequality bounds the absolute determinant by the product of these entries, so the squared covolume is at most $e^{k\beta}$. [Hadamard's determinant inequality](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l125-hadamard_det_inequality) · [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=233#L229)

### L237 LevelPlaces.LevelForm.covolumeSq_elim_le

Split the pairing matrix of $y\oplus z$ into blocks corresponding to the two families. It is positive semidefinite and its diagonal blocks are the pairing matrices of $y$ and $z$. Fischer's inequality bounds its absolute determinant by the product of the absolute determinants of those blocks. The given bound $e^V$ and the bound $e^{k\beta}$ from L229 give $e^{V+k\beta}$. [Fischer's determinant inequality](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l111-fischer_det_inequality) · [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean&view=source&end=239#L237)
