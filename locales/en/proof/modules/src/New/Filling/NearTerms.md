# Sublattice bounds, unipotent approximation, and frame arithmetic for near terms

Write $o=\varrho$, $n=o+1$, $k=|\kappa|$, $f=|\Sigma_\infty(E)|$, and $F=(e_0,\ldots,e_{o-1},z)$. Let $J$ be the standard form over the number field and put $Z(\gamma)=F^*J\gamma F$. A near term has a witness at the infinite places such that both the witness and its translated point lie in the frame box and satisfy the cutoff. We bound positive definite sublattices and their orthogonal complements, then use finite-place congruences to constrain the frames. [Frames and changes of basis at the infinite places](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean) · [Definition of a near term](/proof/notes?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean#l106-fillingboxedpoints "Starts at the first subsection for these definitions or lemmas")

A sublattice discriminant is computed with the Gram determinant of a primitive lattice basis. At the infinite places we bound pairings by the norms of the translated frame vectors. [Lattice bases and discriminants](/proof/notes?file=src%2FNew%2FFilling%2FGramLiouville.lean#l49-fillingsublatticebasis) · [Norm bound for the frame pairing](/proof/notes?file=src%2FNew%2FRealPlace%2FFrameNorm.lean#l92-norm_realframegram_le_mul)

## Siegel's lemma and sums of reciprocal sublattice discriminants

### L27 Filling.siegel_lemma

Work in the positive definite space $E^k$. Fix a finite-adelic unitary matrix $u$ with associated lattice $L=E^k\cap u\widehat{\mathcal O}^{\,k}$. Let $V\subseteq E^k$ have codimension $s$ and let $d=\operatorname{disc}(L\cap V)$. Choose bases of $V$ and $V^\perp$ over the number field and change their bases at the finite places so that the resulting columns are primitive integral columns in the $u^{-1}$ coordinates. Write $Y$ for the basis matrix of $V^\perp$ and $a\in\mathrm{GL}_s(\mathbb A_f)$ for its finite-adelic change of basis. Then $Ya$ generates the finite completion of the lattice in the orthogonal complement. [Lean source · Choose rational bases and primitive finite-adelic columns for both complements](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=36#L27)

The orthogonal complement also has discriminant $d$. Apply the Jacobi discriminant identity to the two complementary families of columns moved to integral coordinates, where the ambient Gram matrix is the identity. They are orthogonal because $u$ is unitary. The relative index of the first family in its saturation is one because the columns are primitive, and the auxiliary block is empty. Thus the generalized indices of the Gram determinants agree. Taking positive square roots gives equality of the discriminants. [Lemma · Complementary discriminants in a unimodular lattice](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean#l76-fillingjacobi_perp_discriminant) · [Lean source · Apply the identity to primitive orthogonal complements](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=40#L36)

At each infinite place $v$, choose an invertible matrix $r_v$ for which the columns of $Y_vr_v$ are orthonormal. Then $|\det r_v|^2=\det(Y_v^*Y_v)^{-1}$. Use the infinite matrices $r_v$ and the finite matrix $a$ to form $A\in\mathrm{GL}_s(\mathbb A_E)$. At a complex place the determinant contributes its absolute value squared, and the finite contribution is $[\det a]^{-1}$. Therefore

$$
|\det A|_{\mathbb A_E}
=\left(\prod_v\det(Y_v^*Y_v)\,[\det a]\right)^{-1}=d^{-1}.
$$

[Lean source · Make the columns isometric at infinity and compute the determinant norm](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=60#L41)

Apply the adelic Minkowski second theorem to $A$ to obtain a basis $b_i$ of $E^s$ and integers $m_i$. The finite coordinates $a^{-1}b_i$ are integral, so $X_i=Y b_i$ belongs to $L$. At each infinite place $\|Y_v b_i\|=\|r_v^{-1}b_i\|$, so the combined Euclidean norm $\|X_i\|$ is at most $2^{m_i}$. These independent columns span $V^\perp$, and their common orthogonal complement is $V$. The determinant estimate in Minkowski's theorem gives

$$
(\prod_i\|X_i\|)^{2f}
\le 2^{2f\sum_i m_i}
\le (8fs\,\mathrm{rd}_E)^{fs}\,d .
$$

Empty products and the empty determinant are both $1$. [Proof · Adelically formulated Minkowski second theorem](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l161-minkowski_second) · [Lean source · The integral vectors, their common kernel, and their norm product](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=60#L42)

[Lean source](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=60#L27)

### L65 Filling.tsum_sublatticeDisc_inv_le

Keep the lattice $L$. For each subspace $V$ of codimension $s$, choose an ordered tuple $(X_1,\dots,X_s)$ of the preceding integral vectors. The common orthogonal complement recovers $V$, so this assignment to tuples is injective. Raise the Siegel product bound to the power $k+1$ and rearrange to get

$$
\operatorname{disc}(L\cap V)^{-(k+1)}
\le (8fs\,\mathrm{rd}_E)^{fs(k+1)}
\prod_{i=1}^s\|X_i\|^{-2f(k+1)} .
$$

[Lean source · Place the subspace weight in the fiber of the chosen tuple of integral vectors](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=83#L73)

In the standard space at infinity of real dimension $2fk$, every nonzero lattice point has norm at least one. Any two distinct lattice points also have distance at least one since their difference is a nonzero lattice point. The exponent $2f(k+1)$ exceeds the dimension by at least two. The reciprocal-power sum bound for separated points gives

$$
\sum_{X\in L\setminus\{0\}}\|X\|^{-2f(k+1)}\le 5^{2f(k+1)}.
$$

Enlarge the tuple sum to all $s$-tuples of nonzero lattice points. The summands are nonnegative, so factor the sum into $s$ separate sums and combine the two preceding estimates to get $(200fs\,\mathrm{rd}_E)^{fs(k+1)}$. If $s\le k$, replacing $s$ by $k$ in the base gives the stated bound $(200fk\,\mathrm{rd}_E)^{fs(k+1)}$. For $s=0$ the empty product is one. If $s>k$ there are no subspaces of the specified codimension and the original sum is zero. [Lemma · Reciprocal-power sums over separated lattice points](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l141-tsum_inv_pow_le_of_separated) · [Lean source · Bound the tuple sum by a product of single-vector sums](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=83#L69)

[Lean source](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=83#L65)

## Strong approximation for the unipotent group and trivial class stabilizers

### L89 A finite-adelic element of trace one

The finite-adelic image of $1/2$ is fixed by conjugation, so its sum with its conjugate is one. [Lean source · The trace-one instance](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=89#L87)

### L94 besselU_dense

The rational unipotent group is dense in the finite-adelic unipotent group. Decompose a finite-adelic point by the flag levels. The single-level intersections in and beyond the middle layer that act trivially on the middle quotient are trivial. In the other cases the single-level elements have a Heisenberg parametrization by free coordinates and one skew-adjoint coordinate. Approximate the free coordinates with elements of $E$ using the density of $E$ in $\mathbb A_f$. For the skew-adjoint coordinate, the continuous map $a\mapsto a-\bar a$ is onto the skew-adjoint subspace, since for a skew-adjoint $z$ one can take $a=z/2$. [Lemma · The number field is dense in its finite adèles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l134-denserange_algebramap_finadele) · [Lean source · Induct along the flag and approximate the parameters on each level](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=106#L94)

The entries of the Heisenberg matrix depend continuously on the parameters. The construction over the number field followed by the finite-adelic embedding agrees with construction directly over the finite adèles. Thus every single-level element is in the closure of the rational unipotent image. This closure is a subgroup and contains their products, which exhaust the finite-adelic unipotent group. [Lean source · Compatibility of the Heisenberg construction with the coefficient embedding](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=110#L102)

[Lean source](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=110#L94)

### L120 Filling.unipotentChar_one

The simple-root sum of the identity matrix is zero, and the additive character takes the value one at zero. Thus $\mathrm{unipotentChar}(1)=1$. [Lean source · The character value at the identity](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=121#L120)

### L125 Filling.exists_besselU_approx

Let $x$ belong to the finite-adelic unipotent group and let $y$ belong to the finite-adelic unitary group. The set $x yK(g)y^{-1}$ is an open neighborhood of $x$, since integrality of an invertible matrix and integrality of the difference from the identity divided by $g$ are open conditions defining the principal level. The change to finite lattice coordinates identifies the unipotent groups in the two models. Strong approximation therefore gives a rational $u\in\mathcal U(E)$ whose finite component lies in that neighborhood, equivalently $y^{-1}x^{-1}u_{\mathrm{fin}}y\in K(g)$. [Lean source · Apply strong approximation in the principal-level neighborhood](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=131#L123)

### L135 Filling.unipotentChar_eq_of_mem_principalLevel

Suppose $u,v$ belong to the finite-adelic unipotent group, $h$ belongs to the middle unitary group $\mathcal H$, and $u^{-1}h^{-1}vh\in K(g)$. The simple-root sum is additive on the unipotent group. Conjugation by $h$ preserves the simple-root sum of $v$ since it fixes the frame. Thus the simple-root sum of the difference element is $\sigma(v)-\sigma(u)$. The principal congruence implies $(\sigma(v)-\sigma(u))/g\in\widehat{\mathcal O}$. The self-dual additive character is trivial on that integral ring, so the unipotent character has the same value on $u,v$. [Lemma · At the principal level the simple-root sum is divisible by the modulus](/proof/notes?file=src%2FLib%2FAdelic%2FPoincare%2FBesselSubgroup.lean#l57-inv_mul_simplerootsum_mem) · [Lean source · Apply the self-dual character to the difference of simple-root sums](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=141#L133)

### L145 Filling.eq_and_mem_classUnip_of_besselS

Suppose $\gamma\in\mathcal S(E)$ and $h_c^{-1}\gamma_{\mathrm{fin}}h_d\in K(g)$. Decompose $\gamma=u\iota(\eta)$ with $u\in\mathcal U(E)$ and $\eta\in U(X_0)(E^+)$. The first factor of the corresponding finite relative position belongs to $\mathcal U$, and the second is $h_c^{-1}\iota(\eta_{\mathrm{fin}})h_d\in\mathcal H$. When the product belongs to the principal level, so does the second factor. In lattice coordinates the entries of the $\mathcal H$ factor and of its inverse are either entries of the product and its inverse or entries of the identity. Thus integrality and the principal congruence pass to the middle factor. [Lemma · Recover the principal-level condition on the middle unitary factor](/proof/notes?file=src%2FLib%2FAdelic%2FPoincare%2FBesselSubgroup.lean#l65-besselh_apply_eq_or "Starts at the first subsection for these definitions or lemmas") · [Lean source · Factor the relative position](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=150#L143)

The column level is the preimage of the principal level. Hence the two column representatives belong to the same double coset, giving $c=d$. The rational stabilizer of that representative at the column level is trivial, so $\eta=1$. Now $\gamma=u$, and the original principal congruence says $\gamma\in\mathcal U_c(g)$. [Lemma · Double coset representatives and trivial stabilizers](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean#l128-eq_and_eq_one_of_doublecoset_rep) · [Lean source · Equality of the classes and membership in the class unipotent level](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=150#L145)

### L152 Filling.exists_rat_approx_unipotentChar_eq

For a finite-adelic unipotent $u$, the conjugate $h_c u h_c^{-1}$ is still unipotent. Apply strong approximation to find a rational unipotent $u_0$ with $h_c^{-1}(h_c u^{-1} h_c^{-1})(u_0)_{\mathrm{fin}}h_c\in K(g)$, or equivalently $u^{-1}\mathrm{termPosition}(c,c,u_0)\in K(g)$. The character agreement lemma then gives the same character value on $u$ and $(u_0)_{\mathrm{fin}}$. [Lean source · Conjugate, approximate, and recover the character value](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=156#L152)

### L158 Filling.exists_besselS_mem_termsOver

Suppose $s$ is in the finite reduction of $\mathcal S$. Choose $k\in K\cap\mathcal S$ reducing to $s$. For the fixed left class $c$ write $h_c k=u\iota(v)$ with $u$ finite-adelic unipotent and $v\in U(X_0)(\mathbb A_f)$. Factor $v$ as $\eta_{\mathrm{fin}}r_d a$, with $\eta$ rational, $r_d$ a right class representative, and $a$ in the column level. Strong approximation gives a rational unipotent $x$ such that

$$
\ell=\iota(v)^{-1}u^{-1}x_{\mathrm{fin}}\iota(v)\in K(g).
$$

[Lean source · Factor the finite Bessel point and use rational unipotent approximation](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=163#L158)

Take $\gamma=x\iota(\eta)$. The factorizations give it relative position $k\ell\iota(a)^{-1}$. Both $\ell$ and $\iota(a)$ are in the principal level, so the relative position remains integral and reduces to $s$. Thus $\gamma$ is the needed rational Bessel term with right class $d$. [Lean source · Check that the new relative position has the prescribed reduction](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=165#L164)

[Lean source](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=165#L158)

### L170 Filling.eq_one_of_reduceAt_eq_one

Let the standard positive definite unitary group have rank $m\le k$. At auxiliary prime $i$ there are $f$ distinct chosen places, all with norm $q_i$. We have $f\ge k\ge 1000(2o+2)$, hence at least two infinite places. Since $m\le k\le b$, $b\ge1000$, and $q_i\ge b^{10}$,

$$
(2m)^{[E:\mathbb Q]}=(2m)^{2f}\le(4b^2)^f<q_i^f .
$$

The chosen places thus satisfy the level freeness criterion for a positive definite unitary group. The finite-adelic conjugate in the hypothesis is integral and reduces to the identity, so the rational element belongs to the stabilizer of the representative at this level. That stabilizer is trivial. Injectivity of the finite-adelic embedding identifies the original rational element with the identity as well. [Lemma · A sufficiently large norm product makes the class stabilizer trivial](/proof/notes?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean#l328-classaut_eq_bot) · [Lean source · Verify the numerical conditions on rank and primes](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=176#L167)

## Frame pairings and the discriminant expression

### L187 Filling.frameImage_mul

Taking the frame columns of a matrix means multiplying by $F$ on the right. Associativity gives $(ss')F=s(s'F)$. [Lean source · Compatibility of the frame image with multiplication](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=187#L187)

### L189 Filling.frameImage_mul_of_mem_besselU0

If $u\in\mathcal U_0$, then $uF=F$. The preceding identity gives $(\gamma u)F=\gamma F$. [Lean source · Right multiplication by the frame stabilizer preserves the frame image](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=190#L189)

### L192 Filling.frameImage_inv_mul_eq_iff

Since $s$ is invertible, $s^{-1}s'F=F$ is equivalent to $s'F=sF$. [Lean source · Cancel the inverse by left multiplication](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=193#L192)

### L201 Filling.star_mul_last_eq_of_frameImage_eq

If $Fx=\gamma Fy$, take Hermitian self-pairings on both sides. The element $\gamma$ is unitary, and the Gram matrix of the frame vanishes except for the entry $-N$ in the $z$ direction. Thus $-N\bar x_o x_o=-N\bar y_o y_o$. Cancel $-N\ne0$ to get the equality of squared norms. [Lean source · Compare the self-pairings of the two expressions for the shared vector](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=203#L201)

### L205 Filling.frameProducts_mulVec_of_frameImage_eq

Multiply $Fx=\gamma Fy$ on the left by $F^*J$. On the right this gives $Z(\gamma)y$, and on the left the only possibly nonzero entry is the last one, $-N x_o$. [Lean source · Pair with the entire frame](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=207#L205)

### L209 Filling.eq_zero_of_ratMiddle_form_eq_zero

If the $z$ coordinate of a middle vector vanishes, its self-pairing comes entirely from the positive definite component $X_0$. At any infinite embedding the latter is the sum of the absolute squares of the coordinates. If the self-pairing vanishes, the image of each coordinate vanishes, and injectivity of the embedding gives the zero vector. [Lean source · Use the sum of positive squares at a single infinite place](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=210#L209)

### L215 Filling.norm_sq_middle_part_eq

Put $t=\gamma Fy$ and suppose $Z(\gamma)y$ has only its last entry $D$ possibly nonzero. Thus $t$ is orthogonal to all $e_a$ and $h(z,t)=D$. The dual hyperbolic coordinates of $t$ vanish and its $z$ coordinate is $-D/N$. Unitarity of $\gamma$ gives $h(t,t)=h(Fy,Fy)=-N\bar y_o y_o$. Let $t_0$ be the $X_0$ component. Evaluate the equality at each $v$ and multiply by $N$ to obtain

$$
N\|\Phi_v(t_0)\|^2=|\Phi_v(D)|^2-N^2|\Phi_v(y_o)|^2 .
$$

If the right side is at most zero at any one place, each nonnegative square on the left vanishes. By injectivity of the embedding, $t_0=0$ and $t$ lies in the span of the frame. [Lean source · Determine the dual hyperbolic and last coordinates, then compare self-pairings](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=223#L212)

### L225 Filling.map_termDisc_eq_norm

Take $y=\operatorname{adj}(Z(\gamma))\mathbf e_o$. Then $Z(\gamma)y=D_{o+1}\mathbf e_o$ and $y_o=D_o$. The preceding norm identity gives

$$
\Phi_v(\mathfrak g(\gamma))
=|\Phi_v(D_{o+1})|^2-N^2|\Phi_v(D_o)|^2
=N\|\Phi_v(t_0)\|^2\ge0 .
$$

Thus the image is a nonnegative real number and equals its complex absolute value. The adjugate identity is valid even for singular $Z(\gamma)$. [Lemma · The last column of an adjugate](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FEichlerMaps.lean#l51-exists_mulvec_eq_single_det) · [Lean source · Express the discriminant as a nonnegative sum of squares](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=228#L225)

### L230 Filling.hasLevel_last

If $\mathfrak g(\gamma)\ne0$, then $D_{o+1}\ne0$. Indeed, $D_{o+1}=0$ would make the value of the discriminant at any infinite place equal to $-N^2|\Phi_v(D_o)|^2\le0$. The preceding lemma makes it nonnegative, hence zero, contradicting injectivity of the embedding. The normal form for level $j=o+1$ has no remaining frame indices to check, so choose unit coefficient one. The other conditions for this level are exactly $D_{o+1}\ne0$ and the assumed nonvanishing of the discriminant. [Lean source · Nonzero discriminant implies top level](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=231#L230)

### L233 Filling.gramDiscReal_realFrameGram_ratToInf

Put $P_v=\prod_{a=0}^o s_{v,a}^2$. After the basis change the full frame minor is $P_v\Phi_v(D_{o+1})$. Since $s_{v,o}^2=1/N$, the leading minor of order $o$ becomes $NP_v\Phi_v(D_o)$. The last diagonal entry of the normalized form is $-1$ and the normalized discriminant is the difference of the two new absolute squares, namely $P_v^2\Phi_v(\mathfrak g(\gamma))$. Nonnegativity identifies its real part with $P_v^2|\Phi_v(\mathfrak g(\gamma))|$. [Proof · Rescale the leading frame minors at infinity](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l379-fillingdet_submatrix_realframegram_rattoinf) · [Lean source · Substitute the two minors and take the real part](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=236#L233)

## Bounds for the frame and relative position of near terms

### L238 Filling.ratToInf_mem_besselU0

Membership $u\in\mathcal U_0$ gives the unipotent matrix shape and the condition that every frame vector is fixed. Embedding the matrix entries and changing basis by a nonzero diagonal matrix preserve the zero entries, the ones on the diagonal, and the fixed frame columns. The image of $u$ at every infinite place therefore belongs to $\mathcal U_0$. [Lean source · Both entrywise conditions are preserved at infinity](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=239#L238)

### L241 Filling.mul_mem_boxedPoints_iff

If each $u_v$ belongs to $\mathcal U_0$, then $(u_vy_v)^{-1}F=y_v^{-1}u_v^{-1}F=y_v^{-1}F$. Thus the frame box condition is unchanged. The Bessel size is also invariant under left multiplication by $\mathcal S$, so the cutoff condition is preserved. [Lean source · Both the frame and the Bessel size are preserved](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=243#L241)

### L245 IsNormalForm.ratToInf

For each $a\ge j$ the normal form over the number field gives a shared vector $Fx=\gamma Fy$. At index $a$ the two coefficients are $c,1$, and all higher coefficients vanish. Apply $\Phi_v$ and multiply the equation on the left by $s_{v,a}D_v^{-1}$. The frame coefficients on both sides scale by $s_{v,a}/s_{v,b}$ at index b, leaving coefficients above $a$ zero and the coefficients at $a$ equal to $\Phi_v(c),1$. Also $\Phi_v(c)\overline{\Phi_v(c)}=1$, which proves the normal form at infinity. [Lean source · The basis change preserves the vanishing and leading coefficients](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=250#L245)

### L252 Filling.termsOver.isIntMatrix_termPosition

Membership in the term set gives a matrix in the integral lattice stabilizer equal to the term's relative position. The definition of the stabilizer makes every entry integral. [Lean source · Obtain the integral witness from membership in the term set](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=253#L252)

### L255 Filling.classCoord_conj_splitGram

The basis matrix $B_c$ of the class lattice is the standard lattice basis matrix multiplied on the left by the middle unitary representative. Because that representative preserves $J$, we have $B_c^*JB_c=J_{\mathrm{lat}}$. With $C_c=B_c^{-1}$, multiplying by the inverse changes of basis gives $C_c^*J_{\mathrm{lat}}C_c=J$. [Lean source · Invert the Gram change of basis for the class lattice](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=257#L255)

### L259 Filling.frameImage_termPosition

The finite relative position is $C_c\gamma_f B_{c'}$. The class lattice basis matrices change only the columns indexed by $X_0$ and fix the frame $F$, so the image of the frame under this position is $C_c\gamma_f F$. [Lean source · The right class lattice basis fixes the frame columns](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=260#L259)

### L262 Filling.frameGram_termPosition

Because $C_cF=F$, the lattice pairing of the frame image $C_c\gamma_f F$ with the standard frame is $(C_cF)^*J_{\mathrm{lat}}C_c\gamma_f F$. Combine the middle three factors into $C_c^*J_{\mathrm{lat}}C_c=J$ to get the finite-adelic image of $Z(\gamma)$. [Lean source · Identify the finite lattice pairing with the rational pairing](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=266#L262)

### L268 Filling.IsNear.mul_of_mem_besselU0

If $y$ witnesses that $\gamma$ is a near term, use $u_\infty y$ as a witness for $u\gamma u'$. Left multiplication by $(u\gamma u')_\infty^{-1}$ sends that point to $(u')_\infty^{-1}\gamma_\infty^{-1}y$. Since $u,u'$ fix each frame vector, the two left translations preserve the frame box and the cutoff. [Lean source · Translate the witness for a near term](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=270#L268)

### L278 Filling.mem_besselS_iff_frameImage

Apply the flag-triangularity criterion at level $o+1$. The columns to compare with the identity are precisely the frame columns $e_a$ and $z$. In the column of frame index $a$, any row whose flag level is at least $a$ must agree with the identity. Equivalently, $s f_a-f_a$ is in the span of the preceding frame vectors. [Lemma · Entrywise flag-triangularity criterion](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l96-mem_unitrigroup) · [Lean source · Apply the criterion to the Bessel subgroup's frame columns](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=279#L275)

### L281 Filling.pow_le_tailScale

Since $k\ge1000(2n)^9$, we have $kf/4\ge128000 n^9 f\ge 10^5 n^9f$. For $e\le10^5n^9 f$, compare powers of $b\ge1000$ to get $b^e\le b^{kf/4}=\tau$. [Lean source · Compare exponents with the tail scale](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=283#L281)

### L285 Filling.tailScale_pow_four

Since $b>0$, the law for iterated real powers gives $(b^{kf/4})^4=b^{kf}$. [Lean source · The fourth power of the tail scale](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=286#L285)

### L288 Filling.of_size_bounds

Both auxiliary primes are at least two, so $g\ge2$. The preceding comparison of powers at $e=1$ gives $\tau\ge b\ge1000$. The two energies are nonnegative because column dimensions and finite reduction orders are nonnegative and the Bessel degree and mass are positive. The prime $N$ and the unipotent covolume are positive, and the desired lower bounds on $b$ follow from $b\ge1000$. The group of reduced unipotent and middle elements contains the identity, so its cardinality is positive. All premises of the given implication now hold. [Lean source · Supply the positivity and size assumptions for the later estimates](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=293#L288)

### L295 Filling.IsNear.norm_frameProducts_le

Take a witness $y$ for the near term. At $v$ the normalized pairing is the Hermitian pairing of a column of $y_v^{-1}F$ with a column of $y_v^{-1}\gamma_{\infty,v}F$. The form matrix $J_1$ has operator norm one. Both column norms are at most $b^{2n^2}$ by the frame box, so the pairing has absolute value at most $b^{4n^2}$. To recover $\Phi_v(Z(\gamma)_{ab})$, divide by $s_{v,a}s_{v,b}$, whose absolute value is at least $1/N$. The result is bounded by $Nb^{4n^2}\le b^{5n^2}$ because $N\le b^{60n}$ and $n\ge60$. [Lemma · Norms of the two frame vectors bound their pairing](/proof/notes?file=src%2FNew%2FRealPlace%2FFrameNorm.lean#l92-norm_realframegram_le_mul) · [Lean source · Undo the scaling and compare the powers](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=300#L295)

### L302 Filling.IsNear.norm_map_leadingMinor_le

Expand the leading principal minor of order $j$ by permutations. Each summand has absolute value at most $b^{5n^2j}$ by the preceding bound, and there are $j!$ summands. Since $j\le n\le b$ we have $j!\le b^j$. Thus the squared absolute value of the minor is at most $b^{10n^2j+2j}\le b^{11n^3}$. [Lean source · Use the entrywise bounds for the squared determinant](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=305#L302)

### L309 Filling.termsOver.eq_and_mem_classUnip₀

Suppose $\gamma,u$ have the same left class and residue matrix and satisfy $\gamma F=uF$. The quotient $\eta=\gamma^{-1}u$ fixes $F$, hence the frame criterion gives $\eta\in\mathcal S(E)$. Its relative position is the quotient of the two original relative positions and belongs to the principal level because their reductions are equal. By freeness at the column level the right classes agree. Write $d$ for their common class. Then $\eta$ belongs to $\mathcal U_d(g)$ and fixes the frame, so it lies in $\mathcal U_d^0(g)$. [Lean source · Apply the Bessel class criterion to the quotient and check that it fixes the frame](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=313#L309)

### L315 Filling.isIntegral_frameProducts

For a term, the relative position and the lattice Gram matrix are integral, so each of its frame pairings is in $\widehat{\mathcal O}$. The finite-place change-of-basis identity identifies these entries with the finite-adelic images of the rational frame pairings. Since $E\cap\widehat{\mathcal O}=\mathcal O_E$, those pairings are algebraic integers. [Frame pairing identity](#l262-fillingframegram_termposition) · [Lean source · Deduce algebraic integrality from finite-place integrality](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=317#L315)
