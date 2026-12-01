# Cone-integral preimages of determinant Fock vectors

Removing hyperbolic planes leads to a cone integral. For an archimedean vector given by a determinant polynomial times a Gaussian, adjoin a hyperbolic block in the larger space and normalize by a positive scalar to obtain a preimage under this integral. [Use of this preimage in hyperbolic-plane descent](/proof/notes?file=src%2FNew%2FExchange%2FEqualRankValue.lean#l44-exists_stdexchange_removing_planes)

### L27 posCoordMatrix

Project the real vector $u$ onto coordinates whose source and target have the same sign. Convert those coordinates back into a real adelic matrix and multiply by the given matrix $F$. At each infinite place this gives the square matrix $M_w$ used in the determinant polynomial. [Lean source · Define the positive-coordinate matrix](/?file=src%2FNew%2FExchange%2FDeterminantVectors.lean&view=source&end=28#L25)

### L32 detVectorFn

Write $\det_\pm M_w$ for the principal minors on the positive and negative target signs. For a given complex scalar $c$, the value of the vector at $u$ is

$$
c\,\operatorname{vac}(u)\,
\overline{\prod_w(\det_+M_w)^{m_w}(\det_-M_w)^{m_w+2k}} .
$$

Here $\operatorname{vac}$ is the Gaussian vacuum. The exponent of the negative principal minor exceeds that of the positive one by $2k$. [Lean source · Define the determinant vector](/?file=src%2FNew%2FExchange%2FDeterminantVectors.lean&view=source&end=33#L30)

### L41 detVectors

This set consists of rapidly decaying Fock vectors whose pointwise values have the determinant form in L32 for some scalar and some adelic matrix. [Lean source · Define the set of determinant vectors](/?file=src%2FNew%2FExchange%2FDeterminantVectors.lean&view=source&end=42#L39)

### L45 frameAt_real_unitary

For a splitting adapted at the identity, the real frame matrix $P$ satisfies $P^*P=I$. Since it is square, $PP^*=I$ as well. The Gram matrix of the original Hermitian form in this frame is the direct sum of the hyperbolic block and the sign matrix of the complementary space. Multiply the identity for $P^*J_sP$ by $P$ on the left to obtain $J_sP=PJ_{\mathrm{split}}$. [Lean source · Orthogonality and the Gram matrix identity](/?file=src%2FNew%2FExchange%2FDeterminantVectors.lean&view=source&end=50#L44)

### L53 posProj_eq

The sign matrix acts by $1$ on positive coordinates and by $-1$ on negative coordinates. Thus $(I+J_s)/2$ acts by $1$ on the positive coordinates and by $0$ on the negative coordinates, giving the positive projection. [Lean source · Compute the positive-coordinate projection](/?file=src%2FNew%2FExchange%2FDeterminantVectors.lean&view=source&end=54#L52)

### L59 PositivePart.exists_slice_eq

Write the adapted real coordinate map as $J(a,u,b)=La+Iu+Kb$. By L45 and L53, positive projection on the hyperbolic part takes the common midpoint of the two coordinates, and on the complement it takes the positive projection. Thus $U=J(-a,u,-a)$ has positive part

$$
-La+I\,u_+-Ka .
$$

Unitarity of the real frame also gives

$$
\langle J(a,u,a),J(c,z,c)\rangle
=2\langle a,c\rangle+\langle u,z\rangle .
$$

For a polynomial Fock vector depending only on positive coordinates, use the translated-vacuum slice formula in the mixed model. The first identity identifies the polynomial coordinates and the second identifies the inner product and Gaussian factor. Test the two linear evaluation maps on translated vacua, which have dense linear span in the corresponding Fock space. This proves that slice evaluation at $u$ equals evaluation of the original vector at $U$. [Lean source · Positive projection and the coordinate inner product](/?file=src%2FNew%2FExchange%2FDeterminantVectors.lean&view=source&end=74#L56) · [Lean source · Check the evaluation maps on translated vacua](/?file=src%2FNew%2FExchange%2FDeterminantVectors.lean&view=source&end=83#L75)

[Lean source](/?file=src%2FNew%2FExchange%2FDeterminantVectors.lean&view=source&end=83#L59)

### L88 surjOn_cone_integral_detVectors

Let $W',V'$ be obtained from $W,V$ by adjoining one hyperbolic plane to each. Suppose the splittings are adapted, $z\ge1$, and $\operatorname{rk}W'=2(k+\operatorname{negCount}(W'))$. For a determinant vector $v$ in the smaller space, choose its parameters $c,F$. Construct a matrix $G$ in the larger space. Its complementary block is $i_A F i_X^*$, and the added hyperbolic block is $k_Ak_X^*+\ell_A\ell_X^*$ multiplied at infinity by the negative inverse of the scaling idele. Form the polynomial of the two kinds of principal minors of $G$ in the positive coordinates with the same exponents $m_w,m_w+2k$. This gives the Fock vector $R(c)$ in the larger space.

Under a compact group element preserving the sign blocks at each place, multiplicativity gives a determinant character for each principal minor. The rank relation makes these characters cancel the weights of the Weil action. Hence the transformed vector still has the determinant-times-Gaussian formula for $G$. The weighted norm estimate for polynomial Fock vectors gives rapid decay. [Lean source · Construct $G$ and its polynomial and compare the weights](/?file=src%2FNew%2FExchange%2FDeterminantVectors.lean&view=source&end=112#L85)

Apply the slice lemma to the real slice in the cone integral. Let $a_w$ be the cone parameter at each infinite place $w$. The adapted unitary frame puts the larger matrix in block diagonal form with the added hyperbolic block $a_wI_2$ and the original matrix for $v$. The positive and negative principal minors therefore each gain a factor $a_w$. The Gaussian gains $\exp(-\sum_w|a_w|^2)$. The conjugate phase from the product of powers of the minors cancels the phase of the cone integrand, leaving $\prod_w|a_w|^{2(k+m_w)}$, multiplied by the adelic modulus of the parameter to the power $z$. Thus for each integration parameter $q$ the integrand vector equals $b(q)v$, where [Slice formula in positive coordinates](/proof/notes?file=src%2FNew%2FExchange%2FDeterminantVectors.lean#l59-positivepartexists_slice_eq) · [Phase factor of the cone integrand](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean#l29-coneintegrand)

$$
b(q)=e^{-\sum_w|a_w|^2}|\iota_\infty(a)|_{\mathbb A}^{z}
\prod_w|a_w|^{2(k+m_w)}>0 .
$$

If $v=0$, take the zero preimage. Otherwise the cone integrand of the rapidly decaying datum is integrable. For a fixed nonzero vector, integrability of its scalar multiples implies integrability of the scalar function, so $b$ is integrable. It is everywhere positive and the Haar measure is nonzero, so its integral is strictly positive. Divide the coefficient $c$ of $R(c)$ by this integral. The resulting determinant vector in the larger space has cone integral $v$. [Integrability of the cone integrand for rapid data](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean#l37-integrable_coneintegrand) · [Lean source · Identify the integrand and normalize the preimage](/?file=src%2FNew%2FExchange%2FDeterminantVectors.lean&view=source&end=144#L113)

[Lean source](/?file=src%2FNew%2FExchange%2FDeterminantVectors.lean&view=source&end=144#L88)
