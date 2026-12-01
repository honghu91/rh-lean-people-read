# Centers of parabolics, Iwasawa decomposition, and adapted frames for Hom spaces

Fix a splitting $H$ of the Hermitian space $W$. Write $k,l,\iota$ for the two isotropic frames and the complementary embedding, and $k^\flat,l^\flat,\iota^\flat$ for the corresponding adelic coordinate maps. In particular $l^\flat=k^*\varepsilon_W$. [The three frames and their coordinates](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l123-spacesplittinglcoord)

### L30 Space.Splitting.radicalCentre

In the formula for the unipotent radical, set the complementary-space parameter to zero and the central parameter to $-2jM$. The cross term in the group law vanishes. Adding matrix parameters corresponds to multiplying group elements, and the zero matrix gives the identity. Thus $z_H(M)$ is a homomorphism from the additive group to the center. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=31#L28)

### L33 Space.Splitting.mat_radicalCentre

Substitute $-2jM$ into the central term. Since $\bar j=-j$, adding its conjugate transpose gives $-2j(M-M^*)$. The factor $-1/(2j)$ in the unipotent matrix formula then gives $z_H(M)=1+k(M-M^*)l^\flat$. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=34#L33)

### L36 Space.Splitting.mul_radicalCentre

If $gk=kc$, then $g^*\varepsilon_Wg=\varepsilon_W$ implies $l^\flat g^{-1}=(gk)^*\varepsilon_W=c^*l^\flat$. Thus the conjugate $g z_H(M)g^{-1}$ replaces the summand $k(M-M^*)l^\flat$ by $kc(M-M^*)c^*l^\flat$. This is the corresponding term of $z_H(cMc^*)$, giving $g z_H(M)=z_H(cMc^*)g$. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=38#L36)

### L40 Space.Splitting.radicalCentre_mem

If $M$ comes from a rational matrix, then so does $-2jM$, and the zero complementary parameter is rational as well. The rational embedding formula for the unipotent radical gives $z_H(M)\in U(W)(E)$. [Rational unipotent coordinates give rational group elements](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l301-spacesplittingradicalelt_mem_gamma) · [Lean source](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=41#L40)

### L43 Space.Splitting.continuous_radicalCentre

The map $M\mapsto z_H(M)$ is the composite of the continuous unipotent coordinate map with $M\mapsto-2jM$, multiplication by a fixed scalar. It is therefore continuous. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=44#L43)

### L48 Space.Splitting.centreCoeff

For a rational matrix index $T$, fix $g$ and average $D(z_H(M)g)$ times $\psi(\operatorname{tr}(TM))$ over the additive group of adelic matrices modulo the rational matrices. This defines the central Fourier coefficient $C_T(D)(g)$ with the positive sign in the character. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=49#L46)

### L52 Space.Splitting.iwasawa_of_witt

Work over the specified ring and continue to write $k$ for the isotropic frame. Assume that each frame with a left inverse can be right multiplied by an invertible block upper triangular matrix to satisfy a property $P$. Also assume that any two totally isotropic frames with property $P$ are related by an isometry from $C$. Apply the first assumption to $k$ and $u^{-1}k$, getting $kb_1$ and $u^{-1}kb_u$. The original frames have left inverses $k^\flat$ and $k^\flat u$. The normalized frames are totally isotropic since $u$ preserves the form and $k$ is totally isotropic. The second assumption gives $\kappa\in C$ carrying the first normalized frame to the second. Rearranging gives $u\kappa k=kb_u b_1^{-1}$. The product on the right belongs to the same block upper triangular group, which is closed under products and inverses. [Coordinate left inverse of the isotropic frame](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l115-spacesplittingkcoord) · [Lean source](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=60#L51)

### L65 Space.Splitting.iwasawa

Given $g\in U(W)(\mathbb A)$, seek a right factor from the maximal compact subgroup so that the resulting product with $g$ preserves the isotropic space spanned by $k$ and acts on $k$ in the specified block order. Apply L52 to construct the infinite and finite components separately. [Constructing the compact factor from frame normalization and transitivity](#l52-spacesplittingiwasawa_of_witt) · [Lean source](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=66#L62)

At an infinite place, a block upper triangular change of basis makes the columns orthonormal for the usual positive definite inner product. Let $A,B$ be two such totally isotropic frames and $J$ the signed standard form at this place. The hyperbolic frames $[A,JA]$ and $[B,JB]$ have the same $J$-Gram matrix $\left(\begin{smallmatrix}0&I\\I&0\end{smallmatrix}\right)$. By Witt extension there is an isometry $u$ carrying $A$ to $B$ and $JA$ to $JB$. These identities and preservation of the form give $u^*u A=A$. In the polar decomposition $u=\kappa z$, this gives $(z+I)(z-I)A=0$. Positivity of $z$ makes $z+I$ invertible, so $zA=A$ and $\kappa A=B$. The compact factor $\kappa$ is the required transitive action on frames for L52. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=74#L67)

At the finite places a block upper triangular basis change over the valuation ring produces a primitive integral frame. Integral Witt extension relates two such frames by an integral unitary element, so L52 applies at the finite adeles as well. The infinite and finite components give $\kappa$ in the global maximal compact subgroup and $g\kappa k=kb$ with $b$ block upper triangular. An element preserving the frame is a product of a unipotent and a Levi element, so $g\kappa=n(c,z)m(b,u_0)$. [Finite integral Witt extension](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l42-witt_%C3%B4) · [Lean source](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=79#L75)

[Lean source](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=79#L65)

### L86 IsAutFunction

The automorphy condition on $D$ means continuity on the adelic group and left invariance under the rational unitary group. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=86#L84)

### L93 Space.Splitting.isContPeriodic_radicalCentre

With $g$ fixed, the central parameter map and $D$ are continuous. Adding a rational matrix $N$ to $M$ is left multiplication of $z_H(M)g$ by $z_H(N)$. By L40 this factor is rational, so the value of $D$ is unchanged. [Rational parameters give rational central elements](#l40-spacesplittingradicalcentre_mem) · [Lean source](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=94#L93)

[Lean source](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=96#L93)

### L98 Space.Splitting.continuous_centreCoeff

The central character is trivial on the rational lattice. Together with L93 this makes the integrand descend continuously to the matrix quotient, jointly with the group variable $g$. The adelic matrix quotient is compact, so integration over it gives a continuous function of $g$. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=101#L98)

### L103 Space.Splitting.centreCoeff_radicalCentre_mul

Replacing $g$ by $z_H(M)g$ makes the action at integration parameter $N$ equal to $z_H(N+M)$. Translate the variable on the quotient by $N'=N+M$. The character becomes $\psi(\operatorname{tr}(TN'))\psi(-\operatorname{tr}(TM))$, giving

$$
\psi(\operatorname{tr}(TM))\,C_T(D)(z_H(M)g)=C_T(D)(g).
$$

[Lean source](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=105#L103)

### L107 Space.Splitting.centreCoeff_rat_mul

Suppose a rational group element $\gamma$ acts on $k$ by a rational matrix $c$. Because $\gamma$ is invertible and preserves the frame subspace, $c$ is invertible. By L36 we have

$$
z_H(M)\gamma=\gamma z_H(c^{-1}M c^{-*}).
$$

Left rational invariance removes $\gamma$. The change of variables $M=cNc^*$ on the matrix quotient and its inverse preserve the rational lattice, so this automorphism preserves probability Haar measure. The trace in the character becomes $\operatorname{tr}(TcNc^*)=\operatorname{tr}(c^*TcN)$. The resulting coefficient is $C_{c^*Tc}(D)(g)$. [Conjugation of central elements](#l36-spacesplittingmul_radicalcentre) · [Lean source](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=112#L107)

### L117 Space.Splitting.centreCoeff_sub

When $D,D'$ are continuous and left rationally invariant, right translation $g\mapsto D(gY)$ and linear combinations preserve both properties. For any splitting and index, the two central integrands are continuous on a compact quotient, so integration is linear. In $D(z_H(M)gY)$ the right translation combines with the central left translation at $gY$. This gives $C_T(D(\cdot Y)-cD')(g)=C_T(D)(gY)-cC_T(D')(g)$. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=122#L114)

### L130 Compactness of the maximal compact subgroup

The maximal compact subgroup is compact as a subset of the adelic unitary group. Give it the induced topology to obtain compactness of the subtype. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=130#L130)

### L132 map_conjugate_selfAdjoint

Let $a$ be an invertible rank-one adelic matrix. Identify a pair $(b,c)$ of self-adjoint scalars with the adelic scalar $(b+j^{-1}c)/2$, with inverse $z\mapsto(z+\bar z,\,jz+\overline{jz})$. Applying $b\mapsto a b a^*$ to both self-adjoint coordinates corresponds to multiplication by $a\bar a$ in the adelic coordinate. This pushes additive Haar measure to $|a|_{\mathbb A}^{-2}$ times itself. The pushforward of the product measure is the product of the two identical pushforwards on self-adjoint scalars. Comparing the squares of the positive Haar scaling constants, the factor on a single coordinate is $|a|_{\mathbb A}^{-1}$. [Haar change of variables for adelic columns](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean#l90-volume_map_mul_mul_adele) · [Lean source](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=140#L132)

### L145 exists_isCompact_rat_mul_radicalElt_mem

The adelic column and rank-one matrix spaces each have compact representatives modulo their rational lattices. Given $n(c,b)$, choose a rational column in the rational frame coordinates of the complementary space so that left multiplication sends the column parameter into the first compact set. The group law changes the central parameter by the cross term of the column correction. Add a rational central parameter to send this corrected value into the second compact set. The two corrections are one rational unipotent element. The continuous unipotent coordinate map takes the product of the two compact sets to a compact set, which gives representatives for all unipotent elements. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=151#L142)

### L159 adaptedHomBasis

For the target space $T$, set $B=(x_T^{-1})^*\otimes I_p$. Both factors are invertible, and the inverse of their Kronecker product is the Kronecker product of their inverses. This gives the adapted basis change $B$ for the mixed coordinate in the Hom space. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=159#L157)

### L168 frameAt_homSource

Substitute $B$ into the three-block frame formula for $A.\operatorname{homSource}(T)$. In the first block, $x_T^{-1}$ cancels the $x_T$ contributed by $B^{-*}$. The target factor of the second block is $x_T^{-1}J_T^{-1}(x_T^{-1})^*$. By $x_T^*J_Tx_T=\varepsilon_T$ and $\varepsilon_T^{-1}=\varepsilon_T$, it is $\varepsilon_T$. The complementary block keeps its original factor. Kronecker multiplication gives the full frame

$$
\bigl[I\otimes(k_A^\flat)^{\mathsf T},\
 \varepsilon_T\otimes(l_A^\flat)^{\mathsf T},\
 I\otimes(\iota_A^\flat)^{\mathsf T}\bigr].
$$

[Lean source](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=170#L168)

### L172 sourceTerm_eq_adapted_mixedTerm

Take the mixed parameter $B^{-*}\operatorname{vec}(x)$, apply the $l$ frame of the induced splitting, and then perform the Heisenberg translation. The first block in L168 and the vectorization identity give the translation matrix $xk_A^\flat$. Both formulas then apply the zero-term operator for the same induced splitting, so they agree. [Definition of the source mixed term](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l266-spacesplittingsourceterm) · [Lean source](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=174#L172)

### L177 IsOrthoIntegral.kronecker

Suppose that $M,B$ have orthonormal columns at infinity and integral entries at all finite places. The matrix $B^{*\mathsf T}$ is the entrywise conjugate $\bar B$, which has both properties. The column Gram matrix of the Kronecker product is the Kronecker product of the two Gram matrices, giving $I\otimes I$. Its finite entries are products of integral scalars. Thus $M\otimes B^{*\mathsf T}$ also satisfies the required orthonormality and integrality. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=179#L176)

### L181 isAdapted_homSource

Assume the frame of $A$ is adapted. Express the three blocks of L168 using the standard forms. They are obtained from $I\otimes\overline{[l_A,k_A,\iota_A]}$ by permuting columns, multiplying on the left by the source form, and multiplying on the right by the corresponding block form. L177 gives archimedean column orthonormality and finite integrality for the Kronecker frame. Column permutations preserve these conditions. The standard forms are diagonal sign matrices at infinity and identities at the finite places, so both multiplications preserve them as well. This gives adaptedness of the induced Hom splitting at $1$ in basis $B$. [Lean source](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean&view=source&end=184#L181)
