# Dense complex points, general members, and determination by coordinates

### L14 countable_sections

The coordinate ring of an affine open $W$ is of finite type over $R$, since an affine open immersion composed with the given locally finite type morphism is still locally of finite type. By `FiniteType.iff_quotient_mvPolynomial`, it is a quotient of a polynomial ring in finitely many variables. The monomials form a countable set, and the finitely supported coefficient families are countable since $R$ is countable. The polynomial ring and its quotient are therefore countable. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean&view=source&end=17#L14)

### L21 exists_countable_residue_point

By `SpecToEquivOfField`, a field-valued point factors through the residue field at its image $z$, giving $\kappa(z)\to K$. Take an affine open $W$ containing the image. Its coordinate ring is countable. The stalk is a localization of this ring, so it is countable because its elements are represented by a numerator and denominator. The residue field $\kappa(z)$ is a quotient of the stalk and is therefore countable. [Countability of sections on an affine open](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean#l14-countable_sections) · [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean&view=source&end=24#L21)

### L29 exists_generic_member

Suppose the family of complex points is holomorphic on a nonempty connected open $U$. Take any open $V$ and $c\in\overline V\cap U$. Choose an affine open $W$ at $\phi(c)$ and a connected open neighbourhood $N\subset U$ of $c$ so that $\phi(N)$ lands in $W$ and the evaluation of every $f\in\Gamma(W,\mathcal O)$ along $\phi$ is holomorphic on $N$. Each nonvanishing locus $D_f$ is open, so its closure minus itself is nowhere dense. Countability of the affine section ring and Baire's theorem give $b\in N\cap V$ outside all these differences. If $f$ has a nonzero value somewhere on $N$, the identity theorem gives a nonzero value in every neighbourhood of $b$. Thus $b\in\overline{D_f}$ and hence $b\in D_f$. Every basic open containing $\phi(e)$ for $e\in N$ then contains $\phi(b)$. This means that the image point of $\phi(b)$ specializes to the image point of each $\phi(e)$. [Countability of the affine section ring](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean#l14-countable_sections)

Apply the local construction with $V=U$ to obtain $b\in U$. Fix this point and let $G\subseteq U$ consist of parameters having an open neighbourhood on which every image point is a specialization of $\phi(b)$. This set is nonempty and open. For any $c\in\overline G\cap U$, use the local construction with $V=G$ to obtain $b'\in G$ whose image point specializes to the image points near $c$. The image point of $\phi(b)$ specializes to that of $\phi(b')$, so transitivity gives $c\in G$. Thus $G$ is also closed in $U$, and connectedness gives $G=U$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean&view=source&end=48#L29)

### L53 IsDenseFamily.surjective

The image of a universally closed morphism is closed. Each point of the dense family has a lift $y_z$, so it lies in this image. A closed image containing a dense set is the whole space. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean&view=source&end=55#L53)

### L61 IsSeparatingFamily.pointFn_ext

Regularity expresses the two functions on $U$ by sections $a,b$ of the structure sheaf. If $a-b$ is nonzero, reducedness makes its nonvanishing basic open nonempty. Density then gives a point $\xi_z$ in this open. The value of $a-b$ there is a unit, but agreement of the functions at $\xi_z$ makes this value zero, a contradiction. From $a=b$ we obtain equality at every ring-valued point landing in $U$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean&view=source&end=66#L61)

### L72 IsSeparatingFamily.hom_ext

Since $G$ is separated over $S$, the equalizer of $f,g$ is a closed subscheme of $X$. The given equalities factor each $e_z$ through the equalizer, so the dense-family surjectivity criterion makes the equalizer surject onto $X$. The scheme $X$ is reduced, and the equalizer morphism to $X$ is dominant. The lemma `ext_of_isDominant_of_isSeparated` gives equality of $f,g$ on all of $X$. [Surjectivity criterion using a dense family](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean#l53-isdensefamilysurjective) · [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean&view=source&end=74#L72)

### L79 IsSeparatingFamily.exists_map_of_coords

The linear system $W$ is the pullback of the standard hyperplane linear system along $f:X\to\mathbb P^\iota_S$. The linear system $M$ defining the projective embedding is the pullback of that standard system along a closed immersion $j:G\to\mathbb P^\iota_S$. The corresponding complex points have the same homogeneous coordinates and the same base point over $S$, so $f(e_z)=j(p_z)$. Density makes $f^{-1}(j(G))$ dense. Reducedness of $X$ gives a factorization of $f$ through $j$, defining $d$. Cancelling the monomorphism $j$ gives $d(e_z)=p_z$, and composition of pullbacks gives $d^*M=W$. [The morphism to projective space defined by a linear system](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean#l290-linebundleislinearsystemexists_hom_projspace) · [The closed immersion defined by a projective embedding](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean#l36-linebundleisprojembeddingexists_isclosedimmersion) · [Factorization from a dense preimage on a reduced source](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean#l105-exists_lift_of_dense_preimage) · [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean&view=source&end=87#L79)
