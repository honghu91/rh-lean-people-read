# Local translates and Hecke eigensystems at split places

### L19 exists_inf_trivialOn_le

The set $K_f\setminus H$ is compact because $K_f$ is compact and $H$ is open. The open sets on which a given component differs from $1$ cover it, since an element with all components equal to $1$ is the identity. A finite subcover yields a finite set $S$ with $K_f\cap G_f.\mathrm{trivialOn}(S)\subset H$. Choose such an $S$ minimal for inclusion.

If $\mathrm{maxCompactAt}(w)\subset H$, set $S'=S\setminus\{w,\bar w\}$. Take $g\in K_f$ trivial on $S'$ and factor $g=ab$ with $a,b\in K_f$, with $a$ supported on $w,\bar w$ and $b$ trivial at $w$. The conjugate component relation for the finite adelic group makes $b$ trivial at $\bar w$ as well. On $S'$ both $a$ and $g$ are trivial, so $b$ is trivial there. Hence $b$ is trivial on all of $S$. Thus $a,b\in H$ and $g\in H$. Minimality of $S$ gives $S'=S$, so neither $w,\bar w$ occurs in $S$. [Factorization separating the specified components](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean#l108-gfexists_supportedon_mul_trivialon) · [Lean source · Compactness and minimality of the set of places](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=27#L19)

### L31 hasHeckePolyAt_iff

At a split place $w$, embed the form space in the right regular representation. The inclusion respects right translation and scalar action, and therefore the Hecke operators. By injectivity, having Hecke polynomial $P$ is equivalent to being fixed by $K_w$, with each $T_{w,j}$ acting by a scalar $t_j$ and $P(X)=\sum_{j=0}^{N}(-1)^j q_w^{j(j-1)/2}t_jX^{N-j}$, where $N=\#n$. [Lean source · Sphericity and the Hecke eigenvalue conditions](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=35#L31)

### L39 offPartComap

Write $i_w=\mathrm{atSplit}$. Pull back $H$ along $g\mapsto g\,i_w(g_w)^{-1}$. This map replaces the components at $w,\bar w$ by $1$ and leaves the other components of $g$ as they are. Factors supported on this pair commute with factors trivial there, so deleting the pair of components is multiplicative. Taking components, embedding, inversion, and multiplication are continuous. The preimage of $H$ is therefore an open subgroup. [Lean source · The open subgroup with the two local components removed](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=41#L39)

### L46 le_span_isSphericalOff

Let $M$ be finite-dimensional and fixed by the subgroup of $K_f$ that is trivial on $S$. Choose an inner product making right translation unitary. At split places where $w,\bar w$ both lie outside $S$, the local maximal compact lies in the given level subgroup. Thus forms in $M$ are spherical there. These places are stable under conjugation. If $M$ is also invariant under their Hecke operators, spherical spectral decomposition spans $M$ by common eigenvectors. For each nonzero common eigenvector use its eigenvalues to define $P(w)=\mathrm{heckePoly}(q_w,\#n,t_w)$, and choose $P(w)$ arbitrarily elsewhere. The Hecke polynomial characterization gives $P(w)$ at the specified places. Together with the level condition this makes the vector a spherical eigenvector off the level. [Spanning by common spherical eigenvectors](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l106-isunitaryle_span_hecke_eigenvectors) · [Characterization of the Hecke polynomial](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean#l31-hasheckepolyat_iff) · [Lean source · The Hecke-stable space is spanned by spherical eigenvectors](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=53#L46)

### L60 embedAtSplit

Use $\mathrm{Fin}(\#n)\simeq n$ to reindex the rows and columns of the local matrix, then use $\mathrm{atSplit}$ to regard the matrix as an element of the finite adelic group. Both maps preserve multiplication, so their composition is a group homomorphism. [Lean source · The split-place group embedding](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=62#L60)

### L66 localFormRep

Compose the right-translation representation on forms of weight $\kappa$ with the group embedding at line 60. This defines the action of the local matrix group on the same space of forms. [Lean source · The local action on forms](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source#L66)

### L74 Smoothness of the local representation

For any form its right stabilizer in the finite adelic group is open. The embedding at line 60 is continuous, by continuity of reindexing and of the split-place embedding. The preimage of the stabilizer is thus an open neighborhood of the identity. Every element in that neighborhood fixes the underlying form and consequently the representation vector. This proves smoothness. [Lean source · Pulling back open stabilizers](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=75#L74)

### L77 Finite dimension of pro-Iwahori invariants in the cyclic span

Let $K$ be the intersection of two open subgroups. One requires the element with its $w,\bar w$ components removed to fix $x$. The other requires the reindexed $w$ component to lie in the pro-Iwahori subgroup. On any local translate of $x$, the away-from-place part of $k\in K$ commutes with the translate and fixes $x$. Thus the action of $k$ agrees with that of its reindexed $w$ component. The two linear actions agree on the generating vectors and hence on the cyclic span. Its pro-Iwahori fixed vectors are therefore fixed by $K$. The global finite-dimensionality theorem applies to the $K$-fixed space, into which the local fixed subspace embeds. [Finite dimension of forms of fixed level](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FFormRepresentation.lean#l29-spacefinite_formtranslation_levelspace) · [Lean source · Embedding local fixed vectors into a global level space](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=83#L77)

### L85 isUnitary_localFormRep

Use the positive definite form for which global right translation is unitary. Each local action operator comes from the global action via the embedding at line 60, so it preserves the same positive definite form. [Lean source · Restriction of a unitary action](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=86#L85)

### L91 IsEigenform.of_mem_cyclicSpan

Let $x$ be an eigenform for the polynomial system $P$ and let $y$ be a linear combination of its local translates at $w$, with $y\ne0$. Remove $w,\bar w$ from the cofinite set where the Hecke polynomials of $x$ hold. At each remaining place $u$ of prime norm, the polynomial characterization gives sphericity and eigenvalues $t_j$. The local translations at $w$ are trivial at $u,\bar u$, so they commute with the local maximal compact and the Hecke operators there. Each translate stays in the same spherical subspace and the same eigenspaces. Hence so does their linear combination, and $y$ has polynomial $P(u)$ at $u$. This proves that it has the original Hecke eigensystem. [Commutation of Hecke operators with translations at disjoint places](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l51-heckesplit_comm_of_trivialon) · [Lean source · Preservation of the eigensystem under local translation](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=97#L91)

### L102 hasHeckePolyAt_iff_localFormRep

First characterize the given polynomial by sphericity and the Hecke eigenvalues. The reindexing isomorphism identifies the local integral matrix group with $\mathrm{GL}_{\#n}(O_w)$, so sphericity is exactly invariance under this subgroup in the local representation. For fixed vectors the reindexing preserves basic double cosets and their indicator functions. The comparison formula under a surjective homomorphism identifies the action of $\mathrm{heckeSplit}$ with that of the corresponding $\mathrm{heckeGL}$. Both actions thus have the same eigenvalues $t_j$ and give the same Hecke polynomial. [Comparing Hecke actions along a surjective homomorphism](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean#l72-heckefun_comp) · [Lean source · The same Hecke polynomial in the local realization](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=110#L102)
