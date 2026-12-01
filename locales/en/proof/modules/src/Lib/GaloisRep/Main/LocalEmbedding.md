# Local Galois embeddings and decomposition-group representations

### L15 GalRep

A representation is a group homomorphism from $\operatorname{Gal}(\Omega/E)$ to $\operatorname{GL}_m(\overline{\mathbb Q}_\ell)$. Continuity can be imposed when needed. [Lean source](/?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean&view=source#L15)

### L19 PadicPlaceEmbedding

In addition to the decomposition-group homomorphism supplied by `OverGp`, give a ring embedding $e:\Omega\to\overline{\mathbb Q}_\ell$. The pullback of the local integer ring must be $A$, and the embedding must be equivariant for the decomposition-group action. The decomposition group must embed openly in the local Galois group with image fixing $e(E)$ pointwise. The definition `InducesPlace` packages these conditions. [Inducing a place and its local group action by an embedding](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean#l116-inducesplace) · [Lean source](/?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean&view=source&end=20#L19)

### L26 decompRep

Restrict $r$ along the inclusion of the decomposition group, then apply `matrixRep` to turn the matrix homomorphism into its linear action on column vectors. [Lean source](/?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean&view=source#L26)

### L30 IsGoodAt

When $\ell$ has valuation $1$ at $A$, every inertia element $s$ must satisfy $r(s)=1$, meaning inertia acts trivially. Also, along each embedding specified by `PadicPlaceEmbedding`, the corresponding decomposition-group representation must be crystalline. [Fixed periods spanning a crystalline representation](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean#l49-iscrystalline) · [Lean source](/?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean&view=source&end=31#L30)

### L35 IsFiniteTypeAt

When $\ell$ has valuation $1$, there must be a neighborhood of the identity in which every inertia element $s$ satisfies $r(s)=1$. Along each corresponding $\ell$-adic place embedding, the decomposition-group representation must be potentially crystalline. [Fixed periods for potential crystallinity](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean#l81-ispotcrys) · [Lean source](/?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean&view=source&end=36#L35)

### L40 PolyKillsAt

When $\ell$ has valuation $1$ at $A$, require the operator equation $P(r(s))=0$. In addition, along each local embedding inducing $A$, for every witness making $s$ a Weil pair with exponent $k$, require `IsKilledBy` for the decomposition-group representation. [Polynomial annihilation along a Weil pair](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean#l113-iskilledby) · [Lean source](/?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean&view=source&end=42#L40)

### L46 JumpsRelAt

Fix an embedding $e$ inducing $A$ and a $\gamma$ agreeing pointwise with the action of $g\in G_\ell$. Take the complex embedding $\iota_\ell^{-1}\circ g^{-1}\circ e|_E$. For each integer $u$, require the relation $R$ between the multiplicity of $u$ in the specified multiset and its Hodge–Tate jump multiplicity at $\gamma$ for the decomposition-group representation, in that order. [Lean source](/?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean&view=source&end=48#L46)

### L52 HasJumpsAt

Take the relation $R$ in L46 to be equality. The specified multiset and the actual jumps then give the same multiplicity for each integer. [Lean source](/?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean&view=source#L52)

### L55 OccursIn

For two multiplicities $m,n$, the condition is that $m\ne0$ implies $n\ne0$. It requires occurrence in this direction. [Lean source](/?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean&view=source#L55)

### L59 SphericalClause

For every $A$ above $w$, require the unramified and crystalline conditions of L30 and the jump-multiplicity relation of L46. For each $s$ whose inverse is an arithmetic Frobenius acting by the $q_w$-power, require the annihilation condition of L40. [Lean source](/?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean&view=source&end=60#L59)

### L67 PadicPlaceEmbedding.isFrob_iff

Unfold `IsFrob`. The decomposition-group membership is already given on both sides. The congruence to compare is $s(x)\equiv x^q$ modulo the maximal ideal for each integral element. The embedding $e$ and the place compatibility preserve integrality and congruence modulo the maximal ideal, and $e(sx)=j(s)e(x)$. Thus the local congruence implies the congruence at $A$.

In the other direction, first obtain the local congruence on $e(\Omega)$. The image is dense by `denseRange_emb_padicAlgCl`. The local integer ring is both open and closed. For integral elements, the condition that the norm of $j(s)x-x^q$ be less than $1$ is closed, since open balls are closed sets in an ultrametric space and the difference is continuous. Thus the condition with its integrality hypothesis extends to the local field, proving the converse. [Density of the algebraic closure in the local algebraic closure](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean#l91-denserange_emb_padicalgcl) · [Lean source](/?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean&view=source&end=72#L67)

### L74 PadicPlaceEmbedding.isWeilPair_zero_iff

The lemma `isWeilPair_zero_iff` rewrites exponent zero as the identity action on the local residue field. Pulling this condition back to the residue field of $A$ by L67 says precisely that $s$ lies in inertia. [Lean source](/?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean&view=source&end=75#L74)

### L77 PadicPlaceEmbedding.cyclotomicGp_eq_cycChar

The condition `InducesPlace` gives equivariance of $e$. Consequently $g$ and $j(g)$ act with the same exponents on all roots of unity of $\ell$-power order before and after embedding. By `cycChar_eq_of_equivariant`, the corresponding cyclotomic characters agree. [Cyclotomic characters agree under equivariant embeddings](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean#l120-cycchar_eq_of_equivariant) · [Lean source](/?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean&view=source&end=78#L77)
