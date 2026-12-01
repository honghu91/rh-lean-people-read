# Apt labels and Hecke-stable subspaces

### L22 isApt_auxPair

Fix a lift step $j$ and a good label family $c$. The auxiliary pair uses the twist level by definition and has tame part $\omega^j\vartheta$. The row index count and the construction of the target give the rank formulas, parity, and bounds. A good label family gives a good tuple over each designated prime. Hence every $c_i$ is a label, and at least one is primitive above each designated prime. [Lean source · Level, ranks, and a primitive component](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=30#L20) · [Definition of the good label families](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l308-datagoodtuplefamilies)

It remains to exclude the root $1$ after scaling the labels. If the scaled polynomial vanishes at $1$, then the original label has as a root the residue-field unit naming $\omega^j\vartheta$ at that place. The character has order dividing $M_\omega$ there, so the $M_\omega$-th power of the root is $1$. Good labels exclude roots with such a power equal to $1$, a contradiction. [Lean source · Using the character order to exclude the root 1](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=30#L26) · [Aptness conditions](/proof/notes?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean#l92-isapt)

### L34 isApt_rank_one

In the rank-one lift put $c_i=X-1$ at each chosen place. This is a valid degree-one label and satisfies the rank-one condition above each designated prime. The rank difference $2z-1$ and source rank $1$ are odd, with the bounds and level condition supplied by the rank-one pair. At the chosen places the tame part is the nontrivial character $\omega^j$. Consequently the root $1$ times the inverse label unit differs from $1$, giving the last aptness condition. [Lean source · Checking the rank-one label family](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=38#L32)

### L42 trivialLift_mem_range_tupleProj_rank_one

Let $u$ be the rank-one lift. For each element $s$ of the finite group at the chosen places, equivariance of the theta map turns translation of the test form by $s$ into the corresponding source-side translation. Pairing against $u$ is computed by a class sum on the source. Translation permutes the terms, so $\langle u,s\Xi\rangle=\langle u,\Xi\rangle$. [Lean source · The pairing is invariant under the group action](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=47#L40)

In $\mathrm{GL}_1$, the label $X-1$ names the trivial character, so its projection averages over the finite group. By the preceding pairing identity and self-adjointness, $e_cu$ has the same pairing with every test vector as $u$. Nondegeneracy gives $e_cu=u$, so $u$ is in the range. [Lean source · Averaging over the trivial type and comparing pairings](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=54#L48)

[Lean source](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=54#L42)

### L59 isConjSelfDual_of_attached

Let the eigenform have rank $N>0$, with Hecke polynomials $Q_w$ and attached representation $R$. At the split places where both $w$ and $\overline w$ are good, write $q=q_w$. Duality of spherical double cosets gives $t_N(w)t_1(\overline w)=t_{N-1}(w)$, where $t_i$ is the Hecke eigenvalue of index $i$. Substitution into the coefficient formula for the Hecke polynomials gives

$$
[X^0]Q_w\,[X^{N-1}]Q_{\overline w}=q^{N-1}[X^1]Q_w.
$$

The exponent in $q^{N-1}$ comes from the difference of the adjacent binomial exponents. [Duality of the Hecke operators at the two places](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l68-heckesplit_dual) · [Lean source · Applying duality and passing to the limit](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=75#L63)

Take the limit along geometric Frobenii approaching $g$. Frobenii at the conjugate places approach $g^c$, and the inverse cyclotomic character gives the image of $q$. Write $C_g(X)=\det(XI-R(g))$. Then $[X^{N-1}]C_{g^c}=-\operatorname{tr}R(g^c)$ and

$$
[X^1]C_g=-C_g(0)\operatorname{tr}(R(g)^{-1}),
$$

Cancel the nonzero $C_g(0)$ in the limit identity to get $\operatorname{tr}R(g^c)=\chi_\ell(g)^{1-N}\operatorname{tr}R(g^{-1})$. The attachment hypotheses already give continuity and nondegeneracy of the trace pairing. If $N=0$, both traces are zero. [Lean source · Reading the conjugate trace from the characteristic polynomial](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=77#L56)

### L83 local_clauses_of_conjPlace

Put $R'(g)=\chi_\ell(g)^{-j_{\rm pred}}R(g^{-1})^{\mathsf T}$ with $j_{\rm pred}=\max(j-1,0)$. Thus $R'$ is the cyclotomic twist of the dual representation. The conjugate trace identity equates its trace with that of $g\mapsto R(g^c)$. With the nondegenerate trace pairing, the Brauer–Nesbitt argument gives a single change of basis conjugating the two representations. [Lean source · From the trace identity to a change of basis](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=95#L87) · [Brauer–Nesbitt for the nondegenerate trace pairing](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean#l144-istracenondegexists_conj_of_trace_eq)

Duality and a cyclotomic twist preserve potential crystallinity. Away from $\ell$ the cyclotomic character is $1$ on inertia, so finite inertia image is preserved as well. The duality pairing sends a jump $u$ to $j_{\rm pred}-u$. The jump formula for weight $\kappa$ makes the same change when the two conjugate embeddings are exchanged. Transport across the conjugate local fields therefore gives the multiset for the same weight and rank. [Lean source · Finite local type and weight jumps](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=106#L93) · [Jump formula from the duality pairing](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean#l119-jump_eq_of_pairing)

Suppose $Q$ satisfies the local annihilation condition at the conjugate place for the inertia element $s$. Away from $\ell$, $R'(s^{-1})$ is the transpose of $R(s)$ because the cyclotomic factor is $1$ on inertia, so transpose the annihilation identity. At $\ell$, the Weil degrees of inertia and its inverse are zero. The duality pairing on crystalline periods transfers the annihilation identity for $s$ to the one for $s^{-1}$ in the dual representation. The fixed change of basis and transport across conjugate local fields now give the local annihilation condition for $Q$ at $(s^{-1})^c$ at the original place. [Lean source · Transport of both local annihilation conditions](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=110#L100)

[Lean source](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=110#L83)

### L112 orthogonal_mem_invtSubmodule_hecke

Assume $Z$ is invariant under all off-level Hecke polynomial operators. Take $y\in Z^\perp$ and $z\in Z$. The adjoint of $H_w(X)$ is $H_{\overline w}(\overline X)$ at the conjugate place, so $\langle H_w(X)y,z\rangle=\langle y,H_{\overline w}(\overline X)z\rangle=0$. The right side vanishes because the adjoint also preserves $Z$. Thus $Z^\perp$ is invariant. [Lean source · Moving the Hecke action across the inner product](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=115#L112) · [Adjoint formula for Hecke polynomials](/proof/notes?file=src%2FNew%2FSelmer%2FFitTwists.lean#l19-levelplaceslevelforminnerat_heckepolyonforms)

### L119 le_of_isotypic_mem

Embed $Z$ into the space of smooth forms, where the level group fixes its vectors. At every off-level place, the Hecke polynomial operator preserves this space for all parameters $X$. Choose one more distinct complex evaluation point than the degree. The Vandermonde matrix is invertible, so every coefficient operator is a linear combination of those evaluations and preserves the space. The coefficient operators give the basic Hecke operators. [Lean source · Smooth realization and extraction of coefficients](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=125#L117)

The spherical spanning theorem writes the space as the span of simultaneous spherical eigenvectors off the level. Each nonzero such vector lies in its Hecke isotypic space, so its original form belongs to $N$ by hypothesis. Taking the span and using the injectivity of the smooth realization gives $Z\subseteq N$. [Lean source · Spanning by isotypic vectors](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=126#L119) · [Spanning by spherical eigenvectors](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean#l46-le_span_issphericaloff) · [A spherical eigenvector lies in an isotypic space](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean#l100-exists_isotypic_of_issphericaloff)
