# Crystalline cohomology and Hodge–Tate jump multiplicities

### L21 repMatrix

First restrict the representation to $\mathbb Z_p$, then take its matrices in the basis $e$. The equivalence LinearMap.toMatrixAlgEquiv preserves composition and the identity, so the composite is a multiplicative monoid homomorphism. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source#L21)

### L25 coordAction

Let $M_g$ be the image of the representation matrix in $B$. The coordinate action is $y\mapsto M_g\,j(g)(y)$ with $j(g)$ acting entrywise. The coefficients of $M_g$ come from $\mathbb Z_p$ and are fixed by $j(h)$. Both parts are $\mathbb Z_p$-linear. The identities $M_{gh}=M_gM_h$ and $M_1=I$ give the composition and identity laws of the representation. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=27#L25)

### L32 equivFun_tensorAction

Expand $y$ as $\sum_l y_l\otimes e_l$ in the base-changed basis. The tensor action sends each summand to $j(g)(y_l)\otimes\rho(g)e_l$. The $i$th coordinate is $\sum_l (M_g)_{il}j(g)(y_l)$, precisely the $i$th entry of the coordinate action. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=36#L32)

### L43 crysCocycles.map

Given $1\otimes c(g)=g y-y$, take the image of $y$ under $1\otimes f$ as witness. The map $f$ intertwines the two representations. Hence the tensor map sends the right-hand side to $g(1\otimes f)(y)-(1\otimes f)(y)$ and the left-hand side to $1\otimes f(c(g))$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=45#L43)

### L48 crysCocycles.coboundary_mem

Take $y=1\otimes x$. As the Galois action fixes the scalar $1$, we have $gy-y=1\otimes(\rho(g)x-x)$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=49#L48)

### L52 crysCocycles.apply_mul

Given the witnesses $1\otimes c(g)=gy-y$, expand $(gh)y-y=(gy-y)+g(hy-y)$. Substituting the witness identities and the tensor action gives $1\otimes c(gh)=1\otimes(c(g)+\rho(g)c(h))$. The free module is flat, so extension along the injective scalar map makes $x\mapsto1\otimes x$ injective. The required identity follows in $T$. [Tensor witness for a crystalline cocycle](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean#l53-cryscocycles) · [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=55#L52)

### L59 crysCocycles.of_smul

Let $y$ witness that $a c$ is crystalline. A nonzero $a$ in $\mathbb Z_p$ is invertible in the period ring. Its inverse $a^{-1}$ comes from $\mathbb Q_p$ and is Galois-fixed. Multiply the witness identity by $a^{-1}$ to use $a^{-1}y$ as witness for $c$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=61#L59)

### L77 hodgeTateMaps.pull

Define $f\mapsto f\circ i$. Compatibility of the scalar homomorphisms makes the composite semilinear along $\gamma'$. For each $x$, take a common neighborhood where the action commutes with $i$ and the weight identity for $f$ holds at $i(x)$. The composite then has the weight-$u$ identity. Pointwise addition and $\overline{\mathbb Q}_p$ scalar multiplication commute with precomposition, giving the required linear map. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=79#L77)

### L84 jump_baseChange

Set $\gamma=\gamma'\circ\varphi$. For all semilinear forms, pullback by $f$ is the identity on the evaluation coordinates in the two bases because $f(b_i)=b'_i$. Thus pullback is bijective. The construction pull sends the weight-$u$ subspace to the weight-$u$ subspace of the source representation. Conversely, if the pullback has this weight, equivariance of $f$ near the identity gives the weight identity for the original map on every $b'_i$. Since $R'$ is algebraic over $\mathbb Z_p$, mem_hodgeTateMaps_of_span extends the identity to the whole module. Pullback therefore restricts to a linear equivalence of the two weight spaces, with equal dimensions. [Extending the Hodge–Tate weight condition from generators](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean#l39-mem_hodgetatemaps_of_span) · [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=91#L84)

### L96 jump_twist_of_period

Multiplication by nonzero $y$ is a linear automorphism of the semilinear-form space. For each $x$ substitute $\rho'(g)x=a(g)\rho(g)x$ and use $\gamma(a(g))y=\chi(g)^{-v}j(g)y$. Since $j(g)y\ne0$, cancel that factor. This shows that $yf$ has weight $u+v$ for $\rho'$ exactly when $f$ has weight $u$ for $\rho$. Thus multiplication by $y$ restricts to a linear equivalence between the weight spaces. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=100#L96)

### L104 jump_eq_zero_iff

The weight space is finite-dimensional. Its dimension is zero exactly when it is the zero subspace, equivalently when every map belonging to it vanishes. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=105#L104)

### L109 exists_jump_bound

From the forms of all weights choose a finite family spanning their $\mathbb C_p$-span. Assign a weight to each chosen map and choose $a$ to bound the absolute values of these integers. If $k$ lies outside $[-a,a]$, mem_span_same_weight puts every map of weight $k$ in the span of the chosen maps of that weight. This family is empty, so each such map vanishes. By jump_eq_zero_iff the multiplicity is zero. [Span criterion for forms of a fixed weight](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean#l51-hodgetatemapsmem_span_same_weight) · [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=112#L109)

### L119 jump_eq_of_pairing

Choose a basis $v$ of $T$ and pull its dual basis back to $T'$ by $b$ to get $w$. After applying $\gamma$, write $A(g),N(g)$ for the two representation matrices in these bases. The pairing identity gives $N(g)^{\mathsf T}A(g)=\chi(g)^c I$. For $\rho$, take a Hodge–Tate frame $P,k_i$. Near the identity it satisfies the following equation.
\[
 A(g)\,j(g)P\,\operatorname{diag}(\chi(g)^{k_i})=P.
\]
Multiply on the left by $N(g)^{\mathsf T}$ and transpose to obtain $P^{\mathsf T}N(g)=\operatorname{diag}(\chi(g)^{c+k_i})\,j(g)(P^{\mathsf T})$. The result hasJumps_of_rows with $P^{\mathsf T}$ gives the weights $-c-k_i$ for $\sigma$. The indices of weight $u$ are exactly those with $k_i=-u-c$. [Hodge–Tate jumps from the rows of a matrix](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean#l136-hasjumps_of_rows) · [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=128#L119)

### L132 hasJumps_of_cyclotomicGp_zpow

Choose a finite basis and use the identity matrix for the coordinate matrix of the semilinear forms in hasJumps_of_rows. The representation matrix is $\chi(g)^c I$, and Galois fixes the entries of the identity matrix. Thus each row has weight $-c$. The number of rows is the rank of $T$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=135#L132)

### L140 jump_twist_cyclotomicGp

In jump_twist_of_period take $y=1$ and $v=-c$, using $j(g)1=1$ and the fact that $\gamma$ preserves the cyclotomic scalars from $\mathbb Z_p$. The shifted weight is $u-c$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=141#L140)

### L152 top_le_span_pullback

Evaluation on $e$ identifies the semilinear forms on $T'$ with $\mathbb C_p$ coordinate vectors. By span_flip_eq_top_iff_linearIndependent, independence of the specified columns makes the rows of the matrix with those columns span the coordinate space. Each row is a basis coordinate of $S_i$ pulled back by $\delta_i$ and $f_i$ and then evaluated. The coordinate form belongs to the span of $b_i$. Pullback and evaluation are linear, so each row is in the required span. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=155#L152)

### L162 exists_jump_of_linearIndependent

Take a $\mathbb C_p$-basis from the Hodge–Tate frame of every $S_i$, with a known weight for each form. Pull back along $f_i$ by pull, which preserves the weight. By top_le_span_pullback the pulled-back forms span all semilinear forms on $T'$. If the multiplicity at $u$ is zero for each $S_i$, the corresponding forms of that weight vanish. By mem_span_same_weight each form of weight $u$ on $T'$ is spanned by those forms of the same weight, so it vanishes. The contrapositive gives the assertion. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=166#L162)

### L173 exists_jump_of_jointly_injective

Combine the $f_i$ into a map to the finite product. The common kernel is zero, making the map injective. In the basis coordinates of the $S_i$, the images of the basis vectors of $T$ are linearly independent over $R$. After passing to $\mathbb C_p$ by the embedding $\gamma$ they remain independent by linearIndependent_algebraMap_comp_iff. Use the identity as the scalar homomorphism and apply exists_jump_of_linearIndependent. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=178#L173)

### L185 linearIndependent_emb_coords

Let $V$ be the matrix with these vectors as columns and set $W=\ker V\subseteq\mathbb C_p^\kappa$. Each $g\in G_p$ permutes the embedding indices from $\gamma$ to $g\circ\gamma$. Thus applying $g$ to a relation at $g^{-1}\circ\gamma$ shows that the entrywise transform by $g$ of its coefficients still lies in $W$. Apply le_of_hodgeTate_stable in weight zero. It suffices to show that a vector of integral algebraic coefficients fixed by the whole group is zero. Every such coefficient lies in $\mathbb Q_p$ and has norm at most $1$, so it lies in $\mathbb Z_p$. Choose an embedding $R\to\mathbb C_p$. Injectivity and separation by basis coordinates show from the relation that every $f_i$ kills the corresponding linear combination of the $e_a$. The common kernel is zero, so the combination vanishes. Independence of $e$ forces all coefficients to vanish. Therefore $W=0$. [The weight criterion for Galois-stable subspaces](/proof/notes?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean#l96-le_of_hodgetate_stable) · [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=197#L185)

### L201 asSemilinear

Use the underlying function of $f_i$. Its $\mathbb Z_p$-linearity is semilinearity along the structure map $\mathbb Z_p\to R$, since the $\mathbb Z_p$ action on the target is restricted along that map. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source#L201)

### L203 Typeclass instance L203

The map $\gamma$ is a $\mathbb Z_p$-algebra map, so composing with $\mathbb Z_p\to R$ gives $\mathbb Z_p\to\mathbb C_p$. This equality gives the compatibility proof for RingHomCompTriple. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source#L203)

### L207 Typeclass instance L207

The number of field-valued algebra homomorphisms is bounded by the finite rank, and finiteness is already available as an instance. Use Fintype.ofFinite to get the finite enumeration. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source#L207)

### L209 card_algHom_eq_finrank

The lemma card_algHom_le_finrank bounds the number of morphisms above by the rank. For the reverse inequality apply linearIndependent_emb_coords to $T'=R$, the singleton identity map, and a $\mathbb Z_p$-basis of $R$. It gives as many independent $\mathbb C_p$ vectors as the rank, with coordinates indexed by the embeddings. Thus the rank is bounded above by the number of embeddings. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=211#L209)

### L218 IsPotCrys.sum_jump_eq_jump_overZp

Use a $\mathbb Z_p$-basis of $R$ and an $R$-basis of $T$ to form a tower basis. At each $\gamma$ take a Hodge–Tate basis $b_{\gamma,i}$ and regard these forms as $\mathbb Z_p$-linear. By linearIndependent_emb_coords and top_le_span_pullback, they span all $\mathbb Z_p$-semilinear forms. By card_algHom_eq_finrank and the tower basis, their number equals the $\mathbb C_p$ dimension, so they form a basis. Each $b_{\gamma,i}$ retains its original weight $k_{\gamma,i}$. Use hasJumps_of_basis and count by $\gamma$ to see that the restricted representation has multiplicity at $u$ equal to the sum of the multiplicities at the individual $\gamma$. [Counting jumps from a weighted basis](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean#l68-hasjumps_of_basis)

Expand any $f$ in the specified set in this basis. The lemma mem_span_same_weight lets us use only terms with $k_{\gamma,i}=u$. Compare the expansions of $f(\zeta t)$ and $wf(t)$. By $\gamma$-semilinearity of $b_{\gamma,i}$ each coefficient $a_{\gamma,i}$ satisfies $(\gamma(\zeta)-w)a_{\gamma,i}=0$. Thus the remaining terms satisfy $\gamma(\zeta)=w$. Their number is the specified sum of multiplicities, bounding the dimension of the span. [Span criterion for forms of a fixed weight](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean#l51-hodgetatemapsmem_span_same_weight) · [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=234#L218)
