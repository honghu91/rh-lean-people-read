# Local crystalline data and the Gram determinant bound

### L22 Local chart at the coefficient prime

For a prime place $v$ of $E$ above $\ell$, choose an $\ell$-adic embedding inducing $v$. The decomposition group maps into $G_\ell$ with image the completion group of this embedding, which is open. The embedding and that open image give the local chart. [Lean source · The local embedding and its open image](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=26#L22)

### L34 coeffEmb

For $g\in G_\ell$, the coefficient embedding includes $O$ into $\overline{\mathbb Q}_\ell$, applies $g$, and then includes the result into $\mathbb C_\ell$. [Lean source · The coefficient embedding](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=35#L32)

### L39 ZfAt

Restrict the global matrix representation $u$ to the decomposition group at the chosen place. The restricted representation acts on $O^n$. Its module of crystalline one-cocycles is $Z_f(v,u)$. [Lean source · Crystalline cocycles at a place](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=39#L37)

### L43 crysRels

At each place above $\ell$, take the finitely supported linear relations that vanish on $Z_f(v,u)$. Transport such a relation from the decomposition group to the global group via its inclusion. The union of the relations from all these places is $\operatorname{crysRels}(u)$. [Lean source · Global relations induced by the local crystalline conditions](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=43#L41)

### L47 blockLoss

The block loss modulo $\ell^M$ is the relative length of the torsion cocycles obeying all column matrix-difference relations with respect to the crystalline relations above. Equivalently, take the length of the first module modulo the intersection of the two modules. [Lean source · Relative length after imposing the crystalline conditions](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=48#L45)

### L50 obeying_crysRels

A function obeys a union of relation sets exactly when it obeys the relations at every place. Evaluating a relation transported from a decomposition group equals evaluating the original relation on the restriction to that group. Thus the global solution module is the intersection of the preimages of the local solution modules under restriction. [Lean source · The intersection of the local relation conditions](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=52#L50)

### L56 cmSign

If the complex embedding $\sigma$ is the one selected by the CM type at its infinite place, its sign is $1$. Otherwise its sign is $-1$. [Lean source · Sign of a complex embedding](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=56#L54)

### L59 complexEmbOf

Given $e:E\hookrightarrow\overline{\mathbb Q}_\ell$, the complex embedding determined by the group element $g$ is $\iota_\ell^{-1}\circ g^{-1}\circ e$. [Lean source · The complex embedding from a local embedding](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=60#L58)

### L64 IsRowType

A row type requires $1\le r\le D.r$ and $t\le D.t$. There is one index $j\le D.m$ such that for every complex embedding and every jump $u$, either $D.h_2\le2|u|$ and $|u|\le D.h_2^2$, or $|\operatorname{cmSign}(\sigma)u+D.w_j([\sigma])|\le D.t$. At each embedding count the jumps with $|u|\le2D.h_2^2$ with multiplicity. That count times $D.k$ is at most $rD.m$. The number of negative jumps over a conjugate pair of embeddings is at most $r$. [Lean source · Bounds on the jumps of a row type](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=70#L62)

### L74 lambdaLoss

The local quantity $v=\lambda_{\rm loss}(h,b,\ell)$ is the $\ell$-adic valuation of the integer

$$
(2b)!\left(\prod_{\max(b-30h^3,0)<j\le b+30h^3}j\right)^{h^3}.
$$

The factorial accounts for valuations of smaller integers. The second factor records the $\ell$-adic valuations of the integers in the interval around $b$. [Lean source · The factorial and the interval product](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=75#L72)

### L78 loss

For data $D$, the normalized local budget at $\ell$ is

$$
10^6\frac{D.m}{D.k}\Bigl(D.b_1v_\ell(D.gProd)+\lambda_{\rm loss}(D.h_2,D.b_1,\ell)\Bigr).
$$

The first term is used at the designated tame inertia primes. The second enters the local estimates for crystalline jumps. [Lean source · The local budget formula](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=79#L77)

### L81 coeffEmb_surjective

Every $\mathbb Z_\ell$-algebra embedding of $O$ into $\mathbb C_\ell$ takes algebraic values, since $O$ is finite over $\mathbb Z_\ell$. Regard the embedding as taking values in $\overline{\mathbb Q}_\ell$, then extend it to a $\mathbb Q_\ell$-automorphism of that algebraic closure. The original embedding is therefore $\operatorname{coeffEmb}(g)$ for some automorphism. [Lean source · Extension to the algebraic closure](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=85#L81)

### L87 tateTwist_smul

On the decomposition group, the global cyclotomic character agrees with the local one read through the embedding. The definition of the Tate line gives the action in block $c$ as multiplication by the $-c$-th power of the local cyclotomic character. [Lean source · Scalar action of the Tate twist](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=89#L87)

### L91 IsCompletionGroup.complexEmbOf_eq_iff

The equality $\iota_\ell^{-1}g^{-1}e=\iota_\ell^{-1}(g')^{-1}e$ is equivalent to $g(g')^{-1}$ fixing $e(E)$. The completion-group hypothesis identifies its stabilizer as $j(\Gamma)$, giving the coset criterion for equality. [Lean source · The stabilizer of the embedding](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=94#L91)

### L98 IsCompletionGroup.index_eq_card_range

By the preceding equality criterion, the map $g\mapsto\operatorname{complexEmbOf}(e,g)$ gives a bijection from the right cosets to the complex embeddings in its image. Their number is the index of the completion subgroup. [Lean source · Index of the completion subgroup](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=100#L98)

### L102 sum_complexEmbOf_le

A complex embedding induces a unique $\ell$-adic place through $\iota_\ell$. If it lies in the image of two local charts, invariance of the $\ell$-adic norm under Galois implies that the two induced places coincide. The embedding sets at distinct places are disjoint. Summing nonnegative weights $a_\sigma$ over the places is thus summing once over their union, which is contained in the set of all embeddings. This gives the bound. [Lean source · Summing over disjoint sets of embeddings](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=106#L102)

### L111 norm_gram_det_le_of_operators

Let $A$ span the finite-dimensional space $Z$, let $s=\dim Z$, and let $x_b\in Z$. Let $j$ be linear and let $\eta_a$ be linear functionals. For every nonzero $p\in A$, assume an operator $G$ whose value on each generator $v$ is a scalar multiple of $j(v)$, with the scalar on $p$, after embedding and multiplication by $m$, of norm at least $e^{-\gamma}$. Also assume $m\,\iota_\ell(\eta_a(w))$ is integral whenever $w\in Z$ and $j(w)=Gx_b$. Choose a basis $\omega_1,\ldots,\omega_s$ from $A$ and the corresponding operators $G_p$ for each $\omega_p$. Write $G_p\omega_k=l_{pk}\,j(\omega_k)$, so $|m\,\iota_\ell(l_{kk})|_\ell\ge e^{-\gamma}$. Write $x_b=\sum_k P_{bk}\omega_k$. Then $w_{pb}=\sum_k P_{bk}l_{pk}\omega_k$ lies in $Z$ and satisfies $j(w_{pb})=G_p x_b$, so $m\,\iota_\ell(\eta_a(w_{pb}))$ is $\ell$-adically integral. [Lean source · Hypotheses, basis, and coordinates](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=120#L108)

For every $k$, the diagonal coefficient of the linear polynomial $d\mapsto \sum_p m\,\iota_\ell(l_{pk})d_p$ has norm at least $e^{-\gamma}$. Use the valuation evaluation lemma to choose integral $d_p$ simultaneously so each value $\lambda_k$ has at least this norm. The lemma scales each polynomial by a largest coefficient and avoids the zero sets of the resulting nonzero reductions over the infinite residue field. The resulting matrix is

$$
\big(\iota_\ell(\eta_a(\omega_k))\big)_{a,k}
\operatorname{diag}(\lambda_k)
\big(\iota_\ell(P_{bk})\big)_{k,b}
$$

Each entry is $\sum_p d_p m\,\iota_\ell(\eta_a(w_{pb}))$ and is thus integral, so the determinant has norm at most $1$. Multiplicativity of determinants factors this determinant as $\prod_k\lambda_k$ times the determinant of the product of the two outer matrices. That outer product is $\big(\iota_\ell(\eta_a(x_b))\big)_{a,b}$. Since $\prod_k|\lambda_k|_\ell\ge e^{-s\gamma}$, the Gram determinant has norm at most $e^{s\gamma}$. [Simultaneous evaluation with coefficient norm bounds](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean#l67-exists_val_coeff_le_val_eval) · [Lean source · Integrality and multiplicativity of the determinant](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=127#L118)

[Lean source](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=127#L111)
