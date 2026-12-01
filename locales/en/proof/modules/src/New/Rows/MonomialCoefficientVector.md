# Bounds after projection and an integral vector for extracting a monomial coefficient

[Integrality and norms of conjugates of the crude rows](/proof/notes?file=src%2FNew%2FExchange%2FCrudeRows.lean#l191-datacrude_rows) · [Jet bounds under conjugation for a definite theta kernel](/proof/notes?file=src%2FNew%2FRows%2FMemberKernels.lean#l47-parametersnorm_jet_le_of_isadmissiblecomb)

### L20 Data.Pair.norm_conj_intAlgPart_le

Assume that the pair is flat, so $c_\tau=z$ at every infinite place and the target rank of the lift is $2z\ge4$. For the trivial twist, all jet degrees are zero and the input Weyl vector has squared norm one. Write the trivial lift $X$ as a class sum with finite data. The conjugates of the individual data are bounded by one, and the sum of absolute values of the coefficients in the vacuum combination is bounded by the number of matrices over the residue ring. The Schur jet bound and the class count give a uniform bound for the squared class-sum norm $\|X\|_\sigma^2$ for every $\sigma$.

The normalized algebraic part equals $M_k\,\mathrm{den}^2\|X\|^2$ since the level norm of the trivial twist is one. After conjugating the inner product, Cauchy–Schwarz bounds it by the product of the class-sum norms for the two automorphisms involved. Apply the uniform bound to both factors, use the class count bounds at principal level for the source and target, and insert the explicit bounds on $M_k,\mathrm{den}$. Taking logarithms bounds the combined contribution by $x^{34}$. Hence $|\sigma(\mathrm{intAlgPart})|\le e^{x^{34}}$. [Definition of the normalized algebraic part](/proof/notes?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean#l254-datapairintalgpart) · [Lean source · Combine classwise norm bounds and size estimates](/?file=src%2FNew%2FRows%2FMonomialCoefficientVector.lean&view=source&end=36#L18)

### L38 Data.iota_goodProjTranslate_apply

Let $e_0=\sum_t a_t[t]$ be the central projection onto good types in $\mathbb C[G]$. Expand the action of $|G|e_0$ in the group basis and compose it with the translation $s$ applied first, replacing each group element by $ts$. The lift $\iota_\vartheta$ intertwines the action of $G$ at finite level, which gives the following at $g$.

$$
\iota_\vartheta(|G|e_0sz)(g)
=\sum_{t\in G}|G|a_t\,(\iota_\vartheta z)(g\,\mathrm{groupLift}_\vartheta(ts)).
$$

[Lean source · Group algebra expansion and equivariance of the lift](/?file=src%2FNew%2FRows%2FMonomialCoefficientVector.lean&view=source&end=41#L38)

### L47 Data.goodProjTranslate_mem_integralForms

Assume that the Weyl gauge of $a\,\iota_\vartheta z$ is at most one for the given $p$-adic embedding. Expand the projected lift by L38. The element $\mathrm{groupLift}_\vartheta(ts)$ lies in the finite integral compact group, so right translation by it preserves the gauge bound at the corresponding local coordinates. The central projection coefficients multiplied by $|G|$ are character values. They are algebraic integers and have absolute value at most one after the embedding. Each summand remains in the unit lattice, and the ultrametric triangle inequality gives the same conclusion for their sum. [Lean source · Translation and character coefficients preserve integrality](/?file=src%2FNew%2FRows%2FMonomialCoefficientVector.lean&view=source&end=54#L43)

### L58 Data.normSqAt_goodProjTranslate_le

For the trivial twist, assume that the squared Weyl norm of each $\sigma(\iota_1z)(g)$ is at most $e^B$. The conjugate of $e_0$ remains a central projection, whose convolution action on $\ell^2(G)$ is a contraction. Applying it to the delta function at the identity gives $\sum_t|\sigma(a_t)|^2\le1$. Cauchy–Schwarz then gives $\sum_t|\sigma(a_t)|\le\sqrt{|G|}$. By L38 and the triangle inequality the projected norm at each point is at most $|G|^{3/2}e^{B/2}$. Sum the squared bounds over the classes, whose weights are at most one. The class count bound and the divisibility of the chosen group order by $|G|$ give $\#\mathrm{classes}\cdot |G|^3\le e^{x^{99}}$. Thus the squared class-sum norm is at most $e^{x^{99}+B}$. [Convolution by a central projection is a contraction](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FCentralConvolution.lean#l22-iscentralprojsum_norm_conv_le) · [Lean source · Pass from pointwise bounds to the class sum](/?file=src%2FNew%2FRows%2FMonomialCoefficientVector.lean&view=source&end=70#L56)

### L80 exists_int_vector_harmonicPoly_eq

Suppose that $x^\alpha$ uses the rows specified by the embedding $e$ and has total degree $d_\tau=\mathrm{jetDeg}(\tau)$ at each infinite place. Reindex this monomial into the single column of the Weyl polynomial model and call it $m$. The single-column model has the weight of the symmetric power of degree $d_\tau$ at each place, so $m$ belongs to the polynomial space of that weight. Let $b_i$ be the integral Weyl basis polynomials, and take $v_i$ to be the coefficient of $m$ in $b_i$. Then $v_i\in\mathbb Z$.

Distinct monomials are orthogonal in the Fock pairing, and the self-pairing of $m$ is $\alpha!=\prod_j\alpha(j)!$. Hence $\langle m,b_i\rangle_{\mathrm{Fock}}=\alpha!v_i$. The pairing between Weyl polynomials and coordinates is normalized by the hook-length product, which at this weight is $\prod_\tau d_\tau!$. Thus the Fock polynomial reconstructed from the coordinates $v_i$ is

$$
\frac{\prod_\tau d_\tau!}{\alpha!}\,x^\alpha
$$

in the originally specified rows. The coordinates of $v$ are integers, so complex conjugation fixes $v$. [Reindexing the polynomial and Fock variables](/proof/notes?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean#l170-lvaluedatatopoly_eq_rename_harmonicpoly) · [Reduction of the hook-length product to factorials](/proof/notes?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean#l218-lvaluedatahooknumber_eq_prod_factorial) · [Lean source · Construct the integral coefficient vector](/?file=src%2FNew%2FRows%2FMonomialCoefficientVector.lean&view=source&end=90#L77)

Over any field of characteristic zero, suppose that the columns of $g$ specified by $e$ agree with the corresponding identity columns. Then the row substitution by $g^{\mathsf T}$ fixes $m$. By transpose adjointness of the Fock pairing, the functional extracting the coefficient of $m$ is fixed by the Schur action of $g$. Expressing this action in the basis $b_i$ gives $\mathrm{WeylRep}(g)v=v$, since the determinant exponent of the single-column weight is zero. [Lean source · Monomial invariance and transpose adjointness](/?file=src%2FNew%2FRows%2FMonomialCoefficientVector.lean&view=source&end=94#L91)

[Lean source](/?file=src%2FNew%2FRows%2FMonomialCoefficientVector.lean&view=source&end=94#L80)
