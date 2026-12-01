# Residue-group determinant types give sorted tame exponents

### L20 exists_sorted_of_detChar

Let $\rho$ be a smooth unitary representation in which the pro-p Iwahori invariants of every cyclic subrepresentation are finite-dimensional. Assume $x$ is fixed by the kernel of reduction of the integral group. Take distinct residue-field multiplicative characters $\chi_a$ and multiplicities $m_a$ with $\sum_a m_a=N$. Assume the sum of the finite-group translates of $x$ weighted by the conjugate of the character given by these determinant types is nonzero. We seek an exponent eigenvector in the cyclic space of $x$ with exponents sorted by absolute value on a uniformizer and with the specified multiplicities on units.

Choose a monotone block function $b$ with exactly $m_a$ coordinates in block $a$. Two integral lifts of the same residue matrix differ by an element of the kernel of reduction and act identically on $x$. A composite of two actions on $x$ therefore agrees with the action of a lift of the residue-group product. The determinant characters satisfy the finite-group induction formula for their product. Nonvanishing of the whole-group weighted sum implies that some finite-group translate has nonzero weighted average $y$ over the corresponding block upper triangular subgroup. Each term is a scalar multiple of an integral translate of $x$, so $y$ belongs to the original cyclic space. [Equivalence of the full-group and block upper triangular weighted sums](/proof/notes?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean#l23-sum_evalgl_prod_eq_zero_iff) · [Lean source · Choose blocks and construct the nonzero weighted vector](/?file=src%2FLib%2FLocalGL%2FIwahori%2FExponentOfLabel.lean&view=source&end=35#L28)

For an element of the block upper triangular subgroup, absorb left multiplication into the index of the average. The weights are the conjugates of the characters obtained by applying $\chi_a$ to the block determinants. The reindexing pulls out the character itself, so the subgroup acts on $y$ by $\prod_a\chi_a(\det g_a)$. For the pro-p Iwahori group, each block determinant reduces to $1$, so it fixes $y$. The character of diagonal units in coordinate $i$ is the pullback of $\chi_{b(i)}$ along reduction. Surjectivity of reduction on units and distinctness of the $\chi_a$ imply that a permutation preserving these unit characters preserves every block. Such a permutation consequently acts on $y$ by a scalar. [Lean source · Reindex to obtain the block determinant character](/?file=src%2FLib%2FLocalGL%2FIwahori%2FExponentOfLabel.lean&view=source&end=44#L36) · [Lean source · Equal unit characters force the permutation to preserve the blocks](/?file=src%2FLib%2FLocalGL%2FIwahori%2FExponentOfLabel.lean&view=source&end=53#L45)

Apply the sorting theorem to $y$ to get a nonzero common eigenvector in its cyclic space with sorted characters $\theta_i$ for which $|\theta_i(\varpi)|$ is nonincreasing. This cyclic space lies in the cyclic space of $x$. Sorting only permutes the unit characters, so for every unit $t$ the multiset of the $\theta_i(t)$ consists of $\chi_a(\bar t)$ with multiplicity $m_a$ for each block. Here $\bar t$ denotes residue-field reduction. The products of the corresponding linear factors give

$$
\prod_i (X-\theta_i(t))
=\prod_a (X-\chi_a(\bar t))^{m_a}.
$$

[The sorting theorem for cyclic spaces](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean#l108-exists_sorted_of_type) · [Lean source · Reindex and group the linear factors by block](/?file=src%2FLib%2FLocalGL%2FIwahori%2FExponentOfLabel.lean&view=source&end=56#L47)

[Lean source](/?file=src%2FLib%2FLocalGL%2FIwahori%2FExponentOfLabel.lean&view=source&end=56#L20)
