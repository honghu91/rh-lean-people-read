# Vanishing after evaluation at the Hodge–Tate cocharacter

### L19 aeval_cocharacter_eq_zero

Choose an open subgroup $V\subset G_p$ contained in the identity neighborhood on which the assumed vanishing holds. Index the terms by the finite monomial support of $F$, and write $u_\alpha=\sum_i\alpha_i\kappa_i$ and $x^\alpha=\prod_i x_i^{\alpha_i}$. Let $W$ be the subspace of coefficient vectors $a$ satisfying the following for every $g\in V$.
$$
\sum_\alpha a_\alpha\chi(g)^{-u_\alpha}g(x^\alpha)=0.
$$
Let $W'$ be the kernel of $a\mapsto\sum_\alpha a_\alpha x^\alpha T^{u_\alpha}$. We prove $W\subset W'$.

For $k\in V$, define $a'_\alpha=\chi(k)^{u_\alpha}k(a_\alpha)$. Substituting $a'$ in the relation at $g$ gives the result of applying $k$ to the relation for $a$ at $k^{-1}g$, since $\chi(k^{-1}g)=\chi(k)^{-1}\chi(g)$ and the cyclotomic character values are fixed by $G_p$. Thus $W$ is stable under the required Hodge–Tate twisted action. If $a\in W$ is supported in a single weight $u$, evaluate its relation at $g=1$ to get $\sum_\alpha a_\alpha x^\alpha=0$. Multiplication by the common factor $T^u$ gives $a\in W'$. This verifies the single-weight support case required by `le_of_hodgeTate_stable`, which yields $W\subset W'$. By hypothesis, the coefficients of $F$ belong to $W$, and hence they belong to $W'$. [Lean source](/?file=src%2FLib%2FGaloisRep%2FHodgeTateCocharacter%2FHodgeTateCocharacter.lean&view=source&end=30#L19)
