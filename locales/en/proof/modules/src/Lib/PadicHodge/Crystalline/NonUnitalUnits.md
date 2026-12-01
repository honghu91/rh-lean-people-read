# Coset sums, semilinear descent, and unit groups

### L14 sum_out_mul

Suppose $G/H$ is finite and $f$ is invariant under right multiplication by $H$. Left multiplication by any $a$ in $G$ permutes the left cosets. The element $a q_{\mathrm{out}}$ and the chosen representative of the translated coset differ by right multiplication by an element of $H$, so $f$ takes the same value at both. Reindexing the finite sum by this permutation gives the result. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FNonUnitalUnits.lean&view=source&end=17#L14)

### L22 mem_span_fixed

Suppose $G$ acts on a field $A$ by field automorphisms and $\Gamma$ acts semilinearly on an $A$-vector space through $j:\Gamma\to G$. Write $\tau$ for this representation. Let $U\le G$ have finite index and suppose that every element fixing $A^U$ pointwise belongs to $U$. Put $\Gamma_U=j^{-1}(U)$. The map $j$ induces $\Gamma/\Gamma_U\hookrightarrow G/U$, so $\Gamma_U$ has finite index. Let $y$ be fixed by $\Gamma_U$. By semilinearity, $ay$ is also fixed by $\Gamma_U$ for every $a\in A^U$. Thus the vector
$$
v(a)=\sum_{q\in\Gamma/\Gamma_U}\tau(q_{\mathrm{out}})(ay)
=\sum_q (j(q_{\mathrm{out}})\cdot a)\,\tau(q_{\mathrm{out}})y
$$
is fixed by $\Gamma$, by applying L14 to the function $g\mapsto\tau(g)(ay)$. The coefficient functions $a\mapsto j(q_{\mathrm{out}})\cdot a$ are pairwise distinct multiplicative homomorphisms. If two of these functions agree, then $j(r_{\mathrm{out}})^{-1}j(q_{\mathrm{out}})$ fixes $A^U$ pointwise, so it belongs to $U$ by hypothesis and $q=r$. These multiplicative homomorphisms are linearly independent over $A$. If their value vectors failed to span $A^{\Gamma/\Gamma_U}$, a nonzero linear functional would annihilate all value vectors and give a linear relation. Thus the coordinate vector of the identity coset is a linear combination of value vectors. Applying the same combination to $v(a)$ leaves only the action of the representative of the identity coset on $y$, which gives $y$. This expresses $y$ in the $A$-span of the invariant vectors. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FNonUnitalUnits.lean&view=source&end=34#L22)

### L38 unitsMapNonUnital

First define a map of multiplicative monoids by $x\mapsto1+f(x-1)$. It sends $1$ to $1$. Using $xy-1=(x-1)+(y-1)+(x-1)(y-1)$ and the additivity and multiplicativity of $f$ shows that the map preserves products. The expansion holds over noncommutative rings as well. The map therefore sends units to units and induces the desired homomorphism of unit groups. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FNonUnitalUnits.lean&view=source&end=39#L38)

### L42 exists_GL_col_mem_of_span

By the spanning hypothesis, `Module.Basis.ofSpan` selects a basis from $s$. Reindex it by $n$ using the standard coordinate basis and form a square matrix with these basis vectors as columns. The columns are linearly independent, so `Matrix.linearIndependent_col_iff_isUnit` makes the matrix invertible. Every column belongs to $s$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FNonUnitalUnits.lean&view=source&end=45#L42)
