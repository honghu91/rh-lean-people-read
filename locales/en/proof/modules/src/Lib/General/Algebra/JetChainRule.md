# Chain rule for formal power series substitution

### L14 mem_range_seriesToCp

Every coefficient of a one-variable series over the valuation ring of $\mathbb C_p$ has norm at most $1$ after inclusion in $\mathbb C_p$. Conversely, regard each coefficient satisfying this bound as an element of the valuation ring and assemble the coefficients into a power series. Exponents in one variable correspond bijectively to single-variable multi-indices, so coefficientwise inclusion recovers $f$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FJetChainRule.lean&view=source&end=15#L14)

### L17 map_pderiv

Compare coefficients at each multi-index. The coefficient of the partial derivative at exponent $d$ is $(d_i+1)f_{d+e_i}$. The ring homomorphism preserves products and natural number scalars. Mapping this coefficient agrees with mapping the entire series first and then differentiating. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FJetChainRule.lean&view=source&end=18#L17)

### L20 isUnit_integer_iff_norm_eq_one

Apply `Valued.integer.isUnit_iff_norm_eq_one`. Both a unit of the valuation ring and its inverse must have norm at most $1$. This is equivalent to the element having norm $1$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FJetChainRule.lean&view=source&end=21#L20)

### L23 constantCoeff_linearSeries

The series `linearSeries` is a finite sum of terms that are linear in the individual variables. Each term has zero constant coefficient, so their sum does as well. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FJetChainRule.lean&view=source&end=24#L23)

### L28 pderiv_subst

Suppose there are finitely many variables to substitute and the family $a$ satisfies `HasSubst`. The claim is $\partial_k(F(a))=\sum_i(\partial_iF)(a)\partial_ka_i$. Give the coefficient ring the discrete topology and power series the coefficientwise topology. The substitution hypothesis makes substitution continuous in $F$. Partial differentiation, multiplication and finite sums are also continuous, so the series $F$ satisfying the identity form a closed set. Polynomials are dense, so it suffices to verify the identity on them. Both sides vanish on constants, and on a variable $X_i$ both sides are $\partial_k a_i$. The identity is preserved by addition and, by the Leibniz rules and multiplicativity of substitution, by multiplication. This gives the identity for polynomials by induction and then for all series by closedness. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FJetChainRule.lean&view=source&end=34#L28)

### L40 jet_subst_linearSeries

Write $G(z)=F(Mz)$. A linear substitution has zero constant term, so for a constant polynomial both sides evaluate at the origin and multiply by the same constant. Both sides are linear in $P$. Multiplying $P$ by the variable with index $k$ becomes $\partial_{z_k}$ on the series side by `jet_mul_X`. By L28,
$$
\partial_{z_k}G=\sum_i M_{ik}(\partial_iF)(Mz).
$$
Apply the induction hypothesis to each $\partial_iF$ and move $\partial_i$ back to the polynomial side. The resulting multiplier is $\sum_i M_{ik}X_i$, exactly the image of this variable under `linSubst M`. This proves the claim by induction on polynomials. [Multiplying by a variable corresponds to differentiating the series](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean#l164-jet_mul_x) · [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FJetChainRule.lean&view=source&end=43#L40)
