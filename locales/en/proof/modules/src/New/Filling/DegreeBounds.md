# Last-stage restriction, Bessel coordinates, and formal-degree bounds

Write $X=\log x$. The energy estimate on the row side uses the number of Bessel coordinates, which counts the finite column indices, and the Bessel formal degree, which comes from the Weyl formula at the archimedean places. At the last stage the pairing in these archimedean representations is expressed by restricting the definite column forms. [Relation between coordinate count, formal degree, and energy](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l263-fillingbesselkernel "Starts at the first subsection for these definitions or lemmas")

The coordinate and formal-degree estimates combine with the class count to give the energy comparison, the bandwidth bound, and the open-cell constant bound needed for the covolume. [Quantitative conditions for real-place filling](/proof/notes?file=src%2FNew%2FFilling%2FFillingAdmissible.lean#l40-填充数据满足-isadmissible)

The class and Bessel coordinates index the column space because at each archimedean place the Weyl coordinates of the column type admit a change of basis compatible with the Bessel functions. [Coordinate isomorphism from Weyl to Bessel coordinates](/proof/notes?file=src%2FNew%2FFilling%2FColumnCoords.lean#l38-weylbesselequiv)

The last-stage pairing uses the branching period formula, which integrates archimedean matrix coefficients to give a branching map. [Compact-group average of the branching period](/proof/notes?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean#l151-integral_algformcoeff_blockemb)

## The last-stage inner product

### L18 Data.exists_last_stage_map

At the last stage $Y_m$ is the standard space and the archimedean parameters match the weight of $(\mathrm{columnsY},e_m)$. This gives a linear isomorphism from automorphic forms of that type to the corresponding algebraic forms. Define $R$ by restricting the algebraic forms on $X_m$ to $Y_m$ and then taking the inverse of the isomorphism. Whenever the lift on the restriction side equals $R$ applied to the combination of the definite chains, pass to algebraic forms to obtain $\iota_\vartheta=B_\vartheta^\Psi$. [Algebraic restriction at the last stage](/proof/notes?file=src%2FNew%2FColumns%2FColumnDefs.lean#l93-datarestricttoy) · [Isomorphism between forms of fixed archimedean type and algebraic forms](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean#l64-spaceisform_ofalgform "Starts at the first subsection for these definitions or lemmas") · [Lean source · Definition of $R$ through the isomorphism with algebraic forms](/?file=src%2FNew%2FFilling%2FDegreeBounds.lean&view=source&end=24#L18)

Fix the linear functional $t$ used for the last-stage matrix coefficient. For such an integrand $F$, the branching period lemma writes the Bessel integral of $F\bar x$ as a constant $C_0$ times a sum over finite definite cosets. The sum pairs the Gram functional of the test form $x$ with the result of applying $\mathrm{br}$ to the block restriction of $\psi$. The last-stage Bessel group is the standard group in degree zero. Its points are embedded as $\operatorname{diag}(g,1)$, so the branching period formula applies. [Reduction of the branching period to a finite coset sum](/proof/notes?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean#l151-integral_algformcoeff_blockemb) · [Lean source · Last-stage Bessel embedding and pairing](/?file=src%2FNew%2FFilling%2FDegreeBounds.lean&view=source&end=34#L25)

Computing $\langle x,R\psi\rangle$ gives the same coset sum. The normalization of the integral for algebraic forms contributes the reciprocal of the Weyl dimension $d_W$. The map $\mathrm{restrictToY}$ contributes a fixed nonzero scalar $s_\pi$. Thus the Bessel integral equals $(C_0 d_W/s_\pi)\langle x,R\psi\rangle$. This constant depends on $t$ and the fixed data and works for all test forms $x$. [Pairing for algebraic forms and normalization by dimension](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean#l49-spacestar_ofalgform "Starts at the first subsection for these definitions or lemmas") · [Lean source · Comparing the two coset integrals and absorbing the factors](/?file=src%2FNew%2FFilling%2FDegreeBounds.lean&view=source&end=30#L25)

[Lean source](/?file=src%2FNew%2FFilling%2FDegreeBounds.lean&view=source&end=34#L18)

## Coordinate count and formal degree

### L42 Data.card_besselCoord_mul_factorial_le

At each archimedean place $v$, an invertible matrix identifies the Bessel coordinates with the Weyl indices. Since $X_0$ has rank $k$, the column counts come from heights $1\le h<k$. Only the count at height one can be nonzero in this range, and that count $u=\kappa_v(1)$ is at most $a$. The coordinate count is therefore the dimension of the symmetric power $\operatorname{Sym}^u(\mathbb C^k)$

$$
\binom{u+k-1}{k-1}\le(k+a)^k .
$$

Also $(k-1)!\le k^k$. From $a\le2xb$, $k\le xb$, and $k\le e^{5X+3}$, we get $k(k+a)\le 3e^{6X+3}b\le b^{5/4}$. The last inequality uses $B=\log b\ge10^{12}X$. At each place, the coordinate count times $(k-1)!$ is thus at most $b^{5k/4}$. Multiply over the $f$ archimedean places to obtain

$$
|\mathrm{BesselCoord}|(k-1)!^f\le (b^{5k/4})^f .
$$

[Invertible matrix between Bessel coordinates and Weyl indices](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean#l21-fillingisbessel) · [Lean source · Symmetric-power dimension and product bound](/?file=src%2FNew%2FFilling%2FDegreeBounds.lean&view=source&end=50#L42)

### L52 Data.rowParameter_sub_mem

Write $\varsigma_i$ for the $i$th row parameter. These form a strictly decreasing integer sequence, so $\varsigma_i-\varsigma_l\ge1$ for $i<l$. If $l<k-1$, both entries are in the first block $\varsigma_i=k/2-1-i$, where $k$ is even. Their difference is $l-i\le k-2\le w_0(v)$, and the natural-number index $l+2-k$ truncates to $0$. If $l\ge k-1$, then $\varsigma_l=h_2-w_{l+2-k}(v)$ and all $\varsigma_i\le h_2$, so $\varsigma_i-\varsigma_l\le w_{l+2-k}(v)$. This gives the required interval. [Definition of the row parameters](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l126-datarowparameter) · [Strict decrease of the parameters](/proof/notes?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean#l46-datavarsigma_strictanti "Starts at the first subsection for these definitions or lemmas") · [Lean source · Difference bounds in the two index ranges](/?file=src%2FNew%2FFilling%2FDegreeBounds.lean&view=source&end=54#L52)

[Lean source](/?file=src%2FNew%2FFilling%2FDegreeBounds.lean&view=source&end=56#L52)

### L61 Data.log_filling_besselDegree_mem_Icc

At each $v$ the row Harish-Chandra parameters are the doubled values $2\varsigma_i$. Order them decreasingly. The numerator in the Weyl formula is $\prod_{0\le i<l<r}(\varsigma_i-\varsigma_l)$, with denominator $\prod_{0\le l<r}l!$. For $l<k-1$ the differences are $l-i$, whose product cancels the corresponding $l!$. With $\deg_B$ denoting the product of the formal degrees at all $v$, we get

$$
\log\deg_B+f\sum_{l=k-1}^{r-1}\log(l!)
=\sum_v\sum_{l=k-1}^{r-1}\sum_{i=0}^{l-1}\log(\varsigma_i(v)-\varsigma_l(v)).
$$

[Weyl formula for the formal degree of each Bessel system](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean#l21-fillingisbessel) · [Lean source · Cancelling the factorials for the first block](/?file=src%2FNew%2FFilling%2FDegreeBounds.lean&view=source&end=78#L72)

For the lower bound, put $j=l+2-k\ge1$ for each $l\ge k-1$ and keep only the terms with $0\le i<k-1$. Then

$$
\varsigma_i-\varsigma_l
=\varsigma_i+(w_0(v)-h_2)+jh
\ge w_0(v)-h_2
\ge w(v),
$$

Here $w$ is the nominal weight. The weights are defined by $w_j(v)=w_0(v)+jh$, with $h=2h_2$. Adding $h$ to the first block's minimum $1-k/2$ gives a nonnegative result, proving the first inequality above. The remaining logarithms are also nonnegative since the parameter differences are at least $1$. There are $m$ choices of $l$, giving the lower bound $\sum_v m(k-1)\log w(v)$. [Lower bound for the rounded nominal weights](/proof/notes?file=src%2FNew%2FData%2FWeights.lean#l29-datanominalweight_le_w_sub) · [Lean source · Lower bound from the first $k-1$ indices](/?file=src%2FNew%2FFilling%2FDegreeBounds.lean&view=source&end=71#L64)

For the upper bound, $j=l+2-k\le m$, so the bound on parameter differences and the logarithmic error for the weights give

$$
\log(\varsigma_i-\varsigma_l)\le\log w_j(v)\le\log w(v)+x^{-1}.
$$

There are at most $r$ choices of $i$ for each $l$, so the total upper bound is $\sum_v mr(\log w(v)+x^{-1})$. [Logarithmic error in the rounded weights](/proof/notes?file=src%2FNew%2FData%2FWeights.lean#l51-datalog_w_le) · [Lean source · Uniform logarithmic bound for all indices](/?file=src%2FNew%2FFilling%2FDegreeBounds.lean&view=source&end=71#L69)

[Lean source](/?file=src%2FNew%2FFilling%2FDegreeBounds.lean&view=source&end=78#L61)
