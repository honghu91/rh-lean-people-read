# From local sieve systems to a coordinatewise adelic sieve

Let $T$ be a finite conjugation-stable set of places, $A_T=\prod_{w\in T}E_w$, and $R_T=\prod_{w\in T}\mathcal O_w$. A rational element integral outside $T$ is a $T$-integer. A nonzero element integral outside $T$ together with its inverse is a $T$-unit. Set $n=o+1$, $k=|\kappa|$, and $f=|\Sigma_\infty(E)|$, and write $\ell_{v,a}=\mathrm{frameScaleSq}(v,a)>0$ for the squared frame scale.

## Characters and sums over frequencies

### L26 Filling.charOnPlaces

Extend $x\in A_T$ by zero outside $T$ and apply the finite adelic self-dual character $\psi_f(-x/\varpi)$. Call the resulting complex additive character $\psi_T$. [Lean source · Extend the local tuple by zero and apply the character](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=27#L24)

### L29 Filling.charOnPlaces_evalPlaces

If $x$ is integral outside $T$, $x$ differs from the zero extension of its $T$-components by an integral finite adele. The normalized self-dual character is trivial on integral finite adeles, giving $\psi_T(x_T)=\psi_f(-x/\varpi)$. [Lean source · The difference lies in the integral ring](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=31#L29)

### L35 Filling.frequencyGain

The finite-place frequency factor is

$$
\beta_T(\xi)=\frac{\sqrt{[\xi]}^{\,k-n^7}}{\operatorname{denomIndex}(\xi)^6}\,b^{n^9 f},
$$

Here $[\xi]$ is the generalized index and the denominator index is $[R_T:R_T\cap\xi^{-1}R_T]$. [Lean source · The finite frequency weight](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=36#L33)

### L40 Filling.ratPoint

With archimedean scales $(r_v)_v$, write the rational point $t$ as $((r_v\Phi_v(t))_v,t_T)$. This records the scaled archimedean components and the selected finite ones. [Lean source · Scaled embedding of rational points](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=40#L38)

### L49 Filling.sum_frequencies_le

For each nonzero $T$-integer $y$ in the finite set, use the line $L_y=E(1,y)$ in $E^2$. These lines are pairwise distinct. Let $I(y)$ be the scalar lattice of $a$ for which $a$ and $ay$ are integral finite adeles. The vector $(1,y)$ has a left inverse, so the integral lattice preimage lemma gives a basis $m_y$. Because $y$ is integral outside $T$, the relative index of $I(y)$ is determined by the conditions at $T$ and is bounded by $\operatorname{denomIndex}(y_T)$. Compute the generalized index of the Gram determinant of column $(1,y)m_y$ and apply the sublattice discriminant bound to obtain

$$
d(L_y)\le [m_y]\prod_v(1+|\Phi_v(y)|^2)
\le \operatorname{denomIndex}(y_T)\prod_v(1+|\Phi_v(y)|^2).
$$

[Proof · Compare the sublattice discriminant and the Gram determinant](/proof/notes?file=src%2FNew%2FFilling%2FGramLiouville.lean#l64-fillingsublatticedisc_mul_index_sq_le) · [Lean source · The integral scalar lattice of the line and its denominator index](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=80#L60)

Put $\mathscr L_h(r)=r^h\min(1,r)^6$. For a nonzero $T$-integer the product formula gives $\sqrt{[y_T]}\le\prod_v|\Phi_v(y)|$. This bounds the index factor by the factor needed to cancel $|\Phi_v(y)|^{-h}$ in each $\mathscr L_h$. If $|c_v|^{-1}\le|x_v|\le B$ and $B\ge1$, we also have

$$
\min(1,|c_v|^{-1}/|\Phi_v(y)|)^6
\le\left(\frac{b B^2}{1+|\Phi_v(y)|^2}\right)^3.
$$

If $|\Phi_v(y)|\le B$, use $1+|\Phi_v(y)|^2\le2B^2$. If it is larger than $B$, use $1+|\Phi_v(y)|^2\le2|\Phi_v(y)|^2$. Both cases use $b\ge2$. Combine with the inverse sixth power of the denominator index and use that the index is at least one. This bounds each term by $\bigl(\prod_v (|x_v|^h(bB^2)^3)\bigr)d(L_y)^{-3}$. [Product formula bound for the generalized index](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean#l134-sqrt_genindex_le_prod_norm) · [Lean source · Bound the damping factor at small and large arguments](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=75#L68)

Enlarge the sum to the inverse cubes of discriminants of all lines in $E^2$. The subspace sum bound from Siegel's lemma in rank two and codimension one gives $(400f\,\mathrm{rd}_E)^{3f}$. As $f\le b/1000$, this is at most $(b\,\mathrm{rd}_E)^{3f}$, proving the frequency sum bound. [Proof · Sum of inverse discriminant powers in codimension one](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l65-fillingtsum_sublatticedisc_inv_le) · [Lean source · Inject the rational frequencies into the lines](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=59#L49)

[Lean source](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=80#L49)

## A Poisson inequality in each common coordinate

### L92 Filling.one_sided_poisson

Suppose the local sieve system has initial bound $E_0$ and prefix weights $\Lambda_i$. The finite alphabet $A$ consists of $T$-units and $g^{-1}$ is a $T$-integer. At stage $i$ sum the two prefixes of length $i$ over $A^i$, with a common final variable $x$, to obtain $F_i(x)$. Positive semidefiniteness propagates down the system, giving $F_i\ge0$. The propagation writes each function as an integral of a nonnegative function from the preceding stage. Fatou's lemma gives lower semicontinuity where the prefix parameters are continuous. The function is integrable. Its integral is the prefix sum of $J_i$ after eliminating the common variable. [Proof · Iterated integrals, nonnegativity, and lower semicontinuity](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l125-sievesystemnonneg_and_lowersemicontinuous) · [Lean source · Apply the sieve system to all rational prefixes](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=110#L103)

Pull $F_i$ back to $\mathbb A_E$, keeping only the part integral at the finite places outside $T$. The component map is

$$
(z_\infty,z_f)\longmapsto
\bigl((\ell_{v,i}z_v)_v,\,(z_f)_T\bigr).
$$

At each complex place the real Jacobian of the scaling is $\ell_{v,i}^2$. Restricting the components outside $T$ to integral adeles gives Haar factor $\operatorname{vol}(\widehat{\mathcal O})$. Thus the pushforward measure factor is

$$
c_i=\operatorname{vol}(\widehat{\mathcal O})\big/\prod_v\ell_{v,i}^2 .
$$

At each rational sample point $t\in V\subset A$, the finite support condition is open and the unit-valued coordinate selection is continuous at the relevant components. Hence the pullback function is lower semicontinuous at $t$. [Volume factor for extraction of the finite components](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean#l67-map_evalplaces_restrict_volume) · [Lean source · The pushforward measure and rational sample points](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=129#L111)

Apply the one-sided Poisson inequality with rational dual frequencies $y/\varpi$. The pulled-back function is invariant under integral finite adelic translations supported outside $T$. For any $r\in\widehat{\mathcal O}$, the translate $r-\operatorname{ext}_T(r_T)$ has that support. A nonzero Fourier coefficient therefore requires the frequency character to be trivial on all these translations. By integral self-duality this means $y$ is integral outside $T$. The resulting archimedean and finite frequency tuple is

$$
\left(\left(\frac{2\pi i\,\Phi_v(y)}{\Phi_v(\varpi)\ell_{v,i}}\right)_v,y_T\right).
$$

This is the same character after the change of variables. At infinity the character is $\exp(c-\bar c)$, and the definition of $\kappa_v$ gives $|2\pi i/\Phi_v(\varpi)|^{-1}=|\kappa_v|/g$. [Proof · One-sided Poisson for nonnegative functions](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FOneSidedPoisson.lean#l16-isdualfamilysum_le_of_fourier) · [Lean source · Change frequency variables and retain those integral outside $T$](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=147#L130)

Since $F_i\ge0$, the absolute value at zero frequency is the integral, equal to $c_i$ times the $J_i$ prefix sum. By hypothesis the nonzero frequency weights sum to at most $\varepsilon$. The Fourier bound also has the squared sum of prefix weights, at most $\Gamma\prod_{a<i}c_a$. Thus the error at stage $i$ is $\Gamma\varepsilon\prod_{a\le i}c_a$. [Lean source · Separate the zero frequency and bound the remaining frequencies](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=149#L127)

Recur on the $J_i$ prefix sum. For $i=0$ use $E_0$. For $i>0$ split the last two head entries $t,t'$ according to whether they are equal. The diagonal part is the previous stage with common variable ranging over $A$ and is bounded by induction. For unequal entries use the frequency $y=g^{-1}(t^{-1}-(t')^{-1})$, nonzero and integral outside $T$. Its archimedean difference frequency is $g\Phi_v(y)/\ell_{v,i-1}$, and $1/g\le|\kappa_v|/g$. Applying the frequency sum bound to the singleton gives an extra factor at most $\varepsilon$ per pair of head weights. The off-diagonal terms give another $\Gamma\varepsilon$. Induction yields

$$
\Re\sum_{t\in V}\sum_{p,q\in A^i}
J_{i+1}(p,t;q,t)\le
\left(\prod_{a\le i}c_a\right)\bigl(E_0+(2i+1)\Gamma\varepsilon\bigr).
$$

[Lean source · Bound the diagonal and off-diagonal terms of the preceding stage](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=164#L148)

[Lean source](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=164#L92)

### L172 Filling.sieve

Multiply the Bessel band systems at infinity and the finite-place sieve system to obtain the system just used. Put $d=k-n^7$, $K=n^6$, and $\mathrm{Deg}=\prod_v\deg_v$. The initial bound is $e\prod_v\bigl((1+b^{-10})/\deg_v\bigr)$, where $e$ is the initial finite-place bound. It remains to check the nonzero frequency bound $\varepsilon$ and the squared prefix bound $\Gamma$. [Proof · Product of local sieve systems](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l96-sievesystempi) · [Frequency weights of the archimedean band system](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l74-hasbandlimits) · [Lean source · Apply the Poisson sieve to the product](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=190#L172)

For any archimedean frequency scale $c_v$ satisfying the preceding hypotheses, $\ell_{v,a}/|c_v|\le|\kappa_v|^{2o+1}/(gN)$. Set $X_v=|\kappa_v|^{2o+1}/(gN)$ and $B=b^{46n}$, so $|X_v|\le B$. The frequency sum lemma gives $(\prod_v X_v^d)(bB^2)^{3f}(b\,\mathrm{rd}_E)^{3f}$. Multiply by the product of archimedean frequency constants $\prod_v(\mathrm{bandConst}\, b^{2000n^9})$ and the finite-place factor $b^{n^9 f}$. Admissibility gives $\prod_v(\mathrm{bandConst}\,b^{7k}X_v^d)\le \mathrm{Deg}^{-1}$. Since $\mathrm{rd}_E\le b$, one may take

$$
\varepsilon=\mathrm{Deg}^{-1}b^{f(-7k+2001n^9+276n+9)}.
$$

[Lean source · Use the line-discriminant bound at nonzero frequencies](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=189#L184) · [Comparison of the band constants and formal degrees](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l301-fillingisadmissible)

Reindex a prefix of $i$ terms by $M_l=\prod_{a<l}p_a$ for $1\le l\le i$. These products recover the prefix since $p_a=M_{a+1}/M_a$. If a product is nonintegral at $T$, the finite head weight is zero. The other products are integral both on and off $T$ and have denominator index one. Enlarge the prefix sum to the product of the finite sets of possible prefix products and sum separately over each $l$. Each factor uses the frequency sum bound with exponent $K$ and inverse archimedean scale at most $N^i$. Thus each factor is bounded by $b^{f(60niK+360ni+9)}$, using $N\le b^{60n}$. [Lean source · Reindex by prefix products and bound each factor](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=208#L191)

The squared prefix sum is bounded by the square of the product of the $i$ factors. Divide by $\prod_{a<i}c_a$ and use $\ell_{v,a}\le b^{46n}$ and $\operatorname{vol}(\widehat{\mathcal O})^{-1}=(\mathrm{rd}_E/2)^f$. The resulting exponent of the bound is at most $f(120n^9+720n^3+92n^2+19n)$, so take $\Gamma=b^{1000n^9 f}$. Finally $2o+1\le b$ and $k\ge1000(2n)^9$ give

$$
(2o+1)\Gamma\varepsilon
\le\mathrm{Deg}^{-1}b^{-6kf-10}.
$$

Insert this error bound and the initial constant of the product system into the coordinatewise Poisson inequality. This is the sieve bound for all the amplitude parameters. [Lean source · Check the scales, ranks, and final exponent](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=213#L195)

[Lean source](/?file=src%2FNew%2FFilling%2FGlobalSieve.lean&view=source&end=213#L172)
