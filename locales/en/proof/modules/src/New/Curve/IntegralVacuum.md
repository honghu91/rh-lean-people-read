# Finite Fourier expansion and integral scaling of the vacuum

## Fourier expansion at a finite modulus

### L19 isAdmissibleComb_name

Let $\mathfrak m$ be the modulus ideal, $R=\mathcal O_E/\mathfrak m$, and $\mathbf m$ the finite idèle generating the ideal locally. Use the primitive additive character $\psi'$ of $R$ to expand a function $\Psi:R^n\to\mathbb C$ as

$$
\Psi(x)=
\sum_{a\in R^n}\Psi(a)\,
\frac{1}{|R|^n}\sum_{b\in R^n}\psi'(-a\cdot b)\psi'(x\cdot b).
$$

The inner sum is $|R|^n$ when $x=a$. If $x\ne a$, some coordinate of the difference is nonzero, so primitivity makes $b\mapsto\psi'((x-a)\cdot b)$ nontrivial by varying that coordinate. Its sum is zero. This proves the Fourier identity pointwise. [Primitive additive character of the modulus](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean#l172-modulusprimaddchar_reduction "Starts at the first subsection for these definitions or lemmas") · [Lean source · Fourier expansion and character orthogonality](/?file=src%2FNew%2FCurve%2FIntegralVacuum.lean&view=source&end=39#L25)

Let $v$ be the projection of $u$ at the modulus places. For each $b$ take an integral lift $\tilde b$. Applying the finite naming operator to the Fourier character $\psi'(x\cdot b)$ gives a translate of $v$, up to the finite-order phase of the chosen lift, by the vector

$$
t_b=\overline{\mathbf 1_{\operatorname{supp}\mathfrak m}\,\mathbf m^{-1}\tilde b}.
$$

The factor $\psi'(-a\cdot b)$ is also a finite-order phase and can be included in the coefficient of the translate. If an integral adele $d$ has $dq\equiv0\bmod\mathfrak m$, then $d_w/\mathbf m_w$ is integral at each place $w\nmid q$ in the modulus support because $q$ is a unit there. Outside the modulus support the translation before conjugation is zero. Thus $\bar d\,t_b$ is integral away from $q$, giving the required support condition. [A Fourier character gives a translate of the projection](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean#l182-modulusname_char_eq_translate_projon) · [Lean source · Integrality of $\bar d\,t_b$ from the modulus condition](/?file=src%2FNew%2FCurve%2FIntegralVacuum.lean&view=source&end=37#L32)

If $gq\in\mathfrak m$, then $\mathrm N\mathfrak m=|R|$ divides $|\mathrm N_{E/\mathbb Q}(gq)|=\mathrm N(g)q^{[E:\mathbb Q]}$. Here $\mathrm N(g)$ denotes the absolute norm of the principal ideal $(g)$, with the norm of the zero ideal taken as $0$. Thus $|R|^n$ divides $\mathrm N(g)^nq^{n[E:\mathbb Q]}$, so multiplying each coefficient of the inner average by $\mathrm N(g)^n$ gives an element integral away from $q$. This average has $|R|^n$ terms, each of norm $|R|^{-n}$ under every complex automorphism, so the sum of norms is $1$. The outer coefficients $\Psi(a)$ are integral away from $q$, and when a size bound is required, their conjugate norms sum to at most $B$. Composing the two combinations gives denominator $\mathrm N(g)^n$ and size bound $B$. [Divisibility controls denominators away from the level](/proof/notes?file=src%2FNew%2FSeesaw%2FIntegralAway.lean#l21-div_mem_integralaway) · [Composition of finite admissible combinations](/proof/notes?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean#l32-isadmissiblecombbind) · [Lean source · The norm divisibility and the Fourier average](/?file=src%2FNew%2FCurve%2FIntegralVacuum.lean&view=source&end=34#L28)

[Lean source](/?file=src%2FNew%2FCurve%2FIntegralVacuum.lean&view=source&end=39#L19)

## Scaling the vacuum from rank one to arbitrary rank

### L43 Parameters.vacuumScale

In the rank-one standard space of the conjugate-generator theorem, choose the nonzero scalar making the vacuum values integral with bounded conjugates. Write it as $\kappa_0$. [Lean source · The rank-one choice](/?file=src%2FNew%2FCurve%2FIntegralVacuum.lean&view=source&end=44#L41)

### L49 Parameters.intVacuum

For a space of rank $n$, define the scaled finite vacuum $\theta^\circ=\kappa_0^n\,\mathrm{vac}$. The exponent agrees with taking the tensor product of $n$ scaled rank-one vacua. [Lean source · The vacuum scaling](/?file=src%2FNew%2FCurve%2FIntegralVacuum.lean&view=source&end=49#L48)

### L53 Parameters.integralAfter

Fix a base-field integer $\delta$ and a set of finite places. Take the finite adelic vectors for which each $\delta x_i$ is integral at every selected place. The local integer rings are closed under addition and negation, so these vectors form an additive subgroup. [Lean source · Local integrality at each coordinate](/?file=src%2FNew%2FCurve%2FIntegralVacuum.lean&view=source&end=55#L51)

### L59 Parameters.standardData

At the fixed embedding $\iota_p$, take the span over the pulled-back valuation ring of the Heisenberg translates $\rho(\alpha x)\theta^\circ$ for which $\delta x$ is integral at every place above $p$. This is the standard data module for $\delta$. [Lean source · Generators of the standard data module](/?file=src%2FNew%2FCurve%2FIntegralVacuum.lean&view=source&end=60#L57)

### L63 Parameters.kappa₀_ne_zero

The conjugate-jet generator theorem in rank one supplies a nonzero complex scalar $c$ such that $c\,\mathrm{vac}$ has the required local integrality and complex bounds. By definition $\kappa_0$ is the chosen $c$, so it is nonzero. [Nonzero scaling and its rank-one bounds](/proof/notes?file=src%2FNew%2FCurve%2FConjugateGenerator.lean#l26-parametersexists_isjetconjugate_generator) · [Lean source · Choice and nonvanishing of $\kappa_0$](/?file=src%2FNew%2FCurve%2FIntegralVacuum.lean&view=source&end=63#L41)

### L69 Parameters.intVacuum_finVec_eq_prod

In a standard space of rank $n$, the vacuum value on a finite vector $x$ is the product of the rank-one vacuum values of its coordinates. Write $\kappa_0^n$ as one factor $\kappa_0$ per coordinate to get

$$
\kappa_0^n\,\mathrm{vac}_V(x)=\prod_i\bigl(\kappa_0\,\mathrm{vac}_1(x_i)\bigr).
$$

[Lean source · Factorization of the standard-space vacuum into rank-one values](/?file=src%2FNew%2FCurve%2FIntegralVacuum.lean&view=source&end=72#L67)

### L77 Parameters.norm_intVacuum_le

Apply a complex automorphism $\sigma$ fixing $K$ to the product. The rank-one scaling theorem bounds each conjugate factor by $e^{C N_1^2}$, where $C$ is the constant in the generator theorem. The norm of the product is thus at most $(e^{C N_1^2})^n$. [Lean source · Applying the rank-one conjugate bound and taking products](/?file=src%2FNew%2FCurve%2FIntegralVacuum.lean&view=source&end=80#L74)

### L84 Parameters.norm_intVacuum_le_one

At the given $p$-adic embedding, the rank-one scaling theorem bounds the $p$-adic norm of each $\kappa_0\,\mathrm{vac}_1(x_i)$ by $1$. The product also has $p$-adic norm at most $1$. [Lean source · Local integrality of each factor gives integrality of the product](/?file=src%2FNew%2FCurve%2FIntegralVacuum.lean&view=source&end=86#L82)

### L90 Parameters.norm_dataInner_le

Let $V$ be standard and assume $|f(\operatorname{finVec}(x))|\le M$ for all finite vectors. Points whose infinite coordinates come from the diagonal $E^n$ are dense. Subtract a rational vector at such a point to obtain one with zero infinite component. A rational translation changes the value of a function in $\mathcal S(V)$ by a phase of unit norm, so $|f|\le M$ on this dense set. Extend the bound by continuity. The inner product $\langle f,f\rangle$ is the normalized quotient integral of $|f|^2$, whose norm is bounded by $M^2$. [Rational translations preserve the norm and the pairing is a quotient average](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l175-spaceapply_vecatpoint_add "Starts at the first subsection for these definitions or lemmas") · [Lean source · Reducing to finite vectors on a dense set and bounding the mean](/?file=src%2FNew%2FCurve%2FIntegralVacuum.lean&view=source&end=95#L90)

### L97 Parameters.exists_intVacuum_ne_zero

If the scaled vacuum vanished on all finite vectors, the unscaled vacuum would vanish there by $\kappa_0\ne0$. Apply the inner-product bound with $M=0$ to obtain $\langle\mathrm{vac},\mathrm{vac}\rangle=0$. The normalized vacuum has inner product $1$ with itself, a contradiction. Hence the scaled vacuum is nonzero at some finite vector. [Unit inner product of the vacuum](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l199-spacedatainner_vacelem_vacelem) · [Lean source · Contradiction from the zero bound on finite vectors](/?file=src%2FNew%2FCurve%2FIntegralVacuum.lean&view=source&end=98#L97)
