# Absolutely integrally closed rings and basic adic completeness lemmas

### L12 frobPow

In $B$ we have $p=0$ for a prime $p$. The map $x\mapsto x^{p^f}$ preserves $1$ and multiplication. The identity `add_pow_prime_pow_eq` gives $(x+y)^{p^f}=x^{p^f}+y^{p^f}$, and zero maps to zero. Thus this is a ring endomorphism. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=13#L12)

### L17 IsAIC

The property `IsAIC A` requires that every monic $P\in A[X]$ of positive degree have a root $x\in A$ with $P(x)=0$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source#L17)

### L21 Typeclass instance L21

Over an algebraically closed field the evaluation function of a positive-degree polynomial is surjective by `IsAlgClosed.eval_surjective`. A preimage of $0$ is a root. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source#L21)

### L25 IsAIC.isAlgClosed

For a field $K$, `IsAlgClosed.of_exists_root` reduces algebraic closedness to finding roots of monic irreducible polynomials. Such polynomials have positive degree, so `IsAIC` gives their roots. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source#L25)

### L27 IsAIC.exists_eval₂_eq_zero

If $A$ is the zero ring, every evaluation gives zero. Otherwise monicity preserves the degree under coefficient map $f$ and the resulting polynomial is monic. Apply `IsAIC` to $P.\mathrm{map}(f)$ and use `eval_map` to express the resulting identity as $P.\mathrm{eval}_2(f,x)=0$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=28#L27)

### L30 IsAIC.of_isIntegrallyClosedIn

For a positive-degree monic polynomial over $B$, use `exists_eval₂_eq_zero` to find a root in $A$. It is integral by its monic equation, so integral closedness of $B$ in $A$ gives a preimage in $B$. Substituting the preimage and using injectivity of $B\to A$ shows it is a root in $B$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=32#L30)

### L34 IsAIC.exists_root_of_coeffs_subset_range

Since the coefficients lie in the image of $f$, use `lifts_and_natDegree_eq_and_monic` to lift $P$ to a monic polynomial over $A$ of the same degree. By `IsAIC` take a root of the lift and map it by $f$. The identity `IsRoot.map` gives a root of $P$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=36#L34)

### L38 IsAIC.exists_pow_eq

In the zero ring take any element. Otherwise $n\ne0$ makes $X^n-a$ monic of positive degree. Its root gives $x^n=a$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=39#L38)

### L43 IsAIC.exists_pow_sub_mul_eq

Let $A$ be a nonzero absolutely integrally closed ring, with $n>1$. The degree of $cX+b$ is strictly smaller than that of $X^n$. Thus $X^n-cX-b$ is monic of degree $n$. Taking a root and rearranging gives $x^n-cx=b$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=45#L43)

### L47 IsAIC.of_surjective

For a positive-degree monic polynomial over $B$, surjectivity puts all coefficients in the image of $f$. Take a root using `exists_root_of_coeffs_subset_range`. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=48#L47)

### L52 IsAIC.of_isLocalization

Let $P$ be monic of positive degree over the localization $B$. Use `scaleRoots_commonDenom_mem_lifts` to pick a common denominator $s$ from $S$ such that scaling the roots by its image puts the coefficients in the image of $A$. Scaling preserves monicity and degree, so `exists_root_of_coeffs_subset_range` gives a root $y$. The image of $s$ is a unit in $B$, so write $y=sx$. The scaled polynomial at $sx$ has value $s^{\deg P}P(x)$. Cancelling this unit factor gives $P(x)=0$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=56#L52)

### L62 IsAIC.exists_root_map_eq

Induct on the degree of the monic polynomial $P$. Since $B$ is a nonzero domain, $A$ is nonzero. In degree zero the only monic polynomial is $1$, whose image has no root. Otherwise `IsAIC` gives a root $a\in A$ and a factorization $P=(X-a)Q$ with $Q$ monic of smaller degree. If $x$ is a root of the image in $B$, then $(x-f(a))Q.\mathrm{eval}_2(f,x)=0$. In the domain this makes either $x=f(a)$, which supplies a preimage, or $x$ a root of the image of $Q$. Induction in the latter case writes $x$ as $f(a')$ with $Q(a')=0$. Then $P(a')=0$ as required. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=65#L62)

### L69 IsAIC.mem_range_of_isIntegralElem

An element $x$ integral over $A$ satisfies in $B$ a monic polynomial over $A$. By `exists_root_map_eq` $x$ is the image of a root in $A$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=70#L69)

### L75 ThePrime

The class `ThePrime p` packages primality of $p$ as an inferable `Fact`, with $p$ an output parameter. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source#L75)

### L79 PadicField

The class `PadicField F p` makes the normed field $F$ a normed algebra over $\mathbb Q_p$ for the fixed prime $p$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source#L79)

### L82 PadicIso

The class `PadicIso ℓ` specifies a ring isomorphism $\iota_\ell:\mathbb C\simeq\overline{\mathbb Q}_\ell$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source#L82)

### L87 PadicPlace

The class `PadicPlace p` specifies a ring homomorphism $\iota_p:\mathbb C\to\mathbb C_p$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source#L87)

### L94 Typeclass instance L94

The field $\mathbb C_p$ has its standard normed algebra structure over $\mathbb Q_p$. Use this as the parent structure of `PadicField`. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source#L94)

### L96 Typeclass instance L96

The standard normed algebra structure on $\overline{\mathbb Q}_p$ extends the norm of $\mathbb Q_p$ to the algebraic closure and gives `PadicField`. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source#L96)

### L98 norm_p_eq_inv

By `norm_algebraMap'` the norm of the natural number $p$ in $F$ is its norm in $\mathbb Q_p$. By `norm_p` that norm is $p^{-1}$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source#L98)

### L100 norm_p_lt_one

By `norm_p_eq_inv` the norm is $p^{-1}$. Since $p$ is prime we have $p>1$, so the norm is less than $1$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source#L100)

### L102 Nat.Coprime.norm_natCast_eq_one

Use `norm_algebraMap'` to express the norm of $n$ in $F$ as its norm in $\mathbb Q_p$. Coprimality of $p$ and $n$ makes this norm $1$ by `norm_natCast_eq_one_iff`. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=103#L102)

### L107 pow_dvd_of_map

Suppose $T(\pi a)=\varpi T(a)$ for every $a$, that $\varpi$ is a non-zero-divisor, and that $\varpi\mid T(a)$ implies $\pi\mid a$. Induct on $n$. For $n=0$ we have $1\mid x$. If $\varpi^{n+1}\mid T(x)$, then $\varpi\mid T(x)$, so write $x=\pi y$ and obtain $T(x)=\varpi T(y)$. Since $\varpi$ is a non-zero-divisor, cancel it from the divisibility equation to get $\varpi^n\mid T(y)$. Induction gives $\pi^n\mid y$, hence $\pi^{n+1}\mid x$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=110#L107)

### L112 smodEq_span_pow_iff_dvd

Congruence modulo a submodule means $x-y$ lies in that submodule. The action of $(\pi)^n$ on the whole ring gives the ideal $(\pi)^n=(\pi^n)$. Membership is exactly $\pi^n\mid x-y$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=113#L112)

### L115 eq_of_forall_pow_dvd_sub

By `smodEq_span_pow_iff_dvd`, the elements $x,y$ are congruent modulo $(\pi)^n$ for all $n$. The $(\pi)$-adic Hausdorff condition, in the form `IsHausdorff.eq_iff_smodEq`, gives $x=y$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=116#L115)

### L118 isUnit_of_dvd_sub

Adic completeness puts $(\pi)$ in the Jacobson radical. Since $\pi\mid x-y$, the element $x-y$ lies in that radical. With the inverse of the unit $y$, it follows that $1+(x-y)y^{-1}$ is a unit. This is $xy^{-1}$, so multiplying by the unit $y$ gives invertibility of $x$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=119#L118)

### L122 isAdicComplete_over_base

The ideal $(p)$ in $S$ extends along the algebra map to $(p)$ in $R$. The equivalence `IsAdicComplete.map_algebraMap_iff` identifies completeness for the two ideal actions. Thus completeness over $R$ gives completeness with respect to the $S$-module structure. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=123#L122)

### L126 shiftDiff

The map `shiftDiff` sends a sequence $(x_j)$ to the sequence with term $x_j-\pi x_{j+1}$ at index $j$, where multiplication by $\pi$ is the action of $R$ on $N$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source#L126)

### L131 isPrecomplete_of_shiftDiff_surjective

Let $I=(x,y)$ and let $f_n$ be the given Cauchy sequence with the prescribed successive congruences. Since $I^{2n}\subseteq(x^n)+(y^n)$, choose $u_n,v_n$ such that
$$
f_{2n}-f_{2n+2}=x^n u_n+y^n v_n.
$$
The inclusion follows from `sup_pow_add_le_pow_sup_pow`, or because each generating monomial contains at least $n$ copies of $x$ or at least $n$ copies of $y$. Use surjectivity of the two difference maps to solve $U_n-xU_{n+1}=u_n$ and $V_n-yV_{n+1}=v_n$. Substitution shows that
$$
f_{2n}-x^nU_n-y^nV_n
$$
is equal for successive $n$, hence constant with value $L$. Since $L-f_{2n}\in I^n$ and $f_{2n}-f_n\in I^n$, we have $L\equiv f_n\pmod{I^n}$. This gives precompleteness. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=139#L131)

### L141 ringHom_ext_of_approx

Fix $a$ and $n$ and choose $b$ as in the hypothesis, with $F(b)=G(b)$ and $a-b$ divisible by $p^n$. Ring maps preserve integer constants, products and subtraction, so $p^n$ divides both $F(a)-F(b)$ and $G(a)-G(b)$. Subtract and substitute $F(b)=G(b)$ to obtain $p^n\mid F(a)-G(a)$. Applying `eq_of_forall_pow_dvd_sub` for all $n$ gives $F(a)=G(a)$, and extensionality gives equality of the ring maps. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=144#L141)
