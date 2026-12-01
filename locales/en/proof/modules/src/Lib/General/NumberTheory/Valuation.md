# Truncated valuations and normalized lengths over the algebraic closure

### L13 apply_eq_self_of_mem_inertiaGroup

At $p$, an inertia element preserves the valuation ring and acts as the identity on the residue field, the Frobenius with exponent $1$. The Frobenius formula on roots of unity says that if the order divides $f$ and $p\nmid f$, its action is $\zeta\mapsto\zeta^1=\zeta$. [Frobenius on roots of unity](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FFrobeniusOnRoots.lean#l17-apply_eq_pow_of_isfrob) · [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source&end=14#L13)

### L16 Nonzero predecessor of a prime power

Since the prime $p>1$ and $f>0$, we have $p^f>1$. Thus the natural number $p^f-1$ is nonzero. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source#L16)

### L18 not_dvd_pow_sub_one

Because $f>0$, the power $p^f$ is zero modulo $p$, and $p^f>1$. Its natural-number predecessor $p^f-1$ is therefore congruent to $-1$ modulo $p$ and is not divisible by $p$. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source#L18)

### L22 ellVal_le_add_iff

Write $v$ for the truncated $\ell$-adic valuation, with $c\ge0$ and $\lVert y\rVert\le1$. If $y=0$, both sides hold. If $y\ne0$ and $x=0$, the left compares infinity with a finite value and the right compares a positive value with zero, so both fail. For two nonzero elements, $v(y)=-\log_\ell\lVert y\rVert\ge0$. Write $b=c-\log_\ell\lVert y\rVert\ge0$. The left side is equivalent to $\max(0,-\log_\ell\lVert x\rVert)\le b$, hence to $-\log_\ell\lVert x\rVert\le b$. Since $\ell>1$, exponentiation makes this equivalent to $\ell^{-b}\le\lVert x\rVert$. Substitute $\ell^{-b}=\ell^{-c}\lVert y\rVert$ to obtain the result. [Definition of the truncated valuation](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean#l26-ellval) · [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source&end=24#L22)

### L26 ellVal_le_iff

Take $y=1$ in L22. Then $\lVert y\rVert=1$ and $v(y)=0$, giving the equivalence. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source&end=27#L26)

### L29 dvd_iff_ellVal_le

Divisibility in the valuation ring identifies $x\mid y$ with $\lVert y\rVert\le\lVert x\rVert$. Since $y$ is integral we have $\lVert y\rVert\le1$. Set $c=0$ in L22 to rewrite the norm inequality as $v(x)\le v(y)$. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source&end=31#L29)

### L33 ellVal_le_ellVal

If $y=0$, then $v(y)=\infty$. Otherwise the norm comparison implies $x\ne0$. The function $-\log_\ell$ is decreasing on positive reals. Taking the maximum with $0$ preserves the resulting inequality, so $v(x)\le v(y)$. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source#L33)

### L35 ellVal_mul_le

If either factor is zero, both sides are infinite. For nonzero factors, the multiplicative norm makes the $-\log_\ell$ values additive. The inequality $\max(0,a+b)\le\max(0,a)+\max(0,b)$ gives the bound for the truncated valuation. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source#L35)

### L39 ellVal_pow

When $k=0$, both sides are zero. When $k>0$ and $y=0$, both sides are infinite. Otherwise the logarithm turns the $k$th power into multiplication by $k$, and taking the nonnegative part commutes with scaling by $k$. Thus $v(y^k)=k\,v(y)$. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source#L39)

### L41 ellVal_natCast

The nonzero natural number $f$ has the same norm in $\overline{\mathbb Q}_\ell$ as in $\mathbb Q_\ell$ by `PadicAlgCl.norm_extends`. The norm there is $\ell^{-v_\ell(f)}$, where $v_\ell(f)=\operatorname{padicValNat}(\ell,f)\ge0$. The negative logarithm gives the image of this natural-number valuation. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source&end=43#L41)

### L45 ellVal_ell

The norm of $\ell$ is $\ell^{-1}$, so $-\log_\ell\lVert\ell\rVert=1$. Its image in the extended nonnegative reals is $1$. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source#L45)

### L49 CoeffRing.isUnit_iff_norm_eq_one

An element is a unit exactly when it divides $1$. The criterion `dvd_iff_norm_le` rewrites this as $\lVert x\rVert\ge1$. Since $x$ is integral we also have $\lVert x\rVert\le1$, giving equality. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source&end=50#L49)

### L54 CoeffRing.normLength

Choose a uniformizer $\varpi$ of the discrete valuation ring $O$. The weight of each unit of length is $v(\varpi)=-\log_\ell\lVert\varpi\rVert$. On natural-number lengths set $n\mapsto nv(\varpi)$. This preserves zero and addition and extends to lengths including infinity by `ENatMap`. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source&end=55#L54)

### L57 CoeffRing.normLength_addVal

For $x=0$, the additive valuation and the $\ell$-adic valuation are infinite, and the uniformizer weight is positive, so the identity holds. For $x\ne0$, write $x=u\varpi^n$ by `eq_unit_mul_pow_irreducible`. The additive valuation is $n$. By L49 the unit $u$ has norm $1$, so $\lVert x\rVert=\lVert\varpi\rVert^n$. The negative logarithm is $n v(\varpi)$, the normalized length. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source&end=60#L57)

### L62 CoeffRing.normLength_natCast_mul

In the extended natural numbers, multiplication by a natural number $k$ is $k$-fold addition. The additive homomorphism `normLength` preserves this multiple. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source&end=63#L62)

### L65 CoeffRing.normLength_mono

If $a\le b$, write $b=a+d$ in the extended natural numbers. The normalized value adds a nonnegative $\operatorname{normLength}(d)$ to the original value, so the map is monotone. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source#L65)

### L67 CoeffRing.eventually_primitiveRoot

Assume $k>0$. Choose a primitive $k$th root of unity $\zeta$ in the algebraic closure by `HasEnoughRootsOfUnity.prim`. Its finite order gives $\lVert\zeta\rVert=1$. Every sufficiently large coefficient ring contains $\zeta$. Viewed in that ring, injectivity of the embedding transfers $\zeta^k=1$ and the exponent condition for $\zeta^j=1$, so it is still a primitive $k$th root of unity. [Integral elements eventually lie in the coefficient rings](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean#l72-coeffringeventually_mem) · [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source&end=69#L67)

### L71 The p-adic integer ring instance for coefficient rings

The coefficient ring is already a characteristic-zero discrete valuation ring and finite free as a $\mathbb Z_\ell$-algebra. Nonzero ideals are open in the additive topology by `isOpen_iff`. Applying `AddSubgroup.quotient_finite_of_isOpen` to these open additive subgroups gives finite quotient rings and completes the `PadicIntegerRing` instance. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source&end=72#L71)
