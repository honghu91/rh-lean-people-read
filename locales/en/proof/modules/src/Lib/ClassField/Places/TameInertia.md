# Roots of unity and tame inertia

### L18 valuation_smul_div_sub_one_lt_one

Since $s$ lies in inertia, the difference between $s(w)$ and $w$ lies in the maximal ideal. By $A(w)=1$, the element $w$ is nonzero and dividing by it preserves the valuation. Hence $A(s(w)/w-1)<1$. [Lean source · reducing the difference of the two units](/?file=src%2FLib%2FClassField%2FPlaces%2FTameInertia.lean&view=source&end=19#L18)

### L25 inertia_fixes_root_of_unit

The equations $w^n=u$, $A(u)=1$ and $n\ne0$ give $A(w)=1$. Since $s(u)=u$, the ratio $s(w)/w$ is an $n$th root of unity. It reduces to $1$ by L18. As $A(n)=1$, `eq_of_val_sub_lt_one` forces this $n$th root of unity to be $1$. Thus $s(w)=w$. [A tame root of unity reducing to one](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean#l40-eq_of_val_sub_lt_one) · [Lean source · applying the root-of-unity criterion](/?file=src%2FLib%2FClassField%2FPlaces%2FTameInertia.lean&view=source&end=27#L25)

### L32 ne_zero_of_tame_root

The assumption $A(n)=1$ implies $n\ne0$. If $y=0$, then $y^n=0$. The base-field element $\pi$ belongs to its multiplicative group, so its image under the field embedding is nonzero. This contradicts the equation for the root. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FTameInertia.lean&view=source&end=33#L32)

### L35 smul_root_eq_ratio_mul

By L32, $b,y$ are nonzero. From $y^n=b^n=\pi$ obtain $(y/b)^n=1$. By L25 the inertia element $s$ fixes $y/b$, giving $s(y)/s(b)=y/b$. Rearrangement yields $s(b)=(s(y)/y)b$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FTameInertia.lean&view=source&end=37#L35)

### L39 inertia_pow_smul_div

Set $u=s(y)/y$. Each $s^i(y)$ is an $n$th root of $\pi$ because $s$ fixes the base field. Taking $b=s^i(y)$ in L35 gives $s^{i+1}(y)=u\,s^i(y)$. Induct from $s^0(y)=y$ and divide by $y$ to get $s^i(y)/y=u^i$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FTameInertia.lean&view=source&end=42#L39)

### L49 IsLocalGalois.exists_valuation_pow_inertia_index

Take the product $c$ of the distinct conjugates of $y$ under inertia $I$. It is nonzero and fixed by $I$. By `exists_val_eq_pow_index`, $A(c)=A(y)^{[I:\mathrm{Stab}(y)]}$. By `IsLocalGalois.exists_ordRat_eq_intCast`, the normalized order of $c$ is an integer $d$. Thus $A(c)=A(\pi)^d$, as required. [Valuation of an orbit product](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean#l34-exists_val_eq_pow_index) · [Integral orders for inertia-fixed elements](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FLocalExtension.lean#l53-islocalgaloisexists_ordrat_eq_intcast) · [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FTameInertia.lean&view=source&end=54#L49)

### L58 exists_inertia_smul_eq_of_orbit_subset

From $A(x)^n=A(\pi)$ and $0<A(\pi)<1$ obtain $x\ne0$, $A(x)\ne1$, and $n>0$. Let $h$ be the size of the inertia orbit of $x$, equal to the inertia stabilizer index. Thus $h>0$. By L49, $A(x)^h=A(\pi)^d=A(x)^{nd}$. Integer powers are injective for this fixed positive base distinct from $1$, so $h=nd$, hence $n\mid h$ and $h\ge n$. The orbit lies in $T$ with $|T|\le n$, so the orbit has size $|T|$ and equals the set. Thus for $y\in T$ some inertia element sends $x$ to it. [Lean source · comparing orbit size and the number of roots](/?file=src%2FLib%2FClassField%2FPlaces%2FTameInertia.lean&view=source&end=64#L58)

### L66 IsLocalGalois.exists_inertia_smul_eq_of_pow_eq

Take $T$ to be the set of roots of $X^n-x^n$. Since $n>0$, it has at most $n$ elements. Inertia fixes the base-field element $x^n=\pi$, so the inertia orbit of $x$ is contained in $T$. The equation $y^n=x^n$ puts $y\in T$. Also $A(x)^n=A(\pi)$, so L58 gives the required inertia element. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FTameInertia.lean&view=source&end=69#L66)

### L79 IsLocalGalois.tame_inertia

Let $I$ be inertia and $f$ a multiplicative homomorphism on $I$ with $f(g)^n=1$ for every $g\in I$. Suppose $A(n)=1$ and $y^n=\pi$, and write $K=\ker f$ for the open kernel. An open subgroup of a compact group has finite index, so $I/K$ is finite, and each element of the quotient has order dividing $n$. By Cauchy's theorem, each prime factor of the quotient order divides $n$. Thus $[I:K]\mid n^M$ for some $M$. Choose $z$ with $z^{n^M}=y$ and put $d_0=n^{M+1}$. Then $z^{d_0}=\pi$ and $A(d_0)=1$.

First show that any inertia element $r$ fixing $z$ belongs to $K$. Take any $x$ fixed by $K$. If $u=r(x)-x\ne0$, normality of $K$ implies that $K$ also fixes $u$. Thus its inertia orbit size $j$ divides $[I:K]$ and hence $d_0$. By L49, $A(u)^j=A(\pi)^d$ for an integer $d$. Set $b=d_0/j$. Then $A(\pi)=A(z)^{d_0}$ implies $A(u)=A(z)^{bd}$. Set $w=u/z^{bd}$. Then $A(w)=1$, and $r$ fixes the denominator. For $i=0,\ldots,n-1$, L18 gives valuation below $1$ for $r^i(w)/w-1$. Their sum also has valuation below $1$. But telescoping and $r^n\in K$ give

$$
\sum_{i=0}^{n-1}\big(r^i(w)/w-1\big)
=\frac{r^n(x)-x}{u}-n=-n.
$$

This contradicts $A(n)=1$. Therefore $r$ fixes the fixed field of $K$. The Galois correspondence for closed subgroups gives $r\in K$.

Now let $r$ fix $y$ and choose $\xi$ such that $\xi^n=r(z)/z$. Since $r(z^{n^M})=z^{n^M}$, we have $\xi^{d_0}=1$ and therefore $(\xi z)^{d_0}=\pi$. By L66 there is $s\in I$ with $s(z)=\xi z$. Apply L39 to the root $z$ to get $s^n(z)/z=\xi^n=r(z)/z$. Thus $s^{-n}r$ fixes $z$ and belongs to $K$ by the preceding paragraph. Hence $f(r)=f(s)^n=1$. This shows that $f$ kills the stabilizer of $y$.

Two inertia elements with the same action ratio on $y$ have a quotient fixing $y$, so $f$ agrees on them. For every $g\in I$, the ratio $g(y)/y$ is an $n$th root of unity. If $s(y)/y$ is primitive, the former ratio is a power of the latter. By L39 it is the ratio for $s^i$, giving $f(g)=f(s)^i$. Finally a $q$-Frobenius $\phi$ preserves $A$ and therefore normalizes $I$. The element $\phi^{-1}(y)$ is still an $n$th root of $\pi$. By L35, $(\phi s\phi^{-1})(y)/y=\phi(s(y)/y)$. Since $A(n)=1$, Frobenius acts on the $n$th roots of unity by the $q$th power. This is the action ratio for $s^q$, giving $f(\phi s\phi^{-1})=f(s)^q$. [Lean source · killing the stabilizer, generation of the image, and Frobenius conjugation](/?file=src%2FLib%2FClassField%2FPlaces%2FTameInertia.lean&view=source&end=106#L79)
