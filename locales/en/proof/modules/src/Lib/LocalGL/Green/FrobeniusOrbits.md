# Green labels, determinant characters, and Frobenius orbits

### L20 monicsOfDegree

A monic polynomial of degree $r$ is determined by its coefficients of degrees $0,\ldots,r-1$. The tuples of such coefficients in a finite field form a finite set. Transport it through the bijection to obtain the finite set of monic polynomials of that degree. [Lean source · Definition](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=21#L19)

### L25 faithfulChar

Use a choice operator with a default value to choose a multiplicative character from the algebraic closure to the complex numbers, with injectivity as the selection condition. Results that require faithfulness assume it explicitly. [Lean source · Definition](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=25#L23)

### L29 IsFaithfulMulChar

The condition records that the coefficient field $K$ is algebraically closed and the multiplicative character $T:K\to\mathbb C$ is injective. Restriction to units gives an embedding of $K^\times$ into $\mathbb C^\times$. [Lean source · Definition](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=30#L27)

### L34 thetaChar

Given $Q$ and $x$, choose a natural number $a$ with $T(x)=\exp(2\pi i/(Q-1))^a$ and set $\theta_x=T^a$. The exponent is chosen by an operator with a default value. If $Q\ge2$ and $x^{Q-1}=1$, the value $T(x)$ is a root of unity of the required order dividing the exponent modulus, so such an exponent exists. [Lean source · Definition](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=34#L32)

### L38 greenTau

For a polynomial $P$, put $d=\deg P$, using the natural-number degree, which is zero for the zero polynomial. Choose a root $x$ in $K$ using the choice operator with a default value and form $\theta_x$ with $Q=|k|^d$. Multiply the rank $d$ part of the Green cuspidal function $C_{\theta_x}$ by $(-1)^d$ to obtain $\tau_P$. [Lean source · Definition](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=39#L36)

### L43 labelChar

For a nonzero $c$, factor it into monic irreducibles with multiplicity. Take the function from L38 for each factor and multiply using Hall multiplication, which corresponds to parabolic induction on invertible classes. Assign the zero function to the zero polynomial. The multisets of irreducible factors concatenate under multiplication of nonzero polynomials, so the map $c\mapsto\Xi_c$ is multiplicative. [Lean source · Definition](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=44#L41)

### L48 IsLabel

A label of degree $r$ is a monic, squarefree polynomial of degree $r$ with nonzero constant coefficient. The last requirement ensures that all roots of its irreducible factors are nonzero. [Lean source · Definition](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=48#L46)

### L52 detChar

For a matrix of size $n$, its determinant equals the constant coefficient of the characteristic polynomial multiplied by $(-1)^n$. Evaluating $\chi$ there defines the class function $\chi\circ\det$ in every rank. [Lean source · Definition](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=52#L50)

### L56 reflectionSum

Sum in the group algebra over the invertible matrices $h=I+ul^{\mathsf T}$ for column vectors $u$, weighting each such group element by $\chi(\det h)^{-1}$. Every other group element has coefficient zero. [Lean source · Definition](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=57#L54)

### L61 labelIdem

For a valid label of rank $n$, put $G=\mathrm{GL}_n(k)$. Form the label character $\Xi_c$ using faithfulChar and evaluate it on $G$. The group algebra element is

$$
e_c=\frac{\Xi_c(1)}{|G|}\sum_{g\in G}\overline{\Xi_c(g)}\,g .
$$

For polynomials failing the rank $n$ label condition, the value is zero. [Lean source · Definition](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=63#L59)

### L68 pow_pred_eq_one_iff

If $Q\ge2$, the equation $x^{Q-1}=1$ implies $x\ne0$, and multiplying by $x$ gives $x^Q=x$. Conversely, if $x\ne0$ and $x^Q=x$, use $x^Q=xx^{Q-1}$ and cancel $x$ to obtain $x^{Q-1}=1$. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=69#L68)

### L71 algebraMap_pow_card_pred_eq_one

The unit group of the finite field $k$ has $|k|-1$ elements. By Lagrange's theorem, raising any unit to this power gives $1$. This identity is preserved by the field embedding into $K$. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=72#L71)

### L76 root_pow_card_pow_eq_self_iff

Let $P$ be irreducible over $k$ and $x$ a root in the extension field. Put $q=|k|$ and $d=\deg P$. The equation $x^{q^a}=x$ holds exactly when $P$ divides $X^{q^a}-X$, since a nonzero scalar multiple of $P$ is the monic minimal polynomial of $x$. Over a finite field, an irreducible polynomial divides this polynomial precisely when its degree $d$ divides $a$. This proves the equivalence. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=77#L76)

### L79 root_pow_card_pow_eq_iff_modEq

The Frobenius $F(y)=y^q$ is injective. If $a\le b$, cancel $F^a$ from $F^a x=F^b x$ to obtain $F^{b-a}x=x$, equivalent to $d\mid b-a$ by L76. If $b\le a$, interchange the indices. In either order the condition is $a\equiv b\pmod d$. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=83#L79)

### L85 aroots_eq_frobenius_orbit

Frobenius fixes the coefficients in $k$, so $x,x^q,\ldots,x^{q^{d-1}}$ are all roots of $P$. By L79 these $d$ roots are distinct. Since the polynomial has degree $d$, these roots form its entire root multiset in the extension. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=88#L85)

### L90 aroots_pow_eq_frobenius_orbit

The root multiset of $P^j$ repeats the root multiset of $P$ exactly $j$ times. The Frobenius orbit has period $d$, so the iterates from $0$ through $jd-1$ give that orbit $j$ times and the $jd$th iterate returns to $x$. If $j=0$, the multiset is empty and the zeroth iterate is the identity, giving the same statements. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=93#L90)

### L95 exists_pow_card_pow_eq_of_root

By L85, any root $y$ is among the first $d$ Frobenius iterates of $x$. Hence there is some $i<d$ with $x^{q^i}=y$. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean&view=source&end=96#L95)
