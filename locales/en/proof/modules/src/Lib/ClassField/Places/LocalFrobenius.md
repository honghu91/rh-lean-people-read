# Normalizing a local valuation and constructing Frobenius

### L21 IsUniformiser.val_lt_one

Take $x=\pi$ in the uniformizer condition. The weak valuation inequality holds by reflexivity, so the equivalence says that the multiplicative valuation of $\pi$ is below $1$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean&view=source#L21)

### L23 dvd_iff_valuationVia_le

Use `Valuation.Integers.dvd_iff_le` in the valuation ring of the restriction of $A$ to $k$. In detail, $y=xu$ for integral $u$ gives $v(y)\le v(x)$. Conversely, for $x\ne0$ the inequality gives $v(y/x)\le1$, so the quotient belongs to the valuation ring. If $x=0$, the inequality forces $y=0$, which still gives divisibility. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean&view=source&end=24#L23)

### L28 isUniformiser_iff_irreducible

The uniformizer condition at $x=\pi$ gives $v(\pi)<1$, so $\pi$ belongs to the valuation ring. For integral $x$, L23 identifies $v(x)\le v(\pi)$ with $x\in(\pi)$, and $v(x)<1$ means that $x$ is in the maximal ideal. The uniformizer condition is therefore equivalent to $(\pi)$ being the maximal ideal. In a discrete valuation ring this is precisely irreducibility of $\pi$. For nonintegral $x$, one has $v(x)>1$, so both comparisons in the uniformizer condition are false. The equivalence for integral elements therefore recovers the original condition. [Lean source · identifying the principal ideal with the maximal ideal](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean&view=source&end=32#L28)

### L34 exists_val_eq_pow_index

The orbit of an algebraic element $x$ is finite since the orbit map is locally constant and $\Gamma$ is compact. Take the product of the distinct conjugates. The group $\Gamma$ permutes the factors, so the product is fixed and comes from an element $c\in k$. Each group element preserves $A$ by hypothesis, so every factor has valuation $A(x)$. The number of factors is the stabilizer index, giving $v(c)=A(x)^{[\Gamma:\mathrm{Stab}(x)]}$. [Lean source · product over an orbit](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean&view=source&end=39#L34)

### L42 IsUniformiser.card_quot

By L28, $\pi$ generates the maximal ideal $\mathfrak m$ of the discrete valuation ring. Equality of valuations shows that $x$ and $\pi^a$ divide one another. Thus $(x)=(\pi^a)=\mathfrak m^a$. Each successive quotient between powers of the maximal ideal has $q=\#(O/\mathfrak m)$ elements. Multiplying along the filtration gives $|O/(x)|=q^a$. For $a=0$ the quotient has one element, as in the formula. [Lean source · reduction to a power of the maximal ideal](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean&view=source&end=45#L42)

### L47 IsUniformiser.exists_val_eq_zpow

By L28, $\pi$ is irreducible in the discrete valuation ring of the base field. Every nonzero $x\in k$ is $u\pi^a$ with $a\in\mathbb Z$ and $u$ a unit of the ring. Since $v(u)=1$, we obtain $v(x)=v(\pi)^a$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean&view=source&end=50#L47)

### L54 IsUniformiser.val_pow_eq_iff_mul_ordRat

Write $v$ for the multiplicative valuation from $A$, and put $\alpha=v(\pi)$, so $0<\alpha<1$. For $x\in\Omega^\times$, let $m_x$ be its stabilizer index. By L34, $v(x)^{m_x}$ is the valuation of a nonzero base-field element, so L47 lets us write it as $\alpha^{b_x}$ with $b_x\in\mathbb Z$. Set $f(x)=b_x/m_x$. Since $m_x>0$ and the integer powers $\alpha^j$ are distinct, clearing denominators shows $f(xy)=f(x)+f(y)$. Specifically, raise $v(xy)=v(x)v(y)$ to the power $m_xm_y m_{xy}$ and compare exponents of $\alpha$. Likewise $v(x)^n=\alpha^a$ is equivalent to $nb_x=m_x a$. In the forward direction raise to the power $m_x$. For the reverse use injectivity of this positive integer power on positive values. Any two uniformizers have equal valuations by applying each uniformizer condition to the other, since both valuations are below $1$. Hence $f$ satisfies the defining choice predicate for `ordRat` for every uniformizer. The chosen `ordRat` therefore has the stated equivalence. [Lean source · constructing the rational order from orbit products](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean&view=source&end=64#L54)

### L66 IsUniformiser.ordRat_eq_one

View the base-field element $\pi$ as an element of $\Omega^\times$. Its valuation is the restricted valuation $v(\pi)$. Taking $n=1,a=1$ in L54 shows from this valuation equality that the normalized rational order is $1$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean&view=source&end=68#L66)

### L72 IsLocalGalois.exists_isUniformiser

The local hypotheses make $A\cap k$ a discrete valuation ring. An irreducible element of this ring is nonzero, so it determines an element of $k^\times$ which is a uniformizer by L28. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean&view=source&end=73#L72)

### L75 IsLocalGalois.ordRat_eq_zero

Choose a uniformizer by L72 and put $n=1,a=0$ in L54. Since the zeroth power of its valuation is $1$, the result follows directly. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean&view=source&end=76#L75)

### L81 IsLocalGalois.frobenius_spec

Let $B=A\cap\Omega$ be the upper valuation ring, $O=B\cap K$, $R=B/\mathfrak m_B$, $r=O/\mathfrak m_O$, and $q=|r|$. The group $\Gamma$ preserves $B$ and acts continuously in the discrete topology since each algebraic element has an open stabilizer. By the fixed-field property, $B^\Gamma=O$. By `Algebra.IsInvariant.isIntegral_of_profinite`, $B$ is integral over $O$, so $R$ is algebraic over $r$. After reduction, $g$ is a $q$-Frobenius exactly when $g\bar x=\bar x^q$ for every $\bar x\in R$. Indeed, two elements of $B$ have equal reductions exactly when their difference has valuation below $1$. Each element of the algebraic extension $R/r$ belongs to a finite field, so the $q$th-power map is an automorphism. Use `stabilizerHom_surjective_of_profinite` to lift it to $\varphi\in\Gamma$.

Let $C$ be the closed subgroup generated by the integer powers of $\varphi$. Elements of $B^C$ reduce to elements fixed by the $q$th power, hence to elements of $r$, since all $q$ roots of $X^q-X$ already lie in $r$. Any $g\in\Gamma$ acts on $R$ fixing those reductions. Apply the same lifting lemma for $C$ and its invariant ring $B^C$, obtaining $s\in C$ with the same action on $R$ as $g$. Thus $s^{-1}g$ is in inertia. In a compact group the closure of the nonnegative powers already equals $C$, so powers $\varphi^n$ approximate $s$. Right multiplication by the fixed inertia element $s^{-1}g$ gives the density of the products $\varphi^ni$. [Lean source · lifting Frobenius and proving density modulo inertia](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean&view=source&end=105#L81)
