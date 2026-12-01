# Naming characters by finite-field elements and averaging over a torus

Multiplication of the naming roots corresponds to multiplication of characters of a finite field. For Green cuspidal functions, pointwise multiplication by the Hall Möbius function reduces an inner product on the general linear group to an average over the multiplicative group of an extension field.

### L29 thetaChar_spec

Let $Q\ge2$ and $x^{Q-1}=1$. Multiplicativity of $T$ makes $T(x)$ a $(Q-1)$th root of unity. The root $\zeta=\exp(2\pi i/(Q-1))$ generates these complex roots of unity, so some $e$ satisfies $T(x)=\zeta^e$. The definition of $\theta_x$ takes $T^e$ for such a chosen exponent $e$. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean&view=source&end=31#L26)

### L36 thetaChar_apply_pow

Assume $Q\ge2$ and $x^{Q-1}=1$, and let $N=(Q-1)m>0$ and $T(z)=\exp(2\pi ia/N)$. Then $T(z^m)=\zeta^a$. The preceding result gives $T(x)=\zeta^e$ and $\theta_x=T^e$, so [The exponent defining the named character](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean#l29-thetachar_spec)

$$
\theta_x(z^m)=(\zeta^a)^e=(\zeta^e)^a=T(x)^a.
$$

[Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean&view=source&end=40#L33)

### L43 thetaChar_mul

Let $x,y,z$ be $(Q-1)$th roots of unity with $Q\ge2$. Write $T(z)=\zeta^a$. Apply the power formula with $m=1$ to obtain $\theta_{xy}(z)=T(xy)^a=T(x)^aT(y)^a$. Applying it to each factor gives $\theta_x(z),\theta_y(z)$. [The power formula for named characters](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean#l36-thetachar_apply_pow) · [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean&view=source&end=45#L42)

### L48 thetaChar_eq_apply_norm_pow

Let $Q\ge2$, $x^{Q-1}=1$, $m=Q^r\ge2$, and $y=x^a$. Put $D=\sum_{j=0}^{r-1}Q^j$. Then $m-1=(Q-1)D$ and $y^{m-1}=1$. If $z^{m-1}=1$, write $T(z)=\exp(2\pi ib/(m-1))$. The power formula at size $m$ gives $\theta_{y,m}(z)=T(y)^b$, and at size $Q$ it gives $\theta_{x,Q}(z^D)=T(x)^b$. Since $T(y)=T(x)^a$, the former value is the $a$th power of the latter. The exponent $D$ is the norm exponent for the corresponding extension of finite fields. [The power formula for named characters](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean#l36-thetachar_apply_pow) · [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean&view=source&end=51#L47)

### L55 charName

Assume $T$ is faithful. For $a\in k^\times$, form $\theta_a$ using $Q=|k|$ and restrict it to $k$. Multiplicativity from L43 gives a homomorphism. If this restriction is trivial, evaluate it at a generator of $k^\times$. Its image under $T$ is a primitive $(Q-1)$th root of unity, so the naming exponent is a multiple of $Q-1$. Thus $T(a)=1$, hence $a=1$, and the homomorphism is injective. Both the unit group of the base field and its group of complex multiplicative characters have $Q-1$ elements. The homomorphism is therefore bijective and $\mathrm{charName}$ is its inverse. [Lean source · Construction](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean&view=source&end=62#L53)

### L68 thetaChar_charName

Forming the character named by $\mathrm{charName}(\chi)$ and restricting to the base field applies the bijection from L55 to the image under its inverse. This recovers $\chi$. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean&view=source&end=69#L66)

### L71 charName_pow_eq_one

Since $\mathrm{charName}$ is a multiplicative isomorphism, $\chi^M=1$ gives $\mathrm{charName}(\chi)^M=\mathrm{charName}(1)=1$. Taking the value in the base field gives the claimed identity. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean&view=source&end=72#L71)

### L81 rankInner_greenCuspidal_mulMu

Let $L/k$ be a finite extension of finite fields with $d=[L:k]$ and $\phi:L\hookrightarrow K$. Write $m_z$ for the $k$-linear map on $L$ given by multiplication by $z$. Let $\mu$ be the Hall Möbius function and $C_\eta$ the Green cuspidal function. The identity is

$$
\langle C_\eta,B\mu\rangle_d
=\frac1{|L^\times|}\sum_{z\in L^\times}
\overline{\eta(\phi z)}\,B(m_z).
$$

**Find the conjugacy classes that can contribute.** Suppose $C_\eta(g)\mu(g)\ne0$. Cuspidal support gives characteristic polynomial $P^j$, and $\mu(g)\ne0$ implies $g$ is semisimple. Thus $P(g)=0$, so $g$ acts as a root scalar in the field $k[X]/(P)$. Its degree $\deg P$ divides $d$, so this field embeds in $L$. Identifying the two $k[X]/(P)$-vector spaces of the same dimension shows that $g$ is conjugate to some $m_y$. [Cuspidal support](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalSupport.lean#l26-halliscuspidalexists_charpoly_eq_pow) · [Lean source · Support and the scalar description](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean&view=source&end=99#L84)

**Compare conjugacy counts.** If $g$ is conjugate to $m_y$, all scalar representatives of $g$ in $L$ are the conjugates of $y$ over the base field. For each such $z$, the change-of-basis matrices conjugating $m_z$ to $g$ form a coset of the centralizer and number $|\operatorname{Cent}(g)|$. The Green formula at field scalars writes $C_\eta(g)\mu(g)$ as the sum of these conjugacy counts weighted by $\eta(\phi z)$, divided by $|L^\times|$. The denominator equals $|L|-1$ and is nonzero. [Value at field scalars](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalAtScalars.lean#l55-mulmu_greencuspidal_lsmul) · [Lean source · Conjugacy counts](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean&view=source&end=109#L100)

Insert the formula in the character inner product on the general linear group, and exchange the finite sums over $g$, $z$, and changes of basis. Since $B$ is conjugacy invariant, each change of basis contributes the same $B(m_z)$. The number of changes of basis cancels the denominator in the group average. The Möbius function $\mu$ is real, so the first argument contributes the complex conjugate of $\eta$. This gives the displayed torus average. [Lean source · Exchange the finite sums](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean&view=source&end=114#L110)

[Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean&view=source&end=114#L81)

### L116 A finite field has prime characteristic

The characteristic of a field is zero or prime. Characteristic zero would embed the integers into the finite field, which is impossible. Thus the characteristic is prime, yielding the instance. [Lean source · Instance](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean&view=source#L116)
