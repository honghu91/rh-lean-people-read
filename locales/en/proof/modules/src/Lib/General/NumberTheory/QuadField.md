# The imaginary quadratic field, its ring of integers, and its different

Write $K=\mathbb Q(\omega)\subset\mathbb C$, where $\omega=i\sqrt d$. The results about the degree and ring of integers below use $d\equiv3\bmod4$. The statements about Gauss sums also require $d$ to be prime. [The imaginary quadratic field and its generator](#l52-quadfield "Starts at the first subsection for this group of definitions or lemmas")

The generator of the ring of integers is obtained by comparing the derivative of the minimal polynomial, the conductor, and the different. [Criterion for a derivative to generate the different](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean#l15-differentideal_eq_span_of_dvd)

## Quadratic characters and cyclotomic degrees

### L14 Primality of the underlying natural number

An element of the prime-number type consists of its natural-number value and a proof of primality. The latter field supplies the primality instance for the underlying natural number. [Lean source · Extracting the primality field](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L14)

### L20 chiK

For a prime $d$, take the integer-valued quadratic Dirichlet character `quadraticChar` modulo $d$. On units modulo $d$ its sign is determined by the square class. It vanishes on nonunits. The next statement, `chiK_eq_legendreSym`, identifies its values with the Legendre symbol. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L20)

### L22 chiK_eq_legendreSym

The character $\chi_K$ is defined by the quadratic character on $\mathbb Z/d\mathbb Z$. After mapping a natural number $n$ into this residue field, the value is the Legendre symbol $(n/d)$. [Lean source · Unfolding the two definitions](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=22#L18)

### L26 quadTwist

Lift the character $\chi$ modulo $N$ to modulus $Nd$ along the divisibility of the moduli. Convert the quadratic character modulo $d$ to complex values along $\mathbb Z\to\mathbb C$, and lift it to modulus $Nd$ as well. The quadratic twist is the pointwise product of these two lifts. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=27#L26)

### L31 entireL

Distinguish whether $\chi$ is the principal character. In the principal case, take `DirichletCharacter.LFunctionTrivChar₁`, the entire extension of $(s-1)L(s,\chi)$. In the other case, take $L(s,\chi)$. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L31)

### L35 chowlaSelbergConst

Take the quadratic twist of the principal character modulo $1$ to obtain the complex-valued quadratic character modulo $d$. Evaluate the logarithmic derivative of its entire normalization at $1$. Subtract the real part of that value from the Euler–Mascheroni constant. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L35)

### L40 PrimeSevenModEight

This is a typeclass on a natural number $d$. It extends the assertion that $d$ is prime and includes a proof of $d\bmod 8=7$. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L40)

### L47 totient_mul_totient_le_finrank

Suppose the number field $M$ contains primitive roots of unity of orders $n,d$ with $(n,d)=1$. Their product has order $\operatorname{lcm}(n,d)=nd$. Its cyclotomic polynomial is irreducible over $\mathbb Q$, so the generated subfield has degree $\varphi(nd)=\varphi(n)\varphi(d)$. The tower law bounds this by $[M:\mathbb Q]$. [Lean source · Order of a product of roots of unity, cyclotomic irreducibility, and multiplicativity of the totient](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=49#L45)

## The imaginary quadratic field and its embeddings

### L52 QuadField

Define `QuadField d` to be the smallest intermediate field of $\mathbb C$ containing $\mathbb Q$ and $i\sqrt d$. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L52)

### L57 QuadField.sqrtNegD

Take the specified generator in this singly generated intermediate field. Its image in $\mathbb C$ is $i\sqrt d$. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L57)

### L59 QuadField.sqrtNegD_sq

In $\mathbb C$, one has $(i\sqrt d)^2=i^2(\sqrt d)^2=-d$. The inclusion into $\mathbb C$ is injective, so the same square identity holds in $K$. [Lean source · Computing the square in complex coordinates](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L59)

### L61 QuadField.isIntegral_sqrtNegD

The element $i\sqrt d$ is a root of the monic polynomial $X^2+d$, so it is integral over $\mathbb Q$. Lean uses the fact that a positive integer power of this element already lies in $\mathbb Q$. [Lean source · The square lies in the base field](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L61)

### L63 The quadratic field is a number field

The field $K$ is generated by an element integral over $\mathbb Q$, so the extension is finite. Thus $K$ is a number field. [Lean source · Finite dimension from an integral generator](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=64#L63)

### L66 Reduction from modulus eight to modulus four

The congruence $d\equiv7\bmod8$ implies $d\equiv7\bmod4$, which is $d\equiv3\bmod4$. [Lean source · Reducing the congruence modulo four](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L66)

### L70 Nonvanishing of d

The natural number $0$ has remainder $0$ modulo $4$. By hypothesis $d$ has remainder $3$ modulo $4$, so $d$ is nonzero. [Lean source · Excluding zero by the congruence modulo four](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L70)

### L72 QuadField.minpoly_sqrtNegD

The monic polynomial $f=X^2+d$ has root $i\sqrt d$. Since $d>0$, it has no rational root. A reducible quadratic over a field has a root in that field. Thus $f$ is irreducible and is precisely the minimal polynomial of the generator. [Lean source · A monic irreducible polynomial vanishing at the generator](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=74#L72)

### L76 QuadField.finrank_K

The degree of a simple algebraic extension equals the degree of the generator's minimal polynomial. The preceding quadratic minimal polynomial therefore gives $[K:\mathbb Q]=2$. [Lean source · Computing the extension degree from the minimal polynomial](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=77#L76)

### L79 The quadratic field is totally imaginary

If $K$ admitted a real embedding, the image of $\omega$ would be a real number with square $-d<0$, a contradiction. Hence every infinite place is complex. [Lean source · Excluding real embeddings by the negative square](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=80#L79)

### L82 The unique infinite place

The degree is the sum of the multiplicities of the infinite places. In a totally imaginary number field each infinite place has multiplicity $2$. The degree of $K$ is $2$, so there is exactly one infinite place. The given inclusion $K\subset\mathbb C$ determines it. [Lemma on the degree and number of infinite places of a totally imaginary field](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean#l35-finrank_eq_two_mul_card_infiniteplace) · [Lean source · The instance for a unique infinite place](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=83#L82)

### L87 QuadField.embOfSqrt

Given an element $y$ of a characteristic-zero field $M$ satisfying $y^2=-d$, the minimal polynomial $X^2+d$ vanishes at $y$. The isomorphism $\mathbb Q[X]/(X^2+d)\simeq K$ gives a $\mathbb Q$-algebra map sending $\omega$ to $y$. Both the source and target are fields, so the map is injective. [Lean source · Constructing the power-basis map from a root of the minimal polynomial](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=88#L85)

### L94 QuadField.nonempty_algHom_of_isPrimitiveRoot

If $M$ contains a primitive $d$th root of unity $\zeta$, then $a\mapsto\zeta^a$ is a primitive additive character. Form its Gauss sum $G=\sum_{a\bmod d}\chi_K(a)\zeta^a$ with the multiplicative quadratic character $\chi_K$. Since $d\equiv3\bmod4$, we have $\chi_K(-1)=-1$, so the character is nonprincipal. The formula for the square of the Gauss sum gives $G^2=\chi_K(-1)d=-d$. Taking $y=G$ in the preceding result gives $K\hookrightarrow M$. [Mathlib source · Square of a quadratic Gauss sum](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/GaussSum.lean#L222-L225) · [Lean source · Constructing the primitive additive character and applying the Gauss sum formula](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=97#L92)

### L99 QuadField.four_dvd_d_add_one

The congruence $d\equiv3\bmod4$ gives $d+1\equiv0\bmod4$, or $4\mid d+1$. [Lean source · Congruence modulo four](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L99)

### L101 Quadratic extension instance

The degree condition for a quadratic extension is $[K:\mathbb Q]=2$. This is the preceding degree formula. [Lean source · Degree condition for a quadratic extension](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L101)

### L103 CM field instance

The field $\mathbb Q$ is totally real and $K/\mathbb Q$ is a totally imaginary quadratic extension. Therefore $K$ is a CM field by definition. [Lean source · The CM structure from a totally imaginary quadratic extension of a totally real field](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L103)

## Conjugation, norms, and the ring of integers

### L105 QuadField.coe_star_eq_conj

Conjugation on a CM field becomes complex conjugation under every complex embedding. Apply this to the inclusion $K\hookrightarrow\mathbb C$ to obtain the claimed compatibility. [Lean source · Compatibility of complex embeddings with CM conjugation](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=106#L105)

### L108 QuadField.star_sqrtNegD

The number $i\sqrt d$ is purely imaginary, so its complex conjugate is $-i\sqrt d$. Injectivity of the complex embedding gives $\bar\omega=-\omega$ in $K$. [Lean source · Conjugation of the generator](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L108)

### L110 QuadField.abs_norm_eq_norm_sq

The field $K$ has a unique complex place. The absolute value of the norm is the absolute value of the product over conjugate pairs of complex embeddings, which here is $|x\bar x|=|x|^2$. [Lean source · Simplifying the norm product at the unique complex place](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=111#L110)

### L113 QuadField.absNorm_span_eq_mul_star

For an algebraic integer $y$, the absolute norm of the principal ideal $(y)$ is the absolute value of the field norm of its generator. By the preceding result this equals $|y|^2=y\bar y$ under the complex embedding. Comparing the two images under that embedding gives the equality used in the source. [Lean source · Norm of a principal ideal and field norm of its generator](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=114#L113)

### L117 QuadField.c₀

Put $c_0=(1+\omega)/2$. Since $\omega^2=-d$,

$$
c_0^2-c_0+\frac{d+1}{4}=0 .
$$

Because $4\mid d+1$, this gives a monic polynomial with integer coefficients. Hence $c_0$ is an algebraic integer. [Lean source · Constructing an integral element with a monic quadratic](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=118#L116)

### L120 QuadField.coe_c₀

The image of the algebraic integer $c_0$ in the field is $(1+\omega)/2$ by definition. [Lean source · Taking the underlying field element](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L120)

### L122 QuadField.star_c₀

Conjugating $c_0=(1+\omega)/2$ gives $(1-\omega)/2=1-c_0$. [Lean source · Using conjugation of the generator](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L122)

### L124 QuadField.c₀_mul_one_sub

The product $c_0(1-c_0)=(1-\omega^2)/4=(d+1)/4$ is the constant term of the monic polynomial used to define $c_0$. [Lean source · Product of the two complementary integral elements](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L124)

### L128 QuadField.sqrtNegDInt

Define $2c_0-1$ in the ring of integers of $\operatorname{QuadField}(d)$. Substituting $c_0=(1+\sqrt{-d})/2$ shows that this element maps to $\sqrt{-d}$ in the field. The expression is formed inside the ring of integers, so it is integral. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source#L128)

### L130 QuadField.sqrtNegDInt_sq

The element $\omega_{\rm int}=2c_0-1$ of the ring of integers maps to $\omega$ and has square $-d$. The inclusion of the ring of integers is injective, so the square identity holds in that ring. [Lean source · Pulling back the square identity to the ring of integers](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=130#L126)

### L134 QuadField.different_eq_span_and_adjoin_c₀

Suppose $d$ is prime and $d\equiv7\bmod8$. The imaginary part of $c_0$ is nonzero, so $c_0\notin\mathbb Q$. Since $K/\mathbb Q$ has degree two, $c_0$ generates the field. The monic integer polynomial $f(X)=X^2-X+(d+1)/4$ satisfies $f(c_0)=0$ and $f'(c_0)=2c_0-1=\omega_{\rm int}$.

Put $I=(\omega_{\rm int})$. Since $\omega_{\rm int}^2=-d$, we have $d\in I^2$. As $d$ is a rational prime, the divisibility criterion gives $I\mid\mathfrak D_{\mathcal O_K/\mathbb Z}$. Now apply the derivative criterion for an integral generator. It states that if an element generates the number field and the ideal generated by the derivative of a monic vanishing polynomial at that element divides the different, then that ideal is the different and the element generates the ring of integers. Thus

$$
\mathfrak D_{\mathcal O_K/\mathbb Z}=(2c_0-1),\qquad
\mathcal O_K=\mathbb Z[c_0].
$$

[Lemma on divisibility of the different when a prime lies in the square of an ideal](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean#l47-dvd_differentideal_of_mem_sq) · [Criterion from the derivative of a monic polynomial](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean#l15-differentideal_eq_span_of_dvd) · [Lean source · Verifying the conditions for the different and the ring of integers](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean&view=source&end=139#L132)
