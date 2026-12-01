# Cyclotomic extensions, infinite places, and the different

The two integral generators in the cyclotomic extension are used to compute Frobenius over finite fields. A generator of the different sets the scale of the Weil data at finite places. [Proof · The Frobenius calculation](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l46-parametersfrob_ext) · [Proof · Construction of the Weil data](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l225-parametersinstweildatae)

## Congruence conditions and the extension degree

### L23 Parameters

Fix $P=(N_0,d)$, where $18480\mid N_0$, $d$ is prime, and $N_0\mid2(d+1)$ and $N_0\nmid d+1$. The first divisibility rules out a zero modulus. As $N_0$ is positive and even, doubling kills precisely the zero class and the class of half the modulus. The second divisibility condition rules out the zero class. Equivalently, $d\equiv N_0/2-1\pmod{N_0}$. [Lean source · The fixed parameters](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=28#L21)

### L34 The parameter modulus is nonzero

If $N_0=0$, then $N_0\mid2(d+1)$ would give $2(d+1)=0$. This is impossible for a natural number $d$. Hence the modulus is nonzero. [Lean source · Exclude zero using divisibility](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=34#L23)

### L36 Parameters.instHeegD

The parameter $d$ is prime. Since $16\mid18480\mid N_0$, the condition $N_0\mid2(d+1)$ gives $8\mid d+1$, or $d\equiv7\bmod8$. Thus the primality and congruence requirements both hold. [Lean source · Derive the congruence modulo eight](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=37#L34)

### L41 towerDeg

For an exponent $s$, put $c_s=\lfloor\log_3s\rfloor+5$, with $c_s=5$ at $s=0$. The tower multiplier is $3^{c_s}2^s$. For $s\ge1$, the inequalities $3^{c_s-5}\le s<3^{c_s-4}$ yield $81s<3^{c_s}\le243s$. [Lean source · The tower multiplier](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=41#L39)

### L44 Parameters.N₁

Put $N_1=N_0\,3^{c_s}2^s$. This is the order of the primitive root of unity to be adjoined. [Lean source · The extension modulus](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=44#L43)

### L47 Parameters.dvd_norm_c₀

Let $p\mid N_1$ be prime. The only prime factors $2,3$ of the extra factor $3^{c_s}2^s$ already divide $N_0$, so $p\mid N_0$. If $p$ is odd, $p\mid2(d+1)$ gives $p\mid d+1$. Since $4\mid d+1$ and $p\nmid4$, it follows that $p\mid(d+1)/4$. If $p=2$, the conclusion follows from $8\mid d+1$. [Lean source · Separate $2$ from the odd prime divisors of the modulus](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=50#L46)

### L52 Parameters.lt_d

We have $N_0\ge18480$, and the positive integer $2(d+1)$ is a multiple of $N_0$. Hence $d+1\ge9240$ and in particular $d>64$. [Lean source · Lower-bound $d$ using a positive multiple](/?file=src%2FNew%2FData%2FDifferent.lean&view=source#L52)

### L55 Parameters.chiK_eq_one_of_dvd

Let $p\mid N_1$ be prime. The preceding divisibility gives $-d\equiv1\bmod p$. For odd $p$, quadratic reciprocity with $d\equiv3\bmod4$ gives $(p/d)=(-d/p)=(1/p)=1$. For $p=2$, the supplementary law and $d\equiv7\bmod8$ give $(2/d)=1$. Thus all these primes have $\chi_K(p)=1$. [Proof · Frobenius in a quadratic field and quadratic reciprocity](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l45-quadfieldlegendresym_eq_pow_of_sq_eq_neg) · [Lean source · Simplify Jacobi and Legendre symbols](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=58#L54)

### L60 Parameters.thirteen_le_of_chiK_ne_one

The primes below $13$ are $2,3,5,7,11$. Each divides $18480$, hence divides $N_0$ and $N_1$. The preceding result gives $\chi_K$ the value $1$ at each of them. Thus a prime with $\chi_K(p)\ne1$ is at least $13$. [Lean source · Enumerate the primes below $13$](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=61#L60)

### L64 Parameters.K

The base field is the imaginary quadratic subfield $K=\mathbb Q(i\sqrt d)$ of the complex numbers. [Lean source · The quadratic base field](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=64#L63)

### L68 Parameters.Mω

The order prescribed for the residue characters $\omega_w$ at the chosen places is $M_\omega=(N_0d)^{s+6}$. This integer is nonzero since $N_0d$ is nonzero. [Lean source · The scale of the character order](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=68#L66) · [Calculation of the character order](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l79-dataorderof_ω)

### L71 Parameters.N₁_mul_d_dvd_M_omega

We have $c_s\le s+5$, and both $2$ and $3$ divide $N_0d$. Hence $3^{c_s}2^s\mid (N_0d)^{s+5}$. Multiplication by $N_0d$ gives $N_1d\mid (N_0d)^{s+6}=M_\omega$. [Lean source · Compare exponents and multiply by $N_0d$](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=72#L66)

### L74 Parameters.coprime_N₁_d

If the prime $d$ divided $N_1$, then $\chi_K(d)=1$. But the defining Legendre symbol is $(d/d)=0$. It follows that $d$ and $N_1$ are coprime. [Lean source · Use the quadratic character to rule out $d\mid N_1$](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=75#L74)

### L79 Parameters.E

Take the $N_1$th cyclotomic extension $E=K(\zeta)$ of $K$, where $\zeta$ is a primitive $N_1$th root of unity. [Lean source · The extension field](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=79#L77)

### L83 Parameters.Φ

Let $\Phi$ denote the infinite places of $E$, which are the complex embeddings modulo complex conjugation. Below we give this set the group structure transported from $\operatorname{Gal}(E/K)$. [Lean source · The set of places](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=83#L81)

### L87 Parameters.bigOmega

Let $\gamma_{\rm E}$ be Euler's constant and set $\ell_d=\gamma_{\rm E}-\operatorname{Re}(L'(1,\chi_K)/L(1,\chi_K))$. The jet scale is

$$
\Omega=e^{\ell_d}\,\frac{2\pi}{|\Delta_E|^{1/[E:\mathbb Q]}}.
$$

[Lean source · The Chowla–Selberg factor and the root discriminant](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=87#L85)

### L89 The cyclotomic extension instance

By definition, $E$ is the splitting field of the $N_1$th cyclotomic polynomial over $K$. This construction gives it the structure of an $N_1$th cyclotomic extension. [Lean source · The cyclotomic field gives the instance](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=89#L77)

### L92 Parameters.irreducible_cyclotomic

Set $M=\mathbb Q(\zeta_d)$. A quadratic Gauss sum gives an embedding $K\hookrightarrow M$. Let $L=M(\zeta_{N_1})$. Since $d,N_1$ are coprime, the two primitive roots in $L$ give a primitive root of order the product of their orders. The cyclotomic degree and multiplicativity of the totient give $[L:\mathbb Q]\ge\varphi(d)\varphi(N_1)$. As $[M:\mathbb Q]=\varphi(d)$, we get $[L:M]\ge\varphi(N_1)$. The minimal polynomial of $\zeta_{N_1}$ over $M$ divides $\Phi_{N_1}$, whose degree is $\varphi(N_1)$. Thus the monic polynomials have equal degree and coincide. Hence $\Phi_{N_1}$ is irreducible over $M$ and therefore over the embedded copy of $K$. [Proof · The Gauss sum embedding](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean#l94-quadfieldnonempty_alghom_of_isprimitiveroot) · [Lean source · The degree lower bound and the minimal polynomial](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=100#L91)

### L104 Parameters.toCycloField

Set $F=\mathbb Q(\zeta_{N_1d})$. The $N_1$th power of the chosen primitive root has order $d$, so the Gauss sum gives an embedding of $K$ into $F$. The $d$th power has order $N_1$, and its powers supply all primitive $N_1$th roots. Thus $\Phi_{N_1}$ splits in $F$. Since $E$ is its splitting field over $K$, the base-field embedding extends to an embedding of the splitting field into $F$. [Lean source · Two roots of unity and a splitting-field embedding](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=108#L102)

### L110 The extension is abelian Galois over the rationals

The extension $F=\mathbb Q(\zeta_{N_1d})$ is abelian Galois over $\mathbb Q$. The previous embedding makes $E$ a subfield. The subgroup fixing $E$ is normal because the Galois group is abelian, so $E/\mathbb Q$ is Galois with Galois group a quotient of an abelian group. [Lean source · An embedded subfield is abelian Galois](/?file=src%2FNew%2FData%2FDifferent.lean&view=source#L110)

### L112 The extension is abelian Galois over the quadratic field

The field $K$ lies in the tower $\mathbb Q\subseteq K\subseteq E$. Hence $E/K$ is Galois, and $\operatorname{Gal}(E/K)$ is a subgroup of the abelian group $\operatorname{Gal}(E/\mathbb Q)$. [Lean source · The extension over an intermediate field](/?file=src%2FNew%2FData%2FDifferent.lean&view=source#L112)

### L114 The cyclotomic extension is totally imaginary

A real embedding of $E$ would restrict to a real embedding of $K$. As $K$ is imaginary quadratic, such an embedding of $K$ is impossible. Thus $E$ is totally imaginary. [Lean source · An extension of a totally imaginary field](/?file=src%2FNew%2FData%2FDifferent.lean&view=source#L114)

## The group structure on infinite places

### L116 Parameters.algHom_eq_of_mk_eq

If two $K$-embeddings $E\to\mathbb C$ represent the same infinite place, they agree or are complex conjugate. In the latter case their restrictions to $K$ are also conjugate. But both restrict to the fixed inclusion $K\subset\mathbb C$, and conjugation negates the imaginary quadratic generator. They must therefore agree. [Lean source · Compare the representatives on $K$](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=117#L116)

### L120 The abelian group of infinite places

Fix a $K$-embedding $\iota:E\hookrightarrow\mathbb C$ and send $\sigma\in\operatorname{Gal}(E/K)$ to the infinite place $[\iota\circ\sigma]$. If two automorphisms give the same place, the previous result identifies the embeddings, and injectivity of $\iota$ identifies the automorphisms. Conversely, choose an embedding representing any infinite place. Its restriction to $K$ is the fixed inclusion or its conjugate. Conjugate the representative if necessary to obtain a $K$-embedding, which has the form $\iota\circ\sigma$ because $E/K$ is Galois. This proves bijectivity and transfers the abelian group law of $\operatorname{Gal}(E/K)$ to the places. [Lean source · A simply transitive action on infinite places](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=123#L119)

### L127 Parameters.galOfPlace

For each infinite place $v$, take the unique $K$-automorphism $\sigma_v$. Compose the fixed $K$-embedding with $\sigma_v$ to get a representative of $v$. This is the group isomorphism from the places to $\operatorname{Gal}(E/K)$. [Lean source · Recover the automorphism from the place](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=127#L125)

### L131 Parameters.placeMulEquiv

After the previous isomorphism, take the unit exponent class $a$ defined by $\sigma_v(\zeta)=\zeta^a$. Irreducibility of the $N_1$th cyclotomic polynomial over $K$ ensures that each unit class modulo $N_1$ occurs. We obtain $\Phi\simeq(\mathbb Z/N_1\mathbb Z)^\times$. [Lean source · Take the exponent class of a cyclotomic automorphism](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=131#L129)

### L135 Parameters.placeOfInt

If the integer $\nu$ represents a unit modulo $N_1$, take the place corresponding to that class. Otherwise take the identity place. [Lean source · The place named by an integer](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=135#L133)

### L139 Parameters.placeClass

For $m\mid N_1$, take the unit class of a place modulo $N_1$ and reduce it modulo $m$. This is a group homomorphism. [Lean source · Reduction of the place class](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=139#L137)

### L142 Parameters.ζ

Choose a primitive $N_1$th root of unity $\zeta$ in $E$. Its image determines the cyclotomic component of an automorphism. [Lean source · The chosen primitive root](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=142#L141)

### L145 The chosen complex embedding at each infinite place

For each infinite place $v$, take the corresponding $\sigma_v\in\operatorname{Gal}(E/K)$ and set $\Phi_v=\iota\circ\sigma_v$. The inverse identities for the bijection ensure that $\Phi_v$ represents $v$, so these choices give a CM type. [Lean source · Compose the embeddings and verify the place](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=146#L144)

### L148 Parameters.phi_algebraMap

The automorphism $\sigma_v$ fixes $K$, and $\iota$ restricts to the chosen inclusion on $K$. Thus $\Phi_v=\iota\circ\sigma_v$ restricts to the same inclusion on $K$. [Lean source · Restrict the composite to the base field](/?file=src%2FNew%2FData%2FDifferent.lean&view=source#L148)

### L156 Parameters.expand_pow_cyclotomic

If $N=0$, both cyclotomic polynomials are the constant $1$. Suppose $N>0$ and the prime $p\mid N$. If the $p$th power of a complex number $\alpha$ has order $N$, then $\alpha$ has finite order. Taking a $p$th power divides the order by its greatest common divisor with $p$. Hence $\alpha^p$ has order $N$ exactly when $\alpha$ has order $pN$. The complex roots of $\Phi_N(X^p)$ and $\Phi_{pN}(X)$ therefore agree. The latter has simple roots, and the former does too because $\Phi_N$ has simple roots and the derivative of $X^p$ is nonzero at the nonzero roots. Both polynomials are monic, so they coincide. Compare their integer coefficients and then map into any commutative ring. Iteration $k$ times gives $\Phi_N(X^{p^k})=\Phi_{Np^k}(X)$, with the identity when $k=0$. [Lean source · The one-step cyclotomic substitution and induction on $k$](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=158#L154)

### L162 Parameters.expand_towerDeg_cyclotomic

Both $2,3$ divide $N_0$. Apply the preceding identity to $2^s$ and $3^{c_s}$. Composing the substitutions yields $\Phi_{N_0}(X^{3^{c_s}2^s})=\Phi_{N_1}(X)$. [Lean source · Compose the two prime-power substitutions](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=164#L162)

### L168 Parameters.card_infinitePlace_E

The cyclotomic character identifies the infinite places with $(\mathbb Z/N_1\mathbb Z)^\times$, so their number is $\varphi(N_1)=\deg\Phi_{N_1}$. Substitution in the preceding identity multiplies the degree by $3^{c_s}2^s$. Thus

$$
|\Phi|=\varphi(N_1)=3^{c_s}2^s\varphi(N_0).
$$

[Group isomorphism given by the cyclotomic character](#l131-parametersplacemulequiv) · [Lean source · Count the infinite places](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=170#L166)

### L174 Parameters.card_placeClass_eq

Reduction of units modulo $N_1$ to units modulo $N_0$ is surjective. Indeed, $N_1,N_0$ have the same prime factors, so an integer representative of a unit modulo $N_0$ is also a unit modulo $N_1$. The places of class $1$ form the kernel, which has cardinality $\varphi(N_1)/\varphi(N_0)=3^{c_s}2^s$. [Lean source · Surjectivity and the index of the kernel](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=176#L172)

### L180 Parameters.isPrimitiveRoot_zeta

The root $\zeta$ chosen by the cyclotomic extension construction satisfies $\zeta^{N_1}=1$, with no smaller positive exponent giving $1$. Thus it is a primitive $N_1$th root of unity. [Lean source · The chosen primitive root in the cyclotomic extension](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=181#L178)

### L183 Parameters.phi_mul

The group law on the places comes from the Galois group, so $\sigma_{vv'}=\sigma_v\circ\sigma_{v'}$. Substituting $\Phi_v=\iota\circ\sigma_v$ gives $\Phi_{vv'}(x)=\Phi_v(\sigma_{v'}(x))$. [Lean source · Translate multiplication into composition](/?file=src%2FNew%2FData%2FDifferent.lean&view=source#L183)

### L185 Parameters.star_ζ

The image of $\zeta$ under the chosen complex embedding has absolute value $1$, since it is a root of unity, and its conjugate is its inverse. The embedding is injective and commutes with CM conjugation, so $\bar\zeta=\zeta^{-1}$ in $E$. [Lean source · Compare conjugation and inversion in a complex embedding](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=187#L185)

### L189 Parameters.galOfPlace_zeta

The class of $v$ modulo $N_1$ is the cyclotomic character of its automorphism. An integer representative $a$ therefore satisfies $\sigma_v(\zeta)=\zeta^a$. [Lean source · The exponent in the cyclotomic character](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=190#L189)

### L193 Parameters.two_pow_dvd_N₁

We have $2\mid N_0$, and $N_1$ contains the additional factor $2^s$. Thus $2^{s+1}\mid N_1$. [Lean source · The required power of two divides the modulus](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=194#L192)

### L196 Parameters.placeOfInt_pow

When $\nu\bmod N_1$ is a unit, the unit-group isomorphism commutes with taking powers. When it is a nonunit, $\nu^i$ is also a nonunit for every positive integer $i$, so both sides are the identity place by definition. If $i=0$, both sides are again the identity place. [Lean source · Split by whether the class is a unit and the exponent is zero](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=197#L196)

### L199 Parameters.placeClass_placeOfInt

If $\nu$ is coprime to $N_0$, it is also coprime to $N_1$, since the moduli have the same prime factors. Then $\operatorname{placeOfInt}(\nu)$ corresponds to the class of $\nu$ among units modulo $N_1$, and reduction along $m\mid N_1$ gives $\nu\bmod m$. [Lean source · Verify the unit condition and compute its reduction](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=202#L199)

### L206 Parameters.galOfPlace_placeOfInt_zeta

When $\nu$ is coprime to $N_0$, the preceding result identifies the cyclotomic character of its place as $\nu\bmod N_1$. Since $\zeta^{N_1}=1$, an integer exponent can be reduced modulo $N_1$. The automorphism of that place sends $\zeta$ to $\zeta^\nu$, including when $\nu$ is negative. [Lean source · Change the natural representative to an integer exponent](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=209#L204)

### L212 Parameters.pow_d_ne_neg_one

The parameter congruence gives $d\equiv N_0/2-1\bmod N_0$. Since $4\mid N_0$, the square $(N_0/2)^2$ is a multiple of $N_0$, hence $d^2\equiv1\bmod N_0$. Even powers have class $1$, and odd powers have class $d$. Since $N_0>2$, the class $1\ne-1$, and the parameter congruence also gives $d\ne-1$ modulo the modulus. Thus no power has class $-1$. [Lean source · Induct separately on the parities of the exponent](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=215#L211)

### L217 Parameters.placeClass_placeOfInt_eq_neg_one

If $\nu\bmod N_1$ is a unit, its place has class $\nu\bmod N_0$ modulo $N_0$, giving the equivalence. If the class is a nonunit, it also reduces to a nonunit modulo $N_0$ and cannot equal the unit $-1$. The chosen place is then the identity, whose class is $1\ne-1$, so both conditions are false. [Lean source · The unit and default-place cases](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=220#L217)

### L224 Parameters.placePerm

For a complex field automorphism $\sigma$ fixing $K$, let $a$ be the place represented by $\sigma\circ\Phi_1$. Left multiplication by $a$, given by $v\mapsto av$, defines the desired permutation of the infinite places. [Lean source · The permutation by left multiplication](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=224#L222)

### L229 Parameters.placePerm_spec

Let $\sigma$ be an automorphism of the complex field fixing $K$. Let $w$ be the infinite place of $\sigma\circ\Phi_1$. Both this embedding and $\Phi_w$ restrict to the fixed inclusion on $K$ and represent the same place, so $\sigma\circ\Phi_1=\Phi_w$. For any $v$, compose with $\sigma_v$ to get $\sigma\circ\Phi_v=\Phi_w\circ\sigma_v=\Phi_{wv}$. Thus the permutation induced by $\sigma$ is left multiplication by $w$. [Lean source · Identify the embedding at the identity and compose](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=231#L222)

### L239 Parameters.exists_zeta_pow_eq

Embed $E$ into the cyclotomic field $\mathbb Q(\zeta_{N_1d})$ of even conductor. The roots of unity in that field form a group of order $N_1d$, so any root of unity $y$ of $E$ has order $t$ dividing $N_1d$. If $t\nmid N_1$, the primality of $d$ and its coprimality with $N_1$ give $d\mid t$. Then $y^{t/d}$ is a primitive $d$th root of unity in $E$. Together with the primitive $N_1$th root this yields the cyclotomic lower bound $[E:\mathbb Q]\ge\varphi(N_1)(d-1)$. But $[E:\mathbb Q]=2\varphi(N_1)$ and $d>64$, a contradiction. Hence $y^{N_1}=1$. As $\zeta$ is primitive, $y=\zeta^k$ for some $0\le k<N_1$. [Lean source · The group of roots of unity and the cyclotomic degree contradiction](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=247#L237)

### L249 Parameters.prod_phi_eq_norm

The norm $N_{E/K}(y)$ is $\prod_{\sigma\in\operatorname{Gal}(E/K)}\sigma(y)$. Infinite places correspond bijectively to this Galois group, with $\Phi_v=\iota\circ\sigma_v$, so $\prod_v\Phi_v(y)=\iota(N_{E/K}(y))$ in the complex numbers. On $K$, the embedding $\iota$ is the fixed inclusion, giving the stated norm identity. [Lean source · Reindex the Galois product by infinite places](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=250#L249)

## The relative different and a purely imaginary generator

### L260 Parameters.zetaInt

The primitive root $\zeta$ satisfies the monic polynomial $X^{N_1}-1$, so it is an algebraic integer. Denote its realization in $\mathcal O_E$ by $\zeta_{\rm int}$. [Lean source · Regard the root of unity as an algebraic integer](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=260#L258)

### L262 Parameters.coe_zetaInt

The monic integer polynomial $X^{N_1}-1$ vanishes at $\zeta$, giving an element of $\mathcal O_E$. Its image in $E$ is the original element $\zeta$ by construction. [Lean source · Coerce the integral root to the field](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=262#L258)

### L264 Parameters.isPrimitiveRoot_zetaInt

The injection $\mathcal O_E\to E$ preserves multiplication, natural powers, and $1$. Thus a power of the integral $\zeta$ equals $1$ exactly when its image in $E$ satisfies that equality. Its order remains $N_1$. [Lean source · Primitivity is preserved in the ring of integers](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=265#L264)

### L268 Parameters.c₀InE

Send the generator $c_0=(1+\sqrt{-d})/2$ of the quadratic ring of integers along $\mathcal O_K\hookrightarrow\mathcal O_E$ to obtain the integral realization of $c_0$ in $E$. [Lean source · Include the quadratic integral generator](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=268#L267)

### L271 Parameters.sqrtNegDInE

The same inclusion of rings of integers sends $2c_0-1=\sqrt{-d}$ into $\mathcal O_E$. [Lean source · The integral image of the quadratic root](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=271#L270)

### L276 Parameters.coe_sqrtNegDInE

In $K$ the integral element $2c_0-1$ equals $\sqrt{-d}$. The two composites through $\mathcal O_E$ into $E$ and through $K$ into $E$ agree. Both give the element $\sqrt{-d}$ in $E$. [Lean source · Compare the two inclusions into the larger field](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=277#L270)

### L279 Parameters.star_sqrtNegDInE

Conjugation negates $\sqrt{-d}$ in $K$. The inclusion $K\hookrightarrow E$ commutes with CM conjugation, so the corresponding integer in $\mathcal O_E$ satisfies $\bar\omega=-\omega$. [Lean source · The inclusion commutes with conjugation](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=280#L279)

### L282 Parameters.star_zetaInt_pow_mul

From $\bar\zeta=\zeta^{-1}$ we obtain $\bar\zeta^c\zeta^c=(\bar\zeta\zeta)^c=1$. Check the equality in $E$, then pull it back along the injective inclusion of the ring of integers. [Lean source · Take powers of a root of unity and its conjugate inverse](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=283#L282)

### L285 Parameters.sqrtNegDInE_dvd

Let $\omega$ denote $\sqrt{-d}$ in $\mathcal O_E$. The equality $\omega^2=-d$ gives $d=\omega(-\omega)$, so $\omega\mid d$. [Lean source · Deduce divisibility from the square relation](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=286#L285)

### L288 Parameters.c₀InE_mul_one_sub

The identity $c_0(1-c_0)=(d+1)/4$ holds in $\mathcal O_K$. Applying the inclusion into $\mathcal O_E$ gives the same product identity there. [Lean source · Transport the identity to the larger ring of integers](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=289#L288)

### L291 Parameters.star_c₀InE

In $E$, we have $c_0=(1+\omega)/2$ and $\bar\omega=-\omega$, so $\bar c_0=(1-\omega)/2=1-c_0$. The inclusion is injective, so the equality also holds in $\mathcal O_E$. [Lean source · Compute conjugation of $c_0$ from conjugation of $\sqrt{-d}$](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=292#L291)

### L294 Existence of a primitive 5040th root of unity

We have $18480=2^4\cdot3\cdot5\cdot7\cdot11$, and $3^{c_s}$ contains at least $3^5$. Since $5040=2^4\cdot3^2\cdot5\cdot7$, this gives $5040\mid N_1$. Thus $\zeta^{N_1/5040}$ is a primitive $5040$th root of unity in $E$, as required by the instance. [Lean source · Construct the instance by taking a power of the primitive root](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=295#L294)

### L299 Parameters.relDifferent_spec

Let $z\in\mathcal O_E$ be a primitive $N_1$th root of unity, write $F(X)=\Phi_{N_1}(X)$, and set $y=F'(z)$. We prove $y\mid N_1$, $\mathfrak D_{E/K}=(y)$, and $\mathcal O_E=\mathcal O_K[z]$.

**Divisibility.** Factor $X^{N_1}-1=F(X)G(X)$ with $G\in\mathbb Z[X]$. Differentiating and evaluating at $z$ gives $N_1z^{N_1-1}=F'(z)G(z)$. Since $z$ is a unit satisfying $z^{N_1}=1$, multiplication by $z$ gives $N_1=y\,zG(z)$. [Lean source · Differentiate the cyclotomic factorization](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=313#L302)

**Compare the two subfields.** Put $L=\mathbb Q(z)$. Its ring of integers is generated by $z$, so its conductor in the conductor–different formula is the unit ideal and $\mathfrak D_{L/\mathbb Q}=(F'(z))=(y)$. After extending ideals along $L\subset E$, $(y)$ divides $\mathfrak D_{E/\mathbb Q}$. The tower through $K\subset E$ gives $\mathfrak D_{E/\mathbb Q}=(\omega)\mathfrak D_{E/K}$, where $\omega=\sqrt{-d}$. Since $\omega\mid d$, $y\mid N_1$, and $(N_1,d)=1$, the ideals $(y)$ and $(\omega)$ are coprime. Cancelling the coprime factor in $(y)\mid(\omega)\mathfrak D_{E/K}$ gives $(y)\mid\mathfrak D_{E/K}$. [Proof · The different of the imaginary quadratic base field](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean#l134-quadfielddifferent_eq_span_and_adjoin_c%E2%82%80) · [Lean source · Use the different of the cyclotomic subfield and cancel the coprime factor](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=313#L303)

**Apply the derivative criterion.** As a primitive $N_1$th root, $z$ generates $E/K$. The annihilating polynomial $F$ lies in $\mathcal O_K[X]$ and has derivative value $y$. The previous step shows that its principal ideal divides the relative different. The derivative criterion for an integral generator gives $\mathfrak D_{E/K}=(y)$ and $\mathcal O_E=\mathcal O_K[z]$. [Proof · Compare the derivative, conductor, and different](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean#l15-differentideal_eq_span_of_dvd) · [Lean source · Apply the derivative criterion](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=313#L308)

[Lean source](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=313#L299)

### L317 Parameters.relDifferentGen

Write $P_1=\Phi_{N_1}$ for the $N_1$th cyclotomic polynomial. Take $P_1'(\zeta_{\rm int})$ as the candidate generator. The computation of the relative different shows that it generates $\mathfrak D_{E/K}$. [Lean source · Evaluate the derivative at the root of unity](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=317#L315) · [Calculation of the relative different](#l299-parametersreldifferent_spec)

### L319 Parameters.relDifferentGen_dvd_N₁

Take $z$ to be the chosen primitive root. The relative different generator is defined as $y=\Phi_{N_1}'(z)$. The first part of the calculation gives $y\mid N_1$. [Lean source · Apply the calculation to the chosen primitive root](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=319#L315)

### L321 Parameters.relDifferentGen_ne_zero

We have $N_1$ nonzero and $y\mid N_1$, so $y$ is nonzero. Its image in the field is still nonzero. [Lean source · A divisor of a nonzero element is nonzero](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=322#L321)

### L324 Parameters.different_eq_span_relDifferentGen_mul

The different satisfies the product formula in the tower $\mathbb Q\subset K\subset E$. We have $\mathfrak D_{E/K}=(y)$, and the image of $\omega=\sqrt{-d}$ in $E$ generates the extension of $\mathfrak D_{K/\mathbb Q}$. Thus $\mathfrak D_{E/\mathbb Q}=(y\omega)$. [Lean source · The tower formula and multiplication of principal ideals](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=327#L324)

### L330 Parameters.cycloConductor_mem_different

From $y\mid N_1$ and $\omega\mid d$ we get $y\omega\mid N_1d$. The previous result identifies $\mathfrak D_{E/\mathbb Q}=(y\omega)$, so $N_1d$ belongs to the different. [Lean source · Multiply the two divisibilities](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=332#L329)

### L334 Parameters.exists_unit_mul_relDifferentGen_real

Let $z$ be the chosen primitive $N_1$th root and set $y=\Phi_{N_1}'(z)$. Factor the cyclotomic polynomial over the primitive roots and differentiate at $z$ to obtain

$$
y=\prod_{\substack{a\in(\mathbb Z/N_1\mathbb Z)^\times\\ a\ne1}}(z-z^a).
$$

Since $N_1$ is even, choose an odd representative of each class $a$. The field $E$ contains a primitive $5040$th root, so it contains an algebraic integer $\iota$ with $\iota^2=-1$ and $\bar\iota=-\iota$. Multiply each factor by the unit $u_a=\iota z^{-(a+1)/2}$. This unit satisfies $\bar u_a u_a=1$, and the product

$$
u_a(z-z^a)=\iota\left(z^{(1-a)/2}-z^{(a-1)/2}\right)
$$

is fixed by conjugation. Conjugation interchanges the terms in parentheses and negates $\iota$, so the two signs cancel. Taking $c=\prod_{a\ne1}u_a$ gives $\bar c c=1$. Now $cy$ is a product of elements fixed by conjugation, so $\overline{cy}=cy$. [Lemma · Construct an integral $\iota$ from a primitive root of unity](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l235-stablyunramexists_i_c%E2%82%80) · [Lean source · Adjust the phase of each cyclotomic factor](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=342#L334)

### L346 Parameters.ϖ

Choose the unit $c$ given above so that $cP_1'(\zeta_{\rm int})$ is fixed by complex conjugation. Set $\varpi_E=cP_1'(\zeta_{\rm int})\sqrt{-d}$. The unit preserves the ideal generated, and the purely imaginary quadratic root makes the resulting generator change sign under conjugation. [Lean source · Choose a unit giving a purely imaginary generator](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=347#L344) · [Existence of the unit](#l334-parametersexists_unit_mul_reldifferentgen_real)

### L350 Parameters.star_ϖ

By definition, $\varpi_E=c\,y\,\omega$, with $cy$ fixed by conjugation and $\bar\omega=-\omega$. Thus $\bar\varpi_E=(cy)(-\omega)=-\varpi_E$. [Lean source · Conjugate the chosen generator](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=350#L344)

### L353 Parameters.different_eq_span_varpi

The identity $\bar c c=1$ makes $c$ a unit, so $(cy\omega)=(y\omega)$. The tower formula gives $(y\omega)=\mathfrak D_{E/\mathbb Q}$, so $\varpi_E$ generates the same different. [Lean source · Multiplying by a unit preserves the principal ideal](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=354#L352)

### L358 Parameters.prod_varpi_eq_rootDiscr_pow

In a totally imaginary field the two conjugate embeddings at each infinite place have equal absolute values. Therefore

$$
\prod_{v}|\Phi_v(\varpi_E)|^2
=|N_{E/\mathbb Q}(\varpi_E)|
=N((\varpi_E))
=|\operatorname{disc}(E)|.
$$

In the last equality use $(\varpi_E)=\mathfrak D_{E/\mathbb Q}$. Since $[E:\mathbb Q]=2|\Phi|$, the right side also equals $\operatorname{rd}(E)^{2|\Phi|}$. Taking the nonnegative square roots gives $\prod_v|\Phi_v(\varpi_E)|=\operatorname{rd}(E)^{|\Phi|}$. [Proof · Pair the complex embeddings by conjugation](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FEmbeddings.lean#l14-prod_embeddings_eq_prod_pairs) · [Lean source · Take the norm of the different and the square root](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=362#L356)

### L364 Parameters.infinitePlace_apply_varpi

Every complex embedding commutes with conjugation. Thus $\bar c c=1$ gives $|\Phi_v(c)|=1$, and $\omega^2=-d$ gives $|\Phi_v(\omega)|=\sqrt d$. Multiplying the absolute values yields $|\Phi_v(\varpi_E)|=|\Phi_v(y)|\sqrt d$. [Lean source · Compute the two factors in the absolute value](/?file=src%2FNew%2FData%2FDifferent.lean&view=source&end=366#L364)
