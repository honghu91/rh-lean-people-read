# A criterion for CM fields and base change at finite places

### L20 isCMField_of_forall_exists_conj

Suppose the number field $L$ extends the totally imaginary field $E$, and for each $x\in L$ there is $y\in L$ with $\phi(y)=\overline{\phi(x)}$ for every complex embedding $\phi$. Then $L$ is totally imaginary as well. Let $K$ be its maximal real subfield. The identity $\phi(xy)=|\phi(x)|^2$ gives $xy\in K$. The associated infinite absolute value satisfies $v(xy)=v(x)^2$. If two infinite places agree on restriction to $K$, the identity and nonnegativity make their values agree at every $x$, so restriction on places is injective. It is also surjective, so both fields have the same number of infinite places. Each place of $L$ has multiplicity two and each place of $K$ multiplicity one. Hence $[L:\mathbb Q]=2[K:\mathbb Q]$. The tower formula gives $[L:K]=2$, so $L$ is a CM field. [Lean source · Counting infinite places in the real subfield](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=27#L20)

### L31 Number field structure of the root field

Irreducibility gives $P\ne0$ and makes $E[X]/(P)$ a field. The quotient has a finite power basis, so it is a finite extension of the number field $E$ and is itself a number field. [Lean source · Finite power basis of the quotient](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=32#L31)

### L37 adjoinRoot_cm_presentation

Let $P$ be monic and irreducible over the CM field $E$, such that after each complex embedding every root $r$ satisfies $r\bar r=\nu\in\mathbb Q$. Put $L=E[X]/(P)$, let $\theta$ be the class of $X$, and let $j$ be the embedding of $E$ into its finite adeles. For each $\phi:L\to\mathbb C$, the element $r=\phi(\theta)$ is a root of the image of $P$ under $\phi|_E$. If $r\ne0$, then $\nu/r=\bar r$. For $r=0$ we have $\nu=0$, and the identity still holds with division by zero defined to be zero. For any $q\in E[X]$, conjugate the coefficients and evaluate at $\nu/\theta$. Under every $\phi$ the resulting element is the conjugate of $\phi(q(\theta))$. Apply the CM-field criterion. Complex embeddings now preserve conjugation and are injective, giving $\theta\bar\theta=\nu$. [CM criterion from a common conjugate](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean#l20-iscmfield_of_forall_exists_conj)
 
The power basis for $P$ remains a power basis over the finite adeles, so evaluation at $\theta$ is surjective. Let $M$ be its monic relation polynomial, so evaluation is zero exactly for multiples of $M$. For polynomials in $E[X]$, expanding the evaluation shows that taking the class in $L$ and embedding into the finite adeles agrees with mapping the coefficients and then evaluating. Thus $P.map\,j$ vanishes at $\theta$, so $M$ divides it. Both are monic and have degree equal to the power-basis length, hence $M=P.map\,j$. If $c$ represents $\bar\theta$, then $c.map\,j$ evaluates to $\bar\theta$ at $\theta$. For $q$ with finite adelic coefficients, argue by addition and monomials. Compatibility of conjugation with coefficient maps shows that conjugating the coefficients and substituting $c.map\,j$ before evaluation gives $\overline{\varepsilon(q)}$, where $\varepsilon$ is the given evaluation map. [Base change of a basis to the finite adeles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean#l145-adelebasis) · [Adele maps preserve conjugation](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean#l104-adelemap_star) · [Lean source · Presenting the finite adeles of the root field](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=52#L37)

### L60 IsStep

IsStep specifies a prime-degree base change step. It requires $E$ to be stably unramified and $E'$ to be a CM number field with $E'/E$ Galois of prime degree. The character $\mu$ has open kernel, and $\mu$ is trivial on principal ideles. For every finite idele $z$, the equality $\mu(z\bar z)=1$ holds exactly when $z$ is a principal idele times the norm of a finite idele from $E'$. There must also be an integer of $E'$ of trace one. [Lean source · Conditions on a base change step](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=66#L60)

### L70 CMOver

CMOver adds compatibility to the CM type on $L$. A complex embedding $\sigma$ is the chosen representative at its infinite place exactly when its restriction to $K$ is the chosen representative at the place below. [Lean source · Compatibility of CM types](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=72#L70)

### L75 normKer

Lift the finite adele norm to a homomorphism of unit groups and compose with $\mu$. The group normKer is its kernel, consisting of the finite ideles of $E'$ whose norm is sent by $\mu$ to $1$. [Lean source · Kernel of the norm followed by the character](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source#L75)

### L79 IsMatched

IsMatched requires $\mu$ to take value one on the embedded local multiplicative group at $w$. For every finite place $u$ above $w$, it also requires $q_u=q_w$ and requires every nonidentity element of $\operatorname{Gal}(E'/E)$ to move $u$. [Lean source · Conditions on a matched finite place](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=80#L79)

### L86 below_comap

Pulling $u$ back along $\sigma$ and then restricting to $E$ is the same as pulling it back along $\sigma\circ\operatorname{algebraMap}$. Since $\sigma$ fixes $E$, the composite is the original embedding. [Lean source · Restrictions of Galois translates of places](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=87#L86)

### L90 bijective_pow_gal

The Galois group has order the prime $d=[E':E]$. The order of the nonidentity element $\sigma$ divides $d$ and so equals $d$. Equality of two powers makes their exponents congruent modulo $d$. For exponents in $0,\ldots,d-1$ this implies equality. The powers define an injection between finite sets of equal cardinality, hence a bijection. [Lean source · The Galois group is enumerated by powers](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=93#L90)

### L97 baseChangeGf

Apply the finite adele map from $E$ to $E'$ entrywise. It commutes with conjugation and therefore preserves conjugate transpose and the unitary relation. This gives the group homomorphism baseChangeGf. [Adele maps preserve conjugation](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean#l104-adelemap_star) · [Lean source · Adelic base change of unitary matrices](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=98#L97)

### L101 galoisGf

Apply the finite adele ring map induced by $\sigma$ entrywise. Since it commutes with conjugation, it defines a unitary group endomorphism on the finite adeles. [Lean source · Entrywise Galois action on the adelic unitary group](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source#L101)

### L111 placesAbove

The set placesAbove first adjoins the conjugates of the finite places in $S$, then takes the inverse image under restriction of finite places of $E'$ to the base field. [Lean source · Finite places above the conjugation closure](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source#L111)

### L114 atPlace_galoisGf

Use $h$ to identify $v$ with the pullback of the finite place $u$ along $\sigma$. The component of the finite adele action of $\sigma$ at $u$ is by definition the local map from that pullback place. Evaluating the matrix entrywise gives the identity. [Lean source · Evaluating a Galois translate locally](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=115#L114)

### L119 IsMatchingPairAbove

Specialize IsMatchingPair to the conjugation-compatible adele map induced by $\sigma$, the degree $[E':E]$, the indicator idempotent of the places above, the kernel of $\mu\circ\operatorname{Nm}$, and the base change homomorphism baseChangeGf. [Definition of a matching pair](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FOrbitClassSum.lean#l39-ismatchingpair) · [Lean source · Matching above the selected places](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=120#L119)

### L122 continuous_baseChangeGf

The inclusion of finite adeles is continuous. Its entrywise action on matrices is therefore continuous and restricts to the unitary group. This is the continuity of baseChangeGf. [Lean source · Continuity of finite adelic base change](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source#L122)

### L124 atPlace_baseChangeGf

Base change of $g$ followed by evaluation at $u$ applies the local field map to each entry of the component at $u|_E$, by definition. [Lean source · Evaluating base change at a finite place](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=125#L124)

### L127 atPlace_sub_one_apply

Evaluation at $w$ preserves subtraction and the identity matrix entrywise, since local evaluation preserves zero and one. Taking entry $(i,j)$ gives the equality. [Lean source · Evaluation of the difference from the identity](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source#L127)

### L131 star_mem_placesAbove

Restriction of finite places commutes with complex conjugation. The set $S\cup\bar S$ is invariant under this involution, so its inverse image is also invariant. This gives the equivalence. [Lean source · Stability of the set of places above under conjugation](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=132#L131)

### L135 locMap_mem_Kw

Membership in the integral general linear group requires integral entries for the matrix and its inverse. The local field map commutes with inversion, and its pullback valuation is equivalent to the valuation on the source. Entrywise integrality is therefore equivalent before and after the map. [Membership criterion for the integral general linear group](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l147-mem_intgl) · [Lean source · Local base change preserves and reflects the maximal compact condition](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=136#L135)

### L138 baseChangeGf_mem_Kf

An adelic unitary matrix belongs to $K_f$ exactly when its entries are integral finite adeles. Base change applies the inclusion of finite adeles entrywise. This preserves and reflects integrality, giving the equivalence. [Lean source · Base change and the adelic maximal compact subgroup](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=139#L138)

### L141 baseChangeGf_mem_supportedOn

If $u$ lies outside $\mathrm{placesAbove}(E',S)$, then $u|_E$ and its conjugate are outside $S$. The component of $g$ at $u|_E$ is the identity matrix. The local evaluation formula for base change maps it to the identity at $u$, giving the support condition. [Lean source · Support after base change](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=142#L141)

### L144 idem_smul_eq_iff_mem_trivialOn

Expand the equality at each finite place and matrix entry. On $S$ the component of $\mathrm{idem}(S)$ is $1$, so the local matrix must be the identity. Off $S$ it is $0$ and the equality is automatic. Together these entrywise conditions say $g\in\mathrm{trivialOn}(n,S)$. [Lean source · Idempotent criterion for local triviality](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=146#L144)

### L148 trivialOn_le_localLevel

Every element of $\mathrm{trivialOn}(n,S)$ has component $1$ at every $w\in S$. Since $1$ belongs to each local level subgroup $K_w$, the element belongs to $\mathrm{localLevel}(n,S,K)$. [Lean source · Local triviality implies membership in the level](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source#L148)

### L150 adeleMap_idem_placesAbove

Pullback of finite places along $\sigma\in\operatorname{Gal}(E'/E)$ preserves the place below and thus preserves membership in placesAbove. Evaluating the idempotent componentwise gives either $0$ or $1$. The local ring maps preserve both values, so the idempotent is fixed. [Lean source · The idempotent of places above is Galois-fixed](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=151#L150)

### L154 IsStep.isClopen_normKer

The subgroup $\mathrm{normKer}$ is the preimage of $\ker\mu$ under the continuous norm on finite ideles. The step hypothesis makes $\ker\mu$ open, so the preimage is an open subgroup and is therefore also closed. [Lean source · The norm kernel is open and closed](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=155#L154)

### L158 IsStep.exists_gal_ne_one

The extension has prime degree, which exceeds $1$. Since the Galois group has cardinality equal to that degree, there is an element distinct from the identity. [Lean source · Existence of a nonidentity Galois element](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=159#L158)

### L161 adeleMap_pow_finrank_eq_one

Set $d=[E':E]$, the order of the Galois group. The induced finite adele map respects powers. The equality $\sigma^d=1$ thus induces the identity finite adele map. [Lean source · The adele action has period dividing the extension degree](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean&view=source&end=162#L161)
