# Tame inertia exponents and label polynomials

### L15 exists_resField_hom

Let the ring homomorphism $g$ kill the prime ideal of the finite place. Then $g$ agrees on elements of the same residue class and factors uniquely through the surjection to the residue field. This is the required residue field homomorphism. [Lean source · proof](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTameExponent.lean&view=source&end=17#L15)

### L21 IsTameExponent

Let $A$ lie over the finite place $w$, let $s$ lie in inertia at $A$, and let $Q=q_w^f$ with $f>0$. Take a uniformizer $\pi$ from the base field at $A$ and choose $z^{Q-1}=\pi$. The ratio $s(z)/z$ is a $(Q-1)$th root of unity. The exponent $a$ is a tame exponent if the faithful character $T$ sends the residue of the ratio to $\exp(2\pi ia/(Q-1))$. The residue map must kill the prime at the chosen place and extend the base residue map. [Lean source · definition](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTameExponent.lean&view=source&end=23#L19)

### L30 IsLabelledAt

For each inertia element $s$ with tame exponent $a$, take the roots $x$ of the label polynomial in the coefficient field. The associated $\ell$-adic values are $\iota_\ell(T(x)^a)$. Form the monic polynomial with these roots counted with multiplicities, and require the stated property $P$ for $s$ and this polynomial. [Lean source · definition](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTameExponent.lean&view=source&end=31#L28)

### L36 IsTameExponent.pow_apply_charName

Let $u$ be a local unit with local Artin class represented by $s$, and suppose $s$ has tame exponent $a$. Put $Q=q_w^f$ and $m=(Q-1)/(q_w-1)$. From $z^{Q-1}=\pi$, the element $z^m$ is a $(q_w-1)$th root of $\pi$. Its inertia ratio is $(s(z)/z)^m$. The local Artin tame symbol formula identifies its residue with that of $u$. [The local Artin tame symbol formula](/proof/notes?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean#l192-isplaceoverlocalartin_tame_symbol)

Write $x_\chi$ for the unit naming $\chi$. By the tame exponent condition, $T$ sends the residue of $s(z)/z$ to the $a$th power of the standard root of unity. The power formula for named characters therefore makes $\theta_{x_\chi,q_w}$ on the $m$th power of that residue equal to $T(x_\chi)^a$. The named character restricts to $\chi$ on the base residue field, so $T(x_\chi)^a=\chi(\bar u)$. [Power formula for named characters](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean#l36-thetachar_apply_pow) · [Lean source · tame symbol and character naming](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTameExponent.lean&view=source&end=45#L33)

### L49 IsLabel.root_pow_eq_one

The monic minimal polynomial of $x$ divides the label polynomial, so its degree $d$ satisfies $1\le d\le r$. The label has nonzero constant coefficient, so $x\ne0$. The Frobenius period gives $x^{q_w^d}=x$ and hence $x^{q_w^d-1}=1$. Since $d\mid r!$, also $q_w^d-1\mid q_w^{r!}-1$, giving the second root-of-unity assertion. [Frobenius period of a root](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean#l76-root_pow_card_pow_eq_self_iff) · [Lean source · proof](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTameExponent.lean&view=source&end=55#L47)

### L60 exists_isTameExponent

Put $N=q_w^{f!}-1>0$. The integer $N$ is prime to the residue characteristic. By the tame generator theorem, choose a uniformizer $\pi$ and an $N$th root $z$ for which the inertia generator $s_0$ has ratio $s_0(z)/z$ of exact order $N$. Reduction preserves the order because $N$ is prime to the residue characteristic. The faithful character $T$ then preserves the order as well. Choose an exponent $j$ coprime to $N$ such that the $j$th power of the residue maps under $T$ to the standard primitive $N$th root of unity. Thus $s_0^j$ has tame exponent $1$. [The tame generator theorem](/proof/notes?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean#l234-isplaceoverexists_tamegenerator)

For any inertia element $s$, the $N$th power of $s(z)/z$ is $1$. Its residue therefore maps under $T$ to an $a$th power of the standard root, giving the tame exponent. If $s=s_0$, the image has order $N$, so $a$ is coprime to $N$. [Lean source · construction and preservation of order](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTameExponent.lean&view=source&end=79#L57)
