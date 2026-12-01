# Frobenius and Weil data in the cyclotomic extension

Keep the notation $K=\mathbb Q(\sqrt{-d})$, $E=K(\zeta)$, with $\operatorname{ord}(\zeta)=N_1$. Let $\sigma_v$ be the automorphism over $K$ associated to the archimedean place $v$, and let $v\cdot w$ be the inverse image of the finite prime ideal $w$ under $\sigma_v$. The decomposition at a finite place is controlled by powers of Frobenius. The Weil data use the purely imaginary element $\sqrt{-d}$ and a generator of the relative different to adjust the finite scales. [Archimedean automorphisms and the different](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l299-parametersreldifferent_spec)

The construction of the splitting character uses the real sign condition on CM norms. [Existence of the splitting character](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharExists.lean#l19-nonempty_splittingchar) · [CM norms and their real signs](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FCMNorms.lean#l35-exists_eq_principalidele_mul_norm)

At a general idèle the splitting character is computed using the archimedean phase and the finite valuations. [Archimedean phase and finite factors of the splitting character](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean#l91-upsilon_eq_prod_mul_of_v_eq)

## Computing Frobenius

### L24 Parameters.galOfPlaceInt

The archimedean place $v$ determines an automorphism $\sigma_v$ of $E/K$. Restrict its action to $\mathcal O_E$ to get the ring homomorphism. [Lean source · The automorphism on the integers](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=24#L22)

### L26 Parameters.coe_galOfPlaceInt

A field automorphism preserves integrality and restricts to an automorphism of the ring of integers. Taking the latter value into the field recovers the original automorphism's value. [Lean source · Restriction to the ring of integers](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=26#L22)

### L28 Action of automorphisms on finite places

Pull back a finite prime ideal along the automorphism corresponding to the archimedean place $v$. Its inverse image is prime, and invertibility of the automorphism makes the inverse image of a nonzero ideal nonzero. This defines a finite place. [Lean source · Action by inverse image](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source#L28)

### L32 Parameters.mem_smul

By the definition of the pullback ideal, $x\in v\cdot w$ exactly when $\sigma_v(x)\in w$. [Lean source · Membership in the inverse image](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=32#L30)

### L36 Parameters.frobElem

Write $\chi=\chi_K(p)$. Pair the archimedean place labelled by $\chi p$ with the integer sign $\chi$. For a prime $p\nmid N_1d$, the sign on the quadratic field is $\chi$. After removing that complex-conjugation action, the remaining cyclotomic action is read from $\chi p$. [Lean source · The two Frobenius components](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=36#L34)

### L39 Parameters.isCoprime_N₀_of_not_dvd

Since $N_0\mid N_1$, a prime $p$ not dividing $N_1$ cannot divide $N_0$. By primality this gives coprimality of $p$ and $N_0$, also when viewed as integers. [Lean source · Divisibility of the two moduli](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=40#L38)

### L46 Parameters.frob_ext

Let $p\nmid N_1$ and $\phi:\mathcal O_E\to R$, with $R$ of characteristic $p$. Let $c$ be the identity or complex conjugation, encoded by $e=1$ or $e=-1$, respectively. Consider the identity

$$
\phi(\sigma_v x)=\phi(cx)^{p^n}\qquad(x\in\mathcal O_E).
$$

Both sides are ring homomorphisms and $\mathcal O_E=\mathbb Z[c_0,\zeta]$. It suffices to check $c_0=(1+\omega)/2$ and $\zeta$. On $\zeta$, the map $c$ gives $\zeta^e$, so the right-hand side is $\phi(\zeta^{e p^n})$. As $p$ is coprime to $N_1$, the place $u$ labelled by $e p^n$ has $\sigma_u(\zeta)=\zeta^{e p^n}$. The first condition is therefore $\phi(\sigma_v\zeta)=\phi(\sigma_u\zeta)$. [Lean source · Checking the two generators](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=51#L43) · [Lean source · The cyclotomic action on the first generator](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=56#L52)

The map $\sigma_v$ fixes $c_0$, and $2c(c_0)-1=e\omega$. Since $2\mid N_1$ and $p\nmid N_1$, the prime $p$ is odd. The Frobenius identity for the quadratic integer gives

$$
2\phi(c(c_0))^{p^n}-1=\chi_K(p)^n e\,\phi(\omega).
$$

The left side must equal $2\phi(c_0)-1=\phi(\omega)$. Since $2$ is invertible in $R$, the homomorphism identity on $c_0$ is equivalent to $\chi_K(p)^n e\,\phi(\omega)=\phi(\omega)$. Together with the identity on $\zeta$, this is equivalent to equality of the two maps on the entire ring of integers. [The place label and the action on the cyclotomic root](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l206-parametersgalofplace_placeofint_zeta) · [Iterated Frobenius on the quadratic integer](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l54-quadfieldeq_map_c₀_pow_iff) · [Lean source · The equation on the second generator](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=56#L52)

[Lean source](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=56#L46)

### L59 Parameters.frob_iff_eq_frobElem_pow

Assume also that $R$ is a domain and $p\nmid N_1d$. Then $\phi(\omega)^2=-d$ is nonzero, so cancel $\phi(\omega)$ in the second condition. As $p$ is odd and $\chi_K(p)$ and $e$ are signs $\pm1$, the condition is precisely $e=\chi_K(p)^n$.

In characteristic $p$, since $p\nmid N_1$, the derivative of $X^{N_1}-1$ is nonzero at its roots, so its cyclotomic factors have no common root. The element $\phi(\zeta)$ is a root of $\Phi_{N_1}$. If its order were a proper divisor of $N_1$, it would also be a root of one of the cyclotomic factors at a proper divisor, a contradiction. Thus its order remains $N_1$. The first generator condition says that the cyclotomic exponent of $v$ is $e p^n\bmod N_1$. Substituting $e=\chi_K(p)^n$ makes $v$ the $n$th power of the place labelled by $\chi_K(p)p$. Combining the two conditions gives

$$
(v,e)=\bigl(\operatorname{placeOfInt}(\chi_K(p)p),\,\chi_K(p)\bigr)^n.
$$

Conversely, the group identity gives both generator conditions. [Lean source · Preserving primitivity, canceling the quadratic generator, and identifying the group element](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=69#L58)

### L77 Parameters.smul_eq_iff_exists_frobElem_pow

Suppose $w$ lies over $p\nmid N_1d$ and let $\pi:\mathcal O_E\to k_w$ be reduction. If $\sigma_v^{-1}(w)=c^{-1}(w)$, then $\sigma_v c^{-1}$ preserves $w$ and induces an $\mathbb F_p$-automorphism of $k_w$. Every such automorphism is $x\mapsto x^{p^n}$. Applying it to $\pi(cx)$ gives $\pi(\sigma_v x)=\pi(cx)^{p^n}$. The preceding result makes $(v,e)$ a power of the Frobenius element.

Conversely, the Frobenius power identity gives the equality in the residue field. Injectivity of powers of Frobenius shows that $\sigma_v(x)$ belongs to $w$ if and only if $c(x)$ belongs to $w$. This identifies the two inverse image ideals. [Lean source · Inducing the residue action and recovering the kernels](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=84#L73)

### L88 Parameters.q_eq_pow

Write $f=[k_w:\mathbb F_p]$. Then $Nw=p^f$, and the $n$th power of Frobenius on the residue field is the identity exactly when $f$ divides $n$. In the preceding residue identity take $v=1$, $c=\mathrm{id}$. The identity action for the $n$th power is equivalent to the group element of Frobenius having identity $n$th power. Therefore $f$ is its order. [Order of finite-field Frobenius from the residue degree](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l31-finplaceexists_q_eq_pow) · [Lean source · Comparing the two identity-power conditions](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=91#L86)

### L94 Parameters.natCast_notMem_sq

If $p\in w^2$, the different criterion gives $w\mid\mathfrak D_{E/\mathbb Q}$. Since $N_1d\in\mathfrak D_{E/\mathbb Q}$, we get $N_1d\in w$. Reduction in residue characteristic $p$ then gives $p\mid N_1d$, a contradiction. [The different criterion for the squared prime ideal](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean#l47-dvd_differentideal_of_mem_sq) · [Lean source · The contradiction from $p\in w^2$](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=95#L93)

### L100 Parameters.intValuation_p

Since $p\in w$ and $p\notin w^2$, we have $\operatorname{ord}_w(p)=1$. The multiplicative valuation is $\exp(-\operatorname{ord}_w)$, hence takes the value $\exp(-1)$ on $p$. [Lean source · Computing the valuation from ideal powers](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=101#L97)

### L105 Parameters.exists_smul_eq_or_star

In the Galois extension $E/\mathbb Q$, the group acts transitively on places above $p$. Choose an automorphism whose inverse image action takes $w$ to $w'$. On $K$ it acts by the identity or complex conjugation. If it fixes $K$, it is some $\sigma_v$. In the second case composition with complex conjugation on $E$ fixes $K$, so $w'$ is the conjugate of some $v\cdot w$. [Lean source · Transitivity and the two possible restrictions](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=110#L103)

## Inert and completely split primes

### L112 Parameters.not_dvd_N₁_mul_d_of_inert

If $\chi_K(p)=-1$, then $p\ne d$ because $\chi_K(d)=0$. Also $p\nmid N_1$, since primes dividing $N_1$ have $\chi_K$ value $1$. Hence the prime $p$ does not divide $N_1d$. [Lean source · The character values exclude both factors](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=113#L112)

### L119 Parameters.smul_eq_iff_inert

For $\chi_K(p)=-1$ the Frobenius element is $(\operatorname{placeOfInt}(-p),-1)$. Fixing $w$ corresponds to second component $1$. Its powers have second component $1$ exactly at even exponents. Thus $v$ must be an even power of the first component, and every such power fixes the place. [Lean source · Fixing the place with second component $1$](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=120#L117)

### L124 Parameters.smul_eq_star_iff_inert

Taking $w$ to its conjugate corresponds to second component $-1$. Powers of the same Frobenius element have this component exactly at odd exponents, so $v$ is an odd power of $\operatorname{placeOfInt}(-p)$. [Lean source · The conjugate component in the decomposition condition](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=125#L122)

### L129 Parameters.q_eq_inert

The order of an element in a direct product is the least common multiple of the orders of its components. Here the second component $-1$ has order $2$. If the first component has order $o$, then $Nw=p^{\operatorname{lcm}(o,2)}$. [Lean source · The order in the direct product](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=130#L127)

### L137 Parameters.chiK_eq_one_of_modEq_one

If $p\equiv1\bmod N_1d$, then it is also $1$ modulo $d$. The character $\chi_K$ is modulo $d$ and takes value $1$ at residue class $1$. [Lean source · Reduction modulo $d$](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=137#L136)

### L139 Parameters.not_dvd_N₁_mul_d_of_modEq_one

If the prime $p\mid N_1d$, reducing $p\equiv1\bmod N_1d$ modulo $p$ would give $0\equiv1\bmod p$, a contradiction. [Lean source · Reducing modulo the assumed prime factor $p$](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=140#L139)

### L144 Parameters.frobElem_eq_one

Under $p\equiv1\bmod N_1d$, the second Frobenius component is $\chi_K(p)=1$. The first is the identity place corresponding to residue $1$ modulo $N_1$. Thus the element is the identity. [Lean source · Computing the two components](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=145#L143)

### L151 Parameters.smul_ne_star

If $v\cdot w=\bar w$, then $(v,-1)$ is a power of the Frobenius element. Frobenius is the identity, so every power has second component $1$, a contradiction. [Lean source · Powers of the identity have no conjugate component](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=152#L149)

### L154 Parameters.smul_eq_self_iff_eq_one

The place $w$ is fixed by $v$ exactly when $(v,1)$ is a power of Frobenius. Since Frobenius is the identity, this holds exactly when $v=1$. [Lean source · The stabilizer from the identity Frobenius](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=155#L154)

### L158 Parameters.q_eq_of_modEq_one

Frobenius is the identity and has order $1$. Substitute this order in $Nw=p^{\operatorname{ord}(\mathrm{Frob}_p)}$ to get $Nw=p$. [Lean source · The norm formula for Frobenius of order $1$](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=158#L157)

### L164 Parameters.star_mem_iff

Let $a\bar a=pc$ with $(p,c)=1$, and let $w$ lie over $p\equiv1\bmod N_1d$. Because $p\in w$ and $w$ is prime, at least one of $a,\bar a$ lies in $w$. If both did, their product would lie in $w^2$. But $c$ is a unit at $w$ and $p$ has valuation of order one, so $pc$ is outside $w^2$. Exactly one of the two factors thus belongs to $w$. [Lean source · Primality and the valuation of $p$](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=166#L162)

### L170 Parameters.intValuation_eq_of_mul_star

If $a\in w$, the preceding result gives $\bar a\notin w$, and hence $\operatorname{ord}_w(\bar a)=0$. We have $\operatorname{ord}_w(pc)=1+0=1$. Taking the valuation in $a\bar a=pc$ gives $\operatorname{ord}_w(a)=1$, with multiplicative value $\exp(-1)$. [Lean source · Valuation of the product](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=172#L168)

### L178 Parameters.nonempty_infinitePlace_equiv_finPlace

Choose any finite place $w_0$ above $p$. By transitivity every place over $p$ is $v\cdot w_0$ or $\overline{v\cdot w_0}$. The trivial stabilizer makes $v\mapsto v\cdot w_0$ injective. No $v$ carries $w_0$ to $\bar w_0$, so distinct $v$ give distinct conjugate pairs. In each pair exactly one place contains $a$, by the exclusive divisibility of $a,\bar a$. Send $v$ to that member. This bijects archimedean places with the finite places containing both $a$ and $p$. [Lean source · Selecting the place containing $a$ in each conjugate pair](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=183#L176)

## The finite idèle and self-duality

### L192 Parameters.valuation_map_relDifferentGen

Let $f$ be an injective endomorphism of the ring of integers and put $y=\Phi_{N_1}'(\zeta)$. Since $f$ fixes the integer coefficients, $f(y)=\Phi_{N_1}'(f(\zeta))$. Injectivity preserves the order of roots of unity, so $f(\zeta)$ is still a primitive $N_1$th root. The generator theorem for the relative different applies to both roots, giving $(f(y))=(y)$. Generators of the same principal ideal have the same valuation at every finite place. [The derivative at any primitive root generates the relative different](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l299-parametersreldifferent_spec) · [Lean source · Preserving primitivity and the principal ideal](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=196#L189)

### L200 Parameters.α

Let $A=\{w:c_0\in w\}$ and let $e_A$ be its idempotent indicator. In the finite adele ring $e_A$ and $1-e_A$ are complementary idempotents. Hence $x\mapsto e_Ax+(1-e_A)$ preserves multiplication and $1$. It sends the diagonal unit from the nonzero integer $y$ to a unit. Take its inverse to define the finite idèle $\alpha$. At $w\in A$ it has component $\alpha_w=y_w^{-1}$, and elsewhere it has component $1$. [Lean source · Patching the components with an idempotent](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=202#L198)

### L207 Parameters.inv_α_mem

Each component of $\alpha^{-1}$ is $y$ or $1$. Both are integral, so $\alpha^{-1}$ lies in $\widehat{\mathcal O}_E$. [Lean source · Integrality of the inverse at every place](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source#L207)

### L211 Parameters.v_alpha_mul_relDifferentGen

Because $c_0+\bar c_0=1$, no prime contains both $c_0,\bar c_0$. At a place $w$ containing $c_0$, the component of $\alpha$ is $y^{-1}$ and that of $\bar\alpha$ is $1$. The component of $\alpha\bar\alpha y$ is therefore $1$. At a place $w$ containing $\bar c_0$, the component is $y/\bar y$, which has unit valuation by the conjugation invariance of the principal ideal.

Suppose $w$ contains neither element. If $y\in w$, then $y\mid N_1$ gives $N_1\in w$. The residue characteristic $p$ then divides $N_1$ and hence $(d+1)/4$. This implies $c_0\bar c_0=(d+1)/4\in w$, so primality puts one of the factors in $w$, a contradiction. Thus $y$ is a local unit in this case as well. At every $w$ the component of $\alpha\bar\alpha y$ is a unit. [The relative different generator divides the cyclotomic modulus](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l319-parametersreldifferentgen_dvd_n%E2%82%81) · [Lean source · The two conjugate supports and the remaining places](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=217#L209)

### L219 Parameters.N₁_mul_α_mem

The component of $N_1\alpha$ is $N_1/y$ at $w\in A$ and $N_1$ elsewhere. Since $y\mid N_1$, both values are integral in the respective completions, so $N_1\alpha\in\widehat{\mathcal O}_E$. [Lean source · Applying divisibility of the different generator to every component](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=220#L219)

### L225 Parameters.instWeilDataE

Let $\omega=\sqrt{-d}$, $y=\Phi_{N_1}'(\zeta)$, and $j=-1/\omega$, with the finite idèle $\alpha$ above. The Weil data require $j$ to be purely imaginary with positive imaginary part under the chosen embeddings, $(1-j^{-1})/2$ to be integral, and the integral lattice to be self-dual for the finite additive character. They also require a splitting character with its prescribed values at the conjugation-fixed places. [Conditions on the Weil data](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean#l30-weildata)

**Archimedean conditions and finite valuations.** Since $\bar\omega=-\omega$, we have $\bar j=-j$. Each chosen embedding restricts to the given embedding of $K$, so $\Phi_v(j)=i/\sqrt d$ has positive imaginary part. Also $j^{-1}=-\omega$, giving the integer $(1-j^{-1})/2=c_0$. At the finite places $\alpha\bar\alpha y$ has unit components, so the valuation of $j\alpha\bar\alpha$ equals that of $(y\omega)^{-1}$. Since $\mathfrak D_{E/\mathbb Q}=(y\omega)$, this value is $\exp(\operatorname{ord}_w\mathfrak D_{E/\mathbb Q})$, precisely the self-duality condition. [Lean source · The purely imaginary element and the different](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=243#L238)

**The splitting character.** The existence theorem requires every root of unity $\xi\in E$ to be $\delta/\bar\delta$ for a unit $\delta\in\mathcal O_E^\times$ with $N_{E/K}(\delta)=1$. Set $m=N_1/4$ and $i_0=\zeta^m$, a primitive fourth root of unity. Let $u=i_0(\zeta-1)$. The cyclotomic norm formulas give $N_{E/K}(\zeta)=1$ and $N_{E/K}(\zeta-1)=\Phi_{N_1}(1)=1$. The latter uses that $N_1$ is divisible by both $2,3$ and hence is no prime power. Thus $N_{E/K}(u)=1$ and the integral element is a unit. [Lean source · Evaluating the cyclotomic polynomial at $1$](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=234#L222)

Using $\bar i_0=-i_0$ and $\bar\zeta=\zeta^{-1}$ yields

$$
\bar u=(-i_0)(\zeta^{-1}-1)=\zeta^{-1}u.
$$

Every root of unity in $E$ is a power $\zeta^k$. Take $\delta=u^k$ to obtain $\delta/\bar\delta=\zeta^k$ and $N_{E/K}(\delta)=1$. The norm condition says that the product of the chosen complex embeddings is $1$. Thus the splitting character existence theorem applies. Finally the CM norm theorem gives character value $-1$ on uniformizers at every $w=\bar w$, completing the Weil data for $E$. [All roots of unity are powers of the cyclotomic root](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l239-parametersexists_zeta_pow_eq) · [A splitting character from ratios of units](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharExists.lean#l19-nonempty_splittingchar) · [Character values at conjugation-fixed places](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FCMNorms.lean#l35-exists_eq_principalidele_mul_norm) · [Lean source · Checking the root-of-unity condition with $u^k$](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=243#L233)

[Lean source](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=243#L225)
