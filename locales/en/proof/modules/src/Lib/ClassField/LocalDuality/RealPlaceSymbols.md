# Local invariants, counts of cocycles, and real places

### L28 IsLocalGalois.mem_zmultiples_of_resH2_eq_zero

First take the prime-index case. Suppose $p=[\Gamma:V]$ is prime and $V$ is normal. The quotient is cyclic, so take a continuous character $\psi$ with $\ker\psi=V$. By `cyclicClass_spec`, the classes split by $V$ are exactly $(\psi,y)$ for $y\in k^\times$. By `cyclicClass_eq_zero_iff_norm`, this symbol vanishes on the norm group $N$ from $K=\Omega^V$. Put $c=|\mathcal O_k/p\mathcal O_k|$ and $q(Y)=|\operatorname{coker}(p:Y\to Y)|/|\ker(p:Y\to Y)|$, using additive notation on the multiplicative groups. By `cokerKerIndex_local_units` and the integral quotient count in `IsLocalGalois.of_finite`,
$$
q(k^\times)=pc,\qquad q(K^\times)=pc^p.
$$
The theorem `tate_index_formula_norm` gives $[k^\times:N]^{p-1}q(K^\times)=q(k^\times)^p$. Since $c>0$ and $p-1>0$, this yields $[k^\times:N]=p$. The class $\beta$ is nonzero because otherwise $1$ would kill $\beta$, although $p$ cannot divide $1$. The element representing $\beta$ therefore gives a nonidentity class in $k^\times/N$, generating this group of prime order. Taking powers and applying the symbol shows that $x$ is an integer multiple of $\beta$.

In general take $S=\mathbb Z\beta$ and apply `mem_of_prime_step` to $x$. For one step, suppose $V\le W\le U\le\Gamma$, with $W$ normal of prime index in $U$, and suppose $x-s$ vanishes on $W$ for some $s\in S$. Set $d=[W:V]$ and $\beta'=d\,\operatorname{res}_U\beta$. Since $\beta$ vanishes on $V$, `index_smul_eq_zero_of_resH2` makes $\beta'$ vanish on $W$. If $n\beta'=0$, the same lemma applied to $U$ gives $nd[\Gamma:U]\beta=0$. Thus $[\Gamma:V]=[\Gamma:U][U:W]d$ divides $nd[\Gamma:U]$. Canceling the positive factors gives $[U:W]\mid n$. By the finite extension theorem, $\Omega^U$ again has an `IsLocalGalois` structure. Apply the prime-index case over this field to get $\operatorname{res}_U(x-s)=j\beta'$. Put $s'=s+jd\beta$. This gives $s'\in S$ with $x-s'$ vanishing on $U$, completing the prime step and proving $x\in S$. [Lean source](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=50#L28)

### L55 IsLocalGalois.isClassOfInv_classOfInv

Take a uniformizer $\pi$ of order $1$ and an arithmetic Frobenius $\phi_0$. By `existsUnique_unramified_char`, each $r\in\mathbb Q/\mathbb Z$ gives a unique unramified $\chi_r$ with $\chi_r(\phi_0)=r$. Uniqueness makes $r\mapsto\chi_r$ additive. Take $c(r)=(\chi_r,\pi)$ as the candidate map.

First prove a divisibility condition. For an unramified character $\chi$, if $(\chi,w)=0$, then by `cyclicClass_spec` the element $w$ is the norm of some $y$ in the fixed field of $\ker\chi$. Because inertia lies in $\ker\chi$, `exists_ordRat_eq_intCast` gives an integer $j$ as the normalized order of $y$. The conjugate factors of the norm have the same order because $\Gamma$ preserves the valuation. Thus $\operatorname{ord}_k(w)=[\Gamma:\ker\chi]\,j$. In particular if $c(r)=0$, then $\operatorname{ord}(\pi)=1$ gives $[\Gamma:\ker\chi_r]\mid1$. Hence $\chi_r=0$ and $r=0$, proving injectivity of $c$.

Now suppose $\operatorname{ord}_k(w)=n$. Both $(\chi,\pi)$ and $(\chi,w)$ split on $\ker\chi$. If a natural multiple of $(\chi,\pi)$ vanishes, the divisibility just proved makes the multiplier divisible by $[\Gamma:\ker\chi]$. By `mem_zmultiples_of_resH2_eq_zero`, we have $(\chi,w)=j(\chi,\pi)$. Apply the divisibility result to $\pi^j/w$ of order $j-n$ and zero symbol. This gives $[\Gamma:\ker\chi]\mid (j-n)$. The index kills every class split by $\ker\chi$, so $j(\chi,\pi)=n(\chi,\pi)$. For any arithmetic Frobenius $\phi$, the element $\phi^{-1}\phi_0$ is inertial, giving $\chi(\phi)=\chi(\phi_0)$. Uniqueness gives $\chi=\chi_{\chi(\phi)}$, hence $(\chi,w)=n c(\chi(\phi))$. The candidate has the required properties, so `classOfInv` does by its choice specification. [Lean source](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=72#L55)

### L77 IsLocalGalois.pairMapH2_classOfInv

Choose arithmetic Frobenius elements $s,t$ on the two sides. Take an unramified character $\chi$ on $\Gamma$ with $\chi(s)=r$. Since $w$ has order $1$, `isClassOfInv_classOfInv` gives $c_k(r)=(\chi,w)$. Applying $(\phi,j)$ to the cocycle gives $(\chi\circ\phi,j(w))$, since $j$ is equivariant and preserves integer powers. Inertia maps to inertia under $\phi$, so $\chi\circ\phi$ is unramified. By `IsFrob.map`, $\phi(t)$ is a $q'$-Frobenius at $A$. The element $s^f$ is also one since $q'=q^f$. Their quotient lies in inertia, so $(\chi\circ\phi)(t)=\chi(s^f)=fr$. Also $j(w)$ has order $e$ in $k'$. The invariant formula therefore gives $e\,c_{k'}(fr)=c_{k'}(efr)$. [Lean source](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=88#L77)

### L93 resH2_classOfInv

By `IsLocalGalois.of_finite` the extension $\Omega^V/k$ has $e,f$ with $ef=[\Gamma:V]$, raises residue field size to the power $f$, and multiplies normalized orders by $e$. Take a base uniformizer of order $1$ and apply `pairMapH2_classOfInv` along $V\hookrightarrow\Gamma$ and the identity on $\Omega$ to get the restriction formula. [Lean source](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=96#L93)

### L98 IsLocalGalois.resH2_classOfInv_eq_zero

By `resH2_classOfInv` the restriction is $c_{\Omega^V}([\Gamma:V]r)$. The hypothesis makes its argument zero. Since $c_{\Omega^V}$ is additive, the restriction vanishes. [Lean source](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=99#L98)

### L106 IsLocalGalois.classOfInv_bijective

Injectivity is `isClassOfInv_classOfInv`. For surjectivity, take a continuous 2-cocycle $a$. By local constancy on the compact group, `exists_openNormalSubgroup_apply_eq`, there is an open normal subgroup $W$ with $a(g,h)=a(g,1)$ for $h\in W$. The cocycle identity gives $a(g,1)=g\,a(1,1)$ in additive coefficient notation. On restriction to $W$ this is the coboundary of the constant 1-cochain $a(1,1)$. Put $d=[\Gamma:W]$ and $r=1/d+\mathbb Z$. The restriction formula makes $c_k(r)$ split on $W$. By injectivity of $c_k$, any natural number killing $c_k(r)$ is divisible by $d$. Apply `mem_zmultiples_of_resH2_eq_zero` to obtain $[a]=j\,c_k(r)=c_k(jr)$. [Lean source](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=111#L106)

### L115 IsLocalGalois.exists_resH2_classOfInv_eq

Let $d=[\Gamma:V]>0$. Multiplication by $d$ on $\mathbb Q/\mathbb Z$ is surjective, as is `classOfInv` for $\Omega^V$. Thus given $y$ choose $r$ with $c_{\Omega^V}(dr)=y$. By `resH2_classOfInv` this is the restriction of $c_k(r)$ from the base. [Lean source](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=117#L115)

### L125 IsLocalGalois.card_kummer_cocycles

Hilbert 90 gives the short exact sequence $1\to k^\times\to\Omega^\times\to Z^1(\Gamma,\Omega^\times)\to1$, with the last map given by coboundaries. For a positive multiplication exponent, `cokerKerIndex_mul_of_exact` makes the ratio of cokernel to kernel cardinalities for multiplication by $n$ multiplicative across the sequence. On the base field `cokerKerIndex_local_units` gives $n|\mathcal O_k/n\mathcal O_k|$. Algebraic closedness gives surjectivity of the $n$th power map on $\Omega^\times$ with kernel consisting of $n$ roots of unity. Surjectivity passes to $Z^1$. If $c$ is the `Nat.card` of its $n$-torsion, this gives
$$
\frac1n=n|\mathcal O_k/n\mathcal O_k|\cdot\frac1c.
$$
The left side is nonzero, so $c>0$ and the group is finite. Clearing denominators gives $c=n^2|\mathcal O_k/n\mathcal O_k|$. [Lean source](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=136#L125)

### L141 IsLocalGalois.finite_Z1_local

Put $N=|M|>0$. The Cartier dual $\operatorname{Hom}(M,\Omega^\times)$ is finite since all its homomorphisms take values in $\mu_N$. Its action is continuous, so `exists_openNormalSubgroup_apply_eq` gives an open normal subgroup $U$ fixing the dual pointwise. Every $f:M\to\Omega^\times$ is therefore equivariant on $U$. Given $z\in Z^1(\Gamma,M)$, the cocycle $f\circ z|_U\in Z^1(U,\Omega^\times)$ is killed by $N$ and has finitely many possibilities by `card_kummer_cocycles`. Record those restrictions for all $f$ and the values of $z$ on representatives of the finite quotient $\Gamma/U$. There are finitely many records. If two cocycles have equal records, then `CommGroup.forall_apply_eq_apply_iff` gives equality on $U$ because the characters separate points of $M$. They agree on the representatives as well. Each group element is a representative times some $u\in U$ on the right, so the cocycle relation gives equality everywhere. Thus the records give an injection into a finite set. [Lean source](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=149#L141)

### L155 IsLocalArtin.exists_frob_of_isUniformiser

Choose arithmetic Frobenius $\phi$ and let $H$ be the image of inertia in the topological abelianization. Inertia is compact, so $H$ is closed. For any character $\chi$ killing $H$, the invariant formula gives $(\chi,\pi)=c_k(\chi(\phi))$ since the uniformizer has order $1$. The Artin formula gives $c_k(\chi(F\pi))=-(\chi,\pi)$. Injectivity of $c_k$ implies $\chi(F\pi)=-\chi(\phi)$. Hence $[\phi^{-1}]/F\pi$ vanishes under every such character. By `mem_of_forall_abelianLift` it is the class of some inertia element $i$. Thus $F\pi=[(i\phi)^{-1}]$ and $i\phi$ is still arithmetic Frobenius. [Lean source](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=162#L155)

### L173 char_eq_zero_of_cyclicClass_eq_zero

For any $g$, put $r=\chi(g)$ and $d=[\Gamma:\ker\chi]$. Since $g^d\in\ker\chi$, we have $dr=0$. By `resH2_classOfInv_eq_zero`, the class $c_k(r)$ dies on $\ker\chi$. By `cyclicClass_spec` it equals some $(\chi,w)$ with $w\in k^\times$. The hypothesis makes that class zero and injectivity of $c_k$ gives $r=0$. [Lean source](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=176#L173)

### L181 DiscreteModule.HoldsCorestrictions.pairingAnnihilator_le

Let $z$ be a cocycle on the full group orthogonal to $Y$. First show its restriction $z'$ to $U$ is orthogonal to $Y'$. For $y\in Y'$, use `HoldsCorestrictions` to choose a cocycle $F$ in the coset function module with Shapiro image $y$ and with sum cocycle in $Y$. Cup $z$ with $F$ via $b$ to get a class $\beta$ with coefficients in the coset function module. Evaluation at the identity coset gives $\operatorname{Shapiro}(\beta)=z'\cup y$. Summation gives $z\cup\sum F=0$, since $b$ is additive and equivariant and $z$ annihilates $Y$.

By `exists_resH2_classOfInv_eq` choose a base invariant $r$ such that $c_k(r)$ restricts to $\operatorname{Shapiro}(\beta)$. By `mapH2_sum_eq_index_smul` the class obtained by summing $\beta$ is $c_k([\,\Gamma:U\,]r)$. This is zero. Injectivity of $c_k$ gives $[\,\Gamma:U\,]r=0$, and restriction gives $z'\cup y=0$. Hence $z'\in X'$. By the corestriction condition for $X$, choose a Shapiro lift $G$ of $z'$ whose sum lies in $X$. The difference between $G$ and the constant-function lift of $z$ has zero Shapiro image in the identity coset, so `shapiro_H1` makes it a coboundary. Summing gives $[\Gamma:U]z$ as $\sum G$ minus a coboundary and thus in $X$. Multiply by the given integer $i$, using $i[\Gamma:U]m=m$ pointwise, to obtain $z\in X$. [Lean source](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=194#L181)

### L202 card_mul_card_le_of_orthogonal

Write $O$ for the base integer ring and $M^\vee=\operatorname{Hom}(M,\Omega^\times)$, take a prime $\ell$, and assume $|O/\ell O|=\ell^d$. Suppose the finite module $M$ is killed by $\ell^r$ and fixed pointwise by a subgroup $Q$, and every group element $g$ has some power $g^{\ell^i}$ in $Q$. Use `DiscreteModule.devissage_induction`, first treating trivial modules killed by $\ell$, then showing the bound passes through short exact sequences. The cocycle groups are finite by `finite_Z1_local`.

In the trivial case choose an $\mathbb F_\ell$ basis of $M$. Values of a dual cocycle on those basis vectors are $\Omega^\times$-valued cocycles killed by $\ell$, and those coordinates determine the cocycle. By `card_kummer_cocycles` and $|O/\ell O|=\ell^d$, each coordinate has $\ell^{2+d}$ possibilities, giving $|Z^1(\Gamma,M^\vee)|\le |M|^{2+d}$. Suppose $y\in Z^1(\Gamma,M)$ is annihilated by every dual cocycle. For each linear functional $j:M\to\mathbb F_\ell$, the composite $j\circ y$ is an additive character. For any $x\in k^\times$ take an $\ell$th root $a$, and pull the Kummer cocycle $g(a)/a$ back through $j$ to a dual cocycle. Its cup product is $-(j\circ y,x)$ by `kummer_cup_eq_neg_cyclicClass`, using $\mathbb F_\ell\hookrightarrow\mathbb Q/\mathbb Z$ for the character. It vanishes, so L173 gives $j\circ y=0$. Functionals separate the points of $M$, hence $y=0$. By `card_pairingAnnihilator_mul_card` and $\operatorname{Br}(k)\simeq\mathbb Q/\mathbb Z$, the cardinality of the annihilator of $W$ times that of $W$ equals the size of the dual cocycle group, since the part of $W$ annihilated by the whole dual cocycle group is zero. Containment of $X$ in the annihilator gives the bound.

Take a short exact sequence $0\to M_1\xrightarrow{\iota}M\xrightarrow{\pi}M_2\to0$. In its dual sequence exactness holds at $M^\vee$ and $\pi^\vee$ is injective, since the homomorphisms killing $M_1$ are precisely those factoring through the quotient $M_2$. The sequences of 1-cocycles remain exact in the middle on both sides. The unique pointwise preimage inherits continuity and the cocycle relation. By naturality of the cup product, $((\pi^\vee)^{-1}X,\,\pi W)$ is orthogonal over $M_2$, and $(\iota^\vee X,\,\iota^{-1}W)$ over $M_1$. Kernel–image counting for finite groups makes $|X||W|$ the product of the cardinality products of those two pairs. The inductive bounds and $|M|=|M_1||M_2|$ give $|X||W|\le |M|^{2+d}$. [Lean source](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=229#L202)

### L237 DiscreteModule.local_duality_card_dvd

First work over $U$ with $X',W'$. They are orthogonal and their cardinality product is maximal. The cocycle groups are finite. Replacing either side with the full annihilator of the other preserves orthogonality. Maximality equates the original and the full annihilator sizes. Containment then makes $X',W'$ each the other's annihilator.

Since $\gcd(|M|,[\Gamma:U])=1$, an integer $i$ makes $i[\Gamma:U]$ act as the identity on $M$. Pointwise evaluation gives the same relation on the dual. Apply `HoldsCorestrictions.pairingAnnihilator_le` on both sides to get $W^\perp\le X$ and $X^\perp\le W$. Interchanging the cup product entries changes its sign by `cupProduct_flip` and preserves vanishing.

Put $C=Z^1(\Gamma,M)$ and let $K_0$ be the full pairing kernel on the dual side. As $W^\perp\le X$, we have $K_0\le X$. By `card_pairingAnnihilator_mul_card` and $\operatorname{Br}(k)\simeq\mathbb Q/\mathbb Z$, $|L^\perp||L|=|C|\,|K_0\cap L|$. Because $K_0\cap L\le K_0\cap X$, this divides $|C|\,|K_0\cap X|=|X^\perp||X|$. Since $X^\perp\le W$, that product divides $|W||X|$. [Lean source](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=250#L237)

### L258 isTotallyPositive_of_isTotallyComplex

An embedding $K'\to\mathbb R$ composed with $\mathbb R\to\mathbb C$ would have image fixed pointwise by conjugation, contradicting that $K'$ is totally complex. Thus there are no real embeddings and the condition that $x$ be positive at each of them holds. [Lean source](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=259#L258)

### L261 isReal_comp_algebraMap

For each $x\in K$, the element $c$ fixes its image in $\Omega$. By hypothesis $j$ maps that image to a complex number fixed by conjugation. Hence $j|_K$ is real, the condition `ComplexEmbedding.IsReal`. [Lean source](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=262#L261)

### L265 exists_isComplexConj

Extend the embedding of the real place $w$ to $j:\Omega\to\mathbb C$. Since $w$ is real, $j$ and $\overline j$ agree on $K$. By `exists_smul_emb_eq` take $c\in\Gamma$ with $j(cx)=\overline{j(x)}$, giving the witness for `IsComplexConj`. [Lean source](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=267#L265)

### L270 IsComplexConj.mul_self

Take the witness $j$. For every $x$ we have $j(c^2x)=\overline{\overline{j(x)}}=j(x)$. Injectivity of $j$ gives $c^2x=x$, so faithfulness of the Galois action gives $c^2=1$. [Lean source](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=271#L270)

### L275 IsTotallyPositive.exists_resH2_cyclicClass_eq_zero

Take $y\in\Omega^\times$ with $y^2=x$. Let $U$ be the intersection of the stabilizer of $y$ and the kernel of $2\chi$. Both groups are open, so $U$ is open. Take a complex conjugation $c$ with witness $j$. By `isReal_comp_algebraMap`, the restriction $j|_K$ is real, so $j(y)^2=j(x)$ is positive real. A complex number with positive real square is real. Writing it as $a+bi$ gives imaginary part $2ab=0$, and $a=0$ would make the square nonpositive. Hence $j(cy)=\overline{j(y)}=j(y)$, so $c$ fixes $y$. Also $c^2=1$ gives $2\chi(c)=0$, hence $c\in U$. On $U$ the element $y$ is fixed and $2\chi|_U=0$. By `resH2_cyclicClass_eq_zero`, the biadditivity in the character and fixed unit gives $(\chi|_U,y^2)=(2\chi|_U,y)=0$. [Lean source](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=281#L275)

### L283 IsComplexConj.false_of_isTotallyComplex

If $c$ is a complex conjugation, take its witness $j$. By `isReal_comp_algebraMap` its restriction to $K$ is real, contradicting that $K$ is totally complex. [Lean source](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=284#L283)

### L287 IsComplexConj.cycCharMod_eq_neg_one

Take the witness $j$ and an $N$th root of unity $\zeta$. Since $N>0$ and $j(\zeta)^N=1$, we have $|j(\zeta)|=1$ and $\overline{j(\zeta)}=j(\zeta)^{-1}$. Injectivity of $j$ gives $c\zeta=\zeta^{-1}$, which equals $\zeta^{N-1}$. By `cycCharMod_eq_iff` the action corresponds to $-1$ modulo $N$. Taking the underlying value of the unit proves the equality. [Lean source](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=290#L287)

### L295 IsComplexConj.cycChar_eq_neg_one

By `cycCharMod_prime_pow_eq` the $\ell$-adic character reduced modulo $\ell^m$ equals the cyclotomic character modulo $\ell^m$. By `IsComplexConj.cycCharMod_eq_neg_one` every reduction is $-1$. Then `PadicInt.ext_of_toZModPow` says the reductions determine the $\ell$-adic integer, so the $\ell$-adic unit is $-1$. [Lean source](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=297#L295)
