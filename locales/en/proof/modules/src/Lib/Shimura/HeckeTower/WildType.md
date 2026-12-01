# Hecke operators at split places and wild characters

### L30 entryConj

On the unitary group take the inverse transpose. Transposing the unitary identity for $g^{-1}$ shows that the product of the inverse transpose and its conjugate transpose in one order is $1$. Reversing the order also gives $1$, so the image is unitary. This operation respects multiplication. For unitary matrices the inverse transpose is entrywise conjugation. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=32#L30)

### L34 conjAtSplit_unitary

The map conjAtSplit first embeds by atSplit into the unitary group and then takes the inverse transpose. By L30 the result still satisfies $h^\dagger h=1$. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=35#L34)

### L37 conjAtSplit_mem_GU

Choose similitude scalar $1$ and integral finite unit $1$. The unitary identity in L34 supplies the required relation. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source#L37)

### L41 evalAt_conjAtSplit

The identity atPlace_atSplit gives value $g$ at $w$. Take inverse transposes on both sides and use that taking a component commutes with inverse transpose. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=42#L41)

### L44 evalAt_conjAtSplit_of_ne

Since $u$ is neither $w$ nor its conjugate, atPlace_atSplit_of_ne gives the original component as $1$. Inverse transpose fixes $1$. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=45#L44)

### L47 dualComponent_conjAtSplit

The map dualComponent takes the component at $w$ and inverts the inverse-transpose operation. By L41 the two inverse transposes cancel, giving $g$. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=48#L47)

### L50 conj_conjAtSplit

The Gram matrix of a unitary similitude is a nonzero scalar matrix, so conjugation by it preserves the unitary group. Both sides are trivial away from $w,\bar w$. At $w$, L41 and multiplicativity of inverse transpose give the same local conjugation identity on both sides. Apply Gf.eq_of_supportedOn for global equality. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=54#L50)

### L58 commute_conjAtSplit

Apply L50 to $g$ with dualComponent equal to $1$. It gives $g\,\operatorname{conjAtSplit}(m)g^{-1}=\operatorname{conjAtSplit}(m)$. Multiply on the right by $g$ to obtain commutation. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=59#L58)

### L61 conjAtSplit_mem_intGL_iff

Inverse transpose preserves integral invertibility by invTransposeGL_mem_intGL. The identity atSplit_mem_Kf then identifies integrality of the embedded element with integral invertibility at $w$. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=62#L61)

### L66 mem_levelGU_of_local

Similitude and integral invertibility are given. It remains to put each entry of $g-1$ in $\mathfrak N\widehat O_E$. By mem_span_iff_valuation_le, check the local valuation bound at primes containing $\mathfrak N$. At each such place $g$ agrees with a level element $\kappa$, so use the bound for $\kappa-1$. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=69#L66)

### L71 isOpen_comap_conjAtSplit

The image of conjAtSplit already lies in the similitude group. When $\mathfrak N\ne0$, the integral principal congruence condition is open by isOpen_congruenceGL_span. Embedding by atSplit, inversion, transpose, and taking the underlying matrix are continuous, hence the preimage is open. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=73#L71)

### L77 conjAtSplit_dualComponent

Let $c=\operatorname{conjAtSplit}(\operatorname{dualComponent}(\kappa))$. Local integral invertibility and L61 make $c$ integrally invertible. Its $w$ component is $\kappa_w$. By hypothesis the conjugate place imposes no congruence, and the other components are $1$. Using $\kappa$ and $1$ as the local witnesses in L66 puts $c$ in the principal level. The element $c^{-1}\kappa$ is still a similitude and has dualComponent $1$. By L58 it commutes with the whole local image. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=82#L77)

### L84 mem_heckeAlgebra

The support hypothesis puts $b$ in the group-algebra span of $GU^+$. Let $x$ be principal-level invariant and take any level element $\kappa$. Use L77 to factor it as $\kappa=cd$, with $c$ in the intersection of the local image and the principal level, and $d$ in the principal level commuting with the local image. By hypothesis $d$ commutes with every generator of $b$ and hence with $b$. Thus $d$ fixes $b x$. The trivial-character fixedToEigen condition says $c$ fixes $b x$ as well. Thus $\kappa$ fixes $b x$, which gives preservation of invariants in every representation as required for the Hecke algebra. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=89#L84)

### L92 commute_scalar_GL

A scalar matrix uses the same scalar in the commutative coefficient ring on each diagonal entry, so it commutes with every matrix. Apply scalar_commute in the stated direction. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source#L92)

### L97 centralScalar_mem_GU

The global matrix for $x$ is $\bar x I$, with Gram matrix $x\bar x$ times the identity. The norm identity expresses $x\bar x$ as the image of the norm of $x$ to the rational finite idèles. First prove the conjugate-product identity on the dense diagonal field elements, then use continuity on the finite adeles. Let $c$ be the modulus of that rational finite idèle. Then $c>0$, and multiplication by $c$ gives absolute value $1$ at every finite prime, so the result is a unit of $\widehat{\mathbb Z}$. This proves the scalar-frame condition and membership in $GU$. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=103#L97)

### L105 tau_mem_spanOn

The element heckeSum is the finite group-algebra sum of heckeIsogeny over the subspaces of the specified dimension. Every summand lies in their span, so their sum does as well. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=106#L105)

### L108 evalAt_centralScalar_of_ne

The idèle locIdele can be nontrivial only at $w$. The relative norm can be nontrivial only at the prime below $w$, and after conjugation only at the conjugate prime. The hypothesis excludes $u$ from the places above that conjugate prime, so its scalar matrix component is $1$. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=110#L108)

### L114 heckeIsogeny_mem_GUPlus

Write $A$ for basicCosetRep and $j=\dim U$. Both factors of heckeIsogeny are similitudes, so check integrality of the inverse matrix. By basicCosetRep_spec, $A$ is integral and its determinant is a unit times $\varpi_w^j$. On the $w$ side the inverse transpose and transpose give $A$ as the local factor of the inverse. On the conjugate side the potential denominator is $\det A$ via the adjugate formula. The central norm scalar in the inverse is integral everywhere, with valuation order at least that of $\varpi^j$ on the conjugate side. Indeed, the local norm of the uniformizer belongs to the maximal ideal below, whose image in the local ring has valuation order at least one. The adjugate is integral, so this factor clears its denominator. At all other places the local matrix is the identity and the scalar is integral. Thus the inverse is integral at every place. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=128#L114)

### L132 SafePlace.mem_levelSpace_conjAtSplit

An element of the maximal compact subgroup at $w$ has integral invertible conjAtSplit image in $GU$. Safety excludes $w$ and $\bar w$ from the primes where congruences are required. At each prime containing $\mathfrak N$ the image is therefore $1$. By L66 it is in the principal level and fixes $x$. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=134#L132)

### L136 asAlgebraHom_tau

Use L132 to apply heckeGL_eq_sum in the local representation $\pi\circ\operatorname{conjAtSplit}$. For fixed $j$, every term in the group-algebra sum has the same central factor $\operatorname{centralScalar}((\operatorname{unifNorm}w)^j)^{-1}$ by definition of heckeIsogeny. Factor its action out of the finite sum. The remaining sum is the local heckeGL operator. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=139#L136)

### L143 tauHecke

L105 gives the required span. Every support element lies in $GU^+$ by L114 and commutes with any element commuting with the entire local image, because its other factor is a central scalar. On principal-level invariants, L136 identifies its action with the local spherical operator followed by the central operator. Bi-invariance of the spherical double coset preserves invariants of the integral local group, and the same holds for the central operator. By L61 the preimage of the principal level under the local embedding is contained in that integral group. This gives the conditions of L84, so the group-algebra sum is a Hecke algebra element. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=147#L143)

### L149 asAlgebraHom_tauHecke_comm

Since tauHecke belongs to the Hecke algebra, one application preserves the principal-level invariant space. Thus L136 applies at each stage of both composites. Move the two central scalars past the sums and operators and commute them. The remaining spherical operators commute by heckeSplit_comm. The required local invariance follows from L132 and mem_sphericalAt_iff. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=156#L149)

### L169 Model.exists_commuting_tau_ops

Fix $w,j$. On level $I(w)$ add the pullbacks along the legs indexed by the $j$-dimensional subspaces. The identity deck_comp_leg rewrites the action of a deck transformation on this sum as left action by a level element on the group-algebra coset sum. The operator tauHecke preserves the invariance of the identity-coset vector in the permutation representation on cosets. Hence the pullback sum is deck-invariant. By $h_d$ it is in the image of the identity leg, and $h_i$ gives uniqueness. This defines the linear map $t_{w,j}$ at the base and proves the stated identity after pullback.
 
Induct on the length of the operator word to prove the coset-sum identity. The empty word acts as the identity. Additivity and coefficient linearity reduce the step to $b$ given by a single $GU^+$ element $g$. Apply the induction hypothesis to remove the tail of the word, using that multiplying by the first tauHecke still gives $GU^+$ support. At sufficiently deep index $i$, eventually_translate supplies a map from this level to $I(w)$ that takes each leg indexed by $q$ to that indexed by $gq$. The identity applies to $1$ and every heckeIsogeny in the sum. Pull back the leg equation for $t_{w,j}$ along this map and use additivity of $\Psi$ to turn the first Hecke factor into the corresponding operator on the base.
 
Finally take $b=1$ and $\Psi$ the identity. At one sufficiently deep level compare the two words of length two in opposite orders. L149 makes their coset actions equal in the permutation representation. The pullback along the identity leg is injective, giving $t_s t_{s'}=t_{s'}t_s$. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=193#L169)

### L207 exists_isCuspidalType

Let $O$ be the local integer ring and $\mathfrak p$ its maximal ideal. Take the multiplication matrix of a generator of the degree-$N$ residue-field extension and lift it entrywise to $B\in M_N(O)$. Its characteristic polynomial modulo $\mathfrak p$ is irreducible. Choose $a$ of valuation order one and an additive character $u$ vanishing on $\mathfrak p^2$ but nonzero at $a$. Characters into $\mathbb Q/\mathbb Z$ separate nonzero quotient classes. Define
$$\theta(k)=\exp\!\big(2\pi i\,u(\operatorname{tr}(B(k-I)))\big).$$
For $k,k'$ in the first principal congruence group, each entry of $(kk'-I)-(k-I)-(k'-I)=(k-I)(k'-I)$ lies in $\mathfrak p^2$, so $\theta$ is multiplicative. It is identically $1$ on the second principal congruence group.
 
For a nontrivial idempotent matrix $\epsilon$, use Smith form $K D Q$ with $K,Q$ integrally invertible and diagonal $D$ having a nonempty proper set of nonzero positions. If the block of $K^{-1}BK$ from these positions to the zero positions vanished modulo $\mathfrak p$, the reduction would be block triangular. Its characteristic polynomial would factor, contradicting irreducibility. Therefore choose $d_i\ne0,d_j=0$ with $(K^{-1}BK)_{ji}$ a unit. Choose $t$ such that $(K^{-1}BK)_{ji}d_i t=a$, and set $S=tE_{ij}$. Then $SD=0$. For $Y=Q^{-1}SK^{-1}$ this gives $\epsilon Y(1-\epsilon)=KDSK^{-1}$. Since $d_i t\in\mathfrak p$, $I+KDSK^{-1}$ is a conjugate elementary unipotent in the first principal congruence group. Its trace argument in $\theta$ is $a$, so its character value is different from $1$. This works for every nontrivial $\epsilon$. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=238#L207)

### L243 exists_levelGU_conj_le

Map the compact set $K_f\setminus H$ into the finite product of local components at $B$. Its image is closed. If an element is $1$ at every component in $B$, then atPlace_star_eq_one_iff and the covering property for $S$ make it $1$ at all places of $S$. The hypothesis then puts it in $H$. Thus the identity tuple is in the open complement of the image. Choose a product neighborhood there and a principal congruence subgroup of exponent $k_w+1$ in each corresponding neighborhood at $w\in B$.
 
Put $I=\prod_{w\in B}\mathfrak p_w^{k_w+1}$. By exists_ideal_pow_eq_span_singleton a positive power $I^c$ is principal, say $(y)$. Put $\mathfrak N=Ny$. The prime-ideal product criterion says a prime contains $\mathfrak N$ exactly when it contains $N$ or belongs to $B$. If the inverse transpose of $u$ is in this principal level, $u$ is integrally invertible. Its difference from the identity at every place of $B$ has entries divisible by $\mathfrak N$, because inverse and transpose preserve congruence to the identity over the integral ring. As $(y)=I^c$, the components lie in the chosen principal congruence neighborhoods. Thus $u$ has components outside the bad-set image, so $u\in H$. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FWildType.lean&view=source&end=257#L243)
