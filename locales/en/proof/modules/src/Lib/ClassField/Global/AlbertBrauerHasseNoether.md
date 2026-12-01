# Finite-place Artin symbols, norm indices, and the Albert–Brauer–Hasse–Noether theorem

### L20 Typeclass instance

By definition, `FinPlace.below` contracts the prime ideal of $w$ along the map of integer rings. The contraction equality required by `Ideal.LiesOver` follows by reflexivity. [Lean source](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=21#L20)

### L27 FinPlace.ncard_above_mul_ef_eq_finrank

Put $v=w|_K$. By `Ideal.liesOver_iff` and extensionality for finite places, the places above $v$ correspond to the prime ideals of $\mathcal O_L$ above the ideal of $v$. Apply `ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn` to their count and common degrees. The product is $\lvert\operatorname{Gal}(L/K)\rvert$. In the Galois case the common ramification index and residue degree equal $e(w/v),f(w/v)$ by `Ideal.ramificationIdxIn_eq_ramificationIdx` and `Ideal.inertiaDegIn_eq_inertiaDeg`. Finally `card_aut_eq_finrank` gives $g e f=[L:K]$. [Lean source](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=34#L27)

### L38 exists_mul_prod_eq_one

For each $x\in G$, if some $c_i(x)=-1$ then $\prod_i(1+c_i(x))=0$. Otherwise the hypothesis gives $\psi(x)=1$. Hence on all of $G$
\[
\prod_i(1+c_i)=\psi\prod_i(1+c_i).
\]
Expand the products over subsets of the indices to get $\sum_T\prod_{i\in T}c_i=\sum_T\psi\prod_{i\in T}c_i$. By `linearIndependent_monoidHom`, each distinct monoid homomorphism occurs with equal multiplicity on the two sides. The trivial homomorphism occurs on the left because the empty product is $1$. Hence some $T$ on the right gives $\psi\prod_{i\in T}c_i=1$. [Lean source](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=43#L38)

### L48 exists_hasPrimeDensity_ray_char

Let $\varpi_v$ be the idèle with a uniformizer at $v$ and identity elsewhere. For trivial $f$, we have $f(\bar\varpi_v)=1$, and `hasPrimeDensity_const` gives $m=0$. Otherwise pull $f$ back through the quotient map to $\psi$. It is trivial on $W$, so its kernel is open. At each infinite place $w$ let $c_w(x)=\Phi_w(x)/|\Phi_w(x)|$, a multiplicative character on $K^\times$. If every $c_w(x)\ne-1$, then $x$ is positive under every real embedding. A nonpositive real image, since $x\ne 0$, would be negative and would have $c_w(x)=-1$. Therefore $\psi$ takes value $1$ on these principal idèles.

By `exists_mul_prod_eq_one`, take a set $T$ of infinite places such that the product of $\psi$ on principal idèles with $\prod_{w\in T}c_w$ is constantly $1$. Thus $\psi$ satisfies `IsHeckeOfType` with infinite type $1$ on $T$ and $0$ elsewhere. The quotient map is onto, so nontriviality of $f$ implies nontriviality of $\psi$. Apply `IsHeckeOfType.exists_hasPrimeDensity` to this Hecke character with the empty extra set of bad places. Its mean is some $-m$, and `heckeCoeff` here is $f(\bar\varpi_v)$. [Lean source](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=59#L48)

### L64 second_inequality

Put $d=[L:K]$, $G=(\mathbb A_{K,f}^\times)/W$, and $n=|G|$. By `finiteIndex_idele_subgroup_of_isOpen`, openness and containment of totally positive principal idèles give $0<n<\infty$. By `exists_hasPrimeDensity_ray_char`, the mean of each complex character $f$ at $\bar\varpi_v$ is $\mathbf 1_{f=0}-m_f$ with $m_f\ge 0$.

Let $b_v$ count the places in $L$ above $v$ with the same norm as $v$. By `hasPrimeDensity_card_degree_one` the mean of $b_v$ is $1$. Transitivity of the Galois action on the places above $v$ gives $b_v\le d$. By `eventually_unramified`, for all but finitely many $v$, the embedded integral units at $v$ belong to $W$. At such a place with $b_v>0$, choose one counted $w$. Equal norm gives $f(w/v)=1$. By `v_localNorm`, $\pi_v/N_{L_w/K_v}(\pi_w)$ is an integral unit. By `adeleNorm_locIdele`, $N(\varpi_w)$ is the idèle with that local norm at $v$ and identity elsewhere. The two factors lie in $W$ and give $\varpi_v\in W$. Character orthogonality `sum_apply_eq_ite` yields $\sum_f f(\bar\varpi_v)=n$. If $b_v=0$, the sum at $v$ is $0$ or $n$. Thus for all but finitely many places
\[
n b_v\le d\operatorname{Re}\!\sum_f f(\bar\varpi_v).
\]
Compare the means by `HasPrimeDensity.re_le_re` to get $0<n\le d(1-\sum_f m_f)$. The $m_f$ are natural numbers, so all vanish and $n\le d$.

Fix a coset $\bar a$. Multiply each character function by $f(\bar a^{-1})$ and sum. By `HasPrimeDensity.sum` the mean of $v\mapsto\sum_f f(\bar\varpi_v\bar a^{-1})$ is $1$, from the trivial character alone. If $\varpi_v/a\in W$ held for only finitely many places $v$ of prime norm, orthogonality would make the sum zero at all remaining places of prime norm. Comparing with zero by `HasPrimeDensity.re_le_re` would give $1\le0$. Thus every coset contains infinitely many such idèles. [Lean source](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=82#L64)

### L91 IsPlaceOver.ncard_above_mul_relIndex

By `IsPlaceOver.exists_above` take a place $u$ of $L$ below $A$ and above $v$. Set $D=\operatorname{Dec}_\Gamma(A)$. The tower formula `IsPlaceOver.ramification_in_tower` gives $[D:D\cap U]=e(u/v)f(u/v)$. Substitute into `FinPlace.ncard_above_mul_ef_eq_finrank`. [Lean source](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=93#L91)

### L100 IsPlaceOver.split_completely

From $D\le U$ we get $[D:D\cap U]=1$, so by `IsPlaceOver.ncard_above_mul_relIndex` there are exactly $d=[L:K]$ places above $v$. For any $u|v$, apply `FinPlace.ncard_above_mul_ef_eq_finrank` and cancel $d>0$ to get $e(u/v)f(u/v)=1$. Thus $f(u/v)=1$ and by `absNorm_pow_inertiaDeg`, $u.q=v.q$. The map $\sigma\mapsto u.\mathrm{comap}(\sigma)$ onto these $d$ places is surjective by `FinPlace.exists_gal_comap_eq`. Its domain also has $d$ elements by `card_aut_eq_finrank`. It is bijective, so $1$ is the only automorphism fixing $u$. [Lean source](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=106#L100)

### L110 IsPlaceOver.range_abelianLift_artinAt

Put $D=\operatorname{Dec}_\Gamma(A)$ and use multiplicative character values. For $x\in K_v^\times$ choose a representative $g$ of its local symbol in $D$. By `IsPlaceOver.artinAt_eq_of_localArtin_eq` the symbol at $v$ in the global abelianization is likewise represented by $g$, with value $\chi(g)$. Conversely, given $g\in D$, the fiber at $\chi(g)$ of the restricted character on the topological abelianization of $D$ contains $[g]$. It is open since the character is continuous with discrete values. By `IsPlaceOver.denseRange_localArtin` the local Artin image meets this fiber. Use `IsPlaceOver.abelianLift_artinAt` to transfer the value to `artinAt`, giving the reverse inclusion. [Lean source](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=114#L110)

### L116 IsPlaceOver.artinAt_trivial_iff_decompGroup_le

The character values for every $x$ are $1$ exactly when the local symbol composed with the character has trivial image. By `IsPlaceOver.range_abelianLift_artinAt` this equals the character image of the decomposition group. Then `Subgroup.map_eq_bot_iff` says it is trivial exactly when the group lies in $\ker\chi$. [Lean source](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=118#L116)

### L120 IsPlaceOver.artinAt_units_trivial_iff_unramified

Suppose $\chi$ kills the symbols of integral local units. Take $g$ in inertia. The inverse $g^{-1}$ acts trivially on the residue field. With $n=0$, `IsPlaceOver.exists_localArtin_eq` gives $x$ of valuation $1$ with local symbol represented by $g$. By `IsPlaceOver.artinAt_eq_of_localArtin_eq`, the hypothesis gives $\chi(g)=1$. Conversely, if $\chi$ is trivial on inertia, `IsPlaceOver.exists_inertia_eq_localArtin` gives an inertia representative for each integral unit symbol, with value $1$. [Lean source](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=124#L120)

### L128 IsPlaceOver.abelianLift_artinAt_of_unramified

Apply `IsPlaceOver.exists_localArtin_eq` with $g=\phi^{-1}$ and $n=1$ to get $z$ of normalized order $1$ with symbol $[\phi^{-1}]$. Put $k=\operatorname{ord}_v(x)=-(v.\mathrm{valuation}(K,x)).\log$ and view $x$ in the local field. Then $xz^{-k}$ has order $0$ and character value $1$ by `IsPlaceOver.artinAt_units_trivial_iff_unramified`. Multiplicativity makes the value on $x$ equal to that on $z^k$, namely $-k\chi(\phi)$ in additive notation. [Lean source](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=133#L128)

### L138 QZChar.eventually_artinAt_eq_one

By `finite_ramified` there is a finite set $R$ outside which each inertia group above $v$ lies in $\ker\chi$. For $v\in R$ the kernel of $a\mapsto\chi(\operatorname{Art}_v(a_v))$ is open by `continuous_hom_locField_units` and `continuous_abelianLift` with the discrete codomain. Intersect these kernels with the open subgroup `idelesUnitOff ∅` of everywhere integral unit idèles to give an open neighborhood of $1$. The values at $R$ there are $1$ by construction. Outside $R$ they are $1$ by `IsPlaceOver.artinAt_units_trivial_iff_unramified`. [Lean source](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=143#L138)

### L147 abelianLift_artinMap_eq_finprod

Fix $a,\chi$. Only finitely many places ramify in $\chi$ or have $a_v$ outside the integral units. At every other place the character value is $1$ by `IsPlaceOver.artinAt_units_trivial_iff_unramified`. The product therefore has finite support. Write it as $P(a,\chi)$. The local Artin maps are multiplicative, and adding characters multiplies their values on the abelianization. With `finprod_mul_distrib`, this makes $P$ a homomorphism in each of $a$ and $\chi$. Apply `QZChar.exists_hom_abelianLift_eq` to the pairing for a homomorphism to the topological abelianization with these character values. The map `artinMap` is chosen to have precisely this property. [Lean source](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=154#L147)

### L157 continuous_artinMap

By `QZChar.continuous_iff_isOpen_ker` it suffices to fix $\chi$ and prove openness of the kernel of $\chi\circ\operatorname{Art}$. By `QZChar.eventually_artinAt_eq_one` there is a neighborhood of $1$ where every local value is $1$. The formula `abelianLift_artinMap_eq_finprod` makes the global value $1$ on the same neighborhood, so the kernel is open. [Lean source](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=158#L157)

### L162 artinMap_locIdele

By `QZChar.abelianization_ext`, compare both sides for every $\chi$. Expand using `abelianLift_artinMap_eq_finprod`. Away from $v$, every component is $1$ and has character value $1$. The rule `finprod_eq_single` leaves only $\chi(\operatorname{Art}_v(x))$. [Lean source](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=163#L162)

### L169 artinMap_adeleNorm

By `exists_galois_restrict` choose a continuous homomorphism $\phi:\Gamma'\to\Gamma$ with $j(\phi(s)z)=s\,j(z)$. This restriction exists because $j$ takes the image of $K$ into that of $L$, which $\Gamma'$ fixes. The given equivariance, injectivity of $j$, and faithfulness of $\Gamma$ imply $\phi(g')=g$.

Fix a continuous character $\chi$ on $\Gamma$. Compare $a\mapsto\chi(\operatorname{Art}_K(Na))$ and $a\mapsto(\chi\circ\phi)(\operatorname{Art}_L(a))$. Both maps are continuous homomorphisms, so their equality locus is a closed subgroup. For an idèle with component $x$ at $w$ and identity elsewhere, take the chosen place $A$ above $w$ and a representative $s$ of the local symbol. As $j$ extends the base embedding, $j^{-1}(A)$ lies above $w|_K$. By `IsPlaceOver.localArtin_adeleNorm`, the local symbol of $N_{L_w/K_{w|_K}}(x)$ is represented by $\phi(s)$. With `adeleNorm_locIdele`, `artinMap_locIdele`, and `IsPlaceOver.artinAt_eq_of_localArtin_eq`, this gives value $\chi(\phi(s))$ for both maps on the given idèle. By `mem_of_locIdele_mem` they agree on all finite idèles. [Compatibility of the local Artin map with norms](/proof/notes?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean#l76-isplaceoverlocalartin_adelenorm)

Set $a=y$ and use $\operatorname{Art}_L(y)=[g']$ to get $\chi(\operatorname{Art}_K(Ny))=\chi([\phi(g')])=\chi([g])$. Apply `QZChar.abelianization_ext`. [Lean source](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=179#L169)

### L181 map_adeleNorm_principalIdele

Take the underlying values in the finite adèle ring. Principal idèles are diagonal embeddings, and `adeleNorm_algebraMap` identifies the norm of a diagonal element with the diagonal embedding of its field norm. Thus the underlying values agree, giving equality of the units. [Lean source](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=183#L181)

### L185 adeleNorm_mem_closure

By `denseRange_algebraMap_finAdele`, $y$ is in the closure of the diagonal image of $L$ in its finite adèles. The map $y\mapsto(\operatorname{adeleNorm}_{L/K}y)_v$ is continuous. By `map_mem_closure`, its value lies in the closure of the image of that diagonal set. Norm compatibility with the diagonal embedding makes this image the field norms of $z\in L$ embedded at $v$. [Lean source](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=188#L185)

### L196 abelianLift_artinAt_of_mem_closure

Put $F=\chi\circ\operatorname{Art}_v$. The underlying-value map from units to $K_v$ is open, so `preimage_closure_subset_closure_preimage` places $u$ in the closure of local units with values from global norms. Take a norm value $w=N_{L/K}(z)$ among them. The value $w$ is nonzero in $K_v$, so $z\ne0$ and is an element of $L^\times$. By `cyclicClass_eq_zero_iff_norm` the cyclic class at $N_{L/K}(z)$ and its restriction vanish. Then `IsPlaceOver.abelianLift_artinAt_eq_one_iff` gives $F(w)=1$. The continuous map $F$ takes this whole closure into the closed set $\{1\}$, giving $F(u)=1$. [Lean source](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=202#L196)

### L204 abelianLift_artinMap_adeleNorm

By `adeleNorm_mem_closure`, each component of a norm idèle has underlying value in the closure of the global norms embedded in the local field. By `abelianLift_artinAt_of_mem_closure` each local symbol has value $1$ under $\chi$. The formula `abelianLift_artinMap_eq_finprod` gives the global value as the product with all factors equal to $1$. [Lean source](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=206#L204)

### L210 exists_localNorm_of_abelianLift_artinAt

Put $v=w|_K$ and take the chosen place above $w$, which is also a place above $v$. The absolute Galois group of $L$ is $\ker\chi$ with its inclusion into $\Gamma$. Take the identity on $\Omega$ and use the scalar tower for the compatibility of the field embeddings. By `IsPlaceOver.abelianLift_artinAt`, the assumption makes the restricted $\chi$ take value $1$ on the decomposition-group symbol $[\,\operatorname{localArtin}(x)\,]$. The converse in `IsPlaceOver.localArtin_adeleNorm` then supplies $y$ with $\operatorname{localNorm}_{L_w/K_v}(y)=x$. [Lean source](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=213#L210)

### L217 relIndex_mul_index_sup

Set $F=f(E)$, $M=N\cap J$, and $A=F\cap J$. From $G=FJ$ and $J\cap FM=AM$, we get $[G:FM]=[J:AM]$. Since $U=f^{-1}(J)$, the map $f$ sends $U$ onto $A$ and $U\cap f^{-1}(N)$ is the preimage of $A\cap M$. Thus $[U:U\cap f^{-1}(N)]=[A:A\cap M]=[AM:M]$. Finally, `relIndex_inf_mul_relIndex` gives $[J:AM][AM:M]=[J:M]$. These correspondences and the product formula apply with natural-number indices assigning value $0$ to infinite index. [Lean source](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=221#L217)

### L229 albert_brauer_hasse_noether

**Reduction to prime index.** Let $W$ be the normal core of $U$. It is closed of finite index, hence open. Restriction along $W\le U$ shows that $\alpha$ dies on $W$. Apply `mem_of_prime_step` to the zero subgroup. In its step, take an open $U'$ containing $W$ and a normal subgroup $V\le U'$ of prime index with $V$ containing $W$, and assume $\alpha|_V=0$. Over the fixed field of $U'$, finite-place decomposition groups are intersections of the original ones with $U'$. By transitivity of restriction, `resH2_swap`, the restriction $\alpha|_{U'}$ still vanishes there. If $g$ is a complex conjugation in $U'$, then each $bgb^{-1}$ is a complex conjugation in $\Gamma$, since if $j$ realizes the action of $g$, then $j\circ b^{-1}$ realizes the conjugate action. Hence every $bgb^{-1}\in U$, so $g\in W\le V$. The prime-index case applied to $\alpha|_{U'}$ and $V$ gives $\alpha|_{U'}=0$. Thus the induction step reduces the problem to normal $U$ of prime index $\ell$.

**Cyclic classes and finite places.** Since $\Gamma/U$ is cyclic of prime order, `exists_ker_eq_of_isCyclic` gives $\chi$ with $\ker\chi=U$. Put $L=\Omega^U$, so $[L:K]=\ell$. By `QZChar.cyclicClass_spec` write $\alpha=(\chi,x)$ with $x\in K^\times$. By `cyclicClass_eq_zero_iff_norm`, it suffices to prove $x\in N_{L/K}(L^\times)$. Vanishing of finite-place restrictions and `IsPlaceOver.abelianLift_artinAt_eq_one_iff` make the local value $\chi(\operatorname{Art}_v(x))$ equal to $1$ for every $v$. [Norm criterion for vanishing of a cyclic class](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCyclicNorm.lean#l164-cyclicclass_eq_zero_iff_norm)

**Places and idèle index.** By `exists_idele_classGroup_hom`, take a map from the finite idèles of $L$ to the ideal class group with kernel the product of principal idèles and everywhere integral unit idèles. Choose one representative of each class in the image. Take a finite set $S$ containing the places where $\chi$ ramifies, where $x$ fails to be an integral unit, and where the norm of a representative fails to be an integral unit. This set is finite since the class group is finite and idèles are integral units almost everywhere. By `exists_sup_idelesUnitOff_eq_top` enlarge $S$ so that the principal idèles $P$ of $K$ and $J=\operatorname{idelesUnitOff}(S)$ generate all finite idèles. Let $T$ be the preimage of $S$ in $L$, and $E_S,E_T$ the two groups of $S,T$-units. The set $T$ is finite. Outside $S$ $\chi$ kills inertia, so `IsPlaceOver.ramification_in_tower` gives ramification index $1$ outside $T$. Thus the normalized valuations there agree on the base field.

Let $\tau$ be the homomorphism of local character values for $v\in S$, with target the product of their images. The map $\tau$ kills every norm idèle by `adeleNorm_mem_closure` and `abelianLift_artinAt_of_mem_closure` at each place. Put $W_S=P(\ker\tau\cap J)$. It contains a neighborhood of $1$ by `QZChar.eventually_artinAt_eq_one`, so it is open, and it contains all principal idèles. Each finite idèle of $L$ is a product of a class representative, a principal idèle, and an everywhere integral unit idèle. The principal factor has principal norm. The representative's norm is an integral unit outside $S$. The integral unit factor has integral unit norm by `v_adeleNorm_eq_one`. The last two norms also lie in the kernel of $\tau$. Thus $W_S$ contains all norm idèles. The `second_inequality` gives $[I_{K,f}:W_S]\le\ell$, where $I_{K,f}=\mathbb A_{K,f}^\times$.

**Two index counts.** Put $A=[E_S:N_{L/K}E_T]$ and $B=[J:J\cap\ker\tau]$. Apply `tate_index_formula_norm` to $E_T,E_S$. The preimage condition for base-field units follows from ramification index $1$ outside $T$ and existence of places above each base place. The Galois group permutes the places outside $T$, so $E_T$ is stable. If $z\in L^\times$ satisfies $\sigma(z)/z\in E_T$ for all automorphisms, then at every $w\notin T$ each $\sigma(z)$ has the same order as $z$. Thus $N(z)$ has order $\ell\operatorname{ord}_w(z)$ at $v=w|_K$. Choose a finite idèle with order at each place the integer quotient of $\operatorname{ord}_v(N(z))$ by $\ell$. These orders have finite support, and division is exact outside $S$. Since $PJ=I_{K,f}$, there is a principal idèle $a$ having those orders outside $S$. Agreement of normalized valuations on the base field gives $a/z\in E_T$. This is the last group condition of Tate's formula.

By `cokerKerIndex_eq_pow_finrank`, the ratio of the cardinalities of the cokernel and kernel of multiplication by $\ell$ on each unit group is the rank power of $\ell$, which is nonzero. By `dirichlet_unit_theorem` their ranks are $|S|+r_K-1$ and $|T|+r_L-1$, with $r_F$ the number of infinite places of $F$. Thus Tate's formula reads
\[
(A\ell)^{\ell-1}\ell^{|T|+r_L}=\ell^{\ell(|S|+r_K)}.
\]
The restriction $\tau|_J$ surjects onto the product of local images because an idèle supported at a single $v\in S$ realizes any specified coordinate and products combine them. Thus $B=\prod_{v\in S}b_v$, where $b_v$ is the local character image size. Let $g_v$ be the number of places of $L$ above $v$. By `IsPlaceOver.range_abelianLift_artinAt`, `relIndex_ker`, and `IsPlaceOver.ncard_above_mul_relIndex`, $g_v b_v=\ell$. Since this is prime, $(g_v,b_v)=(\ell,1)$ or $(1,\ell)$, each giving $b_v^{\ell-1}\ell^{g_v}=\ell^\ell$. Multiply over $S$ to obtain
\[
B^{\ell-1}\ell^{|T|}=\ell^{\ell|S|}.
\]
Every real place stays real. Extend it to a complex embedding $j$ of $\Omega$. When $j$ is real on $K$, $j$ and its conjugate agree on $K$. By `exists_smul_emb_eq` some $g\in\Gamma$ implements the conjugation. By hypothesis it belongs to $\ker\chi$ and fixes $L$, so $j$ is real on $L$. Now `IsUnramifiedAtInfinitePlaces.card_infinitePlace` gives $r_L=\ell r_K$. Cancel the matching nonzero powers from the index formulas. As $\ell-1>0$, we get $A\ell=B$. The local count gives $B>0$, so $A$ is finite.

**The global norm.** Let $Q$ be the subgroup of $E_S$ whose principal idèles are killed by $\tau$. Applying `relIndex_mul_index_sup` to the principal idèle map, $J$, and $\ker\tau$ gives $B=[I_{K,f}:W_S][E_S:Q]$. Together with $A\ell=B$ and $[I_{K,f}:W_S]\le\ell$, this gives $A\le[E_S:Q]$. Since norm idèles are killed by $\tau$ and the idèle norm agrees with the field norm on principal idèles, $N_{L/K}E_T\le Q$. The index $A$ is finite, so strict containment would give $A>[E_S:Q]$ by `index_strictAnti`. Hence the two groups coincide. The choice of $S$ gives $x\in E_S$, and the finite-place hypothesis gives $\tau(x)=1$. Thus $x\in N_{L/K}E_T$, and `cyclicClass_eq_zero_iff_norm` gives $\alpha=0$. [Lean source](/?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean&view=source&end=294#L229)
