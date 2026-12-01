# Auxiliary places, twisting relations, and finite coordinates for Selmer modules

### L38 AuxPrimeData

The data of an auxiliary place consist of a place $A$ of the algebraic closure, an inertia element $\gamma$, a Frobenius element $\phi$, and a character $h$ valued in $\mathbb Z/q$. The additive group of $\mathbb Z/q$ is written multiplicatively in Lean. [Lean source](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=40#L36)

### L46 IsAnticyclotomicAt

Require the norm of $P$ to be $1$ modulo $q$, with $A$ above $P$ and $\phi$ an arithmetic Frobenius there. Require $P$ to be outside the excluded set $T$. The character $h$ comes from $U(1)$ with modulus $P$ and sends the chosen tame inertia generator $\gamma$ to the additive generator $1$ of $\mathbb Z/q$. [Lean source](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=51#L44)

### L55 IsAuxiliary

Each place in the auxiliary set has prime norm and lies outside the excluded set $S$ along with its conjugate. Its conjugate also lies outside the auxiliary set. [Lean source](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=55#L53)

### L60 IsFamily

The family consists of continuous characters $\nu_i$ and values $\operatorname{val}(I,\chi)$. For fixed auxiliary $I$, the value is a finite linear combination of $\chi(g_j)$ with all coefficients of norm at most $1$, and $\operatorname{val}(\varnothing,1)\ne0$. If $\chi$ satisfies the anticyclotomic condition with auxiliary modulus $I$ and with ramification permitted above $\ell$, insertion of a new auxiliary prime $P$ raises the valuation by at most $8c$, provided every $1-\nu_i(\phi_P)\chi(\phi_P)^{\pm1}$ has valuation at most $c$. [Lean source](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=68#L57)

### L77 exists_isAnticyclotomicAt

Suppose the target $z$ lies in the normal closure of inertia at the permitted old places. We seek a Frobenius at a new prime in the neighborhood $W$ of $z$ and an anticyclotomic character ramified only at the new place and its conjugate. Put $q=\ell'^N$. Choose a finite set $T$ containing the original excluded set, its conjugate, and the places above $\ell'$, and avoiding the remaining old ramification places. Choose $T$ so that every finite idèle is a principal idèle times an idèle that is a unit outside $T$. Choose finitely many generators of the $T$-unit group, and choose their $q$-th roots. [Lean source · The set of places and unit generators](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=84#L74) · [Decomposition into principal idèles and units](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean#l61-exists_sup_idelesunitoff_eq_top)

These units are local units at the permitted old ramification places, which lie away from $\ell'$. Hence inertia fixes the chosen roots as well as $\mu_q$. The normal core of the open subgroup fixing these data still contains $z$. Apply Chebotarev with this fixing condition and the neighborhood condition to choose a new place $P$ of prime norm and a Frobenius $\sigma$, avoiding $T$, the old places, and their conjugates. Because $\sigma$ fixes $\mu_q$, we have $q\mid \mathrm NP-1$. [Existence form of Chebotarev](/proof/notes?file=src%2FLib%2FClassField%2FChebotarev%2FFrobeniusFilter.lean#l22-chebotarev) · [Lean source · The choice of Frobenius](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=95#L85)

At $P$, remove the power of a uniformizer from each local element and take the discrete logarithm of its residue-field unit modulo $q$, giving a local character $f$. The residue-field generator is furnished by a local Artin preimage of the tame inertia generator. If the chosen $q$-th root of a global $T$-unit $u$ is fixed by $\sigma$, then its residue class satisfies $\bar u^{(\mathrm NP-1)/q}=1$, and consequently $f(u)=1$. Thus $f$ is trivial on the $T$-units and extends through the quotient by principal idèles to an idèle character $\theta$. [Lean source · Descent of the residue-field character](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=121#L96)

Form the anticyclotomic character by descending $\theta(x/\bar x)$ through the global Artin map to obtain $h$. On the tame generator at $P$, the additive value of $h$ is $1$, since $P$ is distinct from its conjugate. Multiply $\sigma$ by a suitable power of the tame inertia generator to obtain $h(\phi)=1$ in multiplicative notation while keeping $\phi$ a Frobenius at the same place. Chebotarev gives the neighborhood condition for the whole Frobenius coset, so $\phi\in W$. These data give the desired auxiliary place and character. [Lean source · Anticyclotomic character and adjustment of Frobenius](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=132#L122)

[Lean source](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=132#L77)

### L136 evenClasses

Take locally constant Selmer cocycles with coefficients in $(O/\ell^\nu)(-e)$, allowed to ramify above $\ell$ and at $S,\bar S$. Require $c(g^c)=c(g)$ and vanishing on the cyclotomic kernels in the decomposition groups above $\ell$. [Lean source](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=138#L134)

### L142 IsNewPlaces

For every new place $w_j$, require that it lie away from $\ell$, that $\phi_j$ fix $\mu_{\ell^\nu}$, and that $\tau_j$ be the tame inertia generator at some place above $w_j$. [Lean source](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=143#L140)

### L147 withConjInv

Use two copies of the original index set. The first gives $\tau_j$, and the second gives its conjugate inverse $(\tau_j^c)^{-1}$. Use the same operation for Frobenius elements. [Lean source](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=147#L145)

### L152 IsPrimeTriangle

Take ordered new places and nonzero Tate types in nondecreasing order. In addition to the new-place condition, require a finite detection set. A Tate cocycle that is unramified away from the coefficient prime and vanishes on this set is zero, and the combined cost of the detection set and the new places is bounded. At the separating element, take the value of each Tate character in turn and its differences with the values of all the other characters. The product of those differences divides $\ell^h$. For even classes still allowed auxiliary ramification, vanishing at earlier inertia generators and earlier Frobenius elements of the same type gives that the current inertia value is killed by $\ell^h$. For even classes without auxiliary ramification, vanishing on all Frobenius elements of the same type yields the coboundary identity for twice the class using the separating element. The required $4$ times the square of the character difference at this element also divides $\ell^h$. [Lean source](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=162#L149) · [Construction of a prime triangle](/proof/notes?file=src%2FNew%2FSelmer%2FTrianglePrimes.lean#l24-exists_isprimetriangle)

### L166 IsAuxTwist

Require $Q$ to be auxiliary and $\psi$ to satisfy the anticyclotomic condition with auxiliary modulus $Q$ and with ramification permitted above $\ell$. For each place of $Q$, one must also be able to choose a tame inertia generator $\sigma_q$ with $\sum_q v_\ell(\psi(\sigma_q)-1)\le c$. [Anticyclotomic condition from $U(1)$](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean#l56-isfromu1) · [Lean source](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=167#L164)

### L169 four_dvd_cycChar_sub_one

If $\ell$ is odd, $4$ is a unit in $\mathbb Z_\ell$ and divides every element. If $\ell=2$, stable unramifiedness supplies a primitive fourth root of unity fixed by $G_{E_1}$, so the cyclotomic character is $1$ modulo $4$. [Lean source](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=173#L169)

### L178 IsNewPlaces.cycInv_withConjInv

The new places lie away from $\ell$, so tame inertia fixes all roots of unity of $\ell$-power order. The inverse cyclotomic character is $1$ on both copies of the inertia elements. On Frobenius it is also $1$ modulo $\ell^\nu$, because Frobenius fixes the corresponding roots of unity. Complex conjugation preserves this character, and inverses and integral powers preserve the congruence. [Lean source](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=185#L178)

### L190 IsNewPlaces.mem_selmerModule_of_tame_eq_zero

Every place to be removed from the allowed ramification set is a $w_j$ or its conjugate. Since it lies away from $\ell$, the cyclotomic character on its inertia is $1$. By hypothesis the representation acts trivially on that inertia group, so the restriction of a cocycle is an additive homomorphism. The coefficients modulo $\ell^e$ kill the image of wild inertia, and the chosen element generates the $\ell$-part of tame inertia. The value on that element is zero, so the cocycle vanishes on the whole inertia group. The cocycle identity transfers this vanishing to conjugate inertia groups. The two copies of the generators treat the original places and their complex conjugates. [Detecting cocycles at auxiliary places using tame inertia](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FTameCocycles.lean#l69-exists_conj_side_detects) · [Lean source](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=199#L187)

### L206 unionWithConj

$\operatorname{unionWithConj}(S,J)=S\cup J\cup\bar J$. [Lean source](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=206#L205)

### L210 pointChar

Given $q$-th roots of unity $y_j$ and characters $h_j$ modulo $q$, put $\chi(g)=\prod_j y_j^{h_j(g)}$. Because $y_j^q=1$, the exponents can be added modulo $q$, so $\chi(gh)=\chi(g)\chi(h)$. [Lean source](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=211#L208)

### L215 twistAtPoint

Change the coefficients of $\rho(g)$ entrywise to the target ring, then multiply by $\prod_j y_j^{h_j(g)}$, using representatives between $0$ and $q-1$ for the exponents. The same formula applies to polynomial parameters before imposing $y_j^q=1$. [Lean source](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=216#L213)

### L219 reduceModPow

Reduce each matrix entry of the representation in $O/\ell^M O$ to obtain the representation modulo $\ell^M$. [Lean source](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=220#L218)

### L227 IsBalanced

The balancedness condition requires that the representation be locally constant modulo $\ell^M$, that the original representation be unramified outside $S$, and that its matrices span the full matrix algebra. If the matrix size is $n$, the residue field must have more than $4n+2$ elements, and coboundaries with coefficients modulo $a$, for every $a$, must satisfy the specified relations. There is also a scalar inertia element $\gamma$ at a place of $S$ away from $\ell$. It and its conjugate inverse both act by $s$, with $s\pm1$ units. Require some $g$ such that it and its conjugate inverse act by scalars $\alpha,\alpha'$ respectively. For each $a\mid\ell^M$, sum over the places the infimum of the local cocycle lengths over the choices of a place above each one. This sum plus the rank times $v(\alpha-\chi(g^c)\alpha')$ is at most $(|S|+f)\operatorname{length}((O/a)^n)+\beta$, where $f$ counts the infinite places and $\chi$ is the cyclotomic character. [Lean source](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=238#L222)

### L243 IsPencil

Each place in the auxiliary set $J$ has anticyclotomic data with ramification permitted above $\ell$ and a vector of slopes. A distinguished auxiliary place $P_0\in J$ has Frobenius in the target neighborhood. For another place $v$, only the character of $P_0$ takes additive value $1$ at $\phi_v$, and the other characters take additive value $0$. At any place, a nonzero slope component requires both its Frobenius and its conjugate inverse to satisfy the corresponding representation condition. [Lean source](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=250#L240)

### L254 tieRelations

For row $i$ at place $v$, impose $c(\gamma_v)=t_{v,i}c(\phi_v)$, and impose the same identity for the conjugate inverses. Both are written as finitely supported linear relations. [Lean source](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=256#L252)

### L258 idOrConjInv_mem_inertiaAbove

If $\tau$ lies in inertia above $P$, then its conjugate lies in inertia above $\bar P$, and its inverse remains in that inertia group. If $S$ contains both $P,\bar P$, then both copies lie in the set of inertia elements above $S$. [Lean source](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=260#L258)

### L267 exists_corepresenting_coords

Suppose $m\ne0$, the matrix action on the coefficient module $B^n$ is trivial in an identity neighborhood $W$, and $mB=0$. Choose an open subgroup $U\subseteq W$. Restriction to $U$ makes each Selmer cocycle an additive homomorphism. Compose each coordinate with any additive homomorphism to $\mathbb Z/m$. This gives a finite-coefficient continuous cocycle on $U$ allowed to ramify only above a fixed finite set of primes. Finiteness of such cocycles gives one open subgroup $V\subseteq U$ on which all these composites vanish. Lean applies the finiteness theorem using the finite module of functions on cosets. The additive homomorphisms to $\mathbb Z/m$ separate the elements of groups killed by $m$, so the original cocycles vanish on $V$. [Finiteness of finite-coefficient cocycles](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerBasic.lean#l58-selmerz1finite_unramified_cocycles) · [Lean source · A common open subgroup](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=274#L264)

The cocycle identity $c(gv)=c(g)+\rho(g)c(v)=c(g)$ shows that the value depends only on the left coset, so use the finite coordinate set $\iota=(G/V)\times n$. Pick a representative of every coset. Write the cocycle, inertia, and extra relations in these coordinates, and include $m\Lambda^\iota$ to generate the relation module $R$. Each Selmer cocycle gives coordinates satisfying $R$. Conversely, coordinates satisfying $R$ define a function on cosets. The cosets are open, so the function is locally constant, and it satisfies the three kinds of relations. The two constructions are inverse and use the same coordinates and relation module $R$ for every allowed $B$. [Lean source · Finite coordinates and the two inverse constructions](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=286#L275)

[Lean source](/?file=src%2FNew%2FSelmer%2FCorepresentable.lean&view=source&end=286#L267)
