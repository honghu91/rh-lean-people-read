# Discrete group modules, primitive relations, and trivialized cocycles

### L23 exists_primitive_relation

Let $R_0=\mathbb Z/\ell^r\mathbb Z$ and $D=R_0^\iota$. Consider the additive map
$$
\Phi(n)=\bigl(x\mapsto p(x)\cdot n,\ j\mapsto n(t(j))\bigr)
$$
into $\operatorname{Hom}(Y,R_0)\times R_0^k$. If the desired vector does not exist, every coordinate of every vector in $\ker\Phi$ is a nonunit. Since $\ell$ is prime and $r>0$, these coordinates all lie in $\ell R_0$, so $\ker\Phi\subseteq\ell D$. Put $H=\Phi(D)$. The preimage of multiples of the exponent in the image is the sum of the corresponding multiples in the domain and the kernel, which is already contained in those multiples. Thus the quotient isomorphism $D/\ell D\simeq H/\ell H$ gives $[H:\ell H]=\ell^{|\iota|}$. The group $H$ is finite, so multiplication by $\ell$ has kernel and cokernel of equal order, giving $|H[\ell]|=\ell^{|\iota|}$.

The first component of an element of $H[\ell]$ is killed by $\ell$, so it factors through $Y/\ell Y$. Embed $R_0$ into $\mathbb Q/\mathbb Z$ and apply `card_hom_QZ`. There are at most $|Y/\ell Y|=|Y[\ell]|$ possibilities for this component, with the equality following from finiteness of the domain group. Each coordinate of the second component has $\ell$ possibilities. Thus $\ell^{|\iota|}\le |Y[\ell]|\ell^k$. The given bound is $|Y[\ell]|\ell^{k+1}\le\ell^{|\iota|}$, contradicting $\ell>1$ and $|Y[\ell]|\ge1$. Hence the kernel contains a vector with a unit coordinate. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=40#L23)

### L44 DiscreteModule

A discrete $\Gamma$-module consists of an $R$-module with the discrete topology, its $R$-linear representation $\rho$, and continuity of the action map $(g,v)\mapsto\rho(g)v$. Discreteness of the coefficient module reduces the last condition to continuity of the orbit map for each fixed $v$. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=52#L44)

### L58 subgroupIncl

Use the inclusion $u\mapsto u$ of the subgroup $U$. It preserves identity and multiplication and is continuous by the subspace topology on the subgroup. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L58)

### L67 DiscreteModule.Typeclass instance L67

View the discrete module as its underlying type $V$. Its elements are the elements of $V$. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L67)

### L71 DiscreteModule.Hom

A homomorphism of modules intertwines their representations. It is an $R$-linear map $u$ satisfying $u\rho_M(g)=\rho_A(g)u$. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L71)

### L75 DiscreteModule.coboundary

Send $m$ to $b_m(g)=gm-m$. The orbit map is continuous, and so is its difference with a constant. The identity $b_m(gh)=gm-m+g(hm-m)$ gives the 1-cocycle law. Linearity of the representation gives linearity of $m\mapsto b_m$. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L75)

### L78 DiscreteModule.H0

Take the submodule of common fixed points of the $\rho(g)$. Since each $\rho(g)$ is linear, the fixed-point condition is closed under addition and scalar multiplication. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L78)

### L81 DiscreteModule.H2

For the representation $\rho_A$, take the existing construction of $H^2(\Gamma,A)$ as the module of continuous 2-cocycles modulo continuous 2-coboundaries. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L81)

### L85 DiscreteModule.restrictAlong

Define the action of $g\in G$ by $\rho_A(\varphi(g))$. The homomorphism property follows from composition, and joint continuity of the new action follows from continuity of $\varphi$ and joint continuity of the original action. Use the underlying module $A$. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=86#L85)

### L91 DiscreteModule.restrictTo

In L85 take the continuous subgroup inclusion $U\hookrightarrow\Gamma$. The resulting action is the restriction of the original action to $U$. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L91)

### L94 DiscreteModule.resH2

Restrict both group variables of a 2-cocycle along $U\hookrightarrow\Gamma$. The coefficient map is the identity and intertwines the restricted action. By `pairMapH2`, this operation preserves cocycles and coboundaries and induces the required linear map of quotients. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L94)

### L98 DiscreteModule.Hom.mapH2

Apply $\iota$ pointwise to the values of 2-cocycles. Equivariance and linearity of $\iota$ make this commute with the coboundary operator, giving the induced cohomology map. This is the case of `pairMapH2` with the identity as group homomorphism. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L98)

### L102 DiscreteModule.IsShortExact

Short exactness requires injectivity of $\iota$, the equality $\operatorname{im}\iota=\ker\pi$, and surjectivity of $\pi$. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L102)

### L104 DiscreteModule.IsShortExact.restrictAlong

Under restriction of the action along $\varphi$, both maps use the same underlying functions. Substituting $\varphi(g)$ in the equivariance law gives equivariance for the restricted action. The injectivity, image-kernel equality, and surjectivity concern those underlying functions and therefore still hold. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=106#L104)

### L110 DiscreteModule.submodule

Restrict the action to the $\Gamma$-stable submodule $W$. Stability means each $\rho(g)$ maps $W$ into itself. Linearity, the representation laws, and continuity follow from those of the original action. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L110)

### L112 DiscreteModule.isShortExact_submodule

Use the inclusion $W\hookrightarrow A$ and the quotient $A\to A/W$. Stability makes the quotient action well defined and both maps equivariant. The quotient $A/W$ is discrete. The map $\Gamma\times A\to\Gamma\times(A/W)$ is an open quotient map. Composing the quotient action with this map gives the continuous map $(g,a)\mapsto[\rho(g)a]$, so the quotient action is continuous. The inclusion is injective and the quotient is surjective with kernel exactly $W$, giving short exactness. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=115#L112)

### L121 DiscreteModule.funModule

Define the action on the function module by $(gf)(x)=g(f(g^{-1}x))$. It is linear pointwise and $(gh)^{-1}=h^{-1}g^{-1}$ gives the representation law. The coset space and the coefficient module are discrete, so for fixed $f$ and $x$ the orbit map in that coordinate is continuous. There are finitely many cosets, so the finitely many coordinate maps give continuity into the discrete function module. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=122#L121)

### L126 DiscreteModule.const

Send $a$ to the constant function with value $a$. The action formula gives $(g\,\operatorname{const}a)(x)=ga$, proving equivariance of this linear map. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L126)

### L131 DiscreteModule.sum

Send $f$ to $\sum_{x\in\Gamma/U}f(x)$. Summation is linear. For the sum of $gf$, bring $g$ outside the sum and reindex by $x\mapsto g^{-1}x$ to get equivariance. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=132#L131)

### L136 DiscreteModule.Hom.mapZ1

Compose pointwise with $\iota$. Continuity, linearity, and equivariance of this coefficient map preserve continuous 1-cocycles. The construction uses `pairMapZ1` with the identity in the group variable. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L136)

### L138 DiscreteModule.card_eq_mul_of_exact

Restrict $g$ to $W$. Its image is $g(W)$ and its kernel is $W\cap\ker g=W\cap\operatorname{im} f$. Since $f$ is injective, the latter group is isomorphic to $f^{-1}(W)$. The order of the domain is the product of the orders of the kernel and image, giving the identity. This also holds for Lean's finite-cardinality convention. If $W$ is infinite, at least one factor is infinite because an extension of two finite groups is finite. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=141#L138)

### L145 DiscreteModule.IsShortExact.card_eq_mul

In L138 take $W=N$. Then $\iota^{-1}(N)$ is all of $M$, and surjectivity gives $\pi(N)=P$. Thus $|N|=|M||P|$ with the same finite-cardinality convention. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=146#L145)

### L148 DiscreteModule.Hom.card_eq_card_comap_mul_card_map

Pointwise injectivity of $\iota$ gives injectivity of the map induced by $\iota$ on cocycles. If a cocycle $z$ with values in $N$ maps to zero pointwise under $\pi$, then $\ker\pi=\operatorname{im}\iota$ ensures that each value $z(g)$ has a unique preimage $y(g)$. This lift $y$ is continuous because the coefficient modules are discrete and $y$ is constant on every fiber of $z$. Equivariance and injectivity of $\iota$ allow the cocycle law of $z$ to be pulled back to $y$. Conversely, $\pi\iota=0$, so the induced sequence is exact at the middle term. Apply L138 to the chosen subgroup of the middle cocycle group. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=151#L148)

### L159 DiscreteModule.trivialisedCocycles

Take pairs of functions $(f,z)$ such that $z$ is continuous, vanishes on $I$, and satisfies $gf(x)=f(gx)+z(g)$ for every $g,x$. This holds for the zero pair, and pointwise addition and negation preserve both the equations, by linearity of the action, and continuity of $z$. Thus the pairs form an additive subgroup. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=160#L159)

### L164 DiscreteModule.HasFewCocycles

The condition requires the Lean cardinality of the group to lie in $(0,|V|^k]$. Positivity ensures that the group is finite and the upper bound limits its order. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L164)

### L169 DiscreteModule.trivialisedCocycles.map

Send $(f,z)$ to $(u\circ f,u\circ z)$. Continuity of the second component follows by composition because the coefficients are discrete. It still vanishes on $I$. Applying $u$ to $gf(x)=f(gx)+z(g)$ and using equivariance gives the target relation. Pointwise composition preserves addition. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=171#L169)

### L173 DiscreteModule.trivialisedCocycles.card_eq_of_isShortExact

Since $\iota$ is injective, the map from L169 is injective on both components. If $(f,z)$ maps pointwise to zero under $\pi$, each value lies in the image of $\iota$ and has a unique lift. The lift of $z$ is continuous because it is constant on every fiber of $z$. Equivariance and injectivity of $\iota$ give both defining relations for the lifted pair, which is therefore in the required group. Conversely, pairs from $A$ map to zero under $\pi\iota$. Thus the induced sequence is exact in the middle. Apply L138 to the entire middle group for the product formula. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=177#L173)

### L181 DiscreteModule.trivialisedCocycles.snd_mem_Z1

Choose $x\in X$. Applying the trivialization relation first to $h$, then to $g$, gives $(gh)f(x)=f(ghx)+z(g)+g z(h)$. Applying the relation to $gh$ and canceling $f(ghx)$ gives $z(gh)=z(g)+g z(h)$. Membership already gives continuity of $z$, so $z$ is a continuous 1-cocycle. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=182#L181)

### L187 DiscreteModule.trivialisedCocycles.exists_mem_of_orbit_reps

Each $y$ can be written as $s x_i$ with the index $i$ uniquely determined. Define $f(y)=s m_i-z(s)$. Replacing $s$ by $su$ with $u$ fixing $x_i$ gives the same result by $z(su)=z(s)+s z(u)$ and $z(u)=u m_i-m_i$. At $f(gy)$ use $gs$ as representative to get $f(gy)=g f(y)-z(g)$, the required trivialization law. At $x_i$ use the representative $1$ and $z(1)=0$ to obtain $f(x_i)=m_i$. Continuity of $z$ and its vanishing on $I$ are given. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=194#L187)

### L199 DiscreteModule.trivialisedCocycles.corestrict_mem

Let the original pair be $(f,z)$. Choose representatives $s_x$ for $G/P$ and put $t_x(g)=s_x^{-1}g s_{g^{-1}x}\in P$, since $g s_{g^{-1}x}$ and $s_x$ represent the same coset. Define
$$
F(y)=\sum_x s_x f(s_x^{-1}y),\qquad Z(g)=\sum_x s_x z(t_x(g)).
$$
Openness of $P$ makes the coset space discrete, so each $t_x(g)$ depends continuously on the group variable and $Z$ is a continuous finite sum. In computing $gF(y)$, reindex the original sum by $g^{-1}x$ and use $g s_{g^{-1}x}=s_x t_x(g)$. The original trivialization relation turns the corresponding term into $s_x f(s_x^{-1}gy)+s_x z(t_x(g))$. Summing gives $gF(y)=F(gy)+Z(g)$.

If $g\in I$, each of its conjugates lies in $I$ and belongs to $P$, so $g$ fixes each coset. Then $t_x(g)=s_x^{-1}g s_x\in I\cap P$ and each term $z(t_x(g))$ is zero. Hence $(F,Z)$ satisfies all the conditions. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=207#L199)

### L212 DiscreteModule.trivialisedCocycles.card_le_of_isShortExact

Write $T_D$ for the group of trivialized cocycles with coefficients in $D$, and $R_\pi$ for the image of $T_B\to T_C$. By L173, $|T_B|=|T_A||R_\pi|$. The integer $|R_\pi|$ is positive and at most $|T_C|$, since $T_C$ is finite. By L145, $|B|^k=|A|^k|C|^k$. The bounds supplied at the ends of the short exact sequence then give $0<|T_B|\le |B|^k$.

If the reverse inequality also holds, the product must attain its upper bound. Its positive factors are bounded by $|A|^k$ and $|C|^k$, so each must attain its own bound. In particular $|R_\pi|=|T_C|$ because $|R_\pi|\le |T_C|\le |C|^k=|R_\pi|$. A subgroup of a finite group with the same order is the entire group, so the map is surjective and $|A|^k\le |T_A|$. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=219#L212)

### L221 DiscreteUnits.ext

The underlying field element determines a discrete unit in additive notation. If two underlying elements agree, `Units.ext` identifies the units and hence the original elements. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L221)

### L225 DiscreteUnits.ofNeZero

From $a\ne0$ construct the unit with value $a$ and multiplicative inverse $a^{-1}$, then give the multiplicative group additive notation. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L225)

### L227 DiscreteUnits.val_ofNeZero

The unit constructed in L225 has underlying field element $a$, so the statement about its value holds by definition. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source#L227)

### L232 DiscreteUnits.val_unitsRep

The map `unitsRep` sends a unit to the unit obtained by the field automorphism. Returning to multiplicative notation and taking the underlying field element gives the result of applying $g$ to the original value, by definition. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=233#L232)

### L235 DiscreteUnits.val_ofBase

The map `ofBase` uses the algebra map $K\to\Omega$ to send a unit of the base into the larger unit group. Forgetting the fixed-point and unit structures leaves precisely the value of the algebra map. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=236#L235)

### L238 DiscreteUnits.exists_nsmul

Since $n>0$, algebraic closedness gives a root $y_0^n=x$. The element $x$ is a unit, so $y_0\ne0$. Regard $y_0$ as the unit $y$ in additive notation. Multiplication by $n$ is taking the $n$th power, so L221 gives $ny=x$. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean&view=source&end=239#L238)
