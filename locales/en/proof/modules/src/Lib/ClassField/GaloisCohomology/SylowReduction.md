# Shapiro's lemma, Kummer cocycles, and Sylow reduction

### L21 QZChar.comap

Send a continuous character $\chi$ to $\chi\circ\varphi$. Composition preserves continuity and commutes with pointwise addition. This is the pullback of cocycles `pairMapZ1`. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source#L21)

### L23 QZChar.exists_ker_eq_of_isCyclic

The quotient $Q=\Gamma/U$ by the open normal subgroup $U$ is finite. If it is cyclic, write its order as $d$ and use a generator to identify $Q$ with the additive group $\mathbb Z/d\mathbb Z$. Then use the injection $a\mapsto a/d+\mathbb Z$. Composing with the quotient map gives a continuous character because the finite quotient is discrete. The identification and the injection are both injective, so the character has kernel exactly $U$. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=25#L23)

### L29 DiscreteModule.funModule_apply_one

The action on the function module is $(uF)(x)=u\cdot F(u^{-1}x)$. For $u\in U$, the element $u^{-1}$ fixes the identity coset $U$, so $(uF)(U)=u\cdot F(U)$. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=30#L29)

### L34 DiscreteModule.shapiroZ1

Restrict the 1-cocycle along $U\hookrightarrow\Gamma$ and evaluate each function value at the coset $U$. Evaluation commutes with the action of $U$ by the identity in L29, so `pairMapZ1` gives the linear map. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=35#L34)

### L39 DiscreteModule.shapiroH2

Restrict the 2-cocycle to $U$ and evaluate at the identity coset. The equivariance in L29 preserves 2-cocycles and sends coboundaries to coboundaries. Thus `pairMapH2` gives the induced map on cohomology. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=40#L39)

### L44 DiscreteModule.corestrictH0

For a $U$-fixed element $y$, take $\sum_{x\in\Gamma/U}s(x)y$, with a chosen representative $s(x)$. Replacing it by $s(x)u$ preserves the summand. Left multiplication by an element of $\Gamma$ permutes the cosets, so the sum is fixed by $\Gamma$. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source#L44)

### L49 DiscreteModule.exists_coset_section

Choose a representative $r(x)$ for each left coset $x$ and put $s(x)=r(x)r(U)^{-1}$. The right factor belongs to $U$, so $s(x)$ still represents $x$, and $s(U)=1$. Moreover $g s(g^{-1}x)$ and $s(x)$ both represent $x$. Hence $s(x)^{-1}g s(g^{-1}x)\in U$. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=52#L49)

### L56 DiscreteModule.shapiro_H0

Put $y=F(U)$. Since $F$ is fixed by $\Gamma$, the identity in L29 makes $y$ fixed by $U$. Evaluate $s(x)F=F$ at $x$ and use $s(x)^{-1}x=U$ to obtain $F(x)=s(x)y$. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=58#L56)

### L60 DiscreteModule.shapiro_H1

Write $F(g)(x)$ for the value of the cocycle $F$ at $(g,x)$. Define $n(gU)=g m-F(g)(gU)$. Replacing $g$ by $gu$ preserves the expression by $F(gu)(gU)=F(g)(gU)+gF(u)(U)$ and $F(u)(U)=u m-m$. For arbitrary $h$ evaluate at $x=hkU$ to get
$$
(hn-n)(hkU)=hk m-hF(k)(kU)-hk m+F(hk)(hkU)=F(h)(hkU).
$$
Every $x$ has this form, so $F(h)=hn-n$. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=63#L60)

### L71 DiscreteModule.shapiroH2_injective

Let $F$ be a continuous 2-cocycle whose image is zero. Choose a continuous 1-cochain $c$ with $F(a,b)(U)=a c(b)-c(ab)+c(a)$ for $a,b\in U$. Use the representatives $s$ from L49 and write $t(x,g)=s(x)^{-1}g s(g^{-1}x)$. Define
$$
B(g)(x)=s(x)c(t(x,g))-F(s(x),t(x,g))(x)+F(g,s(g^{-1}x))(x).
$$
The map $B$ is continuous. The coset space is finite and discrete, and each $t(x,g)$ varies continuously on the open sets where $g^{-1}x$ is constant.

To check $dB=F$, fix $g,k,x$. Put $y=g^{-1}x$, $z=k^{-1}y$, $p=s(x)$, $u=s(y)$, $v=s(z)$, $q=t(x,g)$, and $r=t(y,k)$. Then $pq=gu$, $ur=kv$, and $qr=t(x,gk)$. In $gB(k)(y)-B(gk)(x)+B(g)(x)$ the terms involving $c$ combine to $pF(q,r)(U)$. Apply the cocycle identity to $(p,q,r)$ to combine this with $F(p,qr)(x)-F(p,q)(x)$ into $F(pq,r)(x)$. The identity at $(g,u,r)$ then combines it with $F(g,u)(x)-gF(u,r)(y)$ into $F(g,kv)(x)$. Finally the identity at $(g,k,v)$ adds the remaining $gF(k,v)(y)-F(gk,v)(x)$ to give $F(g,k)(x)$. Hence $F$ is a coboundary and the map has zero kernel. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=77#L71)

### L79 DiscreteModule.index_smul_eq_sum_const

There are $[\Gamma:U]$ cosets in $\Gamma/U$, so summing the constant function with value $m$ gives $[\Gamma:U]m$. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=80#L79)

### L85 DiscreteModule.mapH2_sum_eq_index_smul

View the representative 2-cocycle of $\alpha$ as a cocycle with constant function values. Its Shapiro image is the restriction of $\alpha$ to $U$, which by hypothesis also equals the image of $\beta$. By L71 the two classes agree. Summing the constant functions and using L79 gives $[\Gamma:U]\alpha$. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=87#L85)

### L89 DiscreteModule.cyclicClass_corestrictH0

Let $w$ be fixed by $U$. The function $f(gU)=gw$ is well defined and fixed by $\Gamma$. Its value at $U$ is $w$ and its sum is $v$. Form the cyclic class $(\chi,f)$ with coefficients in the function module. Restriction to $U$ followed by evaluation at the identity coset gives $(\chi|_U,w)$, which is $\alpha|_U$. By L85, summing the function values gives $[\Gamma:U]\alpha$. The same map sends the representing cocycle $\operatorname{carry}(\chi(g),\chi(k)) f$ to $\operatorname{carry}(\chi(g),\chi(k))v$. The result is therefore $(\chi,v)$. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=94#L89)

### L96 DiscreteModule.index_smul_eq_zero_of_resH2

Set $\beta=0$ in L85. When the restriction of $\alpha$ to $U$ vanishes, summing gives $[\Gamma:U]\alpha=0$. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=97#L96)

### L102 DiscreteModule.resH2_cyclicClass_eq_zero

Restrict the symbol to $U'$. The first variable becomes $\chi|_{U'}$ and the second is $kr$, with $r$ fixed by $U'$. Biadditivity gives $(\chi|_{U'},kr)=(k\chi|_{U'},r)$. The latter character is zero, hence so is the class. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=105#L102)

### L107 isGalois_fixedFieldOf

Consider the fixed field of the normal subgroup $U$. If $x$ is fixed by $U$, then for $\gamma\in\Gamma'$ and $u\in U$ we have $u(\gamma x)=\gamma((\gamma^{-1}u\gamma)x)=\gamma x$. Thus every $\gamma$ preserves the fixed field. Since $\Gamma'$ maps onto the automorphism group of $\Omega/K$, the criterion `normal_iff_forall_map_le'` gives normality. The field inherits separability from the larger extension, so it is Galois over $K$. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=109#L107)

### L113 kummer_cup_eq_neg_cyclicClass

Let $r(g)$ be the representative of $\xi(g)$ in $0,\ldots,n-1$, and let $c(g,h)$ be the carry from adding $r(g)/n$ and $r(h)/n$. Then $r(g)+r(h)-r(gh)=nc(g,h)$. For the continuous cochain $b(g)=r(g)a$ we calculate
$$
(db)(g,h)=r(h)(ga-a)+c(g,h)\,na=z(g,h)+c(g,h)w .
$$
This is the sum of $z$ and the cyclic-class representative, so the two classes are negatives of each other. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=119#L113)

### L124 hilbert90_unitsRep

In multiplicative notation the continuous cocycle $f$ takes value $1$ at the identity. By `exists_openNormalSubgroup_apply_eq` there is an open normal subgroup $U$ with $f|_U=1$. Define a semilinear action on $\Omega$ by $T_g(x)=f(g)\,g(x)$. The cocycle identity gives $T_gT_h=T_{gh}$, and $U$ fixes $1$ for this action. By Galois correspondence, $U$ is the group fixing its fixed field pointwise, and $U$ has finite index. The descent lemma `mem_span_fixed` therefore writes $1$ as an $\Omega$-linear combination of globally fixed vectors, at least one of which is a nonzero $x$. Then $f(g)g(x)=x$, so setting $m=x^{-1}$ gives $f(g)=g(m)/m$. [`mem_span_fixed`](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FNonUnitalUnits.lean#l22-mem_span_fixed) · [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=130#L124)

### L138 exists_kummer_cocycle

By algebraic closedness take $a^n=x$. Since $x$ is fixed, $g(a)/a$ is an $n$th root of unity. The chosen isomorphism $j:\mathbb Z/n\mathbb Z\to\mu_n$ gives the unique $\xi(g)=j^{-1}(g(a)/a)$. The coboundary $g\mapsto g(a)/a$ is continuous with discrete values, so $\xi$ is continuous. The cyclotomic character modulo $n$ is trivial, so $g$ fixes every $n$th root of unity. Thus $(gh)(a)/a=(g(a)/a)(h(a)/a)$, and $\xi$ is a homomorphism. If $b^n=x$, then $b/a$ is a fixed $n$th root of unity, so $g(b)/b=g(a)/a$ and the same $\xi$ works for every $b$. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=145#L138)

### L149 DiscreteModule.HoldsCorestrictions

The condition requires $Y$ to contain all coboundaries of the full group. For each $y\in Y'$ it also requires a lift $F$ with values in the function module. The Shapiro map from L34 sends $F$ to $y$, and summing the function values of $F$ gives a cocycle in $Y$. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=150#L149)

### L153 DiscreteModule.resH2_swap

The two iterated restrictions express $U\cap V$ with membership in $V$ and then $U$, or in $U$ and then $V$. Swapping the two membership conditions gives a group isomorphism compatible with inclusion into $\Gamma$. Pulling back one restricted class yields the other, and pulls back zero to zero. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=155#L153)

### L159 DiscreteModule.mem_of_prime_step

Let $a$ be the image of $\alpha$ in $H^2(\Gamma,M)/S$. Suppose a prime $\ell$ divides the additive order of $a$, and consider the finite group $Q=\Gamma/W$. Among the $\ell$-subgroups on whose preimage some class $\alpha-s$ vanishes, choose one maximal under inclusion, called $K$. Put $|K|=\ell^n$ and choose the associated $s\in S$. The trivial subgroup is one candidate because $\alpha|_W=0$. By L96, the index $[Q:K]$ kills $\alpha-s$ on the full group and hence kills $a$. Thus $\ell$ divides $[Q:K]$, giving $\ell^{n+1}\mid |Q|$. By `Sylow.exists_subgroup_card_pow_succ` enlarge $K$ to a group $L$ of order $\ell^{n+1}$.

The index of $K$ in the $\ell$-group $L$ is $\ell$, so it is normal. Let $U$ be the preimage of $L$ and $V$ the preimage of $K$ viewed inside $U$. Both contain $W$ and are open, with $V$ normal in $U$ of index $\ell$. Iterated restriction is restriction to the preimage, using L153 to exchange nested subgroup conditions, so $\alpha-s$ vanishes on $V$. The prime-index hypothesis gives $s'\in S$ such that $\alpha-s'$ vanishes on $U$, contradicting maximality of $K$. Thus no prime divides the additive order of $a$. The order is $1$, so $\alpha\in S$. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean&view=source&end=175#L159)
