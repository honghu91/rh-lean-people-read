# Positive-power vanishing, transfer of local conditions, and unramified periods

### L19 eval₂_eq_zero_of_pos_pow

Let $S,T$ be ring elements commuting with the coefficient field $K$, with $a_i\ne0$. Put $p(X)=\prod_i(X-a_i)$ and assume $p(T)=0$. For every $m>0$ suppose $\prod_i(ST^m-\alpha_i a_i^m)=0$. We seek the same equality for $m=0$.

Set $B=K[X]/(p)$ and let $u$ be the class of $X$. Since $p$ is monic, $B$ is finite-dimensional. Its defining polynomial has nonzero constant term, so $X$ is coprime to $p$ and $u$ is a unit. For the $i$th factor define $\lambda_i:B\to A$ by sending the polynomial class $b$ to $S\,b(T)-\alpha_i b(a_i)$. Both evaluations kill $p$, so the map is well-defined. Multiply these linear-map values in the given order to get a linear map $\Lambda$ from the tensor product. For $U=u\otimes\cdots\otimes u$, we have $\Lambda(U^m)=\prod_i(ST^m-\alpha_i a_i^m)$.

The unit $U$ lies in a finite-dimensional algebra, so its powers satisfy a polynomial relation with nonzero constant term. If a relation initially has zero constant term, divide it by the smallest power of $U$ that occurs. Applying $\Lambda$, the positive-power terms vanish. The nonzero constant coefficient therefore forces $\Lambda(1)=0$, giving $\prod_i(S-\alpha_i)=0$. The proof uses only that $S,T$ commute with the coefficients and the factors are multiplied in their given order. [Lean source · Finite-dimensional tensor algebra and the relation among positive powers](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean&view=source&end=38#L17)

### L43 local_clauses_of_retract

Suppose the open embedding $\phi$ is induced by an automorphism $c$ of the algebraic closure. Put $A'=c^{-1}A$, and suppose $r'(g)P=Pr(\phi g)$ for $g$ in an identity neighbourhood $S$, with $P'P=I$. Conjugation identifies the inertia and decomposition groups and the coefficient embeddings that induce the places. Since $\phi$ is an open embedding, the intertwining identity holds on the corresponding local representations after shrinking the neighbourhood.

If $\ell$ is a unit at $A$ and $r'$ is trivial on a smaller neighbourhood in inertia, multiply the intertwining identity on the left by $P'$ to see that $r$ is trivial on the corresponding neighbourhood. Likewise for $s\in S$, the identity $Q(r'(s))P=P Q(r(\phi s))$ transfers an annihilating polynomial from $r'$ to $r$. [Lean source · Inertia and polynomial cancellation](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean&view=source&end=61#L40)

Above $\ell$, rewrite the embedding inducing the place using $c$ and $\phi$. The corresponding linear map of local period modules still has a left inverse and intertwines the actions on the common open subgroup. Transfer of admissibility through an injection passes potential crystallinity from $r'$ to $r$. For compatible Weil pairs, $P$ also intertwines linear Frobenius. Injectivity on the period modules then passes the annihilation identity. When $PP'=I$ as well, $P$ gives a base-change isomorphism, preserving Hodge–Tate jumps along the isomorphism and the corresponding coefficient embedding. [Admissibility through an injection](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean#l107-isadmissibleof_jointly_injective) · [Annihilation through an injection](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean#l175-iskilledbyof_jointly_injective) · [Lean source · Local periods, jumps, and Frobenius](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean&view=source&end=76#L62)

[Lean source](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean&view=source&end=76#L43)

### L81 local_clauses_twist

Let $r'=\nu\otimes r$, where $\nu$ is a one-dimensional scalar character. Away from $\ell$, if both representations are trivial on a neighbourhood in inertia, their tensor product is trivial on the intersection of those neighbourhoods. It is also trivial on all of inertia when both representations are. Above $\ell$, crystallinity and potential crystallinity follow from admissibility of the tensor product. This gives the finite-type and good local conditions.

If the sole jump of $\nu$ at the given coefficient embedding is $u$, choose a corresponding nonzero Hodge–Tate period. Tensoring with this period sends the degree $v$ periods of $r$ to degree $v+u$ with the same multiplicity. Thus the multiset of jumps is shifted by $u$.

Fix a Weil element. If the action of $\nu$ is killed by $X-c$, its linear action is the scalar $c$. The tensor acts by $c$ times the action on $r$. Thus the annihilation identity for $Q(cX)$ on $r$ gives the identity for $Q(X)$ on $r'$. Away from $\ell$ this is a matrix substitution. Above $\ell$ use the bilinear pairing on period modules and the tensor formula for linear Frobenius to make the same substitution. [Lean source · Transfer under tensoring](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean&view=source&end=99#L78)

### L112 Frobenius and Galois actions on the tensor product of period rings

On $A_{\inf}\otimes_{\mathbb Z_p}T$, use the existing algebra action of $\mathrm{FrobGal}$ on the first factor and the identity on the coefficient algebra $T$. The tensor product algebra maps give an action preserving addition, multiplication, and the unit. [Lean source · Instance](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean&view=source&end=114#L112)

### L119 exists_unramified_period

Let $T$ be a finite free $\mathbb Z_p$-algebra, with $(1-a)^e$ divisible by $p$. Put $\alpha=1\otimes a$ and let $\varphi$ be Frobenius on the period ring. The first step is to construct a unit $y$ with $\alpha\varphi(y)=y$.

Put $L(x)=\alpha\varphi(x)-x$. The map $\varphi-1$ is surjective on $A_{\inf}$ and stays surjective after tensoring with $T$. Given an error term $v$, solve $(\varphi-1)x=v$ and write $v=L(x)+(1-\alpha)\varphi(x)$. Since $L$ commutes with multiplication by $1-\alpha$, iterating $e$ times gives $v=L(n)+(1-\alpha)^e w$. The final term is divisible by $p$, so $L$ is surjective modulo $p$. The ring is $p$-adically complete and $L$ commutes with multiplication by $p$, so lifting solutions successively makes $L$ surjective. [Surjectivity of Frobenius minus the identity](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean#l209-ainfexists_frobend_sub_xi_pow_mul_eq)

Choose $L(x)=1$ and set $y=1+(1-\alpha)x$. Then $L(1)=\alpha-1$ and $L((1-\alpha)x)=1-\alpha$, yielding $L(y)=0$. Since $1-\alpha$ is nilpotent modulo $p$ in the $p$-adically complete ring, it belongs to the Jacobson radical. Thus $y$ is a unit. [Lean source · Successive solutions and the unit solution](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean&view=source&end=134#L116)

For $m\in\mathrm{FrobGal}$, the action commutes with $\varphi$ and fixes $\alpha$, so $m(y)$ satisfies the same equation. Hence $m(y)/y$ is fixed by $\varphi$. The Frobenius fixed subring of $A_{\inf}$ is $\mathbb Z_p$. Tensoring with the free module $T$ preserves this kernel, so the ratio comes from $T$. [Frobenius fixed points in the period ring](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean#l103-exists_algebramap_eq_of_frobenius_eq)

For a Weil pair $(s,k)$, the composite action $(k,s)$ is the identity on the Witt vectors of the residue field. Thus the ratio coming from $T$ becomes $1$ there. The coefficient embedding stays injective after tensoring, and the image of $y$ remains a unit, so the ratio itself is $1$. Hence $\varphi^k s(y)=y$. Iterating $\alpha\varphi(y)=y$ then gives $s(y)=\alpha^k y$. [Lean source · Frobenius fixed points and Weil pairs](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean&view=source&end=147#L135)

[Lean source](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean&view=source&end=147#L119)

### L154 isPotCrys_of_unramified_char

Let $\nu$ be a continuous scalar character trivial on a neighbourhood in inertia. Choose a smaller local open subgroup $U$ on whose inertia $\nu$ is trivial, and with $\|1-\nu(g)\|_p<1$ for $g\in U$. Take a Frobenius element $\phi$ of this subgroup, with residue degree $f$. Over the algebraically closed coefficient field choose $a^f=\nu(\phi)$ with $\|1-a\|_p<1$. Such a root exists because $X^f-\nu(\phi)$ has value of norm less than $1$ at $1$. The product of its linear factors evaluated at $1$ thus has norm less than $1$, so some factor has norm less than $1$. Take a finite integral coefficient ring $O$ containing $a$. The power $(1-a)^e$ is divisible by $p$ for sufficiently large $e$, so L119 gives a unit period $y$. [Lean source · Choosing an open subgroup and a root, then constructing the period](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean&view=source&end=168#L149)

On the dense subgroup of powers of $\phi$ times inertia elements, L119 gives $g^{-1}y=\nu(g)y$. This uses triviality of $\nu$ on the inertia factor and $a^f=\nu(\phi)$ for the relation between powers of Frobenius and Weil degrees. For general $g$ the ratio still belongs to $O$. Evaluate coefficients through the period-ring projection to make the desired identity a closed condition and extend it from the dense subgroup. Injectivity on coefficients and invertibility of $y$ then give the identity for the original ratio. Thus $gy=\nu(g)^{-1}y$ on the chosen open subgroup. [Lean source · Extension from the dense subgroup of Weil elements](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean&view=source&end=178#L169)

Send $y$ to the crystalline period ring. On the tensor representation its inverse character cancels $\nu$ on the coefficient module, so each $(1\otimes x)y$ is a potentially crystalline period. As $y$ is a unit these elements span after period base change, proving potential crystallinity. Evaluating the unit period $y$ at each coefficient embedding gives a nonzero degree-zero Hodge–Tate period, so the jumps agree with those of the trivial action. For a Weil pair $(s,k)$, L119 makes the composite action on the period fix $y$. On the generators just described, linear Frobenius is therefore the scalar $\nu(s)$, so $X-\nu(s)$ annihilates it. [Lean source · Potential crystallinity, jumps, and the annihilating polynomial](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean&view=source&end=193#L179)

[Lean source](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean&view=source&end=193#L154)
