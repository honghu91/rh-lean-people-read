# Cup products and Cartier duality

### L21 unitsModule

Write $\Omega^\times$ additively and give it the discrete topology, retaining the linear representation of the Galois action. For each fixed unit, the orbit map of its underlying field element is locally constant. The injection from units to field elements implies local constancy of the unit's orbit map as well. The space of units is discrete, so continuity for each fixed unit gives joint continuity. [Lean source · the discrete module of field units](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCupProduct.lean&view=source&end=22#L21)

### L24 Typeclass instance at line 24

Rewrite the target multiplicatively. When $A$ is finite, every value of an additive homomorphism is killed by $|A|$. It corresponds to one of the finitely many $|A|$th roots of unity. There are only finitely many functions from the finite source to this finite root set. Lean uses the existing finiteness instance via the equivalence to multiplicative notation. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCupProduct.lean&view=source#L24)

### L26 Typeclass instance at line 26

For a positive integer $m$, algebraic closure gives a nonzero $m$th root of every nonzero field element. In additive notation multiplication by $m$ is therefore surjective. Inversion handles negative integers, giving divisibility by every nonzero integer. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCupProduct.lean&view=source&end=27#L26)

### L34 pairingAnnihilator

Restrict the first variable of $b$ to $L$, then interchange the variables to send $y$ to the homomorphism $x\mapsto b(x,y)$. Its kernel is the set of elements with $b(x,y)=0$ for every $x\in L$. This kernel is the annihilator subgroup. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCupProduct.lean&view=source&end=35#L34)

### L37 Typeclass instance at line 37

Equip the additive homomorphism space with the discrete topology. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCupProduct.lean&view=source#L37)

### L39 Typeclass instance at line 39

The topology chosen in L37 is discrete by definition, so the required equality follows by reflexivity. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCupProduct.lean&view=source#L39)

### L43 card_pairingAnnihilator_mul_card

Restrict the first variable of the pairing to $L$. Write $K_L,K_B$ for the left and right kernels, so $K_L=L\cap\ker b$ and $K_B=L^\perp$. By $C\cong\mathbb Q/\mathbb Z$, the quotient $L/K_L$ injects into $\operatorname{Hom}(B/K_B,\mathbb Q/\mathbb Z)$, and $B/K_B$ likewise injects into the dual of $L/K_L$. The kernels we divided out are exactly the elements pairing trivially on each side. If one quotient is finite, its rational-mod-integer dual has the same order by `card_hom_QZ`. The other quotient is then finite and its order divides the first. Interchanging the sides gives reverse divisibility, hence equal orders. If both quotients are infinite, their cardinalities in the natural-number convention of this statement are both $0$. In either case the two kernel indices agree. Apply $|L|=|K_L|[L:K_L]$ and $|B|=|K_B|[B:K_B]$. The same index factor gives $|K_B||L|=|B||K_L|$. [Lean source · comparing indices by injection into the dual quotients](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCupProduct.lean&view=source&end=49#L43)

### L58 cupProduct

For $x\in Z^1(M)$ and $y\in Z^1(N)$ put $C(g,h)=b(x(g),g\,y(h))$, using the module action of $g$. Continuity follows from continuity of the cocycles, the module action, and the pairing on discrete modules. Equivariance gives $g C(h,k)=b(gx(h),ghy(k))$. In the two-cocycle identity expand $x(gh)=x(g)+g x(h)$ and $y(hk)=y(h)+h y(k)$. Biadditivity makes the terms cancel in pairs. Take the class of $C$ in $H^2(W)$. The representative is additive in each argument and remains biadditive after taking classes. [Lean source · forming the two-cocycle and taking its class](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCupProduct.lean&view=source&end=60#L58)

### L66 cupProduct_flip

Set $d(g)=-b(x(g),y(g))$, a continuous cochain. Expand $g\,d(h)-d(gh)+d(g)$ using the one-cocycle identities and equivariance of the pairing. The terms involving only $g$ or only $h$ cancel, leaving $b(x(g),g y(h))+b(g x(h),y(g))$. This is exactly the sum of the representatives for the two orders of the cup product. Their sum is a coboundary, so their classes are negatives of one another in $H^2$. [Lean source · the cochain whose coboundary gives the sum](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCupProduct.lean&view=source&end=68#L66)

### L76 DiscreteModule.cartierDual

On $\operatorname{Hom}(M,\Omega^\times)$ define the action $g\cdot f$ as $m\mapsto g(f(g^{-1}m))$. It is an additive homomorphism and depends linearly on $f$. The group law follows since inverse elements compose in reverse order and the outside action is a group action. Give the space of homomorphisms the discrete topology. For fixed $f$, the action is continuous in each coordinate $m$. Since $M$ is finite, intersect finitely many neighborhoods to make all coordinates constant at once. This gives continuity of the orbit maps and of the action. [Lean source · continuity in the discrete dual](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCupProduct.lean&view=source&end=78#L76)

### L82 DiscreteModule.evalCup

Apply L58 to the evaluation pairing $(f,m)\mapsto f(m)$. By L76, $(g f)(g m)=g(f(m))$, so the pairing is equivariant and gives the stated evaluation cup product. [Cup product for an equivariant pairing](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCupProduct.lean#l58-cupproduct) · [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCupProduct.lean&view=source#L82)

### L88 DiscreteModule.Hom.cartierDualMap

Send $f$ to $f\circ u$. Composition commutes with pointwise addition and multiplication by integers. Since $u$ is equivariant, $u(g^{-1}m)=g^{-1}u(m)$. Substitution into the action formula in L76 shows that the linear map is equivariant and is therefore a morphism of the dual modules. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCupProduct.lean&view=source&end=89#L88)
