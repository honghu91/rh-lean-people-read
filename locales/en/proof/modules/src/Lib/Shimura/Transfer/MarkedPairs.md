# Conjugation invariance for marked triples

### L17 ratConj_eigenReflection

Under the complex embedding, the matrix of $zyz^{-1}$ is conjugate to the matrix of $y$ by $z$, so the characteristic polynomial is unchanged. Thus `eigenReflection` uses the same characteristic polynomial and the same numbered root to form the interpolation polynomial. Evaluating a polynomial at a matrix commutes with conjugation, giving the claimed identity. When the marking condition is false, the constant polynomial $1$ gives the same identity. [Definition of the reflection for a numbered root](/proof/notes?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean#l58-eigenreflection) · [Lean source](/?file=src%2FLib%2FShimura%2FTransfer%2FMarkedPairs.lean&view=source&end=19#L17)

### L21 isSignedFrame_mul_iff

If $xg$ is a frame for the sign datum $\ell$, apply `IsSignedFrame.mul` with rational left multiplier $z$ and right multiplier $g^{-1}\in\operatorname{GU}$. The result is that $\iota(z)x$ is a frame for the conjugate sign datum. For the reverse implication use left multiplier $z^{-1}$ and right multiplier $g$, since the two conjugations are inverse. [Transforming a signed frame by rational matrices and unitary similitudes](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean#l105-issignedframemul) · [Lean source](/?file=src%2FLib%2FShimura%2FTransfer%2FMarkedPairs.lean&view=source&end=23#L21)

### L25 finsum_countTerm_eq_sum

Evaluate the two versions of `countTerm` on the same orbit representative. Both terms vanish when the signature condition fails. When it holds, the weighted term is the term with weight $1$ multiplied by $w(P,\mu)$. Its support is therefore contained in the finite support of the unweighted term, so the sum can be taken over that finite set. [Definition of the counting term](/proof/notes?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean#l163-countterm) · [Lean source](/?file=src%2FLib%2FShimura%2FTransfer%2FMarkedPairs.lean&view=source&end=27#L25)

### L32 isReflection_eigenReflection

Separability gives pairwise distinct numbered roots $\lambda_i$. Choose a basis in which the complex matrix $y$ becomes $\operatorname{diag}(\lambda_i)$. The Lagrange interpolation polynomial is $1$ at root $i$ and $-1$ at all other roots. Thus the $i$th marked reflection in this basis is $2E_{ii}-1$. It satisfies the definition of a reflection, which is preserved by change of basis.

Conversely, write a reflection commuting with $y$ as $J=uw^{\mathsf T}-1$ with $w^{\mathsf T}u=2$. As the diagonal roots are distinct, commutation gives $u_a w_b=0$ whenever $a\ne b$. The dot product is $2$, so there is an $i$ with $u_i w_i\ne0$. The off-diagonal equations then give $u_a=w_a=0$ for all $a\ne i$, and the dot product gives $u_i w_i=2$. Hence $J+1=2E_{ii}$. Left multiplication by the diagonal matrix scales this by $\lambda_i$. The matrices $2E_{jj}-1$ are distinct, so $J$ equals the reflection indexed by $j$ exactly when $i=j$. Conjugating back gives both assertions. [Lean source](/?file=src%2FLib%2FShimura%2FTransfer%2FMarkedPairs.lean&view=source&end=45#L32)

### L47 heckeAlgebra.heckeCosetFn_conj

The coset function is right $K$-invariant by definition. Applying the Hecke element to the basis vector for the coset $K$ gives a combination of cosets whose coefficients are the values of this function. The `fixedToEigen` condition makes the resulting vector invariant under left translation by $K$, so its coefficient function is left $K$-invariant as well. Successive use of these invariances shows that the values at $x^{-1}gx$ and $g$ agree. [The fixedToEigen condition](/proof/notes?file=src%2FLib%2FShimura%2FHeckeTower%2FGroupRingOperators.lean#l32-fixedtoeigen) · [Lean source](/?file=src%2FLib%2FShimura%2FTransfer%2FMarkedPairs.lean&view=source&end=48#L47)

### L50 heckeAlgebra.mem_GUPlus_of_ne_zero

By `spanOn.exists_mem_of_cosetFn_ne_zero`, the coset contains a support element $d\in\operatorname{GU}^+$, so $g=dk$ for some $k\in K$. By `mem_GUPlus_of_mem_levelGU`, we have $k\in\operatorname{GU}^+$. Closure under multiplication gives the same membership for $g$. [A nonzero coset value gives a support representative](/proof/notes?file=src%2FLib%2FShimura%2FHeckeTower%2FGroupRingOperators.lean#l46-spanonexists_mem_of_cosetfn_ne_zero) · [The level subgroup lies in the positive unitary similitude group](/proof/notes?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean#l214-mem_guplus_of_mem_levelgu) · [Lean source](/?file=src%2FLib%2FShimura%2FTransfer%2FMarkedPairs.lean&view=source&end=52#L50)

### L54 countTerm_mk

Start from a triple $(xK,y,\mu)$. The selected orbit representative is obtained by some $z\in\operatorname{GL}_n(E)$ and has the form $(\iota(z)xK,zyz^{-1},\mu)$. The selected representative of its coset is $\iota(z)xk$ for some $k\in K$. The inverse automorphism used in the definition therefore satisfies
$$
\gamma(zyz^{-1},\iota(z)xk)=k^{-1}\gamma(y,x)k.
$$
By L47, the Hecke function has the same value. Matrix conjugation also preserves the characteristic polynomial and the root index. By L17, conjugation by $z$ transforms the signature matrix, and L21 identifies the transformed frame condition with the original condition. Thus in either branch of the definition the value can be computed from the original triple. [Conjugation invariance of the Hecke coset function](/proof/notes?file=src%2FLib%2FShimura%2FTransfer%2FMarkedPairs.lean#l47-heckealgebraheckecosetfn_conj) · [Conjugation formula for the marked reflection](/proof/notes?file=src%2FLib%2FShimura%2FTransfer%2FMarkedPairs.lean#l17-ratconj_eigenreflection) · [Equivalence of the signed frame conditions](/proof/notes?file=src%2FLib%2FShimura%2FTransfer%2FMarkedPairs.lean#l21-issignedframe_mul_iff) · [Lean source](/?file=src%2FLib%2FShimura%2FTransfer%2FMarkedPairs.lean&view=source&end=60#L54)
