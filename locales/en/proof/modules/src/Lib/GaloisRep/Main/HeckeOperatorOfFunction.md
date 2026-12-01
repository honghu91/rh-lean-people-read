# Hecke polynomials and operators attached to test functions

### L15 coeff_heckePoly

In `heckePoly`, the term indexed by $i$ has exponent $N-i$, with $0\le i\le N$. For the coefficient of degree $j$, all terms vanish if $j>N$. If $j\le N$, the only contribution has $i=N-j$, so the coefficient is $\bigl((-1)^{N-j}q^{\binom{N-j}{2}}\bigr)t_{N-j}$. [Lean source](/?file=src%2FLib%2FGaloisRep%2FMain%2FHeckeOperatorOfFunction.lean&view=source&end=17#L15)

### L19 HasHeckePolyAt.isMonicOfDegree

Write $N=|n|$. The Hecke polynomial data makes the form spherical at this place and gives $T_{w,0}f=t_0f$. The lemma `heckeGL_zero` identifies the index-zero operator with the identity on spherical vectors, so $t_0f=f$. Since $f\ne0$, scalar multiplication on this vector is injective, giving $t_0=1$. The coefficient formula in L15 now gives coefficient $1$ at degree $N$ and zero at each higher degree. This proves monicity and degree $N$. [The index-zero Hecke operator](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean#l195-heckegl_zero) · [Lean source](/?file=src%2FLib%2FGaloisRep%2FMain%2FHeckeOperatorOfFunction.lean&view=source&end=22#L19)

### L24 Weight.nodup_jumps

Let $v$ be the place of $\sigma$ and put $u_j=\kappa_2(v)+\sum_{j<h<N}\kappa_1(v,h)+N-1-j$. If $i<j<N$, the summation range for the later index is contained in that for the earlier index and each summand is nonnegative. The inequality $N-1-i>N-1-j$ then gives $u_i>u_j$. According to the embedding $\sigma$, the definition uses either $u_j$ or $N-1-u_j$. Both assignments are injective on $0,\ldots,N-1$. Mapping the list of indices therefore preserves the absence of repetitions. [Lean source](/?file=src%2FLib%2FGaloisRep%2FMain%2FHeckeOperatorOfFunction.lean&view=source&end=26#L24)

### L35 leftTranslation

Let $g$ act by precomposition with $x\mapsto g^{-1}x$. This is pointwise complex-linear, and the identity element acts as the identity operator. The equality $(gh)^{-1}=h^{-1}g^{-1}$ gives the order required for composition of operators. This is the left regular representation. [Lean source](/?file=src%2FLib%2FGaloisRep%2FMain%2FHeckeOperatorOfFunction.lean&view=source&end=36#L35)

### L40 IsOperatorOf

An element $a$ of the group algebra witnesses the condition. Require $f$ to be the function whose value on each coset in $G/K$ is the sum of the corresponding coefficients of $a$. On every $K$-fixed vector, require $T$ to agree with the action of $a$. Thus the function is invariant under right translation by $K$ and supported on finitely many cosets. [Lean source](/?file=src%2FLib%2FGaloisRep%2FMain%2FHeckeOperatorOfFunction.lean&view=source#L40)

### L44 indicator_subgroup_mul_left

If $k\in K$, then $kg\in K$ holds exactly when $g\in K$ holds, by multiplying on the left by $k^{-1}$ in one direction and using closure under multiplication in the other. The two evaluations of the indicator with value $1$ on the subgroup therefore agree. [Lean source](/?file=src%2FLib%2FGaloisRep%2FMain%2FHeckeOperatorOfFunction.lean&view=source&end=45#L44)

### L47 IsOperatorOf.heckeFun_mul

Choose $b$ witnessing the group algebra formula for $T$. For the new operator take
$$
b'=\left(\sum_{q}F(q_{\mathrm{out}})[a(q_{\mathrm{out}})]\right)b,
$$
Here $q$ runs over the finitely many supporting cosets supplied by `HasFiniteCosets`. Left multiplication by $[a(q_{\mathrm{out}})]$ followed by taking the coset function precomposes the original function with $g\mapsto a(q_{\mathrm{out}})^{-1}g$, the left translation of L35. Hence the coset function of $b'$ is the specified $\varphi$. In a representation, group algebra multiplication becomes composition. The element in parentheses acts by the stated Hecke operator, whose restriction to the level space is given. Thus the action there is the product of that restriction with $T$. [Expansion of a group algebra element as an operator](/proof/notes?file=src%2FLib%2FShimura%2FHeckeTower%2FGroupRingOperators.lean#l23-asalgebrahom_eq_sum_support) · [Lean source](/?file=src%2FLib%2FGaloisRep%2FMain%2FHeckeOperatorOfFunction.lean&view=source&end=50#L47)
