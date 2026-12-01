# Coset functions and operators in the group algebra

### L17 spanOn

For $D\subseteq G$, define `spanOn D` as the $k$-linear span in the group algebra $k[G]$ of the basis vectors $[d]$ for $d\in D$. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FGroupRingOperators.lean&view=source#L17)

### L23 asAlgebraHom_eq_sum_support

A group algebra element has a finite expansion $a=\sum_g a_g[g]$ on its support. The algebraic extension of the representation sends $[g]$ to $\pi(g)$, so $a$ acts by the finite sum $\sum_g a_g\pi(g)$. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FGroupRingOperators.lean&view=source&end=24#L23)

### L28 cosetFn

Let $k[G]$ act on the free module on $G/K$. The element $[g]$ sends the basis vector $[K]$ to $[gK]$. Hence the coefficient of $a\cdot[K]$ at the coset $q$ is $\sum_{g\,:,gK=q}a_g$, summed over the finite support of $a$. This defines `cosetFn`. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FGroupRingOperators.lean&view=source#L28)

### L32 fixedToEigen

Given a group homomorphism $\iota:H\to G$, a subgroup $J\subseteq H$, and a character $\chi:J\to k$, require that $a$ send $K$-fixed vectors in every $k$-linear representation $\pi$ to the $\chi$-eigenspace for $J$ acting through $\iota$. The defaults are $J=\iota^{-1}(K)$ and $\chi=1$. For each such vector, the map $a\mapsto\pi(a)v$ is linear and the target eigenspace for $J$ is a submodule. These conditions are therefore closed under zero, addition, and scalar multiplication. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FGroupRingOperators.lean&view=source&end=34#L32)

### L39 Model.cosetSum

First add the coefficients of $a$ within each coset. Then take the finite linear combination of the values of $\psi:G/K\to W$ with these sums as coefficients. This gives $\sum_g a_g\psi(gK)$. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FGroupRingOperators.lean&view=source#L39)

### L41 single_one_mem_levelSpace

In the permutation representation on $G/K$, any $k\in K$ satisfies $kK=K$ and hence fixes the basis vector supported at $K$. That is the required membership in the level space. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FGroupRingOperators.lean&view=source&end=42#L41)

### L46 spanOn.exists_mem_of_cosetFn_ne_zero

For each generator $[d]$ of the span defined by $D$, its coset function is supported only at $dK$. If a coset $q$ has no representative $d\in D$ with $dK=q$, taking the coefficient at $q$ is a linear map that kills every generator and hence the entire span. Thus a nonzero coset coefficient of $a$ at $q$ guarantees such a $d$. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FGroupRingOperators.lean&view=source&end=47#L46)

### L49 spanOn.mul

Expand the two factors as finite linear combinations of their generators. Each basis product is $[g][g']=[gg']$, with $g\in D$ and $g'\in D'$. The hypothesis puts $gg'\in D''$, so every term and the full sum belong to $\operatorname{spanOn}(D'')$. The source applies `span_mul_span` followed by `span_mono`. [Lean source](/?file=src%2FLib%2FShimura%2FHeckeTower%2FGroupRingOperators.lean&view=source&end=50#L49)
