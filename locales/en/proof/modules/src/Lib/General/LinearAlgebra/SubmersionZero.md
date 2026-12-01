# Separating linear forms, ultrametric matrix bounds and holomorphic vanishing

### L11 tensor_eq_zero_of_separating

Let $R$ be a principal ideal domain and $V$ a torsion-free $R$-module. Suppose the common kernel of the linear forms $f_i:U\to R$ is zero. Let $Z\in U\otimes_R V$ satisfy $(f_i\otimes1)Z=0$ for each $i$. Write $Z$ as a finite sum of pure tensors and let $W\subseteq V$ be the finitely generated submodule spanned by their right factors. Thus $Z$ has a preimage in $U\otimes_R W$. The module $W$ is torsion-free and therefore finite free. In a basis $(w_j)$ write the preimage as $\sum_j u_j\otimes w_j$. For each $i$ we have $\sum_j f_i(u_j)w_j=0$ in $V$. The inclusion $W\hookrightarrow V$ and independence of the basis give $f_i(u_j)=0$ for all indices. The common-kernel condition gives $u_j=0$ for every basis coefficient, so $Z=0$. [Lean source · Proof](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSubmersionZero.lean&view=source&end=19#L9)

### L23 norm_mulVec_le

Let $K$ be an ultrametric normed field and suppose the entries of a finite matrix $M$ have norm at most $c\ge0$. The $i$th component is $\sum_j M_{ij}x_j$. Its norm is bounded by the greatest norm of a summand by the ultrametric triangle inequality, hence by $c\|x\|_\infty$. Taking the supremum over rows gives $\|Mx\|_\infty\le c\|x\|_\infty$. The empty sum is zero and satisfies the same bound. [Lean source · Proof](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSubmersionZero.lean&view=source&end=26#L21)

### L30 eq_zero_of_submersion

Let $E,F$ be complex Banach spaces, $G:F\to\mathbb C$ entire, and $f:E\to F$ strictly differentiable over the complex numbers at $a$ with surjective derivative. If $G\circ f$ vanishes near $a$, the submersion theorem for strictly differentiable maps gives $f_*(\mathcal N(a))=\mathcal N(f(a))$. Hence $G$ vanishes near $f(a)$. The complex Banach space is connected, so the holomorphic identity theorem applied to $G$ and the zero function gives $G(y)=0$ for every $y\in F$. [Lean source · Proof](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSubmersionZero.lean&view=source&end=34#L28)
