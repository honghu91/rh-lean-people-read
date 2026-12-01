# The middle unitary block of the Bessel subgroup

Decompose the space into the hyperbolic columns, the positive-definite middle block $X_0$, the last column $z$, and the dual hyperbolic columns. The group $\mathcal H$ fixes the standard basis columns outside $X_0$. The embedding of the middle block below gives a factorization of any element of the Bessel subgroup. [Using the factorization to take a fixed unitary operator out of the Bessel integral](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FBesselNormInvariance.lean#l15-isbesselfunctionenorm_integral_bessels_mul)

### L17 toBesselH

Given $u\in U(X_0)$, define $\iota(u)$ to act by $u$ on $X_0$ and by the identity on the other blocks. The block $X_0$ is orthogonal to the other blocks, so this block diagonal matrix preserves the Hermitian form on the whole space. Multiplication of these matrices is multiplication of their middle blocks, making $\iota$ a group homomorphism. [Lean source · Embed the unitary matrix with identity blocks elsewhere](/?file=src%2FLib%2FAdelic%2FPoincare%2FMiddleGroupEmbedding.lean&view=source&end=20#L14)

### L24 toBesselH_mem

The group $\mathcal H$ fixes the standard basis columns outside $X_0$. The map $\iota(u)$ acts as the identity on those columns and hence belongs to $\mathcal H$. [Lean source · The image fixes the specified columns](/?file=src%2FLib%2FAdelic%2FPoincare%2FMiddleGroupEmbedding.lean&view=source#L24)

### L26 exists_toBesselH_eq

Suppose $h\in\mathcal H$ and the parameter $N$ is a unit. The fixed part consists of the hyperbolic columns and the last column $z$, with an invertible Gram matrix. For $x\in X_0$ and $v$ in the fixed part, we have $\langle v,hx\rangle=\langle hv,hx\rangle=\langle v,x\rangle=0$. Therefore $hx$ still lies in $X_0$. The inverse $h^{-1}$ also fixes the same part, so the restriction to $X_0$ is invertible and preserves its identity Hermitian form. Taking this unitary block as $u$ gives $h=\iota(u)$. [Lean source · Recover the middle block from the fixed columns and the form it preserves](/?file=src%2FLib%2FAdelic%2FPoincare%2FMiddleGroupEmbedding.lean&view=source&end=30#L26)

### L32 exists_besselU_mul_toBesselH

For $s\in\mathcal S$, the product decomposition gives $s=u h$ with $u\in\mathcal U$ and $h\in\mathcal H$. The preceding result identifies $h$ as the image of a middle unitary element, yielding $s=u\iota(g)$. [Product decomposition of the Bessel subgroup](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l184-mem_bessels) · [Lean source · Express the compact factor as an embedded middle unitary block](/?file=src%2FLib%2FAdelic%2FPoincare%2FMiddleGroupEmbedding.lean&view=source&end=34#L32)
