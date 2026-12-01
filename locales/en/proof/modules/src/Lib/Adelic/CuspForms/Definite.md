# First minimum, height, and rapidly decreasing automorphic functions

Let $\lambda_1(g)$ be the first minimum of the rational lattice moved by $g$, obtained as the infimum of the nonzero lattice lengths together with $1$. Thus $0<\lambda_1(g)\le1$, and the height is $\operatorname{ht}(g)=1/\lambda_1(g)$. [Definition and positivity of the truncated first minimum](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean#l85-firstminimum_pos)

### L13 inf_le_firstMinimum_sum

The moved lattice in a direct sum is the direct sum of the two moved lattices. Any nonzero vector has a nonzero component, and its Euclidean norm is at least that component's norm. Hence its length is at least the first minimum of that component's lattice and therefore at least the smaller of the two first minima. Taking the infimum together with $1$ gives the stated lower bound for the direct sum. [Lean source · Compare the norms of the two components](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean&view=source&end=19#L11)

### L25 Space.one_le_height

Since $0<\lambda_1(g)\le1$, its reciprocal $\operatorname{ht}(g)$ is at least $1$. [Lean source · Take the reciprocal of the truncated first minimum](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean&view=source&end=25#L25)

### L27 Space.height_pos

By L25, the height is at least the positive number $1$, hence strictly positive. [Lean source · Height is positive](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean&view=source&end=27#L27)

### L32 Space.exists_height_le_mul

Let $K$ be a compact set in the group and suppose $u=g^{-1}\gamma k\in K$ for rational $\gamma$. Compactness gives a uniform archimedean operator norm bound $R$ and a single positive integer $c$ clearing denominators in the finite matrix components. Given a rational vector $v$ in the lattice moved by $k$, take $c\gamma v$. In the standard coordinates at $g$ it is obtained by applying $c\,u$ to the coordinates of $v$ at $k$. Its finite component is therefore integral and its archimedean length is at most $cR$ times the original length. The transformed vector is nonzero if the original one is nonzero.

Hence $\lambda_1(g)\le C\lambda_1(k)$ with $C=\max(1,cR)$ accounting for the cutoff at $1$. Taking positive reciprocals gives $\operatorname{ht}(k)\le C\operatorname{ht}(g)$. [Uniform denominators and lattice norm bounds for compact sets](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean#l54-exists_smul_mulvec_mem_latticeball) · [Lean source · Compare lattice heights by rational translation and compactness](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean&view=source&end=39#L31)

### L41 Space.exists_mul_height_pow_le

If a rational element $\gamma$ satisfies $\gamma g\in K$, apply L32 with the identity as the comparison point. This yields $\operatorname{ht}(g)\le C_K\operatorname{ht}(1)$. Thus a fixed constant times $\operatorname{ht}(g)^B$ has a uniform upper bound on these elements $g$. [Lean source · Bound powers of the height using compact representatives](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean&view=source&end=43#L41)

### L45 Space.IsRapid.bounded

Rapid decay means that $|F(g)|\operatorname{ht}(g)^B$ is uniformly bounded for every integer exponent $B\ge0$. Take $B=0$ to see that $F$ is bounded. [Lean source · Use the decay condition at exponent zero](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean&view=source&end=45#L45)

### L47 Space.IsRapid.mul

If $|M(g)|\le C\operatorname{ht}(g)^A$, then $|M(g)F(g)|\operatorname{ht}(g)^B\le C |F(g)|\operatorname{ht}(g)^{A+B}$. The right-hand side is bounded by rapid decay of $F$ at exponent $A+B$. Hence $MF$ has rapid decay. [Lean source · Add the moderate growth exponent to the decay exponent](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean&view=source&end=48#L47)

### L50 Space.IsRapid.comp_mul_right

Fix the right factor $x$. Apply L32 to the compact singleton $\{x^{-1}\}$ to obtain $\operatorname{ht}(g)\le C_x\operatorname{ht}(gx)$. Then $|F(gx)|\operatorname{ht}(g)^B$ is bounded by $C_x^B$ times the bounded quantity for $F$ at $gx$ and exponent $B$. Thus right translation preserves rapid decay. [Lean source · Compare the translated height using a compact singleton](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean&view=source&end=52#L50)

### L54 Space.IsRapid.integrable

A continuous rapidly decreasing function is bounded and measurable. The automorphic quotient measure has finite total mass, so its integral of the absolute value is bounded by that mass times a uniform bound. The function is integrable. [Lean source · Integrate a bounded measurable function against the finite quotient measure](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean&view=source&end=55#L54)

### L59 Space.rapidFunctions

Take continuous, left rational-invariant, rapidly decreasing functions that are right invariant under some open subgroup of the finite adelic group. A linear combination is fixed by the intersection of the two open stabilizers. The triangle inequality preserves boundedness at each decay exponent, giving a complex subspace. Right translation by a finite adelic element preserves automorphy, since the open right stabilizer is conjugated. It also preserves rapid decay, so the space is a subrepresentation of the finite adelic right translation representation. [Right translation preserves rapid decay](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean#l50-spaceisrapidcomp_mul_right) · [Lean source · Check stability under linear combinations and right translations](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean&view=source&end=63#L57)

### L69 Space.isRapid_of_isCocompact

Suppose $F$ is continuous, invariant under left translation by rational points, and the rational quotient is compact. Choose a compact set $K$ meeting every rational left orbit. For each $g$, choose $\gamma$ with $\gamma g\in K$. Continuity bounds $|F(g)|=|F(\gamma g)|$ on the compact set, and L41 bounds $\operatorname{ht}(g)^B$. Multiplying the two bounds gives rapid decay for every $B$. [Lean source · Move the function value to a compact set and bound the original height](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean&view=source&end=72#L69)

### L74 Space.IsAutomorphic.mem_rapidFunctions

When all signs agree, the Hermitian form is definite and the rational automorphic quotient is compact. An automorphic function is already continuous and left rational-invariant, so L69 gives rapid decay. Together with automorphy this gives membership in the space of rapidly decreasing functions in L59. [Compactness of the rational quotient for a definite unitary group](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l156-spaceexists_iscompact_of_definite) · [Lean source · Deduce rapid decay from compactness of the definite quotient](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean&view=source&end=76#L74)
