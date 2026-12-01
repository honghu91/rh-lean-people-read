# Adelic torsion classes and coordinates of Shimura moduli points

### L23 torsionClass_eq_iff

The map `torsionClass` is the quotient by the submodule of integral adelic vectors. By `eq_iff_sub_mem`, two classes agree exactly when the difference lies in that submodule, meaning every coordinate of the difference is in $\widehat{\mathcal O}_E$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source&end=24#L23)

### L26 torsionClass_eq_zero

In L23 take the second vector to be zero. The difference is the original vector, so the class is zero exactly when every coordinate is integral. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source&end=27#L26)

### L29 torsionClass_induction

Every class has a representative vector. Quotient induction reduces the assertion to the hypothesis on all representatives. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source&end=30#L29)

### L34 exists_nsmul_adelicTorsion_eq_zero

Use L29 to choose a representative vector $x$. By `exists_forall_mul_mem_Ô` choose one nonzero natural number $m$ so that every $mx_i$ in the finite set of coordinates is integral. The quotient map preserves natural-number multiples. By L26 the $m$-fold multiple of the class is zero. [Clearing denominators in finitely many adelic coordinates](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l99-exists_forall_mul_mem_%C3%B4) · [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source&end=35#L34)

### L37 isOpen_preimage_torsionClass

The kernel of the quotient is the finite product of copies of $\widehat{\mathcal O}_E$, open by `isOpen_Ô`. The quotient topology is discrete since the kernel and all its cosets are open. Thus every set of classes has open inverse image. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source&end=38#L37)

### L40 torsionClass_mulVec_eq_zero

Assume all entries of $h$ are integral. By L26 the zero class condition makes all $x_i$ integral. The integral adele ring is closed under multiplication and finite sums, so every coordinate $(hx)_i=\sum_j h_{ij}x_j$ is integral. By L26 the resulting torsion class is still zero. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source&end=41#L40)

### L45 RealVectors

Record a complex number for each of the $n$ coordinates and each archimedean place of $E$. This gives $\prod_i\prod_{v\mid\infty}\mathbb C$ as the underlying real vector space. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source#L45)

### L49 ModuliPoint

A moduli point records a finite adelic frame $x$, a complex matrix $\ell$, and $\nu$ real vectors $P_i$, with proofs that $\ell$ is a reflection and $(x,\ell)$ satisfies the signature condition. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source&end=52#L49)

### L56 cmEmbedding

Take the product ring homomorphism of the complex embeddings $\Phi_v$ selected by the CM type, sending $e\in E$ to $(\Phi_v(e))_v$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source#L56)

### L60 realVecAction

Apply the CM-type embedding to the matrix coefficients and multiply the column vectors place by place. This yields the linear action $w_v\mapsto\Phi_v(\beta)w_v$ at $v$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source#L60)

### L65 toRealVectors

Apply the underlying additive map of L56 to each coordinate of $E^n$. Addition is preserved coordinatewise, giving an additive map into `RealVectors`. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source#L65)

### L69 frameCoords

Embed each coordinate along $E\to\mathbb A_f(E)$, then multiply on the left by $g^{-1}$. Matrix multiplication is linear over the finite adeles, so restriction of scalars and composition give the $E$-linear coordinate map. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source&end=70#L69)

### L74 frameTorsionClass

Restrict L69 to an $\mathcal O_E$-linear map, then take the quotient of L23. The image of $y$ is the torsion class of $g^{-1}y$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source&end=75#L74)

### L80 classLattice

Pull back the additive subgroup $S$ along `frameTorsionClass`. This is the group of $y\in E^n$ whose $g^{-1}y$ has torsion class in $S$. Take its image under the CM embedding followed by $Q$. This additive subgroup defines a $\mathbb Z$-submodule. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source&end=82#L80)

### L86 frameLattice

In L80 take $S=0$ and let $Q$ be the identity. By L26 the torsion class is zero exactly when $g^{-1}y$ is integral. The subgroup is therefore the CM image of $E^n\cap g\widehat{\mathcal O}_E^n$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source#L86)

### L95 IsPeriodMap

At archimedean place $v_0$ act by $i\ell$, and at the other places act by $i$. For every vector, require that this real-linear action followed by $Q$ is equal to applying $Q$ and then multiplying by $i$ in the target. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source#L95)

### L99 ModuliPoint.act

The new frame is $xg$, the reflection is unchanged, and vector $i$ becomes $\operatorname{cmEmbedding}(\alpha_i)P_i$. The element $g\in\operatorname{GU}^+$ is a unitary similitude. In `IsSignedFrame.mul` take the rational matrix on the left to be $1$, giving the same signature condition on the new frame. The reflection condition carries over because the matrix is unchanged. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source&end=101#L99)

### L105 ModuliPoint.IsLevelIso

Let $z$ be an invertible rational matrix. A level isomorphism from $a$ to $b$ requires $b.x^{-1}\iota(z)a.x\in K$. At the distinguished archimedean place $v_0$, the image of $z$ must conjugate the reflection of $a$ to that of $b$. At every marked point the difference between the action of $z$ on $a.P_i$ and $b.P_i$ must lie in the lattice of $b.x$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source&end=109#L105)
