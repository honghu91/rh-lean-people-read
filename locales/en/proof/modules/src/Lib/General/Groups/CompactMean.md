# Averaging a smooth representation over a compact subgroup

Let $\rho$ be a smooth representation of the topological group $G$ on a complex vector space $V$, and let $H$ be a compact subgroup. Each orbit map on $H$ is locally constant and can be averaged over finitely many cosets. The resulting operator $P_H$ projects onto the space fixed by $H$. [Double coset averages and change of level](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l32-classintegral)

### L16 IsSmoothRep

For each vector $x$, some neighborhood of the identity satisfies $\rho(g)x=x$ for all its elements. Equivalently, the stabilizer of every vector is open. [Lean source · Smoothness from an identity neighborhood](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source&end=16#L15)

### L19 IsUnitary

For a sesquilinear form $B$, require $B(x,x)>0$ as a positive real value for every nonzero $x$. Also require invariance $B(\rho(g)x,\rho(g)y)=B(x,y)$ for all $g,x,y$. [Lean source · Define a positive definite invariant form](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source&end=19#L18)

### L21 Restriction of scalars to the rationals

Restrict scalars along $\mathbb Q\to\mathbb C$. This allows class averages to use rational weights. [Lean source · Rational scalars on a complex vector space](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source#L21)

### L23 A single double coset

Take $\{1\}$ as the left subgroup and the whole group $G$ as the right subgroup. Every $g$ lies in $1\cdot G$, so there is just the double coset of the identity. [Lean source · Identify the unique double coset](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source&end=24#L23)

### L28 Finite type for a compact group

For compact $G$, the pair $\{1\}$ and $G$ has one double coset by L23, with trivial stabilizer. The right subgroup is the whole group, hence open and compact. This verifies the finite-type condition for the class average. [Lean source · Check the double cosets, stabilizers, openness and compactness](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source&end=29#L28)

### L31 orbit_mem_smoothInvariants

On the compact group $H\times H$, put $F(a,b)=\rho(a^{-1}b)x$. Left invariance under the trivial subgroup is automatic. Right translation by $(u,v)$ gives $F(au,bv)=F(a,b)$ exactly when $\rho(b^{-1}a u^{-1}a^{-1}b v)x=x$. For fixed $(a,b)$, the inner group element varies continuously and equals $1$ at $(u,v)=(1,1)$. Smoothness thus gives a neighborhood on which the equality holds. Compactness of $H\times H$ makes it possible to choose one identity neighborhood of $(u,v)$ working for all $(a,b)$. The right stabilizer of $F$ is therefore open. [Lean source · Choose a uniform stabilizer neighborhood using compactness](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source&end=35#L31)

### L39 compactMean

For $x$, take the normalized class average of $(a,b)\mapsto\rho(a^{-1}b)x$ on $H\times H$. By L31 each orbit function can be averaged over finitely many cosets. Addition and complex scalar multiplication commute with the average, giving the linear operator $P_H$. [Lean source · Construct the linear operator by class averaging](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source&end=41#L37)

### L46 apply_compactMean

For $h\in H$, right translate the first coordinate of the average by $h$, so that $(ah)^{-1}b=h^{-1}a^{-1}b$. Acting by $\rho(h)$ on the translated integrand recovers the initial function. The average is invariant under right translation and commutes with the linear action, giving $\rho(h)P_Hx=P_Hx$. [Lean source · Translate the first coordinate and factor out $\rho(h)$](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source&end=47#L46) · [Class averages under right translations and additive maps](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l180-map_classintegral)

### L49 compactMean_apply

The integrand for $P_H(\rho(h)x)$ is $\rho(a^{-1}bh)x$. Right translation $b\mapsto bh$ in the second coordinate preserves the average, so $P_H(\rho(h)x)=P_Hx$. [Lean source · Translate the second coordinate](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source&end=50#L49)

### L52 map_compactMean_of_const

Let $\phi$ be semilinear with $\phi(\rho(h)x)=c$ for every $h\in H$. A semilinear map preserves the rational weights in the class average, so $\phi$ can be moved inside. Since $a^{-1}b\in H$, the resulting function is constant at $c$. Its normalized average gives $\phi(P_Hx)=c$. [Lean source · Move the map inside and average the constant function](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source&end=54#L52)

### L59 map_compactMean_of_factor

Assume the linear map $\phi$ is invariant under $\rho(K)$. For each $k\in H$, suppose there is $u$ with $gug^{-1}\in K$ and $\rho(u^{-1}k)x=x$. Then

$$
\phi(\rho(gk)x)
=\phi\!\left(\rho(gug^{-1})\,\rho(g)\,\rho(u^{-1}k)x\right)
=\phi(\rho(g)x).
$$

Apply L52 to $\phi\circ\rho(g)$ to obtain $\phi(\rho(g)P_Hx)=\phi(\rho(g)x)$. [Lean source · Use the two factors to get a constant value under the average](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source&end=62#L56)

### L64 compactMean_mem_levelSpace

L46 gives $\rho(h)P_Hx=P_Hx$ for each $h\in H$. This is the membership condition in the level space for the trivial character. [Lean source · Express invariance as membership in the level space](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source#L64)

### L66 compactMean_eq_self

If $x$ is fixed by $H$, its orbit function is constant at $x$. Thus L52 gives $P_Hx=x$. With L64 this makes $P_H$ a projection onto the fixed space. [Lean source · Average a fixed vector](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source&end=67#L66)

### L74 IsUnitary.adjoint_eq_inv

Substitute $\rho(g^{-1})y$ for the second vector in the invariance identity. This gives $B(\rho(g)x,y)=B(x,\rho(g^{-1})y)$. [Lean source · Substitute the action of the inverse](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source&end=74#L71)

### L78 IsUnitary.compactMean_adjoint

As $P_Hx$ is fixed by $H$, L74 gives $B(P_Hx,\rho(h)y)=B(P_Hx,y)$. Averaging over $h$ yields $B(P_Hx,P_Hy)=B(P_Hx,y)$. In the other variable, invariance of $P_Hy$ gives $B(P_Hx,P_Hy)=B(x,P_Hy)$. Thus $P_H$ is self-adjoint for $B$. [Lean source · Average the constant pairing in each variable](/?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean&view=source&end=80#L76)
