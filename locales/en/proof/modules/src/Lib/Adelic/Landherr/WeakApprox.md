# Cayley transforms and weak approximation in unitary groups

Let $E$ be a number field with a CM type and $V$ the unitary space specified by a Hermitian matrix $J$ and an adelic frame $X$. Write $A^*$ for conjugate transpose and $A_{\mathbb A}$ for the adelic image of a rational matrix. An element $g$ has matrix $g_0$ in the frame and matrix $Xg_0X^{-1}$ in the original coordinates for $J$. [Change of coordinates for the adelic frame](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l278-spacetoratcoords)

### L14 The norm-one group is infinite

Choose $z\in E$ with $z\ne\bar z$. For each natural number $n$, the denominator $n+z$ is nonzero and $c_n=(n+\bar z)/(n+z)$ satisfies $\bar c_nc_n=1$. If $c_n=c_m$, cross-multiplication gives $(n-m)(z-\bar z)=0$, so $n=m$. Thus the group of elements of norm $1$ is infinite.

[Lean source](/?file=src%2FLib%2FAdelic%2FLandherr%2FWeakApprox.lean&view=source&end=15#L14)

### L19 Space.cayleyMap

Take $c\in E$ with $c\bar c=1$, and any rational matrix $A$. Define

$$
N=(c1-A^*)J,\qquad Q=N+\frac c2(A^*JA-J),
\qquad B=c^{-1}1-A.
$$

Let $D=Q^{-1}$, with the convention $D=0$ when $Q$ is singular. The Cayley formula gives the matrix $M=A+B(1-DN)=c^{-1}1-BDN$. To prove that it preserves $J$, use $B^*J=N$ and the identity

$$
B^*JB=cQ^*+c^{-1}Q.
$$

Expanding gives

$$
M^*JM-J=N^*\bigl(-cD-c^{-1}D^*+D^*(cQ^*+c^{-1}Q)D\bigr)N .
$$

If $Q$ is invertible, the terms in parentheses cancel by $QD=DQ=1$. If $Q$ is singular, $D=0$ also gives zero. Since $J$ is invertible and $M^*JM=J$, the square matrix $M$ is invertible. Thus $M$ is a rational point of the unitary group for $J$. Its image in the adelic group defines the Cayley map. [Invertibility of the rational Gram matrix](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceGram.lean#l37-spaceisunit_j) · [Embed rational unitary points using the frame](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l282-spaceratembed)

[Lean source](/?file=src%2FLib%2FAdelic%2FLandherr%2FWeakApprox.lean&view=source&end=24#L19)

### L26 Space.eventually_tendsto_cayleyMap

Let $g$ be an adelic unitary element and $\Gamma=Xg_0X^{-1}$ its matrix in the coordinates for $J$. Let $f:\mathbb A_E\to K$ be a continuous ring homomorphism into a normed field $K$, and choose $e\in\mathbb A_E$ with $f(e)=f(\bar e)=0$. Write $\iota=f|_E$. Vary the rational matrix $A$ and the adelic matrix $C$ along the filter defined by $A_{\mathbb A}+eC\to\Gamma$. Continuity of $f$ and the vanishing of both corrections give convergence of $(\iota(A),\iota(A^*))$ to $(f(\Gamma),f(\Gamma^*))$. Apply $f$ separately to the two matrices.

At the limit, $\Gamma^*J_{\mathbb A}\Gamma=J_{\mathbb A}$ gives $Q=N$, whose image under $f$ is $(\iota(c)1-f(\Gamma^*))\iota(J)$. This limiting matrix is invertible if $\iota(c)$ is outside the spectrum of $f(\Gamma^*)$. Only finitely many $c$ are excluded, since the characteristic polynomial has finitely many roots and the field embedding $\iota$ is injective. For the remaining $c$, the determinant of the image tends to a nonzero limit, so the original matrix $Q$ is eventually invertible and taking its inverse commutes with $\iota$. Continuity of matrix inversion makes the image of $1-DN$ tend to zero. Hence $f(M_{\mathbb A})\to f(\Gamma)$. Changing coordinates by $f(X)$ gives convergence of the Cayley map to $f(g_0)$ in the component tested by $f$. [Formula for the Cayley matrix](#l19-spacecayleymap)

[Lean source](/?file=src%2FLib%2FAdelic%2FLandherr%2FWeakApprox.lean&view=source&end=40#L26)

### L47 Space.weak_approximation

Let $S$ be a finite set of finite places and $T=S\cup\bar S$. We show that right-multiplying rational unitary points by finite adelic unitary elements equal to $1$ at $S$ gives a dense subset of the full adelic unitary group.

Take an adelic unitary element $g$ and write $\Gamma=Xg_0X^{-1}$. Take $e$ to be the adelic idempotent that is $1$ at the finite places outside $T$ and zero elsewhere. Additive strong approximation for matrices gives a dense range for $A_{\mathbb A}+eC$, where $A$ is rational and $C$ is adelic. Thus the neighborhood filter at $\Gamma$ pulls back to a nontrivial filter. Evaluation at each infinite place and each $w\in T$ kills both $e$ and $\bar e$. The preceding lemma excludes only finitely many norm-one scalars $c$ for each place. There are finitely many places under consideration and infinitely many norm-one scalars, so choose one $c$ for all of them. The rational point $x=\operatorname{Cayley}_c(A)$ then tends to $g$ in matrix coordinates at each of these places. [Additive strong approximation for matrices](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FMatrixApprox.lean#l41-denserange_rat_matrix_add) · [Limits of the Cayley map at individual places](#l26-spaceeventually_tendsto_cayleymap)

Let $\pi$ keep the archimedean components and the finite components on $T$, replacing the rest by $1$. This is a group homomorphism. Since $T$ is finite, $\pi(x)\to\pi(g)$ in the adelic topology. Each finite matrix entry after truncation is a constant entry plus a finite sum of single-place adeles. Each summand comes from the appropriate completion by a continuous inclusion, so componentwise convergence gives convergence for the truncated adelic matrix and hence for the group elements via their matrix embedding. [Truncate to a finite set of places](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean#l97-gfcomponenton "Starts at the first subsection for these definitions or lemmas") · [Continuity of the single-place adelic inclusion](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l74-continuous_singleadele "Starts at the first subsection for these definitions or lemmas") · [Matrix embedding of the adelic unitary group](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l218-gtounitary "Starts at the first subsection for these definitions or lemmas")

Right-multiply the truncated points by $\pi(g)^{-1}g$. The products $\pi(x)\pi(g)^{-1}g$ tend to $g$ and agree with $x$ at the infinite places and on $S$. Thus each product is $x(1,h)$ for some finite adelic unitary element $h$ equal to $1$ on $S$. Since each $x$ is rational, $g$ belongs to the required closure.

[Lean source](/?file=src%2FLib%2FAdelic%2FLandherr%2FWeakApprox.lean&view=source&end=59#L47)
