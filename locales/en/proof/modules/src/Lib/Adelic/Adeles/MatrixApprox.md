# Additive strong approximation for adeles and matrices

### L12 Infinitely many finite places

Every rational prime extends to at least one finite place of the number field. Restriction from its finite places is surjective onto the finite places associated with rational primes. There are infinitely many rational primes, so the number field has infinitely many finite places. [Lean source · Transfer of infinitude along the restriction map](/?file=src%2FLib%2FAdelic%2FAdeles%2FMatrixApprox.lean&view=source&end=13#L12)

### L17 idemAdele

For any set $S$ of finite places, take the adele whose component is $1$ at places in $S$ and $0$ at all other finite and infinite places. This is the idempotent $e_S$. Multiplication by it projects onto the finite part supported in $S$. [Lean source · Forming the full adele from the finite-place idempotent](/?file=src%2FLib%2FAdelic%2FAdeles%2FMatrixApprox.lean&view=source&end=17#L15)

### L23 strong_approximation

Let $E$ be a totally imaginary number field and $S$ a nonempty set of finite places. Let $H$ be the closure of the sum of the diagonal copy of $E$ and $e_S\mathbb A_E$. If a point $x$ lies outside $H$, a continuous complex function on the Hausdorff group quotient $\mathbb A_E/H$ separates $x+H$ from zero. Pull the function back to $\mathbb A_E/E$, subtract its Haar average, and call the result $F$. It is continuous and periodic by $E$, has zero constant Fourier coefficient, and is invariant under translations by $e_S\mathbb A_E$.

Take a frequency $a\in E$ with $a\ne0$ and suppose its Fourier coefficient is nonzero. Translation in the quotient by any $u\in e_S\mathbb A_E$ leaves the coefficient unchanged and multiplies it by $\psi(au)$ or its inverse. Thus $\psi(au)=1$ for every such $u$. Write $u=e_S b$ and let $b$ range over all adeles. Nondegeneracy of the standard additive character gives $e_S a=0$. At any place in $S$, the embedding of the number field into the local field is injective, so $a=0$, a contradiction. All Fourier coefficients vanish, and Fourier uniqueness on the compact quotient gives that $F$ is identically zero. The function originally pulled back is constant, contradicting separation. Hence $H=\mathbb A_E$. [The dual family of characters and Fourier uniqueness on the adelic quotient](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean#l30-isdualfamily_ratadeles) · [Nondegeneracy of the standard adelic additive character](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean#l79-eq_zero_of_forall_stdaddchar_eq_one) · [Lean source · Supported translations eliminate nonzero frequencies and give density](/?file=src%2FLib%2FAdelic%2FAdeles%2FMatrixApprox.lean&view=source&end=33#L19)

### L35 denseRange_Φ

In L23 let $S$ contain all finite places. On projection to the infinite part, every correction term supported by $e_S$ vanishes. The projection is continuous and surjective, so the diagonal image of the number field is dense at the infinite places. [Additive strong approximation](#l23-strong_approximation) · [Lean source · Projection to the infinite components](/?file=src%2FLib%2FAdelic%2FAdeles%2FMatrixApprox.lean&view=source&end=36#L35)

### L41 denseRange_rat_matrix_add

Suppose $S$ is nonempty. Apply L23 entry by entry to obtain a dense family of matrices $A+e_S B$, with entries of $A$ in the number field $E$ and $B$ an adelic matrix. Left multiplication by the inverse $x^{-1}$ of the fixed invertible frame is a continuous linear homeomorphism of matrix spaces and commutes with the scalar $e_S$. This gives the dense family $x^{-1}A+e_S(x^{-1}B)$. The matrix $x^{-1}B$ still ranges over all adelic matrices, giving the desired approximation. [Lean source · Entrywise approximation and multiplication by the inverse frame](/?file=src%2FLib%2FAdelic%2FAdeles%2FMatrixApprox.lean&view=source&end=45#L38)
