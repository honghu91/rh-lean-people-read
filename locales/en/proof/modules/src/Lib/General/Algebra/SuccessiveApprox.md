# Successive approximation and divisibility by powers of an element

### L13 Typeclass instance L13

If two sequences have the same image under `shiftDiff`, their difference $z$ satisfies $z_j=\pi z_{j+1}$. Induction on $k$ gives $z_j=\pi^k z_{j+k}$. For each $j$, the entry $z_j$ lies in every $\pi^kN$. The intersection is zero by $\pi$-adic separatedness, so the sequences agree coordinatewise. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FSuccessiveApprox.lean&view=source&end=15#L13)

### L17 Typeclass instance L17

Given a sequence $y$, take the finite sum $\sum_{i<k}\pi^i y_{j+i}$ for each $j$ and each modulus $\pi^kN$. The residues are compatible, so $\pi$-adic completeness gives an element $x_j$ of $N$. At each level the adjacent residues satisfy $x_j-\pi x_{j+1}\equiv y_j$. The terms other than the first cancel up to a boundary term divisible by $\pi^k$. Completeness includes separatedness, so the equality holds in $N$ and gives a preimage under `shiftDiff`. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FSuccessiveApprox.lean&view=source&end=21#L17)

### L26 mem_range_of_approx

For each $x$ choose $n(x)$ and $y(x)$ with $g(x)=f(n(x))+\pi'g(y(x))$. Starting from $x$, iterate $y$ to form the sequence $x_j=y^j(x)$. By surjectivity of the shift difference on $N$, choose $u_j$ with $u_j-\pi u_{j+1}=n(x_j)$. Applying the additive map $f$ and using compatibility with the scalar actions gives $f(u_j)-\pi'f(u_{j+1})=f(n(x_j))$. The expression $g(x_j)-\pi'g(x_{j+1})$ has the same value. Injectivity of the shift difference on $M$ gives equality of the sequences $f(u_j)$ and $g(x_j)$. At $j=0$ this is $f(u_0)=g(x)$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FSuccessiveApprox.lean&view=source&end=31#L26)

### L33 exists_eq_pow_mul_of_not_forall_dvd

Suppose some power $\pi^n$ fails to divide $x$. By `FiniteMultiplicity.not_iff_forall`, the multiplicity of $\pi$ in $x$ is finite. Apply `exists_eq_pow_mul_and_not_dvd` to write $x$ as $\pi^m c$, with $c$ indivisible by $\pi$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FSuccessiveApprox.lean&view=source&end=34#L33)
