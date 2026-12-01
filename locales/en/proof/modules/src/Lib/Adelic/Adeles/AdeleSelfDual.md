# Adelic duality for diagonal field and matrix points

The standard additive character is trivial on the diagonal copy of the number field. The duality results below take $E$ to be totally imaginary, with a chosen complex embedding at each infinite place. Elements and matrices over the number field provide dual families of characters on the respective compact quotients. [Properties of the standard adelic additive character](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean)

### L17 ψf_half

In a CM field, $\psi_f(\bar x)=\psi_f(x)$. Hence

$$
\psi_f((x+\bar x)/2)=\psi_f(x/2)\psi_f(\overline{x/2})
=\psi_f(x/2)^2=\psi_f(x).
$$

This allows the self-adjoint average to replace the original element in the finite part. [Lean source · Expanding the additive character and using conjugation invariance](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean&view=source&end=18#L17)

### L20 stdAddChar_half

For a CM field with chosen complex embeddings, replacing an infinite component by $(x_v+\bar x_v)/2$ preserves its real part. Thus the infinite character is unchanged. L17 gives the corresponding assertion for the finite part, so the full adelic character is unchanged. [Lean source · Averaging in the infinite and finite characters](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean&view=source&end=22#L20)

### L30 isDualFamily_ratAdeles

For $a\in E$, set $\chi_a(x)=\psi(ax)$. The character is continuous, has unit modulus, and is multiplicative under addition separately in $x$ and $a$. Since $\psi$ is trivial on the diagonal copy of the field, adding a diagonal point to $x$ leaves $\chi_a(x)$ unchanged. Thus it defines a continuous character on $\mathbb A_E/E$. If $\chi_a$ is one for all $x$, nondegeneracy of the standard character and injectivity of the diagonal embedding force $a=0$. If $x$ satisfies $\chi_a(x)=1$ for every $a$, the annihilator criterion for the diagonal copy gives $x\in E$. Hence the family separates points in the quotient and satisfies the dual family axioms. [Nondegeneracy of the standard additive character](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean#l79-eq_zero_of_forall_stdaddchar_eq_one) · [Annihilator criterion for the diagonal field](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean#l74-mem_ratadeles_of_psi) · [Dual family axioms on a compact quotient](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l19-isdualfamily) · [Lean source · Using the scalar annihilator properties to construct the dual family](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean&view=source&end=33#L26)

### L35 isDualFamily_ratMatrices

For $X\in M_{m,n}(\mathbb A_E)$ and $A\in M_{n,m}(E)$, set $\chi_A(X)=\psi(\operatorname{tr}(AX))$. Bilinearity of the trace pairing gives multiplicativity under addition in each argument. The standard character is continuous and has unit modulus. Adding a matrix over the number field to $X$ changes the trace by an element of $E$, so the character descends to the matrix quotient.

The trace expands as $\sum_{i,j}A_{ij}X_{ji}$. If every matrix $A$ over the number field annihilates $X$, take the test matrix with sole possibly nonzero entry $A_{ij}=b\in E$. Then $\psi(bX_{ji})=1$ for every $b$. The scalar annihilator criterion puts every $X_{ji}$ in the diagonal copy of the field. If instead $A$ gives $\chi_A$ identically one, take the test matrix with sole possibly nonzero entry $X_{ji}=u$ and let $u$ run over all adeles. Scalar nondegeneracy gives $A_{ij}=0$. Doing this entrywise gives $A=0$, so the matrix characters also satisfy the dual family axioms. [Duality in the scalar case](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean#l30-isdualfamily_ratadeles) · [Lean source · Reduction to scalar duality by testing one entry at a time](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean&view=source&end=40#L35)
