# Formulations of the Riemann hypothesis and the statements for Dirichlet L-functions

Let $N\ge1$, let $\chi$ be a complex Dirichlet character modulo $N$, and let $L(s,\chi)$ be its $L$-function.

### L3 RiemannZetaZerosOnLine

For every $s\in\mathbb C$, if $\zeta(s)=0$, $s$ is outside $-2,-4,-6,\ldots$, and $s\ne1$, then $\operatorname{Re}s=1/2$. The entry-point theorem derives this statement from the Dirichlet $L$-function of modulus $1$ and the reflection formula for the completed $\zeta$ function. [Entry-point proof](/proof/notes?file=src%2FMain.lean#l4-riemannhypothesis) · [Lean source · Quantifiers and hypotheses on the zero](/?file=src%2FStatements.lean&view=source&end=4#L3)

### L6 DirichletLNonvanishingRightOfHalf

For every $N\ge1$, every $\chi$ modulo $N$, and every complex number $s$, suppose $\operatorname{Re}s>1/2$ and either $\chi$ is nonprincipal or $s\ne1$. Then $L(s,\chi)\ne0$. The latter hypothesis excludes the pole at $s=1$ for principal characters. [Proof of right half-plane nonvanishing](/proof/grh#证明右半平面无零点) · [Lean source · Half-plane and pole conditions](/?file=src%2FStatements.lean&view=source&end=8#L6)

### L10 DirichletLZerosOnLine

For every $N\ge1$ and every $\chi$ modulo $N$, if $s$ satisfies $0<\operatorname{Re}s<1$ and $L(s,\chi)=0$, then $\operatorname{Re}s=1/2$. The proof applies right half-plane nonvanishing to both the zero and its reflection under the functional equation. [Derivation using the functional equation](/proof/notes?file=src%2FMain.lean#l10-lfunction_eq_zero_re) · [Lean source · Zeros in the critical strip](/?file=src%2FStatements.lean&view=source&end=12#L10)

### L14 PrimitiveDirichletLZerosOnLine

Add to the preceding statement the hypothesis that $\chi$ is primitive. Every zero in the critical strip still satisfies $\operatorname{Re}s=1/2$. The corresponding entry-point proof applies the result for arbitrary characters. [Corollary for primitive characters](/proof/notes?file=src%2FMain.lean#l12-lfunction_eq_zero_re_of_isprimitive) · [Lean source · Restricting to primitive characters](/?file=src%2FStatements.lean&view=source&end=16#L14)
