# Five entry-point theorems

Let $N$ be a positive integer and let $\chi$ be a complex Dirichlet character modulo $N$. Write $L(s,\chi)$ for its $L$-function and $\zeta$ for the Riemann zeta function.

## Riemann zeta function

### L4 riemannHypothesis

**Proposition.** If $\zeta(s)=0$ and $s$ lies outside $-2,-4,-6,\ldots$ and differs from $1$, then $\operatorname{Re}s=\tfrac12$.

**Proof.** The right half-plane nonvanishing theorem `New.grh` supplies the hypothesis of `New.zeta_zeros_on_line`. That lemma uses the modulus $1$ case together with the functional equation of $\zeta$ to obtain the asserted location of the zeros. [Definition of the proposition on zeta zeros](/proof/notes?file=src%2FStatements.lean#l3-riemannzetazerosonline) · [Proof for the nontrivial zeros of the Riemann zeta function](/proof/grh#黎曼-ζ-函数的非平凡零点) · [Lean source · Combining the two results](/?file=src%2FMain.lean&view=source#L4)

### L6 riemannZeta_eq_zero_re

Unfolding `RiemannZetaZerosOnLine` and Mathlib's `RiemannHypothesis` gives the same proposition about the real parts of the nontrivial zeros. Thus `riemannHypothesis` proves this statement directly. [Definition of the proposition](/proof/notes?file=src%2FStatements.lean#l3-riemannzetazerosonline) · [Lean source · Direct application](/?file=src%2FMain.lean&view=source#L6)

## Dirichlet L-functions

### L8 LFunction_ne_zero_of_half_lt_re

If $\operatorname{Re}s>\tfrac12$ and either $\chi$ is nonprincipal or $s\ne1$, then $L(s,\chi)\ne0$. This is precisely the conclusion of `New.grh`. [Definition of the proposition](/proof/notes?file=src%2FStatements.lean#l6-dirichletlnonvanishingrightofhalf) · [Proof of right half-plane nonvanishing](/proof/grh#证明右半平面无零点) · [Lean source · Direct application](/?file=src%2FMain.lean&view=source#L8)

### L10 LFunction_eq_zero_re

If $L(s,\chi)=0$ and $0<\operatorname{Re}s<1$, then $\operatorname{Re}s=\tfrac12$. Apply `New.zeros_on_line` with `New.grh`. The former uses right half-plane nonvanishing at both $s$ and the reflected point $1-s$. [Definition of the proposition](/proof/notes?file=src%2FStatements.lean#l10-dirichletlzerosonline) · [Proof for zeros of Dirichlet L-functions in the critical strip](/proof/grh#狄利克雷-l-函数的临界带零点) · [Lean source · Combining the two theorems](/?file=src%2FMain.lean&view=source#L10)

### L12 LFunction_eq_zero_re_of_isPrimitive

For a primitive character $\chi$ and a zero in the critical strip, apply the preceding result, which holds for every character. [Definition of the proposition](/proof/notes?file=src%2FStatements.lean#l14-primitivedirichletlzerosonline) · [Lean source · Restricting to primitive characters](/?file=src%2FMain.lean&view=source&end=13#L12)
