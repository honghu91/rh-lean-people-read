# Symmetry of zeros of Dirichlet L-functions

Write $L(s,\chi)$ for the ordinary Dirichlet $L$-function, $\gamma_\chi(s)$ for its Gamma factor, and $\Lambda_\chi(s)$ for the completed function. We use Lean's convention assigning the Gamma factor the value $0$ at its poles.

## Euler factors and primitive characters

### L14 prod_euler_factor_ne_zero

If $\sigma=\operatorname{Re}s\ne0$, then for every prime $p$ the factor $1-\chi(p)p^{-s}$ is nonzero. When $\chi(p)=0$ the factor equals $1$. Otherwise $|\chi(p)|=1$, so $|\chi(p)p^{-s}|=p^{-\sigma}\ne1$ and the term subtracted from one cannot equal $1$. A finite product of nonzero factors is nonzero, including the empty product. Apply this to the primes dividing any $M$. [Lean source · From the individual Euler factors to the finite product](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FZeroSymmetry.lean&view=source&end=17#L11)

### L21 exists_isPrimitive_changeLevel_eq

Let $\chi$ be a character modulo $N\ge1$. Its conductor $M$ is a positive divisor of $N$. By minimality of that conductor, the character $\psi$ obtained by descending $\chi$ to modulus $M$ is primitive. Inducing it from modulus $M$ back to modulus $N$ recovers $\chi$. The Lean proof uses the conductor and primitive-character lemmas. [Lean source · Nonzero conductor, primitivity, and induction](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FZeroSymmetry.lean&view=source&end=23#L19)

## Reflecting zeros

### L27 LFunction_one_sub_eq_zero

**Proposition.** Suppose $N\ge1$, $\operatorname{Re}s\ne0$, $s\ne1$, and $L(s,\chi)=0$. Then $\gamma_\chi(s)=0$ or $L(1-s,\chi^{-1})=0$.

**Proof.** Choose a primitive character $\psi\bmod M$ inducing $\chi$. The formula for the $L$-function at a larger modulus gives $L(s,\chi)$ as $L(s,\psi)$ times finitely many Euler factors. They are nonzero for $\operatorname{Re}s\ne0$, so $L(s,\psi)=0$. The characters $\chi$ and $\psi$ agree at $-1$, giving them the same Gamma factor. If $\gamma_\chi(s)=0$, the first conclusion holds. Otherwise $s\ne0$ gives $L(s,\psi)=\Lambda_\psi(s)/\gamma_\psi(s)$ with nonzero denominator, hence $\Lambda_\psi(s)=0$. [Lean source · Reduce to the primitive character with the same parity](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FZeroSymmetry.lean&view=source&end=33#L27) · [Mathlib source · Formula for induction to a larger modulus](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/DirichletContinuation.lean#L146-L155) · [Mathlib source · The completed function and the Gamma factor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/DirichletContinuation.lean#L254-L263)

The inverse character $\psi^{-1}$ has the same conductor as $\psi$ and is primitive. Apply the functional equation for the completed function of $\psi^{-1}$.

$$
\Lambda_{\psi^{-1}}(1-s)=M^{s-1/2}\varepsilon(\psi^{-1})\Lambda_\psi(s)=0.
$$

Since $1-s\ne0$, the ordinary function there is the completed function divided by the Gamma factor. Its numerator vanishes, giving $L(1-s,\psi^{-1})=0$. Lean uses total division, which gives zero also when the Gamma factor is zero. Finally $\chi^{-1}$ is induced from $\psi^{-1}$. Multiplying by the Euler factors preserves the zero. [Lean source · Reflect the inverse character and increase the modulus](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FZeroSymmetry.lean&view=source&end=33#L29) · [Mathlib source · Functional equation for primitive characters](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/DirichletContinuation.lean#L281-L287)
