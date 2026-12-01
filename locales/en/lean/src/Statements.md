# Mathematical notes on `Statements.lean`

Source file `src/Statements.lean`

Declarations identified: 4.

## `RiemannZetaZerosOnLine`

**Definition of the proposition**

For any complex number $s$, if the Riemann zeta value $\zeta\left(s\right)$ is zero and There is no natural number $n$ such that $s$ equals $-2 \cdot \left(\left(n : \mathbb{C}\right) + 1\right)$ and $s$ does not equal $1$, then the real part of $s$ equals $\frac{1}{2}$.

$$
\begin{gathered}
\forall\, s\in \mathbb{C}, \\
\zeta\left(s\right) = 0\;\Longrightarrow \\
\neg \left(\exists\, n\in \mathbb{N},\quad s = -2 \cdot \left(\left(n : \mathbb{C}\right) + 1\right)\right)\;\Longrightarrow \\
s \ne 1\;\Longrightarrow \\
\operatorname{Re}\left(s\right) = \frac{1}{2}
\end{gathered}
$$

**Lean declaration (line 3)**

```lean
def RiemannZetaZerosOnLine : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2
```

## `DirichletLNonvanishingRightOfHalf`

**Definition of the proposition**

For any nonzero natural number $N$, complex-valued Dirichlet character modulo $N$ $\chi$, complex number $s$, if $\frac{1}{2}$ is less than the real part of $s$ and ($\chi$ is nonprincipal or $s$ does not equal $1$), then the Dirichlet L-value $L\left(s, \chi\right)$ is nonzero.

$$
\begin{gathered}
\forall\, N\in \mathbb{N}\setminus\{0\},\; \chi : \mathord{\text{DirichletCharacter}}\left(\mathbb{C}, N\right),\; s\in \mathbb{C}, \\
\frac{1}{2} < \operatorname{Re}\left(s\right)\;\Longrightarrow \\
\chi \ne 1 \lor s \ne 1\;\Longrightarrow \\
L\left(s, \chi\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 6)**

```lean
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0
```

## `DirichletLZerosOnLine`

**Definition of the proposition**

For any nonzero natural number $N$, complex-valued Dirichlet character modulo $N$ $\chi$, complex number $s$, if the real part of $s$ lies strictly between $0$ and $1$ and the Dirichlet L-value $L\left(s, \chi\right)$ is zero, then the real part of $s$ equals $\frac{1}{2}$.

$$
\begin{gathered}
\forall\, N\in \mathbb{N}\setminus\{0\},\; \chi : \mathord{\text{DirichletCharacter}}\left(\mathbb{C}, N\right),\; s\in \mathbb{C}, \\
0 < \operatorname{Re}\left(s\right)\;\Longrightarrow \\
\operatorname{Re}\left(s\right) < 1\;\Longrightarrow \\
L\left(s, \chi\right) = 0\;\Longrightarrow \\
\operatorname{Re}\left(s\right) = \frac{1}{2}
\end{gathered}
$$

**Lean declaration (line 10)**

```lean
def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2
```

## `PrimitiveDirichletLZerosOnLine`

**Definition of the proposition**

For any nonzero natural number $N$, complex-valued Dirichlet character modulo $N$ $\chi$, if $\chi$ is a primitive character, then For any complex number $s$, if the real part of $s$ lies strictly between $0$ and $1$ and the Dirichlet L-value $L\left(s, \chi\right)$ is zero, then the real part of $s$ equals $\frac{1}{2}$.

$$
\begin{gathered}
\forall\, N\in \mathbb{N}\setminus\{0\},\; \chi : \mathord{\text{DirichletCharacter}}\left(\mathbb{C}, N\right), \\
\operatorname{IsPrimitive}\left(\chi\right)\;\Longrightarrow \\
\forall\, s\in \mathbb{C}, \\
0 < \operatorname{Re}\left(s\right)\;\Longrightarrow \\
\operatorname{Re}\left(s\right) < 1\;\Longrightarrow \\
L\left(s, \chi\right) = 0\;\Longrightarrow \\
\operatorname{Re}\left(s\right) = \frac{1}{2}
\end{gathered}
$$

**Lean declaration (line 14)**

```lean
def PrimitiveDirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2
```
