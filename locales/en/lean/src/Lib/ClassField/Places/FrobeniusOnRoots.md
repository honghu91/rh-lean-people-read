# Mathematical notes on `FrobeniusOnRoots.lean`

Source file `src/Lib/ClassField/Places/FrobeniusOnRoots.lean`

Declarations identified: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
> (known result; see Lib.ClassField.Places.LocalFrobenius).
> 
> This file: Frobenius of Q_ℓ raises prime-to-ℓ roots of unity to powers of ℓ.

## `isUniformiser_ell`

**Lemma**

$\mathord{\text{IsUniformiser}}\left(\mathord{\text{intQpBar}}\left(\mathord{\text{ℓ}}\right), \mathord{\text{Units.mk0}}\left(\left(\mathord{\text{ℓ}} : \mathord{\text{ℚ\_}}\left[\mathord{\text{ℓ}}\right]\right), \mathord{\text{NeZero.out}}\right).1\right)$ holds.

$$
\mathord{\text{IsUniformiser}}\left(\mathord{\text{intQpBar}}\left(\mathord{\text{ℓ}}\right), \mathord{\text{Units.mk0}}\left(\left(\mathord{\text{ℓ}} : \mathord{\text{ℚ\_}}\left[\mathord{\text{ℓ}}\right]\right), \mathord{\text{NeZero.out}}\right).1\right)
$$

**Lean declaration (line 11)**

```lean
lemma isUniformiser_ell : IsUniformiser (intQpBar ℓ) (Units.mk0 (ℓ : ℚ_[ℓ]) NeZero.out).1
```

## `valuation_natCast_eq_one`

**Lemma**

if it is not the case that $\mathord{\text{ℓ}}$ divides $M$, then $\mathord{\text{intQpBar}}\left(\mathord{\text{ℓ}}, M\right)$ equals $1$.

$$
\begin{gathered}
\neg \mathord{\text{ℓ}} \mid M\;\Longrightarrow \\
\mathord{\text{intQpBar}}\left(\mathord{\text{ℓ}}, M\right) = 1
\end{gathered}
$$

**Lean declaration (line 14)**

```lean
lemma valuation_natCast_eq_one : ¬ℓ ∣ M → intQpBar ℓ M = 1
```

## `apply_eq_pow_of_isFrob`

**Lemma**

For any parameter of type $\mathord{\text{IsFrob}}\left(\mathord{\text{intQpBar}}\left(\mathord{\text{ℓ}}\right), q, \varphi\right)$ $\mathord{\text{hφ}}$, assuming it is not the case that $\mathord{\text{ℓ}}$ divides $M$ (denoted by $\mathord{\text{hM}}$), if $z^{M}$ equals $1$, then $\varphi\left(z\right)$ equals $z^{q}$.

$$
\begin{gathered}
\forall\, \mathord{\text{hφ}} : \mathord{\text{IsFrob}}\left(\mathord{\text{intQpBar}}\left(\mathord{\text{ℓ}}\right), q, \varphi\right),\; \mathord{\text{hM}} : \neg \mathord{\text{ℓ}} \mid M, \\
z^{M} = 1\;\Longrightarrow \\
\varphi\left(z\right) = z^{q}
\end{gathered}
$$

**Lean declaration (line 17)**

```lean
lemma apply_eq_pow_of_isFrob (hφ : IsFrob (intQpBar ℓ) q φ) (hM : ¬ℓ ∣ M) : z ^ M = 1 → φ z = z ^
  q
```

## `exists_apply_eq_pow`

**Lemma**

For any parameter of type $\mathord{\text{Gp}}\left(\mathord{\text{ℓ}}\right)$ $g$, assuming it is not the case that $\mathord{\text{ℓ}}$ divides $M$ (denoted by $\mathord{\text{hM}}$) and $z^{M}$ equals $1$ (denoted by $\mathord{\text{hz}}$), There exists parameter $n$ such that $g\left(z\right)$ equals $z^{\mathord{\text{ℓ}}^{n}}$.

$$
\begin{gathered}
\forall\, \mathord{\text{hM}} : \neg \mathord{\text{ℓ}} \mid M,\; \mathord{\text{hz}} : z^{M} = 1,\; g : \mathord{\text{Gp}}\left(\mathord{\text{ℓ}}\right), \\
\exists\, n,\quad g\left(z\right) = z^{\mathord{\text{ℓ}}^{n}}
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma exists_apply_eq_pow (hM : ¬ℓ ∣ M) (hz : z ^ M = 1) (g : Gp ℓ) : ∃ n, g z = z ^ ℓ ^ n
```

## Lean context

```lean
variable {ℓ} [Fact ℓ.Prime] {φ : Gp ℓ} {q M z}
```
