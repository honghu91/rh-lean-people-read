# Mathematical notes on `OscillatorDefs.lean`

Source file `src/Lib/DiscreteSeries/Theta/OscillatorDefs.lean`

Declarations identified: 22.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> Part of: Theta correspondence of discrete series for real unitary dual pairs; joint harmonics
> (known result; see Lib.DiscreteSeries.Theta.LocalThetaCorrespondence).
> 
> This file: Oscillator actions on Fock polynomials, matched parameters, joint harmonics.

## `canonical_commutation`

**Lemma**

For any parameter $\eta$, parameter of type $R$ $a$, $b$, parameter $P$, $\mathord{\text{raiseOp}}\left(\eta, a, \mathord{\text{raiseOp}}\left(\eta, b, P\right)\right)$ equals $\mathord{\text{raiseOp}}\left(\eta, b, \mathord{\text{raiseOp}}\left(\eta, a, P\right)\right)$ and ($\mathord{\text{lowerOp}}\left(\eta, a, \mathord{\text{lowerOp}}\left(\eta, b, P\right)\right)$ equals $\mathord{\text{lowerOp}}\left(\eta, b, \mathord{\text{lowerOp}}\left(\eta, a, P\right)\right)$ and $\mathord{\text{lowerOp}}\left(\eta, a, \mathord{\text{raiseOp}}\left(\eta, b, P\right)\right)$ equals $\mathord{\text{raiseOp}}\left(\eta, b, \mathord{\text{lowerOp}}\left(\eta, a, P\right)\right) + \mathord{\text{ite}}\left(a = b, P, 0\right)$).

$$
\begin{gathered}
\forall\, \eta,\; a, b : R,\; P, \\
\mathord{\text{raiseOp}}\left(\eta, a, \mathord{\text{raiseOp}}\left(\eta, b, P\right)\right) = \mathord{\text{raiseOp}}\left(\eta, b, \mathord{\text{raiseOp}}\left(\eta, a, P\right)\right) \land \mathord{\text{lowerOp}}\left(\eta, a, \mathord{\text{lowerOp}}\left(\eta, b, P\right)\right) = \mathord{\text{lowerOp}}\left(\eta, b, \mathord{\text{lowerOp}}\left(\eta, a, P\right)\right) \land \mathord{\text{lowerOp}}\left(\eta, a, \mathord{\text{raiseOp}}\left(\eta, b, P\right)\right) = \mathord{\text{raiseOp}}\left(\eta, b, \mathord{\text{lowerOp}}\left(\eta, a, P\right)\right) + \mathord{\text{ite}}\left(a = b, P, 0\right)
\end{gathered}
$$

**Lean declaration (line 15)**

```lean
lemma canonical_commutation η (a b : R) P : raiseOp η a (raiseOp η b P) =
  raiseOp η b (raiseOp η a P) ∧ lowerOp η a (lowerOp η b P) = lowerOp η b (lowerOp η a P) ∧
  lowerOp η a (raiseOp η b P) = raiseOp η b (lowerOp η a P) + ite (a = b) P 0
```

## `pairSign`

> For a sign σ, sign vectors ε, ε' and an index pair (r,c), the sign σ ε_r ε'_c.

**Definition**

Given parameter $i$, define $\mathord{\text{pairSign}}\left(i\right)$ as $\sigma \cdot \varepsilon\left(\mathord{\text{Prod.fst}}\left(i\right)\right) \cdot \mathord{\text{ε'}}\left(\mathord{\text{i.2}}\right)$.

$$
\mathord{\text{pairSign}}\left(i\right) = \sigma \cdot \varepsilon\left(\mathord{\text{Prod.fst}}\left(i\right)\right) \cdot \mathord{\text{ε'}}\left(\mathord{\text{i.2}}\right)
$$

**Lean declaration (line 21)**

```lean
def pairSign i := σ * ε (Prod.fst i) * ε' i.2
```

## `FockDualPair`

> The data of a dual pair with signs ε, ε' in Fock space: a sign σ, integers γ, γ', and a
> bijection naming the variable X_rc of row r and column c.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 25)**

```lean
structure FockDualPair (ε : R → ℤˣ) (ε' : C → ℤˣ) ι where (σ : ℤˣ) (γ γ' : ℤ) (varEquiv : R × C ≃ ι)
```

## `FockDualPair.std`

> The dual pair data with sign σ = 1, integers γ and γ' + |R|, and variables indexed by R × C
> itself.

**Abbreviation**

Given parameter $\gamma$, $\mathord{\text{γ'}}$, define $\mathord{\text{FockDualPair.std}}\left(\gamma, \mathord{\text{γ'}}\right)$ as $\left(\left\langle 1, \gamma, \mathord{\text{γ'}} + \mathord{\text{card}}\left(R\right), \mathord{\text{.refl}}\left(\mathord{\text{\_}}\right) \right\rangle : \mathord{\text{FockDualPair}}\left(\varepsilon, \mathord{\text{ε'}}, \mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{FockDualPair.std}}\left(\gamma, \mathord{\text{γ'}}\right) = \left(\left\langle 1, \gamma, \mathord{\text{γ'}} + \mathord{\text{card}}\left(R\right), \mathord{\text{.refl}}\left(\mathord{\text{\_}}\right) \right\rangle : \mathord{\text{FockDualPair}}\left(\varepsilon, \mathord{\text{ε'}}, \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 29)**

```lean
abbrev FockDualPair.std γ γ' := (⟨1, γ, γ' + card R, .refl _⟩ : FockDualPair ε ε' _)
```

## `swap`

> The dual pair data with rows and columns exchanged: sign −σ, integers γ', γ in this order,
> and the same variables.

**Abbreviation**

define $\mathord{\text{swap}}$ as $\left\langle -\mathord{\text{T.σ}}, \mathord{\text{T.γ'}}, \mathord{\text{T.γ}}, \mathord{\text{.trans}}\left(\mathord{\text{.prodComm}}\,\ldots, \mathord{\text{T.varEquiv}}\right) \right\rangle$ with values of type $\mathord{\text{FockDualPair}}\left(\mathord{\text{ε'}}, \varepsilon, \iota\right)$.

$$
\mathord{\text{swap}} = \left\langle -\mathord{\text{T.σ}}, \mathord{\text{T.γ'}}, \mathord{\text{T.γ}}, \mathord{\text{.trans}}\left(\mathord{\text{.prodComm}}\,\ldots, \mathord{\text{T.varEquiv}}\right) \right\rangle
$$

**Lean declaration (line 37)**

```lean
abbrev swap : FockDualPair ε' ε ι := ⟨-T.σ, T.γ', T.γ, .trans (.prodComm ..) T.varEquiv⟩
```

## `swap_swap`

**Lemma**

$\mathord{\text{T.swap.swap}}$ equals $T$.

$$
\mathord{\text{T.swap.swap}} = T
$$

**Lean declaration (line 40)**

```lean
lemma swap_swap : T.swap.swap = T
```

## `varSign`

> The sign σ ε_r ε'_c of the variable X_rc.

**Abbreviation**

define $\mathord{\text{varSign}}$ as $\mathord{\text{pairSign}}\left(\mathord{\text{T.σ}}, \varepsilon, \mathord{\text{ε'}}\right)$.

$$
\mathord{\text{varSign}} = \mathord{\text{pairSign}}\left(\mathord{\text{T.σ}}, \varepsilon, \mathord{\text{ε'}}\right)
$$

**Lean declaration (line 43)**

```lean
abbrev varSign := pairSign T.σ ε ε'
```

## `η`

> The signs of the variables as a function on ι: the variable named by (r, c) has sign σ ε_r
> ε'_c.

**Abbreviation**

define $\eta$ as $\mathord{\text{T.varSign}} \circ \mathord{\text{T.varEquiv.symm}}$.

$$
\eta = \mathord{\text{T.varSign}} \circ \mathord{\text{T.varEquiv.symm}}
$$

**Lean declaration (line 47)**

```lean
@[simp] abbrev η := T.varSign ∘ T.varEquiv.symm
```

## `vacuumWeight`

> The weight of the vacuum on a row of sign s: γ minus the number of columns c with σ s ε'_c =
> −1.

**Definition**

Given parameter $s$, define $\mathord{\text{vacuumWeight}}\left(s\right)$ as $\mathord{\text{T.γ}} - \#\left\{ c \;\middle|\; \mathord{\text{T.σ}} \cdot s \cdot \mathord{\text{ε'}}\left(c\right) \ne 1 \right\}$.

$$
\mathord{\text{vacuumWeight}}\left(s\right) = \mathord{\text{T.γ}} - \#\left\{ c \;\middle|\; \mathord{\text{T.σ}} \cdot s \cdot \mathord{\text{ε'}}\left(c\right) \ne 1 \right\}
$$

**Lean declaration (line 51)**

```lean
def vacuumWeight s := T.γ - #{c | T.σ * s * ε' c ≠ 1}
```

## `relWeight`

> The entry Λ_r of the lowest K-type for l = 2λ minus the weight of the vacuum on a row of
> sign ε_r.

**Abbreviation**

Given parameter $r$, define $\mathord{\text{relWeight}}\left(r\right)$ as $\mathord{\text{l.lowestKType}}\left(r\right) - \mathord{\text{T.vacuumWeight}}\left(\varepsilon\left(r\right)\right)$.

$$
\mathord{\text{relWeight}}\left(r\right) = \mathord{\text{l.lowestKType}}\left(r\right) - \mathord{\text{T.vacuumWeight}}\left(\varepsilon\left(r\right)\right)
$$

**Lean declaration (line 55)**

```lean
abbrev relWeight r := l.lowestKType r - T.vacuumWeight (ε r)
```

## `centredParam`

> The integer l_r − 2γ + |C|; for l = 2λ it is twice the centred parameter λ_r − γ + |C|/2.

**Abbreviation**

Given parameter $r$, define $\mathord{\text{centredParam}}\left(r\right)$ as $l\left(r\right) - 2 \cdot \mathord{\text{T.γ}} + \mathord{\text{card}}\left(C\right)$.

$$
\mathord{\text{centredParam}}\left(r\right) = l\left(r\right) - 2 \cdot \mathord{\text{T.γ}} + \mathord{\text{card}}\left(C\right)
$$

**Lean declaration (line 58)**

```lean
@[simp] abbrev centredParam r := l r - 2 * T.γ + card C
```

## `oscRows`

> The row action of gl(R) on polynomials: E_ab acts by s·Σ_c A_(a,c)B_(b,c) + γδ_ab, A =
> `raiseOp`, B = `lowerOp`, s = 1 if ε_a = ε_b, else σ.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 64)**

```lean
def oscRows : GlModule R (MvPolynomial ι ℂ) := let U a b := ((if ε a = ε b then 1 else T.σ : ℂ) •
          ∑ c, glOp T.η (T.varEquiv (a, c)) (T.varEquiv (b, c)) + if a = b then ↑T.γ else 0)
  .mk (liftLinear ℂ (.smulRight .id <| U · ·)) (by
        repeat intro; induction ‹_› using Matrix.induction_on' <;> simp_all [add_sub_add_comm]
        simp [liftLinear_apply, mul_apply, mul_comm]
        simp [U, canonical_commutation, apply_ite (raiseOp ..), -ite_smul,
          DFunLike.ext_iff, -zsmul_eq_mul, ← ite_zero_smul, ite_add_zero, ← smul_sum]
        intro; rw [sum_comm]; match_scalars <;> norm_cast <;> aesop)
```

## `fockLaplacian`

> The operator Σ A_(a,c)B_(b,c) over the columns c where X_ac has sign −1; for ε_a ≠ ε_b it is
> the Laplacian −Σ ∂_ac∂_bc.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 75)**

```lean
def fockLaplacian a b := ∑ c with T.varSign (a, c) = -1,
  glOp T.η (T.varEquiv (a, c)) (T.varEquiv (b, c))
```

## `polarisation`

> The polarisation Σ X_ac ∂Φ/∂X_bc of the polynomial Φ, summed over the columns c where X_bc
> has sign s.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 80)**

```lean
def polarisation a b s := ∑ c with T.varSign (b, c) = s,
  X (T.varEquiv (a, c)) * Φ.pderiv (T.varEquiv (b, c))
```

## `IsMatchedPair`

> Row r and column c are matched: ξ = l_r − 2γ + |C| equals −(l'_c − 2γ' + |R|), and σ ε_r
> ε'_c ξ exceeds the absolute value of |R| − |C|.

**Definition of the proposition**

For any parameter $r$, $c$, $\mathord{\text{T.centredParam}}\left(l, r\right)$ equals $-\mathord{\text{T.swap.centredParam}}\left(l', c\right)$ and $\left\lvert \left(\mathord{\text{card}}\left(R\right) - \mathord{\text{card}}\left(C\right) : \mathbb{Z}\right) \right\rvert$ is less than $\mathord{\text{T.varSign}}\left(\left(r, c\right)\right) \cdot \mathord{\text{T.centredParam}}\left(l, r\right)$.

$$
\begin{gathered}
\forall\, r, c, \\
\mathord{\text{T.centredParam}}\left(l, r\right) = -\mathord{\text{T.swap.centredParam}}\left(l', c\right) \land \left\lvert \left(\mathord{\text{card}}\left(R\right) - \mathord{\text{card}}\left(C\right) : \mathbb{Z}\right) \right\rvert < \mathord{\text{T.varSign}}\left(\left(r, c\right)\right) \cdot \mathord{\text{T.centredParam}}\left(l, r\right)
\end{gathered}
$$

**Lean declaration (line 85)**

```lean
abbrev IsMatchedPair r c := T.centredParam l r = -T.swap.centredParam l' c ∧
  |(card R - card C : ℤ)| < T.varSign (r, c) * T.centredParam l r
```

## `IsHarmonic`

> Φ is harmonic for the row group: ∂_ac∂_bc Φ = 0 whenever ε_a ≠ ε_b, so no monomial has
> variables of opposite signs in one column.

**Definition of the proposition**

For any parameter $a$, $b$, $c$, if $\varepsilon\left(a\right)$ does not equal $\varepsilon\left(b\right)$, then $\mathord{\text{Φ.pderiv}}\left(\mathord{\text{T.varEquiv}}\left(\left(b, c\right)\right)\right).\mathord{\text{pderiv}}\left(\mathord{\text{T.varEquiv}}\left(\left(a, c\right)\right)\right)$ equals $0$.

$$
\begin{gathered}
\forall\, a, b, c, \\
\varepsilon\left(a\right) \ne \varepsilon\left(b\right)\;\Longrightarrow \\
\mathord{\text{Φ.pderiv}}\left(\mathord{\text{T.varEquiv}}\left(\left(b, c\right)\right)\right).\mathord{\text{pderiv}}\left(\mathord{\text{T.varEquiv}}\left(\left(a, c\right)\right)\right) = 0
\end{gathered}
$$

**Lean declaration (line 90)**

```lean
def IsHarmonic := ∀ a b c, ε a ≠ ε b → (Φ.pderiv (T.varEquiv (b, c))).pderiv (T.varEquiv (a, c)) = 0
```

## `IsRowHarmonic`

> Φ is killed by the Laplacians of the row group: for ε_a ≠ ε_b, Σ ∂_ac∂_bc Φ = 0, summed over
> the columns c where X_ac has sign −1.

**Definition of the proposition**

For any parameter $a$, $b$, if $\varepsilon\left(a\right)$ does not equal $\varepsilon\left(b\right)$, then $\mathord{\text{T.fockLaplacian}}\left(a, b, \Phi\right)$ equals $0$.

$$
\begin{gathered}
\forall\, a, b, \\
\varepsilon\left(a\right) \ne \varepsilon\left(b\right)\;\Longrightarrow \\
\mathord{\text{T.fockLaplacian}}\left(a, b, \Phi\right) = 0
\end{gathered}
$$

**Lean declaration (line 94)**

```lean
def IsRowHarmonic := ∀ a b, ε a ≠ ε b → T.fockLaplacian a b Φ = 0
```

## `IsPreJointHarmonic`

> The polynomial Φ is nonzero, killed by the row and column Laplacians
> (`FockDualPair.IsRowHarmonic`), K-highest of weight Λ for l, and killed by the compact raising
> column operators for l'.

**Definition of the proposition**

$\Phi$ does not equal $0$ and ($\mathord{\text{T.swap.oscRows.IsCompactPrimitive}}\left(l', \Phi\right)$ holds and ($\mathord{\text{T.IsRowHarmonic}}\left(\Phi\right)$ holds and ($\mathord{\text{l.IsKHighest}}\left(\mathord{\text{T.oscRows}}, \mathord{\text{l.lowestKType}}, \Phi\right)$ holds and $\mathord{\text{T.swap.IsRowHarmonic}}\left(\Phi\right)$ holds))).

$$
\Phi \ne 0 \land \mathord{\text{T.swap.oscRows.IsCompactPrimitive}}\left(l', \Phi\right) \land \mathord{\text{T.IsRowHarmonic}}\left(\Phi\right) \land \mathord{\text{l.IsKHighest}}\left(\mathord{\text{T.oscRows}}, \mathord{\text{l.lowestKType}}, \Phi\right) \land \mathord{\text{T.swap.IsRowHarmonic}}\left(\Phi\right)
$$

**Lean declaration (line 99)**

```lean
def IsPreJointHarmonic := Φ ≠ 0 ∧ T.swap.oscRows.IsCompactPrimitive l' Φ ∧ T.IsRowHarmonic Φ ∧
  l.IsKHighest T.oscRows l.lowestKType Φ ∧ T.swap.IsRowHarmonic Φ
```

## `IsJointHighest`

> Φ is a nonzero polynomial, harmonic for both groups (`FockDualPair.IsHarmonic`), K-highest of
> weight ν for the row action and K'-highest of weight ν' for the column action.

**Definition of the proposition**

For any parameter $\nu$, $\mathord{\text{ν'}}$, $\Phi$ does not equal $0$ and ($\mathord{\text{l'.IsKHighest}}\left(\mathord{\text{T.swap.oscRows}}, \mathord{\text{ν'}}, \Phi\right)$ holds and ($\mathord{\text{T.IsHarmonic}}\left(\Phi\right)$ holds and ($\mathord{\text{l.IsKHighest}}\left(\mathord{\text{T.oscRows}}, \nu, \Phi\right)$ holds and $\mathord{\text{T.swap.IsHarmonic}}\left(\Phi\right)$ holds))).

$$
\begin{gathered}
\forall\, \nu, \mathord{\text{ν'}}, \\
\Phi \ne 0 \land \mathord{\text{l'.IsKHighest}}\left(\mathord{\text{T.swap.oscRows}}, \mathord{\text{ν'}}, \Phi\right) \land \mathord{\text{T.IsHarmonic}}\left(\Phi\right) \land \mathord{\text{l.IsKHighest}}\left(\mathord{\text{T.oscRows}}, \nu, \Phi\right) \land \mathord{\text{T.swap.IsHarmonic}}\left(\Phi\right)
\end{gathered}
$$

**Lean declaration (line 104)**

```lean
def IsJointHighest ν ν' := Φ ≠ 0 ∧ l'.IsKHighest T.swap.oscRows ν' Φ ∧ T.IsHarmonic Φ ∧
  l.IsKHighest T.oscRows ν Φ ∧ T.swap.IsHarmonic Φ
```

## `swap_oscRows_E`

> In the column action (row action of the swap of T), E_ab acts by −s·Σ_r B_(r,a) A_(r,b) +
> γ'δ_ab, with A, B the operators `raiseOp`, `lowerOp` for the signs of the
> variables, s = 1 if ε'_a = ε'_b, else σ.

**Lemma**

For any parameter $a$, $b$, $\mathord{\text{T.swap.oscRows.E}}\left(a, b\right)$ equals $\left(\mathord{\text{ite}}\left(\mathord{\text{ε'}}\left(a\right) = \mathord{\text{ε'}}\left(b\right), 1, \mathord{\text{T.σ}}\right) : \mathbb{C}\right) \cdot -\left(\sum_{r} \mathord{\text{lowerOp}}\left(\mathord{\text{T.η}}, \mathord{\text{T.varEquiv}}\left(\left(r, a\right)\right)\right) \cdot \mathord{\text{raiseOp}}\left(\mathord{\text{T.η}}, \mathord{\text{T.varEquiv}}\left(\left(r, b\right)\right)\right)\right) + \mathord{\text{ite}}\left(a = b, \uparrow \mathord{\text{T.γ'}}, 0\right)$.

$$
\begin{gathered}
\forall\, a, b, \\
\mathord{\text{T.swap.oscRows.E}}\left(a, b\right) = \left(\mathord{\text{ite}}\left(\mathord{\text{ε'}}\left(a\right) = \mathord{\text{ε'}}\left(b\right), 1, \mathord{\text{T.σ}}\right) : \mathbb{C}\right) \cdot -\left(\sum_{r} \mathord{\text{lowerOp}}\left(\mathord{\text{T.η}}, \mathord{\text{T.varEquiv}}\left(\left(r, a\right)\right)\right) \cdot \mathord{\text{raiseOp}}\left(\mathord{\text{T.η}}, \mathord{\text{T.varEquiv}}\left(\left(r, b\right)\right)\right)\right) + \mathord{\text{ite}}\left(a = b, \uparrow \mathord{\text{T.γ'}}, 0\right)
\end{gathered}
$$

**Lean declaration (line 111)**

```lean
lemma swap_oscRows_E a b : T.swap.oscRows.E a b = (ite (ε' a = ε' b) 1 T.σ : ℂ) • -∑ r,
  lowerOp T.η (T.varEquiv (r, a)) * raiseOp T.η (T.varEquiv (r, b)) + ite (a = b) ↑T.γ' 0
```

## `IsMatch`

> The parameters l = 2λ, l' = 2λ' have gap 500(n+n')³; with ξ_r = λ_r−γ+n'/2, ξ'_c = λ'_c−γ'+n/2,
> each ξ_r is some −ξ'_c or |ξ_r| < (n−n')/2, symmetrically for ξ'_c, and matched pairs have
> σε_rε'_cξ_r > |n−n'|/2.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 124)**

```lean
structure IsMatch where
  gap : l.HasGap (500 * (card R + card C) ^ 3)
  gap' : l'.HasGap (500 * (card C + card R) ^ 3)
  left r : (∃ c, T.IsMatchedPair l l' r c) ∨ |T.centredParam l r| < card R - card C
  right c : (∃ r, T.IsMatchedPair l l' r c) ∨ |T.swap.centredParam l' c| < card C - card R
```

## `IsJointHarmonic`

> Joint harmonic: l, l' match and Φ ≠ 0 is highest of weights Λ, Λ' for the row and column
> actions and satisfies `IsHarmonic` along columns and along rows.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 132)**

```lean
structure IsJointHarmonic extends IsMatch T l l' where
  isJointHighest : T.IsJointHighest l l' Φ l.lowestKType l'.lowestKType
```

## Lean context

```lean
noncomputable section

open Matrix Fintype MvPolynomial Sgn Finset GlModule

variable {R C ι : Type} [Fintype R] [Fintype C] [Fintype ι] (σ : ℤˣ) (ε : R → ℤˣ) (ε' : C → ℤˣ)

omit [Fintype R] in

variable {ε ε'} (T : FockDualPair ε ε' ι) (l : HCParam ε) (l' : HCParam ε') (Φ : MvPolynomial ι ℂ)

namespace FockDualPair

omit [Fintype R] [Fintype C] [Fintype ι] in

attribute [local simp] add_mul mul_add ite_and mul_assoc glOp single_apply

omit [Fintype ι] in

end FockDualPair
```
