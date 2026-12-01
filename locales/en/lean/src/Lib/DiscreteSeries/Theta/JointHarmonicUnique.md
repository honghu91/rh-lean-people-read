# Mathematical notes on `JointHarmonicUnique.lean`

Source file `src/Lib/DiscreteSeries/Theta/JointHarmonicUnique.lean`

Declarations identified: 9.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Theta correspondence of discrete series for real unitary dual pairs; joint harmonics
> (known result; see Lib.DiscreteSeries.Theta.LocalThetaCorrespondence).
> 
> This file: Weights of matched parameters; uniqueness up to scalar of the joint harmonic.

## `int_unit_val_eq_one_or_neg_one`

**Lemma**

For any parameter of type $\mathord{\text{ℤˣ}}$ $x$, $\mathord{\text{x.1}}$ equals $1$ or $\mathord{\text{x.1}}$ equals $-1$.

$$
\begin{gathered}
\forall\, x : \mathord{\text{ℤˣ}}, \\
\mathord{\text{x.1}} = 1 \lor \mathord{\text{x.1}} = -1
\end{gathered}
$$

**Lean declaration (line 14)**

```lean
@[local grind .] lemma int_unit_val_eq_one_or_neg_one (x : ℤˣ) : x.1 = 1 ∨ x.1 = -1
```

## `polarisation_eq_of_isCompactPrimitive`

> Let l be injective, P killed by compact raising row operators and column Laplacians, D_ab =
> Σ_{X_bc of sign s} X_ac∂_bc. Then D_abP = 0 if ε_a = ε_b, s·l_b < s·l_a. If E_aaP = Λ_aP, k
> = s·`FockDualPair.relWeight`(a) ≥ 0, then D_aaP = kP and ∂_acP = 0 for X_ac of sign −s.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 24)**

```lean
lemma polarisation_eq_of_isCompactPrimitive {P} (hl : l.Injective) (h :
  T.oscRows.IsCompactPrimitive l P) (hP : T.swap.IsRowHarmonic P) a (s : ℤˣ) :
  (∀ b, ε a = ε b → s * l b < s * l a → T.polarisation P a b s = 0) ∧
  (T.oscRows.E a a P = (l.lowestKType a : ℂ) • P → let k := s * T.relWeight l a
  0 ≤ k → T.polarisation P a a s = (k : ℂ) • P ∧ ∀ c, T.varSign (a, c) = -s →
    pderiv (T.varEquiv (a, c)) P = 0) := by
  let u a p := -pderiv (T.varEquiv (a, Prod.fst p)) (pderiv (T.varEquiv (a, p.2)) P)
  let N a b := ∑ p ∈ .product {c | T.varSign (a, c) = 1} {c | T.varSign (a, c) = -1}, ⟪u a p,
    u b p⟫_ℂ
  have G s a b (q : ε a = ε b) : ⟪T.polarisation P b a (-s), T.polarisation P a b s⟫_ℂ = N a b := by
    fin_cases s <;> [skip; erw [sum_inner]] <;> simp +zetaDelta [-sum_add_distrib, polarisation,
      ↓sum_product, q, _root_.pderiv_comm] <;> congr! <;> grind [inner_zero_left, neg_units_ne_self]
  simp +contextual [oscRows_E_eq_polarisation_sub] at h
  replace hP a := (sum_eq_zero_iff_of_nonneg (s := {b | ε b = ε a}) (f := N a) (by
    unfold polarisation at *; grind [G 1, G (-1), neg_neg, sum_nonneg,
      CStarModule.inner_self_nonneg])).1 (sum_comm.trans (sum_eq_zero fun p k ↦ by
    rw [← inner_sum, inner_eq_zero_of_right]; specialize hP p.1 p.2
    cases int_unit_val_eq_one_or_neg_one T.σ <;> simp_all [u, ↓sum_filter,
      ← _root_.eq_inv_mul_iff_mul_eq]))
  simp +contextual [hP] at G; use by fin_cases s <;> simp <;> grind [inner_self_eq_zero]
  intro w k o; specialize G s a a; have p : T.polarisation P a a s = T.polarisation P a a (-s) +
    (k : ℂ) • P := by fin_cases s <;> simp [k, sub_smul, ← w, oscRows_E_eq_polarisation_sub]
  simp (disch := simp [polarisation] <;> positivity) [p, add_eq_zero_iff_of_nonneg] at G
  simp [*]
  simpa [polarisation] using congr(⟪$(G.1), P⟫_ℂ)
```

## `FockDualPair.IsJointHighest.isPreJointHarmonic`

**Lemma**

For any parameter $\Phi$, $\nu$, if $\mathord{\text{T.IsJointHighest}}\left(l, l', \Phi, \mathord{\text{l.lowestKType}}, \nu\right)$ holds, then $\mathord{\text{T.IsPreJointHarmonic}}\left(l, l', \Phi\right)$ holds.

$$
\begin{gathered}
\forall\, \Phi, \nu, \\
\mathord{\text{T.IsJointHighest}}\left(l, l', \Phi, \mathord{\text{l.lowestKType}}, \nu\right)\;\Longrightarrow \\
\mathord{\text{T.IsPreJointHarmonic}}\left(l, l', \Phi\right)
\end{gathered}
$$

**Lean declaration (line 51)**

```lean
lemma FockDualPair.IsJointHighest.isPreJointHarmonic {Φ ν} : T.IsJointHighest l l' Φ l.lowestKType
  ν → T.IsPreJointHarmonic l l' Φ
```

## `HCParam.HasGap.two_mul_lowestKType_sub_vacuumWeight`

**Lemma**

For any parameter $h$, parameter $r$, parameter of type $\mathord{\text{l.HasGap}}\left(h\right)$ $g$, $2 \cdot \mathord{\text{T.relWeight}}\left(l, r\right)$ equals $l\left(r\right) + \sum_{j} \varepsilon\left(r\right) \cdot \varepsilon\left(j\right) \cdot \left(l\left(j\right) - l\left(r\right)\right).\mathord{\text{sign}} - \left(2 \cdot \mathord{\text{T.γ}} - \left(\mathord{\text{card}}\left(C\right) - \sum_{c} \left(\mathord{\text{T.varSign}}\left(\left(r, c\right)\right) : \mathbb{Z}\right)\right)\right)$.

$$
\begin{gathered}
\forall\, h,\; r,\; g : \mathord{\text{l.HasGap}}\left(h\right), \\
2 \cdot \mathord{\text{T.relWeight}}\left(l, r\right) = l\left(r\right) + \sum_{j} \varepsilon\left(r\right) \cdot \varepsilon\left(j\right) \cdot \left(l\left(j\right) - l\left(r\right)\right).\mathord{\text{sign}} - \left(2 \cdot \mathord{\text{T.γ}} - \left(\mathord{\text{card}}\left(C\right) - \sum_{c} \left(\mathord{\text{T.varSign}}\left(\left(r, c\right)\right) : \mathbb{Z}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 55)**

```lean
@[local grind .] lemma HCParam.HasGap.two_mul_lowestKType_sub_vacuumWeight {h} r (g :
  l.HasGap h) : 2 * T.relWeight l r = l r + ∑ j,
  ε r * ε j * (l j - l r).sign - (2 * T.γ - (card C - ∑ c, (T.varSign (r, c) : ℤ)))
```

## `IsMatch.hasLargeGap`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 64)**

```lean
lemma IsMatch.hasLargeGap {A} (h : A ≤ card ι := by simp) : l.HasLargeGap A := hm.1.mono (by
  grw [gapThreshold, h, ← Fintype.card_congr T.varEquiv]; norm_cast; simp; cases card C <;> lia)
```

## `IsMatch.sum_cols_le_sum_rows`

**Lemma**

For any parameter of type $R \to \mathbb{Z}$ $F$, parameter of type $C \to \mathbb{Z}$ $G$, assuming (For any parameter $r$, $c$, if $\mathord{\text{T.IsMatchedPair}}\left(l, l', r, c\right)$ holds, then $G\left(c\right)$ is less than or equal to $F\left(r\right)$) and ((For any parameter $r$, if $\left\lvert \mathord{\text{T.centredParam}}\left(l, r\right) \right\rvert$ is less than $\mathord{\text{card}}\left(R\right) - \mathord{\text{card}}\left(C\right)$, then $0$ is less than or equal to $F\left(r\right)$) and (For any parameter $c$, if $\left\lvert \mathord{\text{T.swap.centredParam}}\left(l', c\right) \right\rvert$ is less than $\mathord{\text{card}}\left(C\right) - \mathord{\text{card}}\left(R\right)$, then $G\left(c\right)$ is less than or equal to $0$)) (denoted by $e$), $\sum_{c} G\left(c\right)$ is less than or equal to $\sum_{r} F\left(r\right)$.

$$
\begin{gathered}
\forall\, F : R \to \mathbb{Z},\; G : C \to \mathbb{Z},\; e : \left(\forall\, r, c,\quad \mathord{\text{T.IsMatchedPair}}\left(l, l', r, c\right) \Longrightarrow G\left(c\right) \le F\left(r\right)\right) \land \left(\forall\, r,\quad \left\lvert \mathord{\text{T.centredParam}}\left(l, r\right) \right\rvert < \mathord{\text{card}}\left(R\right) - \mathord{\text{card}}\left(C\right) \Longrightarrow 0 \le F\left(r\right)\right) \land \left(\forall\, c,\quad \left\lvert \mathord{\text{T.swap.centredParam}}\left(l', c\right) \right\rvert < \mathord{\text{card}}\left(C\right) - \mathord{\text{card}}\left(R\right) \Longrightarrow G\left(c\right) \le 0\right), \\
\sum_{c} G\left(c\right) \le \sum_{r} F\left(r\right)
\end{gathered}
$$

**Lean declaration (line 71)**

```lean
lemma IsMatch.sum_cols_le_sum_rows (F : R → ℤ) (G : C → ℤ) (e : (∀ r c, T.IsMatchedPair l l' r c →
  G c ≤ F r) ∧ (∀ r, |T.centredParam l r| < card R - card C → 0 ≤ F r) ∧
  ∀ c, |T.swap.centredParam l' c| < card C - card R → G c ≤ 0) : ∑ c, G c ≤ ∑ r, F r
```

## `IsMatch.lowestKType_sub_vacuumWeight_eq_neg`

> Let λ, λ' match, for groups of ranks n, n'. If ξ_r = −ξ'_c, where ξ_r = λ_r − γ + n'/2 and
> ξ'_c = λ'_c − γ' + n/2, then Λ_r − v_r = −(Λ'_c − v'_c), with v, v' the weights of the vacuum 1.

**Lemma**

For any parameter $r$, $c$, parameter of type $\mathord{\text{T.IsMatchedPair}}\left(l, l', r, c\right)$ $e$, $\mathord{\text{T.relWeight}}\left(l, r\right)$ equals $-\mathord{\text{T.swap.relWeight}}\left(l', c\right)$.

$$
\begin{gathered}
\forall\, r, c,\; e : \mathord{\text{T.IsMatchedPair}}\left(l, l', r, c\right), \\
\mathord{\text{T.relWeight}}\left(l, r\right) = -\mathord{\text{T.swap.relWeight}}\left(l', c\right)
\end{gathered}
$$

**Lean declaration (line 80)**

```lean
lemma IsMatch.lowestKType_sub_vacuumWeight_eq_neg {r c} (e : T.IsMatchedPair l l' r c) :
  T.relWeight l r = -T.swap.relWeight l'
  c
```

## `IsMatch.sign_mul_lowestKType_sub_nonneg`

**Lemma**

For any parameter $r$, parameter of type $\mathord{\text{ℤˣ}}$ $s$, assuming $\mathord{\text{card}}\left(C\right) - \mathord{\text{card}}\left(R\right)$ is less than $\uparrow s \cdot \mathord{\text{T.centredParam}}\left(l, r\right)$ (denoted by $e$), $0$ is less than or equal to $s \cdot \mathord{\text{T.relWeight}}\left(l, r\right)$.

$$
\begin{gathered}
\forall\, r,\; s : \mathord{\text{ℤˣ}},\; e : \mathord{\text{card}}\left(C\right) - \mathord{\text{card}}\left(R\right) < \uparrow s \cdot \mathord{\text{T.centredParam}}\left(l, r\right), \\
0 \le s \cdot \mathord{\text{T.relWeight}}\left(l, r\right)
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
lemma IsMatch.sign_mul_lowestKType_sub_nonneg r (s : ℤˣ) (e :
  card C - card R < ↑s * T.centredParam l r) : 0 ≤ s * T.relWeight l r
```

## `IsMatch.unique`

> For matching parameters l, l' (`IsMatch`), any two polynomials P, Q satisfying
> `FockDualPair.IsPreJointHarmonic` are proportional: P = cQ for some complex number c.
> 
> Known result: Theta correspondence of discrete series for real unitary dual pairs; joint
> harmonics.

**Lemma**

For any parameter $P$, $Q$, parameter of type $\mathord{\text{T.IsPreJointHarmonic}}\left(l, l', P\right)$ $\mathord{\text{hP}}$, parameter of type $\mathord{\text{T.IsPreJointHarmonic}}\left(l, l', Q\right)$ $\mathord{\text{hQ}}$, There exists complex number $c$ such that $P$ equals $c \cdot Q$.

$$
\begin{gathered}
\forall\, P, Q,\; \mathord{\text{hP}} : \mathord{\text{T.IsPreJointHarmonic}}\left(l, l', P\right),\; \mathord{\text{hQ}} : \mathord{\text{T.IsPreJointHarmonic}}\left(l, l', Q\right), \\
\exists\, c\in \mathbb{C},\quad P = c \cdot Q
\end{gathered}
$$

**Lean declaration (line 107)**

```lean
lemma IsMatch.unique {P Q} (hP : T.IsPreJointHarmonic l l' P) (hQ : T.IsPreJointHarmonic l l' Q) :
    ∃ c : ℂ, P = c • Q
```

## Lean context

```lean
open Fintype (card)

variable {R C ι} [Fintype R] [Fintype C] [Fintype ι] {ε ε' l l'} {T : @FockDualPair R C ε ε' ι}
  (hm : IsMatch T l l')

open MvPolynomial Finset InnerProductSpace ComplexOrder Fischer Int Units FockDualPair

attribute [local simp] sum_eq_zero_iff_of_nonneg IsRowHarmonic IsJointHighest coeff_sum glOp

omit [Fintype ι] in

omit [Fintype ι] in

omit [Fintype ι] in

include hm

section

omit [Fintype ι]

end

omit [Fintype ι] in
```
