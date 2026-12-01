# Mathematical notes on `RowLadder.lean`

Source file `src/New/Exchange/RowLadder.lean`

Declarations identified: 2.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: general results applied to the objects of this proof.
> 
> Part of: Crude rows: integral twisted lifts and bounded conjugates (see New.Exchange.CrudeRows).
> 
> This file: The one-square lemma applied to a grid square, constant costing one square.

## `Data.exists_squareLaw_grid`

> For a, b < m, lift-then-descent and descent-then-lift from node (a, b+1) to (a+1, b) of grid
> z, as functions of the point data under any functional, satisfy `SquareLaw` with constant
> κ/c(ϑ): κ is free of ϑ, and c ≠ 0 costs one square (`Data.CostsSquares`).

**Lemma**

For any parameter $z$, assuming $a$ is less than $\mathord{\text{D.m}}$ (denoted by $h$) and $b$ is less than $\mathord{\text{D.m}}$ (denoted by $m$), There exists parameter $\kappa$, $\sigma$ such that There exists parameter of type $\mathord{\text{\_}} \to \mathord{\text{ℂˣ}}$ $c$ such that $\mathord{\text{D.CostsSquares}}\left(1, \left(c\left(\mathord{\cdot}\right)\right)\right)$ holds and (For any parameter $\mathord{\text{ϑ}}$, parameter of type $\mathord{\text{\_}} \times \left(\mathord{\text{GridForm}}\left(z, a + 1, b\right) \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathbb{C}\right)$ $l$, $\mathord{\text{SquareLaw}}\left(\left(\mathord{\text{edgeChar}}\left(\mathord{\text{ϑ}}, \mathord{\text{verticalEdge}}\left(z, a, b\right)\right) \cdot \mathord{\text{edgeChar}}\left(\mathord{\text{ϑ}}, \mathord{\text{rowEdge}}\left(z, a, b\right)\right)\right)^{-1}, \sigma, \frac{\kappa}{c\left(\mathord{\text{ϑ}}\right)}, x \mapsto \mathord{\text{l.2}}\left(\mathord{\text{descentMove}}\left(\mathord{\text{x.toCols₂}}, \mathord{\text{liftMove}}\left(\mathord{\text{x.toCols₁}}, \mathord{\text{l.1}}\right)\right)\right), y \mapsto \mathord{\text{l.2}}\left(\mathord{\text{liftMove}}\left(\mathord{\text{y.toRows₂}}, \mathord{\text{descentMove}}\left(\mathord{\text{y.toRows₁}}, \mathord{\text{l.1}}\right)\right)\right)\right)$ holds).

$$
\begin{gathered}
\forall\, z,\; h : a < \mathord{\text{D.m}},\; m : b < \mathord{\text{D.m}}, \\
\exists\, \kappa, \sigma,\quad \exists\, c : \mathord{\text{\_}} \to \mathord{\text{ℂˣ}},\quad \mathord{\text{D.CostsSquares}}\left(1, \left(c\left(\mathord{\cdot}\right)\right)\right) \land \left(\forall\, \mathord{\text{ϑ}},\;l : \mathord{\text{\_}} \times \left(\mathord{\text{GridForm}}\left(z, a + 1, b\right) \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathbb{C}\right),\quad \mathord{\text{SquareLaw}}\left(\left(\mathord{\text{edgeChar}}\left(\mathord{\text{ϑ}}, \mathord{\text{verticalEdge}}\left(z, a, b\right)\right) \cdot \mathord{\text{edgeChar}}\left(\mathord{\text{ϑ}}, \mathord{\text{rowEdge}}\left(z, a, b\right)\right)\right)^{-1}, \sigma, \frac{\kappa}{c\left(\mathord{\text{ϑ}}\right)}, x \mapsto \mathord{\text{l.2}}\left(\mathord{\text{descentMove}}\left(\mathord{\text{x.toCols₂}}, \mathord{\text{liftMove}}\left(\mathord{\text{x.toCols₁}}, \mathord{\text{l.1}}\right)\right)\right), y \mapsto \mathord{\text{l.2}}\left(\mathord{\text{liftMove}}\left(\mathord{\text{y.toRows₂}}, \mathord{\text{descentMove}}\left(\mathord{\text{y.toRows₁}}, \mathord{\text{l.1}}\right)\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 16)**

```lean
lemma Data.exists_squareLaw_grid z (h : a < D.m) (m : b < D.m) : ∃ κ σ, ∃ c : _ → ℂˣ, D.CostsSquares
  1 (c ·) ∧ ∀ ϑ (l : _ × (GridForm z (a + 1) b →ₗ[ℂ] ℂ)), SquareLaw (edgeChar ϑ (verticalEdge z a
  b) * edgeChar ϑ (rowEdge z a b))⁻¹ σ (κ / c ϑ) (fun x ↦ l.2 (descentMove x.toCols₂
  (liftMove x.toCols₁ l.1))) fun y ↦ l.2 (liftMove y.toRows₂ (descentMove y.toRows₁ l.1))
```

## `Data.descent_past_gridPathMap`

> A descent moves past a lifts. For a ≤ b < m there are κ and c(ϑ) ≠ 0 costing a squares such
> that, if each edge of w avoids grid z or is (i, b) → (i+1, b) with i ≥ a, every tidy Λ of
> order n has a tidy Φ of order n + 2a with Λ(path to (a, b)) = (κ/c(ϑ))·Φ(path to (a, b+1),
> then descent), under linear functionals reading only w.

This declaration is shown in the original Lean. Unsupported term [.

**Lean declaration (line 40)**

```lean
lemma Data.descent_past_gridPathMap {P} {D : Data P} {a b} (h : b < D.m) z (h' : a ≤ b) : ∃ κ, ∃ c :
    _ → ℂˣ, D.CostsSquares a (c ·) ∧ ∀ ϑ n w Λ,
  (∀ e ∈ w, z ∉ [e.1.1, e.2.1] ∨ ∃ i ≥ a, e = rowEdge z i b) → IsTidy n (w ∪ D.gridPath z a b) Λ →
  ∃ Φ, IsTidy (n + 2 * a) (insert (verticalEdge z a b) (D.gridPath z a (b + 1)) ∪ w) Φ ∧ ∀ F
  (l : EdgeTuple ϑ → _ →ₗ[ℂ] ℂ), DependsOn l w → Λ (fun S ↦ l S (gridPathMap S z a b F)) =
  κ / c ϑ * Φ fun S ↦ l S (descentMove (S (verticalEdge z a b)) (gridPathMap S z a _ F)) := by
  induction' a with a i
  · use 1, 1, .one, fun _ _ w Λ _ C ↦ ⟨Λ, by
      convert! C using 1; simp [gridPath, legEdges]; grind, by simp [gridPathMap,
      legDescents.eq_1 _ z b, h]⟩
  choose κ' c' g' H' using i (by lia)
  choose κ σ c g Q using exists_squareLaw_grid z (h.trans' h') h
  use κ' * κ, c' * c, g'.mul g .refl, fun ϑ n w Λ _ C ↦ ?_
  simp [gridPath, Finset.range_add_one] at C ⊢
  obtain ⟨Φ, C, M⟩ := H' ϑ _ _ Λ (by grind) (w.insert_union .. ▸ C)
  simp [↓Finset.insert_union, gridPath] at C
  refine (C.exists_square_move _ (.refl _) (.sumEmpty ..) (.sumEmpty _ Empty) 1 (Q ϑ) (by
    simp [IsAdmissibleFamily, Units.ext_iff, ← Matrix.ext_iff]; grind)
    (by simp [-Prod.forall]; grind [legEdges])).imp
    fun Φ' ↦ .imp_right fun M' F l hl ↦ (M F (l · ∘ₗ _) (by grind [DependsOn])).trans ?_
  simpa [Fintype.card_congr Matrix.of.symm, ← mul_assoc, div_mul_div_comm] using! congr(κ' / _ *
    $(M' (fun S _ ↦ (gridPathMap S z a _ F, l S)) (by clear * - hl; grind [DependsOn,
    gridPathMap_congr, gridPath])))
```

## Lean context

```lean
variable {P} {D : Data P} {a b}
```
