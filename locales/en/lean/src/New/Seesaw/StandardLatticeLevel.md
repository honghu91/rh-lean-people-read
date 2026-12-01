# Mathematical notes on `StandardLatticeLevel.lean`

Source file `src/New/Seesaw/StandardLatticeLevel.lean`

Declarations identified: 2.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).
> 
> This file: Under `Grading.SpansLattice`, the inclusion U(X) → U(V) maps a congruence
> subgroup mod π into `Kf`; base case of the support bound.

## `Grading.hasNearLines_zero`

**Lemma**

For any parameter $x$, $Q$, $K$, $n$, parameter of type $\mathord{\text{Y.SpansLattice}}\left(a, \pi, \mathord{\text{divStar}}\left(a\right)^{n}\right)$ $\mathord{\text{hL}}$, assuming $K$ is less than or equal to $\mathord{\text{Kf}}\,\ldots$ (denoted by $l$) and There exists parameter $r$ such that $r$ belongs to $\mathord{\text{Y.besselFin}}$ and $r \cdot x$ belongs to $K$ (denoted by $H$), $\mathord{\text{Y.HasNearLines}}\left(a, Q, n, 0, x\right)$ holds.

$$
\begin{gathered}
\forall\, x, Q, K, n,\; \mathord{\text{hL}} : \mathord{\text{Y.SpansLattice}}\left(a, \pi, \mathord{\text{divStar}}\left(a\right)^{n}\right),\; l : K \le \mathord{\text{Kf}}\,\ldots,\; H : \exists\, r,\quad r \in \mathord{\text{Y.besselFin}} \land r \cdot x \in K, \\
\mathord{\text{Y.HasNearLines}}\left(a, Q, n, 0, x\right)
\end{gathered}
$$

**Lean declaration (line 16)**

```lean
lemma Grading.hasNearLines_zero {x Q K n} (hL : Y.SpansLattice a π (divStar a ^ n)) (l : K ≤ Kf ..)
    (H : ∃ r ∈ Y.besselFin, r * x ∈ K) : Y.HasNearLines a Q n 0 x
```

## `Grading.inclXFin_mem_Kf`

This declaration is shown in the original Lean. Expected ), found ∙.

**Lean declaration (line 25)**

```lean
lemma Grading.inclXFin_mem_Kf {P u h} (hL : Y.SpansLattice a π u) (p : IsSplitSquarefree P N π)
    (H : h.1 ∈ congruenceGL (Ô E ∙ ↑π) .inr) : Y.inclXFin h ∈ Kf .. := hL.elim fun _ a ↦ by
  have r : IsIntMatrix _ (of _) := (a.1.isIntMatrix <| Y.indexEquiv <| .inl ·)
  by_cases Odd s <;> [have := isIntMatrix_scaleAt_sub_one π (Sum.inr ()) (by grind
    [IsSplitSquarefree]) H; have := H.1.isIntMatrix.sub .one] <;> simpa [show (Y.inclXFin h).1.1 =
    V.xFin⁻¹ * (V.ratCoordMatrixFin (Y.inclXFin h) - 1) * V.xFin + 1 by simp [ratCoordMatrixFin,
    sub_mul, mul_sub], mul_apply, ratCoordMatrixFin_inclXFin, Y.2, gradedGram, ↓inv_eq_left_inv
    gram_xFin, (reindex_equiv Y.indexEquiv).2, IsIntMatrix, apply_ite star, Matrix.mul_assoc,
    mem_Kf, *] using (r.isInt_conjTranspose.mul (this.mul r)).add .one
```

## Lean context

```lean
open Filling Matrix Space

variable {E X ι} [Field E] [CMType E] [Fintype ι] [Fintype X] {ε s N} {V : Space E ι ε}
  (Y : Grading V N (X ⊕ _) s) {a π}

attribute [local simp] mul_assoc flagOrder BlockTriangular gradedLatticeBasis diagonal coe_divStar
  division_def
```
