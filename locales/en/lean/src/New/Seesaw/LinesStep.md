# Mathematical notes on `LinesStep.lean`

Source file `src/New/Seesaw/LinesStep.lean`

Declarations identified: 2.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).
> 
> This file: Support of unfolded periods: lattice lines move at most one step per lift.

## `Grading.IsAdaptedAt.ideleLogVal_add_rev_nonpos`

> Let E be stably unramified, b an adapted basis at x with string diagonal β, and N = ππ̄
> split along P. For odd s assume that for no n in `Grading.besselFin` and w in P is (nx)⁻¹K_w(X)nx ⊂
> K_w(V). Then ord_w β_i + ord_{w̄} β_{s−1−i} ≥ 0 for all i, w.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 17)**

```lean
lemma Grading.IsAdaptedAt.ideleLogVal_add_rev_nonpos {x b β P π} [StablyUnram E] (h :
  Y.IsAdaptedAt x b β) (q : IsSplitSquarefree P N π) (hg : Odd s → ∀ᵉ (n ∈ Y.besselFin) (w : P),
  ¬∀ a ∈ maxCompactAt X w, (n * x)⁻¹ * (Y.inclXFin a * (n * x)) ∈ maxCompactAt ι w)
  i w : ideleLogVal (β i) w + ideleLogVal (β i.rev) (star w) ≤ 0 := by
  have G {x b β} (h : Y.IsAdaptedAt x b β) i := by simpa [apply_ite, -ite_mul, Y.2, q.1, smul_def,
             ← log_le_log, ← ideleLogVal.eq_1] using mem_Ô.1 (h.gram_string_entry i _ le_rfl ▸
    h.2.isIntMatrix_inv.isInt_conjTranspose.mul h.2.isIntMatrix_inv _ _ :)
  have K w : ideleLogVal π w = ite (w ∈ P) (-1) 0 := by simp [ideleLogVal, q.2, apply_ite]
  wlog p : star w ≠ w ∧ Odd s ∧ i.rev = i ∧ w ∈ P generalizing w; grind [star_star, q.2 w]
  have L a w : ideleLogVal (star β⁻¹ a) w = -ideleLogVal (β a) (star w) := by simp [ideleLogVal]
  let γ a := ite (a ≤ i) (β a) (star β⁻¹ a.rev)
  let d := diagGL ((1 ⊕ᵥ γ) ∘ Y.indexEquiv.symm)
  have D : Y.IsAdaptedBasis d d γ := by constructor <;> simp [d]
  have ⟨y, o, e⟩ : ∃ y ∈ supportedOn ι {w}, d.map (evalAt w) = (V.xFin * ↑(y * x)).map (evalAt w) :=
    ⟨atSplit p.1 (.map (evalAt w) (V.xFin⁻¹ * d / x)), by simp +contextual [atSplit,
    evalAt_star_locGL, p]⟩
  have ⟨_, _, h'⟩ := Y.exists_isAdaptedAt (y * x); contrapose! hg
  obtain := D.ideleLogVal_eq h' e, (h.ideleLogVal_eq
    h' <| by simpa using mem_supportedOn.1 o · · ·), h'.ideleLogVal_le D (w := star w) (by
    simp_rw [GeneralLinearGroup.val_map_apply, Units.val_mul, coe_units_inv, inv_eq_left_inv
      (gram_mul_of_gram_eq gram_xFin (y * x).2), Matrix.map_mul,
      @id (_ᴴ.map _ = _) (evalAt_star_GL rfl _), ← e]
    simp [d, reindex_equiv Y.indexEquiv, Y.2, apply_ite, -evalAt_apply, q.1, IsIntMatrix,
      v.mem_integer_iff]
    simp [← log_le_log, ← ideleLogVal.eq_1]; grind [star_star])
  refine (h.exists_mem_besselFin h' (by grind [star_star, q.2 w])).elim fun _ ⟨k, r⟩ ↦ ⟨p.2.1, _, r,
    ⟨w, p.2.2.2⟩, fun A ⟨⟨B, a⟩, l⟩ ↦ (and_congr_left mem_Kf_iff_of_supportedOn).2 ⟨?_,
    mem_supportedOn.2 fun u b c ↦ by simpa [mul_eq_one_iff_eq_inv] using
    (Units.ext (congr($(Y.ratCoordMatrixFin_inclXFin A).map _).trans (by simp_all [-evalAt_apply,
    Units.ext_iff, ← submatrix_map])) : (V.xFin * _ * _).map _ = 1)⟩⟩
  simpa [e, mul_assoc] using mem_intGL_Ô.1 (mul_mem (inv_mem k) (mul_mem (a := MulAut.conj (d⁻¹ *
    V.xFin) _) ⟨reindexGL Y.indexEquiv (blockGL (B, 1)), by simp [Units.ext_iff, ← ext_iff, d,
    reindex_equiv Y.indexEquiv, diagGL, ← ratCoordMatrixFin.eq_1, -Matrix.mul_assoc, -coe_units_inv,
    ratCoordMatrixFin_inclXFin, ← @id (_ = A.1) a, apply_ite]⟩ k)) w
```

## `Grading.HasNearLines.step`

> One step of `Grading.HasNearLines`: from Y, x, m, k to Y', x', m', k + 1, where s' + 1 = s and m
> = m' (s odd) or m' + 1 (s even). Assume (c) = (aā), b | conj(α/a)∏_Q w, ϱ_f(b·Ô-vectors) fixes
> f, `Grading.constTermAtT` of t ⊗ f is non-zero at (x, x'), and adapted bases at x' have ord_w β_i +
> ord_{w̄} β_{s'−1−i} ≥ 0. Here c is the constant of the grading Y and α = `WeilData.α`.

**Lemma**

For any parameter of type $\mathord{\text{Grading}}\left(V', N, X', s'\right)$ $Y'$, parameter $\mu$, $f$, $a$, $m$, $m'$, $Q$, $k$, $x$, $x'$, $t$, parameter of type $\mathord{\text{Y.HasNearLines}}\left(a, Q, m, k, \mathord{\text{x.2}}\right)$ $\mathord{\text{hx}}$, parameter $b$, assuming an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available and $m$ equals $m' + \mathord{\text{ite}}\left(\mathord{\text{Odd}}\left(s\right), 0, 1\right)$ (denoted by $\mathord{\text{hm}}$) and $s' + 1$ equals $s$ (denoted by $\mathord{\text{hs}}$) and For any parameter $w$, $v\left(\left(\mathord{\text{Y.c}} : \mathord{\text{𝔸f}}\left(E\right)\right)\left(w\right)\right)$ equals $v\left(\left(a \cdot \mathord{\text{star}}\left(\mathord{\text{a.1}}\right)\right)\left(w\right)\right)$ (denoted by $\mathord{\text{ha}}$) and $\mathord{\text{Y.constTermAtT}}\left(Y', \mu, \mathord{\text{integrated}}\left(\mathord{\text{\_}}, t, f\right), x, x'\right)$ does not equal $0$ (denoted by $n$) and For any parameter $w$, $\mathord{\text{ideleLogVal}}\left(\mathord{\text{star}}\left(\frac{\alpha}{a}\right), w\right)$ is less than or equal to $\mathord{\text{ideleLogVal}}\left(b, w\right) + \mathord{\text{ite}}\left(w \in Q, 1, 0\right)$ (denoted by $\mathord{\text{hb}}$) and For any parameter $y$, if $y$ belongs to $\mathord{\text{stdLattice}}\left(E, \mathord{\text{\_}}\right)$, then $\mathord{\text{finHeisOp}}\left(\mathord{\text{\_}}, \mathord{\text{b.1}} \cdot y, f\right)$ equals $f$ (denoted by $\mathord{\text{hf}}$) and For any parameter $b$, $\beta$, if $\mathord{\text{Y'.IsAdaptedAt}}\left(\mathord{\text{x'.2}}, b, \beta\right)$ holds, then For any parameter $i$, $w$, $\mathord{\text{ideleLogVal}}\left(\beta\left(i\right), w\right) + \mathord{\text{ideleLogVal}}\left(\beta\left(\mathord{\text{i.rev}}\right), \mathord{\text{star}}\left(w\right)\right)$ is less than or equal to $0$ (denoted by $\mathord{\text{hg}}$), $\mathord{\text{Y'.HasNearLines}}\left(a, Q, m', k + 1, \mathord{\text{x'.2}}\right)$ holds.

$$
\begin{gathered}
\forall\, Y' : \mathord{\text{Grading}}\left(V', N, X', s'\right),\; \left[\mathord{\text{WeilData}}\left(E\right)\right],\; \mu, f, a, m, m', Q, k, x, x', t,\; \mathord{\text{hx}} : \mathord{\text{Y.HasNearLines}}\left(a, Q, m, k, \mathord{\text{x.2}}\right),\; \mathord{\text{hm}} : m = m' + \mathord{\text{ite}}\left(\mathord{\text{Odd}}\left(s\right), 0, 1\right),\; \mathord{\text{hs}} : s' + 1 = s,\; \mathord{\text{ha}} : \forall\, w,\quad v\left(\left(\mathord{\text{Y.c}} : \mathord{\text{𝔸f}}\left(E\right)\right)\left(w\right)\right) = v\left(\left(a \cdot \mathord{\text{star}}\left(\mathord{\text{a.1}}\right)\right)\left(w\right)\right),\; n : \mathord{\text{Y.constTermAtT}}\left(Y', \mu, \mathord{\text{integrated}}\left(\mathord{\text{\_}}, t, f\right), x, x'\right) \ne 0,\; b,\; \mathord{\text{hb}} : \forall\, w,\quad \mathord{\text{ideleLogVal}}\left(\mathord{\text{star}}\left(\frac{\alpha}{a}\right), w\right) \le \mathord{\text{ideleLogVal}}\left(b, w\right) + \mathord{\text{ite}}\left(w \in Q, 1, 0\right),\; \mathord{\text{hf}} : \forall\, y,\quad y \in \mathord{\text{stdLattice}}\left(E, \mathord{\text{\_}}\right) \Longrightarrow \mathord{\text{finHeisOp}}\left(\mathord{\text{\_}}, \mathord{\text{b.1}} \cdot y, f\right) = f,\; \mathord{\text{hg}} : \forall\, b, \beta,\quad \mathord{\text{Y'.IsAdaptedAt}}\left(\mathord{\text{x'.2}}, b, \beta\right) \Longrightarrow \left(\forall\, i, w,\quad \mathord{\text{ideleLogVal}}\left(\beta\left(i\right), w\right) + \mathord{\text{ideleLogVal}}\left(\beta\left(\mathord{\text{i.rev}}\right), \mathord{\text{star}}\left(w\right)\right) \le 0\right), \\
\mathord{\text{Y'.HasNearLines}}\left(a, Q, m', k + 1, \mathord{\text{x'.2}}\right)
\end{gathered}
$$

**Lean declaration (line 57)**

```lean
lemma Grading.HasNearLines.step {Y' : Grading V' N X' s'} [WeilData E] {μ f a m m' Q k x x' t} (hx :
  Y.HasNearLines a Q m k x.2) (hm : m = m' + ite (Odd s) 0 1) (hs : s' + 1 = s) (ha : ∀ w, v ((Y.c :
  𝔸f E) w) = v ((a * star a.1) w)) (n : Y.constTermAtT Y' μ (integrated _ t f) x x' ≠ 0) b (hb :
  ∀ w, ideleLogVal (star (α / a)) w ≤ ideleLogVal b w + ite (w ∈ Q) 1 0) (hf : ∀ y ∈ stdLattice E _,
  finHeisOp _ (b.1 • y) f = f) (hg : ∀ {b β}, Y'.IsAdaptedAt x'.2 b β → ∀ i w, ideleLogVal (β i) w +
  ideleLogVal (β i.rev) (star w) ≤ 0) : Y'.HasNearLines a Q m' (k + 1) x'.2
```

## Lean context

```lean
open Matrix Gf WithZero Space Kronecker Valued Fintype WeilData MatMul Algebra

variable {E ι ι' X X' : Type} [Field E] [CMType E] [Fintype ι] [Fintype ι'] [Fintype X]
  {s s' N ε ε'} {V : Space E ι ε} {V' : Space E ι' ε'} {Y : Grading V N X s}

attribute [local simp] gradedGram ite_apply division_def v_inv smul_smul atPlace

attribute [-simp] coe_units_inv in
```
