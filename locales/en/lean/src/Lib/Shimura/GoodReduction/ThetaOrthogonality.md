# Mathematical notes on `ThetaOrthogonality.lean`

Source file `src/Lib/Shimura/GoodReduction/ThetaOrthogonality.lean`

Declarations identified: 29.
Declarations shown in the original Lean: 13.

See the Lean context at the end for file-level parameters and notation.

> Part of: Good reduction of unitary PEL abelian varieties, in analytic form (no toric
> degeneration) (known result; see Lib.Shimura.GoodReduction.ArcReduction).
> 
> This file: Valuations of theta values at torsion points, sup norm, boundedness, peak-shifting
> defects. Orthogonality of translates of theta functions; stable integral lattices are
> proportional.

## `torsionPoints`

> The ℤ-submodule of the vectors a of V with na in L for some n ≠ 0: the preimage in V of the
> torsion subgroup of V/L.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 17)**

```lean
def torsionPoints (L : Submodule ℤ V) := ((torsion' ℤ _ (nonZeroDivisors ℕ)).comap L.mkQ).copy
    {a | ∃ n ≠ 0, n • a ∈ L} (by simp [← Quotient.mk_smul])
```

## `IsAmpleType`

> (L, B, χ) is an Appell–Humbert datum with positive Riemann form, and χ has finite order on
> L: χⁿ = 1 there for some n ≠ 0.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 22)**

```lean
structure IsAmpleType (χ) extends isAppellHumbert : IsAppellHumbert B χ, isPosRiemann :
  IsPosRiemann B where finite_order : ∃ n ≠ 0, ∀ l ∈ L, χ l ^ n = 1
```

## `LatticeForm.sizeAt`

> The size of f at a vector x torsion modulo L: the valuation v of the value at 0 of the
> translate `RealComplexForm.thetaShift` of f by x.

**Definition**

Given parameter $f$, parameter of type $\mathord{\text{torsionPoints}}\left(L\right)$ $x$, define $\mathord{\text{LatticeForm.sizeAt}}\left(f, x\right)$ as $v\left(\mathord{\text{B.thetaShift}}\left(x, f, 0\right)\right)$.

$$
\mathord{\text{LatticeForm.sizeAt}}\left(f, x\right) = v\left(\mathord{\text{B.thetaShift}}\left(x, f, 0\right)\right)
$$

**Lean declaration (line 29)**

```lean
noncomputable def LatticeForm.sizeAt f (x : torsionPoints L) := v (B.thetaShift x f 0)
```

## `LatticeForm.thetaNorm`

> The norm ‖f‖: the supremum of the size `LatticeForm.sizeAt` of f over all vectors torsion modulo
> L.

**Abbreviation**

Given parameter of type $\mathord{\text{LatticeForm}}\left(L\right)$ $B$, parameter $v$, $f$, define $\mathord{\text{LatticeForm.thetaNorm}}\left(B, v, f\right)$ as $\mathord{\text{iSup}}\left(\mathord{\text{B.sizeAt}}\left(v, f\right)\right)$.

$$
\mathord{\text{LatticeForm.thetaNorm}}\left(B, v, f\right) = \mathord{\text{iSup}}\left(\mathord{\text{B.sizeAt}}\left(v, f\right)\right)
$$

**Lean declaration (line 33)**

```lean
noncomputable abbrev LatticeForm.thetaNorm (B : LatticeForm L) v f := iSup (B.sizeAt v f)
```

## `LatticeForm.sizes`

> The sizes of degree B: the functions `LatticeForm.sizeAt` of theta functions f for B and some
> multiplier χ satisfying `IsAmpleType`.

This declaration is shown in the original Lean. Inductive type declaration.

**Lean declaration (line 37)**

```lean
inductive LatticeForm.sizes : Set (torsionPoints L → ℝ≥0) | of_mem_thetaSpace {χ f} :
  IsAmpleType B χ → f ∈ B.thetaSpace χ → sizes (B.sizeAt v f)
```

## `HasMultiplicativeNorm`

> Good reduction of V/L at v: for all polarisations B, C and twisted theta functions f, g of these
> degrees, the sup norm of fg is the product of the norms.

**Definition of the proposition**

For any parameter $L$, For any parameter of type $\mathord{@}\mathord{\text{LatticeForm}}\left(V, \mathord{\text{\_}}, L\right)$ $B$, $C$, parameter $\varphi$, $\psi$, if $\varphi$ belongs to $\mathord{\text{B.sizes}}\left(v\right)$ and $\psi$ belongs to $\mathord{\text{C.sizes}}\left(v\right)$, then $\mathord{\text{iSup}}\left(\varphi \cdot \psi\right)$ equals $\mathord{\text{iSup}}\left(\varphi\right) \cdot \mathord{\text{iSup}}\left(\psi\right)$.

$$
\begin{gathered}
\forall\, L, \\
\forall\, B, C : \mathord{@}\mathord{\text{LatticeForm}}\left(V, \mathord{\text{\_}}, L\right),\; \varphi, \psi, \\
\varphi \in \mathord{\text{B.sizes}}\left(v\right)\;\Longrightarrow \\
\psi \in \mathord{\text{C.sizes}}\left(v\right)\;\Longrightarrow \\
\mathord{\text{iSup}}\left(\varphi \cdot \psi\right) = \mathord{\text{iSup}}\left(\varphi\right) \cdot \mathord{\text{iSup}}\left(\psi\right)
\end{gathered}
$$

**Lean declaration (line 42)**

```lean
def HasMultiplicativeNorm L := ∀ ⦃B C : @LatticeForm V _ L⦄ ⦃φ ψ⦄, φ ∈ B.sizes v → ψ ∈ C.sizes v →
  iSup (φ * ψ) = iSup φ * iSup ψ
```

## `HasGoodReduction`

> The conditions of `IsAmpleType`, with NL^∨ ⊆ L for some natural N with v(N) = 1, r > 1 with
> v(r) = 1, and multiplicative sup norm (`HasMultiplicativeNorm`).

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 47)**

```lean
structure HasGoodReduction (χ) (v : Valuation ℂ ℝ≥0) (r : ℕ) extends IsAmpleType B χ where
  dual_torsion : ∃ N : ℕ, v N = 1 ∧ ∀ a ∈ B.dualLattice, N • a ∈ L
  val_eq_one : v r = 1
  one_lt : 1 < r
  hasMultiplicativeNorm : HasMultiplicativeNorm v L
```

## `LatticeForm.HasShiftBound`

> The torsion vector w has defect at most C in degree B: every size φ of degree B satisfies
> φ(y)² ≤ C sup_x φ(x) φ(x + w) for all y.

This declaration is shown in the original Lean. Unsupported term ⨆.

**Lean declaration (line 55)**

```lean
def LatticeForm.HasShiftBound w C := ∀ φ ∈ B.sizes v, ∀ y, φ y ^ 2 ≤ C * ⨆ x, φ x * φ (x + w)
```

## `sizeAt_mul`

**Lemma**

$\left(B + B'\right).\mathord{\text{sizeAt}}\left(v, f \cdot g\right)$ equals $\mathord{\text{B.sizeAt}}\left(v, f\right) \cdot \mathord{\text{B'.sizeAt}}\left(v, g\right)$.

$$
\left(B + B'\right).\mathord{\text{sizeAt}}\left(v, f \cdot g\right) = \mathord{\text{B.sizeAt}}\left(v, f\right) \cdot \mathord{\text{B'.sizeAt}}\left(v, g\right)
$$

**Lean declaration (line 61)**

```lean
@[simp] lemma sizeAt_mul : (B + B').sizeAt v (f * g) =
  B.sizeAt v f * B'.sizeAt v g
```

## `sizeAt_pow`

**Lemma**

$\left(n \cdot B\right).\mathord{\text{sizeAt}}\left(v, f^{n}\right)$ equals $\mathord{\text{B.sizeAt}}\left(v, f\right)^{n}$.

$$
\left(n \cdot B\right).\mathord{\text{sizeAt}}\left(v, f^{n}\right) = \mathord{\text{B.sizeAt}}\left(v, f\right)^{n}
$$

**Lean declaration (line 64)**

```lean
lemma sizeAt_pow : (n • B).sizeAt v (f ^ n) = B.sizeAt v f ^ n
```

## `valuation_eq_one_of_pow_eq_one`

**Lemma**

For any parameter $\zeta$, assuming $n$ does not equal $0$ (denoted by $\mathord{\text{hn}}$) and $\zeta^{n}$ equals $1$ (denoted by $h$), $v\left(\zeta\right)$ equals $1$.

$$
\begin{gathered}
\forall\, \zeta,\; \mathord{\text{hn}} : n \ne 0,\; h : \zeta^{n} = 1, \\
v\left(\zeta\right) = 1
\end{gathered}
$$

**Lean declaration (line 66)**

```lean
lemma valuation_eq_one_of_pow_eq_one {ζ} (hn : n ≠ 0) (h : ζ ^ n = 1) :
  v ζ = 1
```

## `IsAppellHumbert.valuation_exp_riemannForm`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 69)**

```lean
lemma IsAppellHumbert.valuation_exp_riemannForm (hB : IsAppellHumbert B χ) : ∀ a b :
  torsionPoints L, v (exp (Real.pi * I * B.riemannForm a b)) = 1
  | ⟨_, _, _, h⟩, ⟨_, _, _, k⟩ =>
    valuation_eq_one_of_pow_eq_one (by aesop) (hB.exp_riemannForm_pow_eq_one h k)
```

## `IsAppellHumbert.sizeAt_thetaShift`

**Lemma**

For any parameter of type $\mathord{\text{IsAppellHumbert}}\left(B, \chi\right)$ $\mathord{\text{hB}}$, parameter of type $\mathord{\text{torsionPoints}}\left(L\right)$ $w$, $x$, $\mathord{\text{B.sizeAt}}\left(v, \mathord{\text{B.thetaShift}}\left(w, f\right), x\right)$ equals $\mathord{\text{B.sizeAt}}\left(v, f, x + w\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hB}} : \mathord{\text{IsAppellHumbert}}\left(B, \chi\right),\; w, x : \mathord{\text{torsionPoints}}\left(L\right), \\
\mathord{\text{B.sizeAt}}\left(v, \mathord{\text{B.thetaShift}}\left(w, f\right), x\right) = \mathord{\text{B.sizeAt}}\left(v, f, x + w\right)
\end{gathered}
$$

**Lean declaration (line 74)**

```lean
lemma IsAppellHumbert.sizeAt_thetaShift (hB : IsAppellHumbert B χ) (w x : torsionPoints L) :
    B.sizeAt v (B.thetaShift w f) x = B.sizeAt v f (x + w)
```

## `factorsThrough_mkQ_of_mem_sizes`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 78)**

```lean
lemma factorsThrough_mkQ_of_mem_sizes : φ ∈ B.sizes v → Function.FactorsThrough φ (L.mkQ ·)
  | ⟨⟨A, _, n, o, c⟩, T⟩, x, y, h => add_sub_cancel y x ▸ A.sizeAt_thetaShift .. ▸ by
    simp [thetaShift_of_mem T, valuation_eq_one_of_pow_eq_one o, c, LatticeForm.sizeAt,
      SModEq.sub_mem.1 h]
```

## `mul_shift_mem_sizes`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 83)**

```lean
lemma mul_shift_mem_sizes : φ ∈ B.sizes v → ψ ∈ B'.sizes v → ∀ w, (fun x ↦ φ x * ψ (x + w)) ∈ (B +
  B').sizes v | ⟨⟨a, p, n, _⟩, b⟩, ⟨⟨c, q, m, _⟩, d⟩,
  ⟨w, r, o⟩ => by simpa [← c.sizeAt_thetaShift] using! LatticeForm.sizes.of_mem_thetaSpace ⟨a.add
  (.shift w), by simp_all [pr_iff, add_pos], n * m * r, by aesop,
  fun l h ↦ by simpa [mul_pow, pow_mul, pow_right_comm _ n, ← exp_nsmul, *, mul_assoc] using
  (c.exp_riemannForm_pow_eq_one (nsmul_mem h (n * m)) o.2)⟩ (mul b (c.thetaShift_mem d w))
```

## `finite_range_nsmul_torsion`

**Lemma**

For any parameter $\alpha$, parameter of type $\mathord{\text{torsionPoints}}\left(L\right) \to \alpha$ $p$, parameter of type $\mathord{\text{p.FactorsThrough}}\left(\left(\mathord{\text{L.mkQ}}\left(\mathord{\cdot}\right)\right)\right)$ $h$, assuming $n$ does not equal $0$ (denoted by $\mathord{\text{hn}}$), $\mathord{\text{range}}\left(x : \mathord{\text{L.comap}}\left(n \cdot \mathord{\text{torsionPoints}}\left(L\right).\mathord{\text{subtype}}\right) \mapsto p\left(x\right)\right).\mathord{\text{Finite}}$ holds.

$$
\begin{gathered}
\forall\, \alpha,\; p : \mathord{\text{torsionPoints}}\left(L\right) \to \alpha,\; \mathord{\text{hn}} : n \ne 0,\; h : \mathord{\text{p.FactorsThrough}}\left(\left(\mathord{\text{L.mkQ}}\left(\mathord{\cdot}\right)\right)\right), \\
\mathord{\text{range}}\left(x : \mathord{\text{L.comap}}\left(n \cdot \mathord{\text{torsionPoints}}\left(L\right).\mathord{\text{subtype}}\right) \mapsto p\left(x\right)\right).\mathord{\text{Finite}}
\end{gathered}
$$

**Lean declaration (line 92)**

```lean
lemma finite_range_nsmul_torsion {α} {p : torsionPoints L → α} (hn : n ≠ 0) (h : p.FactorsThrough
  (L.mkQ ·)) : (range fun x : L.comap (n • (torsionPoints L).subtype) ↦ p x).Finite
```

## `isCocompact_of_isFullRankLattice`

> A lattice L of full rank in V is cocompact.

**Lemma**

$\mathord{\text{L.toAddSubgroup.Cocpt}}$ holds.

$$
\mathord{\text{L.toAddSubgroup.Cocpt}}
$$

**Lean declaration (line 99)**

```lean
lemma isCocompact_of_isFullRankLattice : L.toAddSubgroup.Cocpt
```

## `eq_zero_of_small_mesh`

> A continuous f on V is zero if there are complex-linear d arbitrarily close to 0, each with
> a left inverse c such that f vanishes on c⁻¹L: lattices of arbitrarily small mesh are dense.

This declaration is shown in the original Lean. Unsupported symbol in.

**Lean declaration (line 105)**

```lean
lemma eq_zero_of_small_mesh (hf : Continuous f) (h : ∃ᶠ d : V →L[ℂ] V in nhds 0, ∃ c : V →L[ℂ] V,
  (∀ y, c (d y) = y) ∧ ∀ y, c y ∈ L → f y = 0) : f = 0 := isCocompact_of_isFullRankLattice (L :=
  L).elim fun _ ⟨K, o⟩ ↦ funext fun z ↦ by_contra fun _ ↦ h ((K.eventually_forall_mem (f <|
  z - · ·) {0}ᶜ (by aesop)).mono fun d k ⟨c, _⟩ ↦ (o (c z)).elim (by aesop))
```

## `eq_zero_of_torsionPoints`

> For a full lattice L in a finite-dimensional complex vector space V, an entire function on V
> that vanishes at every vector of finite order modulo L is zero.

**Lemma**

For any parameter of type $\mathord{\text{Differentiable}}\left(\mathbb{C}, f\right)$ $\mathord{\text{hf}}$, assuming For any parameter of type $\mathord{\text{torsionPoints}}\left(L\right)$ $x$, $f\left(x\right)$ equals $0$ (denoted by $h$), $f$ equals $0$.

$$
\begin{gathered}
\forall\, \mathord{\text{hf}} : \mathord{\text{Differentiable}}\left(\mathbb{C}, f\right),\; h : \forall\, x : \mathord{\text{torsionPoints}}\left(L\right),\quad f\left(x\right) = 0, \\
f = 0
\end{gathered}
$$

**Lean declaration (line 112)**

```lean
lemma eq_zero_of_torsionPoints (hf : Differentiable ℂ f) (h : ∀ x : torsionPoints L, f x = 0) :
    f = 0
```

## `LatticeForm.HasShiftBound.of_doubling`

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 118)**

```lean
lemma LatticeForm.HasShiftBound.of_doubling {ι} (B : ι → LatticeForm L) (w : ι →
  _) : let P D := ∀ i, (B i).HasShiftBound v (w i) D
  Nonempty (Subtype P) → (∀ D, P D → ∀ i, (B i + B i).HasShiftBound v (w i) (D * C)) → P C := by
  intro P _ h; have m := (le_iInf_mul fun C : Subtype P ↦ C.2 · · · ·)
  exact (m · · · · |>.trans (mul_le_mul_left (by nlinarith [le_sqrt_iff_sq_le.1 (ciInf_le'
    (@Subtype.val _ P) ⟨sqrt (_ * C), fun i φ k ↦ by
    simpa [← sq, ← le_sqrt_iff_sq_le, sqrt_mul] using h _ m i _ (mul_shift_mem_sizes k k 0)⟩)]) _))
```

## `bddAbove_of_mem_sizes`

> For a full lattice L in a finite-dimensional complex space V and an ℝ≥0-valued valuation v
> on ℂ, every size φ of degree B is bounded above on the torsion points of V/L.

**Lemma**

if $\varphi$ belongs to $\mathord{\text{B.sizes}}\left(v\right)$, then $\mathord{\text{BddAbove}}\left(\mathord{\text{range}}\left(\varphi\right)\right)$ holds.

$$
\begin{gathered}
\varphi \in \mathord{\text{B.sizes}}\left(v\right)\;\Longrightarrow \\
\mathord{\text{BddAbove}}\left(\mathord{\text{range}}\left(\varphi\right)\right)
\end{gathered}
$$

**Lean declaration (line 128)**

```lean
lemma bddAbove_of_mem_sizes : φ ∈ B.sizes v → BddAbove (range φ)
```

## `size_le_iSup`

**Lemma**

For any parameter $x$, assuming $\varphi$ belongs to $\mathord{\text{B.sizes}}\left(v\right)$ (denoted by $h$), $\varphi\left(x\right)$ is less than or equal to $\mathord{\text{iSup}}\left(\varphi\right)$.

$$
\begin{gathered}
\forall\, h : \varphi \in \mathord{\text{B.sizes}}\left(v\right),\; x, \\
\varphi\left(x\right) \le \mathord{\text{iSup}}\left(\varphi\right)
\end{gathered}
$$

**Lean declaration (line 149)**

```lean
lemma size_le_iSup (h : φ ∈ B.sizes v) x : φ x ≤ iSup φ
```

## `mul_le_iSup_of_hasShiftBound`

> Let φ, ψ be sizes of degrees B, B' and x, y, w torsion modulo L. If `LatticeForm.HasShiftBound`
> holds in degree B + B' for y − x − w with constant 1, then φ(x)ψ(y) ≤ sup_z φ(z)ψ(z + w).

This declaration is shown in the original Lean. Unsupported term ⨆.

**Lean declaration (line 153)**

```lean
lemma mul_le_iSup_of_hasShiftBound (hφ : φ ∈ B.sizes v) (hψ : ψ ∈ B'.sizes v) (h :
  (B + B').HasShiftBound v (y - x - w) 1) : φ x * ψ y ≤ ⨆ z, φ z * ψ (z + w) := let d := y - x - w
  match mul_shift_mem_sizes hφ hψ, d.2 with
    | m, ⟨n, o, k⟩ => not_lt.1 fun q ↦ (strictMono_nat_of_lt_succ (f := fun k ↦ ⨆ z,
      φ z * ψ (z + (w + k • d))) (Nat.rec (.trans_le (by simpa [d]) (size_le_iSup (m _) x))
      fun k i ↦ lt_of_mul_lt_mul_right' ((mul_lt_mul_of_pos_left i i.pos).trans_le (by
                 grw [← sq, iSup_pow, ciSup_le' (h _ (m _)), mul_iSup_le fun z ↦ ?_]
                 grw [← size_le_iSup (m _) z, ← size_le_iSup (m _) (z + d)]
                 grind [succ_nsmul, Eq.le]))) o.pos).ne congr(⨆ z,
      _ * $(factorsThrough_mkQ_of_mem_sizes hψ (by simpa [← Quotient.mk_smul])))
```

## `IsAmpleType.nsmul`

**Lemma**

For any parameter of type $\mathord{\text{IsAmpleType}}\left(B, \chi\right)$ $G$, assuming $n$ does not equal $0$ (denoted by $\mathord{\text{hn}}$), $\mathord{\text{IsAmpleType}}\left(n \cdot B, \chi^{n}\right)$ holds.

$$
\begin{gathered}
\forall\, G : \mathord{\text{IsAmpleType}}\left(B, \chi\right),\; \mathord{\text{hn}} : n \ne 0, \\
\mathord{\text{IsAmpleType}}\left(n \cdot B, \chi^{n}\right)
\end{gathered}
$$

**Lean declaration (line 165)**

```lean
lemma IsAmpleType.nsmul (G : IsAmpleType B χ) (hn : n ≠ 0) : IsAmpleType (n • B) (χ ^ n)
```

## `IsAmpleType.thetaNorm_pos`

**Lemma**

For any parameter of type $\mathord{\text{IsAmpleType}}\left(B, \chi\right)$ $G$, assuming $f$ belongs to $\mathord{\text{B.thetaSpace}}\left(\chi\right)$ (denoted by $\mathord{\text{hf}}$) and $f$ does not equal $0$ (denoted by $h$), $0$ is less than $\mathord{\text{B.thetaNorm}}\left(v, f\right)$.

$$
\begin{gathered}
\forall\, G : \mathord{\text{IsAmpleType}}\left(B, \chi\right),\; \mathord{\text{hf}} : f \in \mathord{\text{B.thetaSpace}}\left(\chi\right),\; h : f \ne 0, \\
0 < \mathord{\text{B.thetaNorm}}\left(v, f\right)
\end{gathered}
$$

**Lean declaration (line 168)**

```lean
lemma IsAmpleType.thetaNorm_pos (G : IsAmpleType B χ) (hf : f ∈ B.thetaSpace χ) (h :
  f ≠ 0) : 0 < B.thetaNorm v f
```

## `LatticeForm.HasShiftBound.of_isPosRiemann_sub`

> Let (B, χ) satisfy `IsAmpleType` and B − B' have positive Riemann form. If φ(y)² ≤ C·sup_x
> φ(x)φ(x + w) for the sizes φ of theta functions for (B, χ), then the same holds for all
> sizes of degree B'.

This declaration is shown in the original Lean. Unsupported term ⨆.

**Lean declaration (line 175)**

```lean
lemma LatticeForm.HasShiftBound.of_isPosRiemann_sub (G : IsAmpleType B χ) (P : IsPosRiemann
  (B + -B')) (h : ∀ f ∈ B.thetaSpace χ, ∀ y, B.sizeAt v f y ^ 2 ≤ C * ⨆ x, B.sizeAt v f x * B.sizeAt
  v f (x + w)) : B'.HasShiftBound v w C := fun φ hφ@⟨⟨K, _, m, _⟩, T⟩ x ↦ IsAmpleType.mk
  (G.add K.neg) P (G.3.imp' (· * m) (by simp_all [mul_pow, pow_mul, pow_right_comm])) |> fun H ↦ by
  obtain ⟨⟨g, hg, g0⟩, N, _, n⟩ := H.exists_theta_ne_zero,
    G.exists_nsmul_mem_of_mem_dualLattice (hp := G.2)
  grw [← mul_le_mul_iff_left₀ (pow_pos (H.thetaNorm_pos hg g0) 2), iSup_pow, mul_iSup_le fun s ↦ ?_]
  let u : torsionPoints L :=
    ⟨(B.riemannForm.toDual G.nondegenerate).symm (B'.riemannForm (s - x)), (s - x).2.imp' (N * ·)
    fun r o ↦ ⟨by aesop, mul_smul N r (_ : V) ▸ n _ (by simpa using K.le_dualLattice o.2 ·)⟩⟩
  grw [← mul_pow, (by simpa [↓sizeAt_mul, ↓K.sizeAt_thetaShift,
    H.sizeAt_thetaShift, ↓Pi.mul_apply] using ((by simp : B' + (B + -B') = B) ▸ h :) _ ((mul
    (K.thetaShift_mem T ↑(u - (s - x))) (H.thetaShift_mem hg u)).imp id
    fun k l m ↦ by have := K.ne_zero m; simp [↓k, u, riemannForm_swap _ l, m,
    exp_sub, field, mul_sub,
    exp_add, mul_add]) (s - u) :), ← iSup_pow, sq, mul_assoc, ciSup_le' fun _ ↦ ?_]
  grw [mul_mul_mul_comm, add_right_comm, size_le_iSup (mul_shift_mem_sizes hφ hφ _)]
  gcongr <;> apply size_le_iSup ⟨H, hg⟩
```

## `IsAmpleType.eventually_isPosRiemann_smul_sub`

> If (B, χ) satisfies `IsAmpleType`, then for any form A and all large m, m ≠ 0 and mB − A has
> positive Riemann form.

This declaration is shown in the original Lean. Unsupported symbol in.

**Lean declaration (line 197)**

```lean
lemma IsAmpleType.eventually_isPosRiemann_smul_sub (G : IsAmpleType B χ) A : ∀ᶠ m : ℕ in atTop,
  m ≠ 0 ∧ IsPosRiemann (m • B + -A) :=
  (eventually_ne_atTop 0).mp (.mono (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ).zero_smul_const A
  G.eventually_add_neg) fun m H n ↦ by simpa [← smul_assoc, n] using H.nsmul n)
```

## `IsAppellHumbert.sum_shift_mul_shift`

> Let B be positive, a_s (s ∈ T finite) dual lattice points that each dual translation
> permutes modulo L, and h = ⌊√[L^∨ : L]⌋. Theta functions f, g satisfy h·Σ_s
> (U_{−a_s}g)(z)·(U_{a_s}f)(w) = |T|·f(z)g(w), with U = `RealComplexForm.thetaShift`.
> 
> Known result: Schur orthogonality for the theta group of a polarised complex torus.

**Lemma**

For any parameter $T$, parameter of type $T \to \mathord{\text{B.dualLattice}}$ $a$, parameter of type $\mathord{\text{B.thetaSpace}}\left(\chi\right)$ $f$, $g$, parameter $z$, $w$, assuming $T$ is a finite type and For any parameter $t$, There exists parameter of type $T \simeq T$ $e$ such that For any parameter $s$, $\left(t + a\left(s\right) - a\left(e\left(s\right)\right)\right).1$ belongs to $L$ (denoted by $\mathord{\text{ha}}$), $\mathord{\text{L.toAddSubgroup.relIndex}}\left(\mathord{\text{B.dualLattice.toAddSubgroup}}\right).\mathord{\text{sqrt}} \cdot \left(\sum_{s} \mathord{\text{B.thetaShift}}\left(-a\left(s\right), g, z\right) \cdot \mathord{\text{B.thetaShift}}\left(a\left(s\right), f, w\right)\right)$ equals $\mathord{\text{Fintype.card}}\left(T\right) \cdot \mathord{\text{f.1}}\left(z\right) \cdot \mathord{\text{g.1}}\left(w\right)$.

$$
\begin{gathered}
\forall\, T,\; \left[\mathord{\text{Fintype}}\left(T\right)\right],\; a : T \to \mathord{\text{B.dualLattice}},\; \mathord{\text{ha}} : \forall\, t,\quad \exists\, e : T \simeq T,\quad \forall\, s,\quad \left(t + a\left(s\right) - a\left(e\left(s\right)\right)\right).1 \in L,\; f, g : \mathord{\text{B.thetaSpace}}\left(\chi\right),\; z, w, \\
\mathord{\text{L.toAddSubgroup.relIndex}}\left(\mathord{\text{B.dualLattice.toAddSubgroup}}\right).\mathord{\text{sqrt}} \cdot \left(\sum_{s} \mathord{\text{B.thetaShift}}\left(-a\left(s\right), g, z\right) \cdot \mathord{\text{B.thetaShift}}\left(a\left(s\right), f, w\right)\right) = \mathord{\text{Fintype.card}}\left(T\right) \cdot \mathord{\text{f.1}}\left(z\right) \cdot \mathord{\text{g.1}}\left(w\right)
\end{gathered}
$$

**Lean declaration (line 209)**

```lean
lemma IsAppellHumbert.sum_shift_mul_shift T [Fintype T] (a : T → B.dualLattice) (ha : ∀ t, ∃ e :
  T ≃ T, ∀ s, (t + a s - a (e s)).1 ∈ L) (f g : B.thetaSpace χ) z w :
  (L.toAddSubgroup.relIndex B.dualLattice.toAddSubgroup).sqrt * ∑ s, B.thetaShift
  (-a s) g z * B.thetaShift (a s) f w = Fintype.card T * f.1 z * g.1 w
```

## `IsAppellHumbert.exists_proportional_orbit_lattice`

> Let B be positive, N·L^∨ ⊂ L with N and all c(a)c(−a) units of the valuation ring O. For
> finite non-zero theta families f_i, g_k and some γ ≠ 0, an O-module stable under the c(a)U_a
> (a ∈ L^∨) contains all g_k iff all γf_i.

**Lemma**

For any parameter $O$, type $\iota$, $\kappa$, parameter of type $\iota \to \mathord{\text{B.thetaSpace}}\left(\chi\right)$ $f$, parameter of type $\kappa \to \mathord{\text{B.thetaSpace}}\left(\chi\right)$ $g$, parameter $i$, $k$, parameter of type $V \to \mathbb{C}$ $c$, natural number $N$, parameter of type $\mathord{\text{IsUnit}}\left(\left(N : O\right)\right)$ $n$, assuming $O$ is a commutative ring and an instance of $\mathord{\text{IsDomain}}\left(O\right)$ is available and an instance of $\mathord{\text{ValuationRing}}\left(O\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(O, \mathbb{C}\right)$ is available and an instance of $\mathord{\text{IsFractionRing}}\left(O, \mathbb{C}\right)$ is available and an instance of $\mathord{\text{Finite}}\left(\iota\right)$ is available and an instance of $\mathord{\text{Finite}}\left(\kappa\right)$ is available and For any parameter $a$, if $a$ belongs to $\mathord{\text{B.dualLattice}}$, then $N \cdot a$ belongs to $L$ (denoted by $t$) and $f\left(i\right)$ does not equal $0$ (denoted by $\mathord{\text{f0}}$) and $g\left(k\right)$ does not equal $0$ (denoted by $\mathord{\text{g0}}$) and For any parameter $a$, if $a$ belongs to $\mathord{\text{B.dualLattice}}$, then There exists parameter of type $\mathord{\text{Oˣ}}$ $e$ such that $\mathord{\text{algebraMap}}\left(O, \mathbb{C}, e\right)$ equals $c\left(a\right) \cdot c\left(-a\right)$ (denoted by $\mathord{\text{hc}}$), There exists parameter $\gamma$ such that $\gamma$ does not equal $\left(0 : \mathbb{C}\right)$ and (For any parameter of type $\mathord{\text{Submodule}}\left(O, \mathord{\text{\_}}\right)$ $M$, if (For any parameter $a$, if $a$ belongs to $\mathord{\text{B.dualLattice}}$, then For any parameter $x$, if $x$ belongs to $M$, then $c\left(a\right) \cdot \mathord{\text{B.thetaShift}}\left(a, x\right)$ belongs to $M$), then (For any parameter $k$, $g\left(k\right).1$ belongs to $M$) if and only if (For any parameter $i$, $\gamma \cdot f\left(i\right).1$ belongs to $M$)).

$$
\begin{gathered}
\forall\, O,\; \left[\mathord{\text{CommRing}}\left(O\right)\right],\; \left[\mathord{\text{IsDomain}}\left(O\right)\right],\; \left[\mathord{\text{ValuationRing}}\left(O\right)\right],\; \left[\mathord{\text{Algebra}}\left(O, \mathbb{C}\right)\right],\; \left[\mathord{\text{IsFractionRing}}\left(O, \mathbb{C}\right)\right],\; \iota, \kappa : \mathord{\text{Type}},\; \left[\mathord{\text{Finite}}\left(\iota\right)\right],\; \left[\mathord{\text{Finite}}\left(\kappa\right)\right],\; f : \iota \to \mathord{\text{B.thetaSpace}}\left(\chi\right),\; g : \kappa \to \mathord{\text{B.thetaSpace}}\left(\chi\right),\; i, k,\; c : V \to \mathbb{C},\; N\in \mathbb{N},\; n : \mathord{\text{IsUnit}}\left(\left(N : O\right)\right),\; t : \forall\, a,\quad a \in \mathord{\text{B.dualLattice}} \Longrightarrow N \cdot a \in L,\; \mathord{\text{f0}} : f\left(i\right) \ne 0,\; \mathord{\text{g0}} : g\left(k\right) \ne 0,\; \mathord{\text{hc}} : \forall\, a,\quad a \in \mathord{\text{B.dualLattice}} \Longrightarrow \left(\exists\, e : \mathord{\text{Oˣ}},\quad \mathord{\text{algebraMap}}\left(O, \mathbb{C}, e\right) = c\left(a\right) \cdot c\left(-a\right)\right), \\
\exists\, \gamma,\quad \gamma \ne \left(0 : \mathbb{C}\right) \land \left(\forall\, M : \mathord{\text{Submodule}}\left(O, \mathord{\text{\_}}\right),\quad \left(\forall\, a,\quad a \in \mathord{\text{B.dualLattice}} \Longrightarrow \left(\forall\, x,\quad x \in M \Longrightarrow c\left(a\right) \cdot \mathord{\text{B.thetaShift}}\left(a, x\right) \in M\right)\right) \Longrightarrow \left(\left(\forall\, k,\quad g\left(k\right).1 \in M\right) \iff \left(\forall\, i,\quad \gamma \cdot f\left(i\right).1 \in M\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 226)**

```lean
lemma IsAppellHumbert.exists_proportional_orbit_lattice {O} [CommRing O] [IsDomain O]
  [ValuationRing O] [Algebra O ℂ] [IsFractionRing O ℂ] {ι κ : Type} [Finite ι] [Finite κ] (f : ι →
  B.thetaSpace χ) (g : κ → B.thetaSpace χ) i k (c : V → ℂ) {N : ℕ} (n : IsUnit (N : O)) (t :
  ∀ a ∈ B.dualLattice, N • a ∈ L) (f0 : f i ≠ 0) (g0 : g k ≠ 0) (hc : ∀ a ∈ B.dualLattice, ∃ e : Oˣ,
  algebraMap O ℂ e = c a * c (-a)) : ∃ γ ≠ (0 : ℂ), ∀ M : Submodule O _, (∀ a ∈ B.dualLattice,
  ∀ x ∈ M, c a • B.thetaShift a x ∈ M) → ((∀ k, (g k).1 ∈ M) ↔ ∀ i, γ • (f i).1 ∈ M)
```

## Lean context

```lean
open Complex Filter Module NNReal QuotientAddGroup Set Submodule thetaSpace ZSpan

variable {V : Type} [FinComplexSpace V] {L : Submodule ℤ V} {v : Valuation ℂ ℝ≥0} {B B' :
  LatticeForm L} (B : LatticeForm L)

variable (v)

variable {v : Valuation ℂ ℝ≥0} {B B' : LatticeForm L} {χ : V → ℂ} {g : V → ℂ}
  {φ : SubmoduleElem (torsionPoints L) → NNReal} {ψ : SubmoduleElem (torsionPoints L) → NNReal}
  {C : NNReal} {n : ℕ} {f : V → ℂ} {x y w : torsionPoints L}

variable [IsFullRankLattice L]

omit [IsFullRankLattice L] in

omit [IsFullRankLattice L] in

omit [IsFullRankLattice L] in

variable {B : LatticeForm L} {χ : V → ℂ} [hB : IsAppellHumbert B χ] [hp : IsPosRiemann B]
```
