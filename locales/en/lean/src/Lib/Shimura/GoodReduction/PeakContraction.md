# Mathematical notes on `PeakContraction.lean`

Source file `src/Lib/Shimura/GoodReduction/PeakContraction.lean`

Declarations identified: 14.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Good reduction of unitary PEL abelian varieties, in analytic form (no toric
> degeneration) (known result; see Lib.Shimura.GoodReduction.ArcReduction).
> 
> This file: Theta identity by Schur, kernel of c keeps peaks, descent and contraction of defects.

## `torsionAction`

> For a in R and x torsion modulo L, the vector ax (the action F a applied to x), again
> torsion modulo L because F a preserves L.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 17)**

```lean
abbrev torsionAction (a : R) (x : torsionPoints L) : torsionPoints L :=
  ⟨F a x, x.2.imp (by grind [IsHermitianAction])⟩
```

## `normShift_comm`

**Lemma**

For any parameter $x$, $y$, $\mathord{\text{h.normShift}}\left(x, \mathord{\text{h.normShift}}\left(y, f\right)\right)$ equals $\mathord{\text{B.riemannPhase}}\left(x, y\right) \cdot \mathord{\text{h.normShift}}\left(y, \mathord{\text{h.normShift}}\left(x, f\right)\right)$.

$$
\begin{gathered}
\forall\, x, y, \\
\mathord{\text{h.normShift}}\left(x, \mathord{\text{h.normShift}}\left(y, f\right)\right) = \mathord{\text{B.riemannPhase}}\left(x, y\right) \cdot \mathord{\text{h.normShift}}\left(y, \mathord{\text{h.normShift}}\left(x, f\right)\right)
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
lemma normShift_comm x y : h.normShift x (h.normShift y f) = B.riemannPhase x y • h.normShift y
  (h.normShift x f)
```

## `multiplier_sq`

**Lemma**

For any parameter $l$, assuming $l$ belongs to $L$ (denoted by $k$), $\mathord{\text{h.multiplier}}\left(l\right)^{2}$ equals $1$.

$$
\begin{gathered}
\forall\, l,\; k : l \in L, \\
\mathord{\text{h.multiplier}}\left(l\right)^{2} = 1
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
lemma multiplier_sq l (k : l ∈ L) : h.multiplier l ^ 2 = 1
```

## `isAmpleType`

**Lemma**

$\mathord{\text{IsAmpleType}}\left(B, \mathord{\text{h.multiplier}}\right)$ holds.

$$
\mathord{\text{IsAmpleType}}\left(B, \mathord{\text{h.multiplier}}\right)
$$

**Lean declaration (line 28)**

```lean
lemma isAmpleType : IsAmpleType B h.multiplier
```

## `sizeAt_add`

**Lemma**

For any parameter $x$, $w$, $\mathord{\text{B.sizeAt}}\left(v, f, x + w\right)$ equals $v\left(\mathord{\text{h.normShift}}\left(x, \mathord{\text{h.normShift}}\left(w, f\right), 0\right)\right)$.

$$
\begin{gathered}
\forall\, x, w, \\
\mathord{\text{B.sizeAt}}\left(v, f, x + w\right) = v\left(\mathord{\text{h.normShift}}\left(x, \mathord{\text{h.normShift}}\left(w, f\right), 0\right)\right)
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma sizeAt_add x w : B.sizeAt v f (x + w) = v (h.normShift x (h.normShift w f) 0)
```

## `sizeAt_eq_normShift`

**Lemma**

For any parameter $x$, $\mathord{\text{B.sizeAt}}\left(v, f, x\right)$ equals $v\left(\mathord{\text{h.normShift}}\left(x, f, 0\right)\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{B.sizeAt}}\left(v, f, x\right) = v\left(\mathord{\text{h.normShift}}\left(x, f, 0\right)\right)
\end{gathered}
$$

**Lean declaration (line 38)**

```lean
lemma sizeAt_eq_normShift x : B.sizeAt v f x =
  v (h.normShift x f 0)
```

## `mem_torsionPoints`

**Lemma**

For any parameter of type $\mathord{\text{h.divLattice}}\left(c\right)$ $a$, $\uparrow a$ belongs to $\mathord{\text{torsionPoints}}\left(L\right)$.

$$
\begin{gathered}
\forall\, a : \mathord{\text{h.divLattice}}\left(c\right), \\
\uparrow a \in \mathord{\text{torsionPoints}}\left(L\right)
\end{gathered}
$$

**Lean declaration (line 43)**

```lean
lemma mem_torsionPoints (a : h.divLattice c) : ↑a ∈ torsionPoints L
```

## `torsionAction_surjective`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 46)**

```lean
lemma torsionAction_surjective c [NeZero c] :
  Surjective (h.torsionAction c) | ⟨y, n, _⟩ => ⟨⟨(F c).inverse y, (h.mem_torsionPoints (c :=
  c) ⟨n • (F c).inverse y, by simp_all [divLattice]⟩).imp' (· * n) (by aesop)⟩, by aesop⟩
```

## `exists_sum_normShift_eq_smul`

> Let c, d = c̄ be non-zero and the identity on L^∨/L. Every theta function t with canonical
> multiplier χ has ∑_{z ∈ (V/L)[d]} χ(cz)⁻¹(U_{cz}t)(cx) = μ·t(dx), U the twisted translation,
> μ = #(V/L)[d] times the mean of `IsAppellHumbert.poincareSeries`(dx, cx).

**Lemma**

There exists parameter $\mu$ such that $\sum_{\mathord{\text{\_}} : \mathord{\text{h.MulKernel}}\left(d\right)} \mathord{\text{quotMean}}\left(\mathord{\text{L.toAddSubgroup}}, x \mapsto \mathord{\text{h.isAppellHumbert.poincareSeries}}\left(F\left(d, x\right), F\left(c, x\right)\right)\right)$ equals $\mu$ and (For any parameter $t$, if $t$ belongs to $\mathord{\text{B.thetaSpace}}\left(\mathord{\text{h.multiplier}}\right)$, then $\left(\sum_{z : \mathord{\text{h.MulKernel}}\left(d\right)} \mathord{\text{h.normShift}}\left(F\left(d, \mathord{\text{z.out}}\right)\right)\right)\left(t \circ F\left(c\right) \circ F\left(d\right).\mathord{\text{inverse}}\right)$ equals $\mu \cdot t$).

$$
\exists\, \mu,\quad \sum_{\mathord{\text{\_}} : \mathord{\text{h.MulKernel}}\left(d\right)} \mathord{\text{quotMean}}\left(\mathord{\text{L.toAddSubgroup}}, x \mapsto \mathord{\text{h.isAppellHumbert.poincareSeries}}\left(F\left(d, x\right), F\left(c, x\right)\right)\right) = \mu \land \left(\forall\, t,\quad t \in \mathord{\text{B.thetaSpace}}\left(\mathord{\text{h.multiplier}}\right) \Longrightarrow \left(\sum_{z : \mathord{\text{h.MulKernel}}\left(d\right)} \mathord{\text{h.normShift}}\left(F\left(d, \mathord{\text{z.out}}\right)\right)\right)\left(t \circ F\left(c\right) \circ F\left(d\right).\mathord{\text{inverse}}\right) = \mu \cdot t\right)
$$

**Lean declaration (line 63)**

```lean
lemma exists_sum_normShift_eq_smul : ∃ μ, ∑ _ : h.MulKernel d, quotMean L.toAddSubgroup (fun x ↦
  h.isAppellHumbert.poincareSeries (F d x) (F c x)) = μ ∧ ∀ t ∈ B.thetaSpace h.multiplier,
  (∑ z : h.MulKernel d, h.normShift (F d z.out)) (t ∘ F c ∘ (F d).inverse) = μ • t
```

## `hasShiftBound_one_of_ker`

> For B, L as in `IsHermitianAction`, let c, c̄ be non-zero, distinct, coprime, identity on L^∨/L;
> p prime, v(p) < 1, v(det c̄) = 1, B − A Riemann-positive. If cw, pⁿw ∈ L, every φ in
> `LatticeForm.sizes` for A has φ(y)² ≤ sup_x φ(x)φ(x + w).

**Lemma**

For any natural number $p$, $n$, parameter of type $\mathord{\text{p.Prime}}$ $\mathord{\text{pp}}$, parameter of type $\mathord{\text{IsPosRiemann}}\left(B + -A\right)$ $o$, assuming $c - d$ is nonzero and $v\left(p\right)$ is less than $1$ (denoted by $\mathord{\text{hv}}$) and $v\left(F\left(d\right).1.\mathord{\text{det}}\right)$ equals $1$ (denoted by $N$) and $F\left(c, w\right)$ belongs to $L$ (denoted by $b$), if $\mathord{\text{IsCoprime}}\left(c, d\right)$ holds and $p^{n} \cdot \mathord{\text{w.1}}$ belongs to $L$, then $\mathord{\text{A.HasShiftBound}}\left(v, w, 1\right)$ holds.

$$
\begin{gathered}
\forall\, \left[c - d\ne 0\right],\; p, n\in \mathbb{N},\; \mathord{\text{pp}} : \mathord{\text{p.Prime}},\; \mathord{\text{hv}} : v\left(p\right) < 1,\; N : v\left(F\left(d\right).1.\mathord{\text{det}}\right) = 1,\; o : \mathord{\text{IsPosRiemann}}\left(B + -A\right),\; b : F\left(c, w\right) \in L, \\
\mathord{\text{IsCoprime}}\left(c, d\right)\;\Longrightarrow \\
p^{n} \cdot \mathord{\text{w.1}} \in L\;\Longrightarrow \\
\mathord{\text{A.HasShiftBound}}\left(v, w, 1\right)
\end{gathered}
$$

**Lean declaration (line 90)**

```lean
lemma hasShiftBound_one_of_ker [NeZero (c - d)] {p n : ℕ} (pp : p.Prime) (hv : v p < 1) (N :
  v (F d).1.det = 1) (o : IsPosRiemann (B + -A)) (b : F c w ∈ L) : IsCoprime c d → p ^ n • w.1 ∈ L →
  A.HasShiftBound v w 1
```

## `hasShiftBound_descent`

> Descent along c ≠ 0: assume `LatticeForm.HasShiftBound` with constant 1 in all degrees at all y
> with cy ∈ L, and c^*B − A Riemann-positive. Then constant D for B at cw gives constant
> D·v(#(c⁻¹L/L))⁻² for A at w.

**Lemma**

For any parameter of type $\forall\, A : \mathord{\text{LatticeForm}}\left(L\right),\;y,\quad F\left(c, \mathord{\text{y.1}}\right) \in L \Longrightarrow \mathord{\text{A.HasShiftBound}}\left(v, y, 1\right)$ $G$, parameter of type $\mathord{\text{IsPosRiemann}}\left(\mathord{\text{pullForm}}\left(F\left(c\right), B\right) + -A\right)$ $p$, parameter $D$, if $\mathord{\text{B.HasShiftBound}}\left(v, \mathord{\text{h.torsionAction}}\left(c, w\right), D\right)$ holds, then $\mathord{\text{A.HasShiftBound}}\left(v, w, D \cdot \left(v\left(\mathord{\text{Nat.card}}\left(\mathord{\text{h.MulKernel}}\left(c\right)\right)\right)^{-1}\right)^{2}\right)$ holds.

$$
\begin{gathered}
\forall\, G : \forall\, A : \mathord{\text{LatticeForm}}\left(L\right),\;y,\quad F\left(c, \mathord{\text{y.1}}\right) \in L \Longrightarrow \mathord{\text{A.HasShiftBound}}\left(v, y, 1\right),\; p : \mathord{\text{IsPosRiemann}}\left(\mathord{\text{pullForm}}\left(F\left(c\right), B\right) + -A\right),\; D, \\
\mathord{\text{B.HasShiftBound}}\left(v, \mathord{\text{h.torsionAction}}\left(c, w\right), D\right)\;\Longrightarrow \\
\mathord{\text{A.HasShiftBound}}\left(v, w, D \cdot \left(v\left(\mathord{\text{Nat.card}}\left(\mathord{\text{h.MulKernel}}\left(c\right)\right)\right)^{-1}\right)^{2}\right)
\end{gathered}
$$

**Lean declaration (line 142)**

```lean
lemma hasShiftBound_descent (G : ∀ (A : LatticeForm L) y, F c y.1 ∈ L → A.HasShiftBound v y 1) (p :
  IsPosRiemann (pullForm (F c) B + -A)) {D} : B.HasShiftBound v (h.torsionAction c w) D →
  A.HasShiftBound v w (D * (v (Nat.card (h.MulKernel c)))⁻¹ ^ 2)
```

## `eventually_hasShiftBound`

> Suppose there are non-zero c with c⁻¹ arbitrarily small on V such that
> `LatticeForm.HasShiftBound` holds with C = 1 in every degree for all y with cy ∈ L. Then each
> torsion point w satisfies `LatticeForm.HasShiftBound` in degree B for all large C.

**Lemma**

For any parameter $\mathord{\text{ᶠ}}$, $C$, $\mathord{\text{in}}$, $\mathord{\text{atTop}}$, $\mathord{\text{B.HasShiftBound}}\left(v, w, C\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{ᶠ}}, C, \mathord{\text{in}}, \mathord{\text{atTop}}, \\
\mathord{\text{B.HasShiftBound}}\left(v, w, C\right)
\end{gathered}
$$

**Lean declaration (line 179)**

```lean
lemma eventually_hasShiftBound : ∀ᶠ C in atTop, B.HasShiftBound v w C
```

## `hasMultiplicativeNorm_of_frequently`

> Contraction: under `IsHermitianAction`, if there are nonzero c in R with arbitrarily small
> inverse on V such that all y with cy in L satisfy `LatticeForm.HasShiftBound` with C = 1 in every
> degree, then sup norms of sizes are multiplicative.

**Lemma**

$\mathord{\text{HasMultiplicativeNorm}}\left(v, L\right)$ holds.

$$
\mathord{\text{HasMultiplicativeNorm}}\left(v, L\right)
$$

**Lean declaration (line 202)**

```lean
lemma hasMultiplicativeNorm_of_frequently : HasMultiplicativeNorm v L
```

## `_root_.hasMultiplicativeNorm_of_expanding`

> Good reduction: on a polarised torus V/L with adjoint action of an order, β + β̄ = 1, nL^∨ ⊆ L,
> p ∤ n, v(p) < 1, sup norms of sizes multiply if non-units c ∣ p^k coprime to c̄ with v(det c̄) = 1
> have arbitrarily small inverses on V.
> 
> Known result: Good reduction of unitary PEL abelian varieties, in analytic form (no toric
> degeneration).

This declaration is shown in the original Lean. Unsupported symbol in.

**Lean declaration (line 227)**

```lean
lemma _root_.hasMultiplicativeNorm_of_expanding [CharZero R] {n p : ℕ} (hn : ¬p ∣ n) (tor :
  ∀ a ∈ B.dualLattice, n • a ∈ L) (pp : p.Prime) (hv : v p < 1) (hc : ∃ᶠ d : V →L[ℂ] V in nhds 0,
  ∃ c k, (∀ x, F c (d x) = x) ∧ ¬IsUnit c ∧ IsCoprime c (star c) ∧ c ∣ p ^ k ∧
  v (F (star c)).det = 1) : HasMultiplicativeNorm v L := h.hasMultiplicativeNorm_of_frequently
  (hc.mono fun _ ⟨c, k, e, _, co, cp@⟨_, _⟩, _⟩ ↦ have : NeZero c := ⟨by aesop⟩
  ⟨c, ‹_›, e, fun A y _ ↦ by
  have ⟨i, hi, i0, P⟩ := ((Nat.frequently_modEq pp.ne_zero n).and_eventually
    (h.isAmpleType.eventually_isPosRiemann_smul_sub A)).exists
  have := (span {(n * i : R)}).finiteQuotientOfFreeOfNeBot (by aesop)
  have ⟨j + 1, _, e⟩ := ((((pp.coprime_iff_not_dvd.2 (pp.not_dvd_mul hn ((hi.dvd_iff dvd_rfl).1.mt
    hn))).cast.pow_left.mono cp dvd_rfl).map (Ideal.Quotient.mk (span {↑n * ↑i}))
    ).isUnit_of_dvd (by simp)).isOfFinOrder.exists_pow_eq_one
  obtain ⟨co, t, e⟩ := star_pow c _ ▸ co.pow (m := j + 1), mk_span_eq_iff_dvd_sub.1 e
  have := NeZero.mk (sub_ne_zero.2 (by simpa [*] using co.isUnit_of_dvd ·.dvd))
  exact (h.nsmul i0).hasShiftBound_one_of_ker rfl (fun a ha ↦ by simp [eq_add_of_sub_eq e,
    (by simpa using h.1 · _ (tor _ (mem_dualLattice_nsmul.1 ha)))]) pp hv (by simp [*]) P (by grind
    [map_mem]) co (map_natCast F _ ▸ (by grind [action_comm, map_mem] : F ↑(p ^ k) y ∈ L))⟩)
```

## Lean context

```lean
namespace IsHermitianAction

open MeasureTheory Complex NNReal Function Finset LinearMap Ideal Filter FiniteDimensional

variable {V R} [FinComplexSpace V] [CommRing R] [StarRing R] {L :
  Submodule ℤ V} {B F f} {β c d : R} (h :
  IsHermitianAction L B F β) {v} [NeZero c] [NeZero d] {A : LatticeForm L}

include h

attribute [local simp] funLeft canonicalMultiplier out_mem_iff_eq_zero thetaShift_apply mul_smul
  add_mem

variable [IsDomain R] [IsFullRankLattice L] [Module.Finite ℤ R]

variable {w : torsionPoints L} (hd : star c = d) (h1 : ∀ a ∈ B.dualLattice, F c a - a ∈ L ∧
  F d a - a ∈ L)

omit [NeZero d] [IsFullRankLattice L] in

include hd in lemma normShift_map_eq_map_star w f : h.normShift (F d w) (f ∘ F c ∘ (F d).inverse) =
    h.normShift (F c w) f ∘ F c ∘ (F d).inverse := by ext; simp [normalizedShift, riemannForm, h.4,
  action_comm, ← hd]

include hd h1

omit hd h1

variable (G : ∃ᶠ d : V →L[ℂ] V in nhds 0, ∃ c, ∃ _ : NeZero c, (∀ x, F c (d x) = x) ∧
  ∀ (A : LatticeForm L) y, F c y.1 ∈ L → A.HasShiftBound v y 1)

include G

omit G
```
