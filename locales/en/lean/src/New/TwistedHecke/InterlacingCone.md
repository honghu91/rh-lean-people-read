# Mathematical notes on `InterlacingCone.lean`

Source file `src/New/TwistedHecke/InterlacingCone.lean`

Declarations identified: 7.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Dimension bounds mod p from flags and a cone volume (see New.TwistedHecke.Counting).
> 
> This file: Cyclic interlacing cone volume as a signed sum over permutations, via determinant of
> indicators. The cyclic interlacing cone fills the share of one flag in volume.

## `permStep`

> For permutations σ_j, the linear map ν ↦ β with β(b,j) = ±(P·ν(b,j+1) − ν(σ_j b, j)), the
> sign being + if v j is true and − otherwise.

**Definition**

Given parameter of type $T \to \mathord{\text{Perm}}\left(\mathord{\text{Fin}}\left(k\right)\right)$ $\sigma$, define $\mathord{\text{permStep}}\left(\sigma\right)$ as $\mathord{\text{.pi}}\left(x \mapsto \mathord{\text{ite}}\left(v\left(\mathord{\text{x.2}}\right), \left(1 : \mathbb{R}\right), -1\right) \cdot \left(P \cdot \mathord{\text{.proj}}\left(\left(\mathord{\text{x.1}}, \mathord{\text{x.2}} + 1\right)\right) - \mathord{\text{.proj}}\left(\left(\sigma\left(\mathord{\text{x.2}}, \mathord{\text{x.1}}\right), \mathord{\text{x.2}}\right)\right)\right)\right)$ with values of type $\mathord{\text{Module.End}}\left(\mathbb{R}, \mathord{\text{Fin}}\left(k\right) \times T \to \mathbb{R}\right)$.

$$
\mathord{\text{permStep}}\left(\sigma\right) = \mathord{\text{.pi}}\left(x \mapsto \mathord{\text{ite}}\left(v\left(\mathord{\text{x.2}}\right), \left(1 : \mathbb{R}\right), -1\right) \cdot \left(P \cdot \mathord{\text{.proj}}\left(\left(\mathord{\text{x.1}}, \mathord{\text{x.2}} + 1\right)\right) - \mathord{\text{.proj}}\left(\left(\sigma\left(\mathord{\text{x.2}}, \mathord{\text{x.1}}\right), \mathord{\text{x.2}}\right)\right)\right)\right)
$$

**Lean declaration (line 14)**

```lean
@[simps!] def permStep (σ : T → Perm (Fin k)) : Module.End ℝ (Fin k × T → ℝ) := .pi fun x ↦
  ite (v x.2) (1 : ℝ) (-1) • (P • .proj (x.1, x.2 + 1) - .proj (σ x.2 x.1, x.2))
```

## `slab`

> The set Σ of real vectors β ≥ 0 with ∑_b β(b,j) in [D_j − 1, D_j] for every j.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 18)**

```lean
def slab (D : T → ℝ) := {β : Fin k' × T → ℝ | 0 ≤ β ∧ ∀ j, ∑ b, β (b, j) ∈ Icc (D j - 1) (D j)}
```

## `pieriCone`

> The cone of ν such that, for all j and b: P·ν(b+1,j+1) ≤ ν(b,j) if v j is true, and ν(b+1,j)
> ≤ P·ν(b,j+1) otherwise.

**Definition**

define $\mathord{\text{pieriCone}}$ as $\left\{ \nu \;\middle|\; \forall\, j,\;b, b' : \mathord{\text{Fin}}\left(k\right),\quad \mathord{\text{b.1}} + 1 = b' \Longrightarrow \mathord{\text{permStep}}\left(v, P, 1, \nu, \left(\mathord{\text{ite}}\left(v\left(j\right), b', b\right), j\right)\right) \le \nu\left(\left(b, j\right)\right) - \nu\left(\left(b', j\right)\right) \right\}$.

$$
\mathord{\text{pieriCone}} = \left\{ \nu \;\middle|\; \forall\, j,\;b, b' : \mathord{\text{Fin}}\left(k\right),\quad \mathord{\text{b.1}} + 1 = b' \Longrightarrow \mathord{\text{permStep}}\left(v, P, 1, \nu, \left(\mathord{\text{ite}}\left(v\left(j\right), b', b\right), j\right)\right) \le \nu\left(\left(b, j\right)\right) - \nu\left(\left(b', j\right)\right) \right\}
$$

**Lean declaration (line 22)**

```lean
def pieriCone := {ν | ∀ j (b b' : Fin k), b.1 + 1 = b' → permStep v P 1 ν (ite (v j) b' b, j) ≤
  ν (b, j) - ν (b', j)}
```

## `det_interlacing_indicator`

> For weakly decreasing x, y in ℝ^k, the matrix with (b,c) entry 1 if y_c < x_b and 0
> otherwise has determinant 1 if x₁ > y₁ ≥ x₂ > y₂ ≥ ⋯ ≥ x_k > y_k, and 0 otherwise.

**Lemma**

For any parameter of type $\mathord{\text{Fin}}\left(k\right) \to \mathbb{R}$ $x$, $y$, parameter of type $\mathord{\text{Antitone}}\left(x\right)$ $\mathord{\text{hx}}$, parameter of type $\mathord{\text{Antitone}}\left(y\right)$ $\mathord{\text{hy}}$, $\mathord{\text{det}}\left(\mathord{\text{of}}\left(b, c \mapsto \mathord{\text{ite}}\left(y\left(c\right) < x\left(b\right), \left(1 : \mathbb{R}\right), 0\right)\right)\right)$ equals $\mathord{\text{ite}}\left(\left(\forall\, b,\quad y\left(b\right) < x\left(b\right)\right) \land \left(\forall\, b, c,\quad \mathord{\text{b.1}} + 1 = \mathord{\text{c.1}} \Longrightarrow x\left(c\right) \le y\left(b\right)\right), 1, 0\right)$.

$$
\begin{gathered}
\forall\, x, y : \mathord{\text{Fin}}\left(k\right) \to \mathbb{R},\; \mathord{\text{hx}} : \mathord{\text{Antitone}}\left(x\right),\; \mathord{\text{hy}} : \mathord{\text{Antitone}}\left(y\right), \\
\mathord{\text{det}}\left(\mathord{\text{of}}\left(b, c \mapsto \mathord{\text{ite}}\left(y\left(c\right) < x\left(b\right), \left(1 : \mathbb{R}\right), 0\right)\right)\right) = \mathord{\text{ite}}\left(\left(\forall\, b,\quad y\left(b\right) < x\left(b\right)\right) \land \left(\forall\, b, c,\quad \mathord{\text{b.1}} + 1 = \mathord{\text{c.1}} \Longrightarrow x\left(c\right) \le y\left(b\right)\right), 1, 0\right)
\end{gathered}
$$

**Lean declaration (line 27)**

```lean
lemma det_interlacing_indicator {x y : Fin k → ℝ} (hx : Antitone x) (hy : Antitone y) :
  det (of fun b c ↦ ite
  (y c < x b) (1 : ℝ) 0) = ite ((∀ b, y b < x b) ∧ ∀ b c, b.1 + 1 = c.1 → x c ≤ y b) 1 0
```

## `isBounded_inter_slab`

> For a finite set of letters, `slab` k D is bounded.

**Lemma**

For any parameter of type $T \to \mathbb{R}$ $D$, parameter $Y$, assuming $T$ is a finite type, $\mathord{\text{Bornology.IsBounded}}\left(Y \cap \mathord{\text{slab}}\left(k, D\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Fintype}}\left(T\right)\right],\; D : T \to \mathbb{R},\; Y, \\
\mathord{\text{Bornology.IsBounded}}\left(Y \cap \mathord{\text{slab}}\left(k, D\right)\right)
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
lemma isBounded_inter_slab [Fintype T] (D : T → ℝ) Y :
    Bornology.IsBounded (Y ∩ slab k D)
```

## `volume_inter_slab_eq_signed_sum`

> Let P > 1, q = P^{m+1}, and `permStep` v P 1 ν ∈ Ω exactly when ν ∈ `pieriCone` v P. Then
> vol(Ω ∩ Σ) = (q − 1)^k/k! · ∑_{τ∈S_k} sgn(τ)/|det(q − A_τ)| · vol(Σ), with Σ = `slab` k
> D and A_τ the permutation matrix.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 47)**

```lean
lemma volume_inter_slab_eq_signed_sum {v : Fin (m + 1) → _} (hP : 1 < P) D {Ω : Set _} (hΩ : ∀ ν,
  permStep v P 1 ν ∈ Ω ↔ ν ∈ pieriCone v P) : let Δ τ := |(1 - (P ^ (m + 1))⁻¹ • funLeft ℝ ℝ τ).det|
  volume.real (Ω ∩ slab k D) =
          Δ id / k.factorial * (∑ τ : Perm (Fin k), τ.sign / Δ τ) * volume.real (slab k D) := by
  let S σ (τ : _ → Perm (Fin k)) (Y : Set _) := {ν | let β := permStep v P σ (ν ∘ prodCongrLeft τ)
    (∀ j, ∑ b, permStep v P 1 ν (b, j) ∈ Icc (D j - 1) (D j)) ∧ (∀ j b, 0 < β (b, j)) ∧ β ∈ Y}
  -- the map of `σ` is injective, as `P > 1`
  have z σ : (@permStep k _ _ _ v P σ).det ≠ 0 := (bot_lt_ker_of_det_eq_zero · |>.not_ge fun ν h ↦
    norm_le_zero_iff.1 (by nlinarith [(funext fun x ↦ by simpa [ite_eq_iff'] using (mul_eq_zero.1
    congr($h (_, _ - 1))) : P • ν = ν ∘ _) ▸ pi_norm_comp_le .., norm_smul P ν, P.le_norm_self]))
  -- change of variables; the walls `β x = 0` are null sets
  have V σ τ Y : volume (S σ τ Y) = .ofReal |(permStep v P σ * (Perm.permMatrix ℝ
    (prodCongrLeft τ)).toLin').det⁻¹| * volume (Y ∩ slab k D) := by
    erw [← measure_inter_conull (ae_all_iff.2 (Measure.ae_eval_ne _ · 0)) (s := Y ∩ _), ←
      Measure.addHaar_preimage_linearMap _ (by simp [z])]
    congr with ν
    simp [S, slab, -Perm.coe_one, ← mul_sum, ← Perm.mul_apply, Pi.le_def, -Perm.coe_mul,
      fun e j ↦ Equiv.sum_comp e (ν ⟨·, j⟩), permMatrix_mulVec, ↓permStep_apply]
    grind
  let B : (_ → ℝ) →ₗ[ℝ] Fin k × Fin m.succ → ℝ := LinearMap.pi fun x ↦ P⁻¹ ^ x.2.1.succ • proj x.1
  have ⟨c, hc⟩ : ∃ c, ∀ σ, (@permStep k _ _ _ v P σ).det = c * (1 - (P ^ (m + 1))⁻¹ • funLeft ℝ ℝ
      (List.ofFn σ).prod).det := ⟨_, fun σ ↦ by
    let G := (Perm.permMatrix ℝ (prodCongrLeft (partialProd σ ∘ castSucc))).toLin'
    let A := funLeft ℝ ℝ ((last _).partialProd σ ·, last m)
    rw [show _ • _ = A ∘ₗ B by ext; simp +zetaDelta [partialProd, List.take_of_length_le]]
    simpa [← det_toMatrix' (_ - _), toMatrix'_comp, det_one_sub_mul_comm B.toMatrix', field, G]
      using congr(($(show permStep v P σ * G = (permStep v 1 1 - permStep v 0 1) * G * (P • 1 -
      .pi fun x ↦ x.2.cases 0 (proj ⟨x.1, ·.castSucc⟩)) * (1 - B ∘ₗ A) by
      ext x ⟨b, j⟩
      cases j using lastCases <;>
      simp +zetaDelta [← succ_last, partialProd_succ, permMatrix_mulVec] <;> grind)).det)⟩
  have e ν : ∑ τ, (S 1 τ Ω).indicator (fun _ ↦ 1) ν =
      ∑ σ, (S σ 1 univ).indicator (fun _ ↦ ((List.ofFn σ).prod.sign : ℝ)) ν := ?_
  · simpa [↓integral_finsetSum, integrable_indicator_iff, fun σ ↦
      (by simp [S, hΩ, pieriCone, -permStep_apply]; use ?_ <;> fun_prop :
      MeasurableSet (S σ 1 univ) ∧ MeasurableSet (S 1 σ Ω)), ↓(V ..).trans_lt (mul_lt_top coe_lt_top
      (isBounded_inter_slab ..).measure_lt_top), -enorm_mul, Measure.real, hc, field, card_perm,
      ↓← ((prodCongrLeft fun g : Fin m → _ ↦ .mulRight (List.ofFn g).prod⁻¹).trans
        (consEquiv fun _ ↦ Perm
      (Fin k))).sum_comp, sum_prod_type_right, ← sum_mul, div_eq_inv_mul, abs_unit_intCast, V, by
      simpa [hc] using z 1, mul_right_comm _ _ (Int.cast _), Nat.cast_comm] using congr(∫ ν, $(e ν))
  -- the product of the determinants, expanded, and read after sorting
  let τ j := sort (-ν ⟨·, j⟩)
  have anti j := (monotone_sort (-ν ⟨·, j⟩)).neg
  simp_rw [indicator, S, hΩ, pieriCone, mem_ofPred, ite_and (∀ j, _ ∈ _), sum_ite_irrel,
    ← forall_and]
  rw [sum_eq_single τ fun σ ne ↦ ite_eq_right fun h ↦ ne (funext fun j ↦ eq_sort_iff'.2
    ((strictMono_iff_forall_covBy _).2 fun _ _ e ↦ .left _ _ (by
    simpa using (h ..).1.trans_le ((h ..).2 _ e.coe_fin.succ_eq)))), eq_comm]
  congr
  trans ∏ j, ((of fun b' b : Fin k ↦ ite (0 < permStep v P (fun _ ↦ .swap b b') ν (b, j)) 1
    0).reindex (τ j).symm (τ (j + 1)).symm).det
  · simp [↓det_reindex, ← Int.cast_prod, ← Units.coe_prod, det_apply', map_list_prod,
      prod_ofFn, -List.ofFn_succ, (AddGroup.addRight_bijective 1).prod_comp (Perm.sign <| τ ·),
      prod_univ_sum, Fintype.prod_ite_zero, -Units.val_mul]
  convert Fintype.prod_boole with j
  have a := (anti (j + 1)).const_mul (by bound : 0 ≤ P)
  by_cases v j <;> [convert (det_transpose _).trans (det_interlacing_indicator a (anti j)); convert
    det_interlacing_indicator (anti j) a using 2] <;> simp [← ext_iff, τ, *, forall_and, sub_add]
  infer_instance
```

## `prod_mul_volume_inter_slab`

> Let P > 1, q = P^N, and let Ω be a set such that `permStep` v P 1 ν lies in Ω exactly when ν
> lies in `pieriCone` v P. Then ∏_{l=1}^{k} (q^l − 1)/(q − 1) · vol(Ω ∩ Σ) = vol(Σ), for Σ =
> `slab` k D.

**Lemma**

For any parameter $N$, parameter $v$, $P$, parameter of type $\mathord{\text{ZMod}}\left(N\right) \to \mathbb{R}$ $D$, parameter $\Omega$, assuming $N$ is nonzero and $1$ is less than $P$ (denoted by $\mathord{\text{hP}}$) and For any parameter $\nu$, $\mathord{\text{permStep}}\left(v, P, 1, \nu\right)$ belongs to $\Omega$ if and only if $\nu$ belongs to $\mathord{\text{pieriCone}}\left(v, P\right)$ (denoted by $\mathord{\text{hΩ}}$), $\left(\prod_{l : \mathord{\text{Fin}}\left(k\right)} \frac{\left(P^{N}\right)^{\mathord{\text{l.1}} + 1} - 1}{P^{N} - 1}\right) \cdot \mathord{\text{volume.real}}\left(\Omega \cap \mathord{\text{slab}}\left(k, D\right)\right)$ equals $\mathord{\text{volume.real}}\left(\mathord{\text{slab}}\left(k, D\right)\right)$.

$$
\begin{gathered}
\forall\, N,\; \left[N\ne 0\right],\; v, P,\; \mathord{\text{hP}} : 1 < P,\; D : \mathord{\text{ZMod}}\left(N\right) \to \mathbb{R},\; \Omega,\; \mathord{\text{hΩ}} : \forall\, \nu,\quad \mathord{\text{permStep}}\left(v, P, 1, \nu\right) \in \Omega \iff \nu \in \mathord{\text{pieriCone}}\left(v, P\right), \\
\left(\prod_{l : \mathord{\text{Fin}}\left(k\right)} \frac{\left(P^{N}\right)^{\mathord{\text{l.1}} + 1} - 1}{P^{N} - 1}\right) \cdot \mathord{\text{volume.real}}\left(\Omega \cap \mathord{\text{slab}}\left(k, D\right)\right) = \mathord{\text{volume.real}}\left(\mathord{\text{slab}}\left(k, D\right)\right)
\end{gathered}
$$

**Lean declaration (line 111)**

```lean
lemma prod_mul_volume_inter_slab {N} [NeZero N] {v P} (hP : 1 < P) (D : ZMod N → ℝ) {Ω} (hΩ : ∀ ν,
  permStep v P 1 ν ∈ Ω ↔ ν ∈ pieriCone v P) : (∏ l : Fin k, ((P ^ N) ^ (l.1 + 1) - 1) /
  (P ^ N - 1)) * volume.real (Ω ∩ slab k D) = volume.real (slab k D)
```

## Lean context

```lean
open Fin Finset Set ENNReal Equiv Fintype LinearMap Matrix MeasureTheory Tuple

variable {k m : ℕ} {T : Type} [Add T] [One T] (v : T → Bool) (P : ℝ) (k' : ℕ)

omit [Add T] [One T] in
```
