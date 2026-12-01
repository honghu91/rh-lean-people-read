# Mathematical notes on `PeriodMatrixBasis.lean`

Source file `src/Lib/PadicHodge/WachKisin/PeriodMatrixBasis.lean`

Declarations identified: 10.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
> Lib.PadicHodge.WachKisin.PeriodMatrixFrame).
> 
> This file: Kisin lattice of a period matrix is free and dense up to p-powers.

## `tau_ne_zero`

**Lemma**

$\mathord{\text{tau}}$ does not equal $0$.

$$
\mathord{\text{tau}} \ne 0
$$

**Lean declaration (line 16)**

```lean
@[simp] lemma tau_ne_zero : tau ≠ 0
```

## `lifting_the_exponent`

> Lifting the exponent. Let f: A_inf → R be a surjective ring map, v a non-unit dividing x −
> 1, with p·f(x − 1)·f(v) dividing f(x − 1)^p. For n ≠ 0, f(x^n − 1) divides p^{v_p(n)} f(x −
> 1).

**Lemma**

For any parameter $R$, parameter of type $\mathord{\text{Ainf}} \mathbin{\text{→+*}} R$ $f$, parameter of type $\mathord{\text{Surjective}}\left(f\right)$ $\mathord{\text{hf}}$, parameter $x$, $v$, parameter $n$, assuming $R$ is a commutative ring and it is not the case that $\mathord{\text{IsUnit}}\left(v\right)$ holds (denoted by $\mathord{\text{hv}}$) and $v$ divides $x - 1$ (denoted by $h$) and $p \cdot f\left(x - 1\right) \cdot f\left(v\right)$ divides $f\left(x - 1\right)^{p}$ (denoted by $H$) and $n$ does not equal $0$ (denoted by $\mathord{\text{hn}}$), $f\left(x^{n} - 1\right)$ divides $p^{\mathord{\text{padicValNat}}\left(p, n\right)} \cdot f\left(x - 1\right)$.

$$
\begin{gathered}
\forall\, R,\; \left[\mathord{\text{CommRing}}\left(R\right)\right],\; f : \mathord{\text{Ainf}} \mathbin{\text{→+*}} R,\; \mathord{\text{hf}} : \mathord{\text{Surjective}}\left(f\right),\; x, v,\; n,\; \mathord{\text{hv}} : \neg \mathord{\text{IsUnit}}\left(v\right),\; h : v \mid x - 1,\; H : p \cdot f\left(x - 1\right) \cdot f\left(v\right) \mid f\left(x - 1\right)^{p},\; \mathord{\text{hn}} : n \ne 0, \\
f\left(x^{n} - 1\right) \mid p^{\mathord{\text{padicValNat}}\left(p, n\right)} \cdot f\left(x - 1\right)
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma lifting_the_exponent {R} [CommRing R] {f : Ainf →+* R} (hf : Surjective f) x v {n}
    (hv : ¬IsUnit v) (h : v ∣ x - 1) (H : p * f (x - 1) * f v ∣ f (x - 1) ^ p) (hn : n ≠ 0) :
    f (x ^ n - 1) ∣ p ^ padicValNat p n * f (x - 1)
```

## `associated_E_mul_tau_mu`

**Lemma**

$\mathord{\text{Associated}}\left(\mathord{\text{c.E}} \cdot \mathord{\text{tau}}, \mathord{\text{mu}}\right)$ holds.

$$
\mathord{\text{Associated}}\left(\mathord{\text{c.E}} \cdot \mathord{\text{tau}}, \mathord{\text{mu}}\right)
$$

**Lean declaration (line 34)**

```lean
lemma associated_E_mul_tau_mu : Associated (c.E * tau) mu
```

## `associated_smul_E`

**Lemma**

For any parameter $g$, $\mathord{\text{Associated}}\left(\mathord{\text{c.E.1}}, \left(g : \mathord{\text{Gp}}\left(p\right)\right) \cdot \mathord{\text{c.E}}\right)$ holds.

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{Associated}}\left(\mathord{\text{c.E.1}}, \left(g : \mathord{\text{Gp}}\left(p\right)\right) \cdot \mathord{\text{c.E}}\right)
\end{gathered}
$$

**Lean declaration (line 37)**

```lean
lemma associated_smul_E g : Associated c.E.1 ((g : Gp p) • c.E)
```

## `exists_tau_mul_E_eq_mul_epsTilt_pow_sub`

**Lemma**

For any parameter $n$, assuming $n$ does not equal $0$ (denoted by $\mathord{\text{hn}}$), There exists parameter $\alpha$, $\beta$ such that $\mathord{\text{tau}} \cdot \mathord{\text{c.E}} \cdot \left(p^{\mathord{\text{padicValNat}}\left(p, n\right)} + \beta \cdot \mathord{\text{c.z}}\right)$ equals $\alpha \cdot \left(\mathord{\text{.teichmuller}}\left(p, \mathord{\text{epsTilt}}\right)^{n} - 1\right)$.

$$
\begin{gathered}
\forall\, n,\; \mathord{\text{hn}} : n \ne 0, \\
\exists\, \alpha, \beta,\quad \mathord{\text{tau}} \cdot \mathord{\text{c.E}} \cdot \left(p^{\mathord{\text{padicValNat}}\left(p, n\right)} + \beta \cdot \mathord{\text{c.z}}\right) = \alpha \cdot \left(\mathord{\text{.teichmuller}}\left(p, \mathord{\text{epsTilt}}\right)^{n} - 1\right)
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
lemma exists_tau_mul_E_eq_mul_epsTilt_pow_sub {n} (hn : n ≠ 0) : ∃ α β, tau * c.E * (p ^ padicValNat
  p n + β * c.z) = α * (.teichmuller p epsTilt ^ n - 1)
```

## `IsPeriodMatrix`

> U over B^+ is a period matrix: UW = (Eτ)^h for some W; φU = vUF, F over S_B invertible over
> B^+; each g fixing Λ and θ(z) has ρ over A_inf with ρ·gU = U; E^h ∣ Uy implies E^h ∣ U·f̂(y)
> (`Lift.Chart.extendToBPlus`).

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 51)**

```lean
structure IsPeriodMatrix where
  exists_inv : ∃ W, U * W = (c.E * tau) ^ h • 1
  exists_frob : ∃ F F', (∀ i j, F i j ∈ c.bicommutant) ∧ F' * F = 1 ∧ U.map frobEnd = v • (U * F)
  exists_gal g : c.FixesThetaZ g → ∃ ρ, .map ρ ainfToBPlus * g • U = U
  hat_stable f y : (∃ w, U *ᵥ y = c.E.1 ^ h • w) → ∃ w, U *ᵥ c.extendToBPlus f ∘ y = c.E.1 ^ h • w
```

## `E_ne_zero`

**Lemma**

$\mathord{\text{c.E.1}}$ does not equal $0$.

$$
\mathord{\text{c.E.1}} \ne 0
$$

**Lean declaration (line 57)**

```lean
lemma E_ne_zero : c.E.1 ≠ 0
```

## `exists_p_pow_mul_mem_amaxImage`

**Lemma**

For any parameter $e$, assuming $e$ divides $\mathord{\text{mu}}$ (denoted by $\mathord{\text{he}}$), There exists parameter $k$ such that For any parameter $y$, $w$, if $U \cdot \mathord{\text{ᵥ}}\left(y\right)$ equals $e^{h} \cdot w$ and (For any parameter $i$, $y\left(i\right)$ belongs to $\mathord{\text{amaxImage}}$), then For any parameter $i$, $p^{k} \cdot w\left(i\right)$ belongs to $\mathord{\text{amaxImage}}$.

$$
\begin{gathered}
\forall\, e,\; \mathord{\text{he}} : e \mid \mathord{\text{mu}}, \\
\exists\, k,\quad \forall\, y, w,\quad U \cdot \mathord{\text{ᵥ}}\left(y\right) = e^{h} \cdot w \Longrightarrow \left(\forall\, i,\quad y\left(i\right) \in \mathord{\text{amaxImage}}\right) \Longrightarrow \left(\forall\, i,\quad p^{k} \cdot w\left(i\right) \in \mathord{\text{amaxImage}}\right)
\end{gathered}
$$

**Lean declaration (line 63)**

```lean
lemma exists_p_pow_mul_mem_amaxImage {e} (he : e ∣ mu) : ∃ k, ∀ {y w}, U *ᵥ y = e ^ h • w →
  (∀ i, y i ∈ amaxImage) → ∀ i, p ^ k * w i ∈ amaxImage
```

## `mulVec_injective`

**Lemma**

$\mathord{\text{Injective}}\left(\mathord{\text{U.mulVec}}\right)$ holds.

$$
\mathord{\text{Injective}}\left(\mathord{\text{U.mulVec}}\right)
$$

**Lean declaration (line 75)**

```lean
lemma mulVec_injective : Injective U.mulVec
```

## `exists_basis`

> For a period matrix U there are Q over A_inf with det Q ≠ 0 and Z over S_B with UZ = E^h Q,
> such that Uy = E^h x, y over S_B, gives x in QS^d, and for any y over B^+, δ ∣ lQ and p ∤ δ
> give δ ∣ l·x.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 81)**

```lean
lemma exists_basis : ∃ Q Z, Q.det ≠ 0 ∧ (∀ i j, Z i j ∈ c.bicommutant) ∧ U * Z =
  c.E.1 ^ h • Q.map ainfToBPlus ∧ (∀ x y, (∀ i, y i ∈ c.bicommutant) → U *ᵥ y =
  c.E.1 ^ h • ainfToBPlus ∘ x → ∃ s : d → c.S, Q *ᵥ (↑) ∘ s = x) ∧
  ∀ x y, U *ᵥ y = c.E.1 ^ h • ainfToBPlus ∘ x → ∀ δ l g, ¬↑p ∣ δ → l ᵥ* Q = δ • g → δ ∣ l ⬝ᵥ x := by
  obtain ⟨⟨⟨W, e'⟩, ⟨F, F', _, o, eF⟩, -, R⟩, K, μ, u, hu, eu⟩ :=
    hU, hU.mulVec_injective, c.associated_E_mul_tau_mu.dvd, c.exists_bicommutant_mul_p_eq_one
  obtain ⟨⟨n, hn⟩, ⟨k, hk⟩, ⟨ε, hε⟩, J, ψ, Ψ⟩ := exists_p_pow_mul_mem_amaxImage W h μ,
    exists_p_pow_mul_mem_amaxImage U h
    (dvd_of_mul_right_dvd μ), c.associated_E_xi.dvd, frobEnd_bijective.imp_right Classical.skolem.1
  simp [ext_iff_mulVec, ← mulVec_mulVec, -funext_iff, -mul_pow] at e'
  let g := c.E.1 ^ h • (Algebra.linearMap Ainf BPlus).compLeft d
  have V := @exists_Ainf_eq_of_contraction p _ {a | ∃ x y w f i, U *ᵥ y = g x ∧
    U *ᵥ c.extendToBPlus f ∘ y = c.E.1 ^ h • w ∧ p ^ k * (p ^ n • w) i = a} h (ε ^ h * v⁻¹) ?_ ?_
  any_goals rintro _ ⟨x, y, w, f, i, hy, hw, rfl⟩
  let P := (mulVecBilin ℕ _ U ∘ₗ c.bicommutant.val.toLinearMap.compLeft d).range.comap
    (g.restrictScalars _)
  choose y (ey : ∀ j, U *ᵥ (↑) ∘ y j = _) using P.coe_mem
  have ⟨⟨_, b⟩, _⟩ := free_finite_of_rank_le rfl (isHausdorff_of_injective_pi c.maxIdeal P.subtype)
    (fun ⟨x, y, k⟩ _ e ↦ (pi_dvd_iff.2 (prime_p.2.2 _ _ ⟨_, congr($e.1 ·)⟩ |>.resolve_left
    c.not_p_dvd_z)).rec (by rintro w rfl; exists ⟨w, (⟨_, hu⟩ * y ·), by
      simpa [g, ← mul_assoc, eu, ← mulVec_smul] using! congr(u • $k)⟩)) (card d) ?L
  choose q hq using (Cardinal.mk_fintype d ▸ b.mk_eq_rank''.trans_le
    ?L).some.2.surjective_comp_right b
  let N := h.succ + k + n
  refine ⟨_ᵀ, _, mt exists_vecMul_eq_zero_iff.2 fun ⟨l, o, _⟩ ↦ o (dotProduct_eq_zero _ fun x ↦ by
    simpa using c.eq_zero_of_z_pow_dvd (map_pow ainfToBPlus _ · ▸ map_dvd ainfToBPlus
      (?Y (tau ^ h • x) (W *ᵥ ainfToBPlus ∘ x) (by simp [e', smul_def]) _ l 0 (c.not_p_dvd_z ∘
      prime_p.dvd_of_dvd_pow) (by simp [*])) :)), by simp, ext_col (ey <| q ·), ?X, ?Y⟩
  exact fun x y o k ↦ ((Submodule.mem_span_range_iff_exists_fun _).1 (Submodule.span_mono
    (Set.range_comp_subset_range ..) (hq ▸ b.mem_span ⟨x, (⟨_, o ·⟩), k⟩))).imp
    (by simp [mulVec_eq_sum, Subtype.ext_iff]; tauto)
  refine fun x y e δ l g o a ↦ N.rec (by simp) (fun _ ↦ (Or.rec o.elim · ∘
    prime_p.left_dvd_or_dvd_right_of_dvd_mul ∘ by simp [pow_succ'])) (dvd_of_approx
    (y := l ⬝ᵥ p ^ N • x) prime_p.2.1 prime_xi.2.1 o fun m ↦ ?_)
  choose _ r using (R · _ ⟨_, e⟩)
  choose z _ using (V _ ⟨_, _, _, ·, ·, e, r _, rfl⟩)
  choose s hs using fun f ↦ (?X (z f) (p ^ N • c.extendToBPlus f ∘ y) · (by simp [*, N]))
  choose G w hw ew using (Filter.eventually_all.2 (y · |> c.eventually_approx_sum_extendedCoord <|
    m + k)).exists
  use g ⬝ᵥ ∑ l ∈ G, c.adicBasis.b l • (↑) ∘ s _ fun _ ↦
    nsmul_mem (c.extendedCoord_mem_bicommutant l _) _
  rw [← smul_eq_mul, ← smul_dotProduct, ← a, ← dotProduct_mulVec, ← dotProduct_sub]
  refine Submodule.sum_smul_mem _ _ fun i _ ↦ mem_span_pow_of_p_pow_dvd ((@hk (p ^ N • u ^ (m + k) •
    (y - ∑ l ∈ G, c.adicBasis.b l • c.extendedCoord l ∘ y)) (u ^ (m + k) • ainfToBPlus ∘ _) ?_
    (fun j ↦ nsmul_mem (by simp [*, ← mul_assoc, ← mul_pow, -pow_add]) _) i).imp fun z e ↦
    injective_Amax_BPlus (by simpa [← pow_add, -Pi.sub_apply, ← mul_assoc, ← mul_pow, eu,
    (mul_comm _ u)] using! congr(p ^ m * $e).symm))
  simp [*, N, G.mul_sum, G.smul_sum, smul_comm (_ ^ h), ← smul_def]
  exact rank_le fun b li ↦ have I {a : b → Ainf} : ∑ j, a j • (·.1) ∘ y j = 0 ↔ ∑ j, a j • j.1.1
    = 0 := (K.eq_iff.iff (g.map_eq_zero_iff fun _ _ ↦ by simp [g, smul_def])).1 (by simp [*])
    by simpa using (linearIndependent_iff.2 fun a ↦ (fun e j ↦ c.adicBasis.eq_zero_of_coord fun i ↦
      linearIndependent_iff.1 li _ (Subtype.ext (by simpa using! I.1 (by
      simpa [smul_def, mul_comm] using congr(c.extendedCoord i ∘ $e)))) j) ∘ I.2).cardinal_le_rank
  apply hk (by rw [smul_comm, ← hw, ← mulVec_smul]) (by simpa [map_p_pow_mul] using
    (c.extendToBPlus_mem_amaxImage f _ <| hn (K (by rw [e', mulVec_smul])) (by aesop) ·))
  have H {r w} (e : U *ᵥ w = r • ainfToBPlus ∘ ψ ∘ (v • c.E.1 ^ h • x)) : F *ᵥ _ =
    frobEnd (ainfToBPlus r) • y := K (by
    simpa [@smul_def _ BPlus, *, g, -e, map_mulVec, mul_left_comm] using congr(frobEnd ∘ $e))
  choose y' ha using (pow_dvd_of_map (map_mul frobEnd _) (by simp [↓mu_ne_zero]) (fun _ ⟨_, _⟩ ↦
    dvd_of_thetaBPlus_frobEnd_eq_zero _ tau_dvd_of_theta_frobEnd (by simp [*]))
    ⟨_, by simpa [o, mul_left_comm] using congr((F' *ᵥ $(H (e' _))) ·)⟩)
  refine match R ⟨⟨ψ ∘ f ∘ frobEnd, by simp [← J.eq_iff, *]⟩, fun s _ ↦ J (by
    simpa [smul_def, Ψ] using! f.2 (c.φ s) _)⟩ y' ⟨_, ?Z⟩, H ?Z with | ⟨w', hw'⟩, Y => ⟨_,
    ⟨_, _, _, _, i, ?Z, hw', rfl⟩, (?_ : _ → _) congr(frobEnd ($hw' i))⟩
  simpa [e', smul_def, mul_left_comm] using congr(U *ᵥ $((funext ha : _ = (_ : BPlus) • y'))).symm
  erw [map_mulVec, comp_def, funext fun _ ↦ show frobEnd _ = c.extendToBPlus f (frobEnd _) from
    sub_eq_zero.1 (eq_zero_of_ainfToBPlus (.mk' (_ ∘ _ - _ ∘ _) (by simp [sub_add_sub_comm])) (fun _
    _ ↦ by apply_rules [sub_mem, extendToBPlus_mem_amaxImage, smul_mem_amaxImage]) (by simp [*])),
    eF, smul_mulVec, ← mulVec_mulVec, show F *ᵥ _ = (_ : BPlus) • c.extendToBPlus f ∘ y by
    simpa [mulVec, dotProduct, *, -Y, pow_mem (c.frobEnd_mem_bicommutant _), -frobEnd_algebraMap]
      using congr(c.extendToBPlus f ∘ $Y)]
  exact (by simp [← by simpa [smul_def _ (w' _), map_eq_zero_iff _ J, hw,
    ← Algebra.mul_smul_comm] using ·, smul_smul, hε, mul_comm _ ε])
```

## Lean context

```lean
attribute [-instance] Subalgebra.moduleLeft

namespace Lift

open Ainf BPlus Fintype RingHom Function Algebra Matrix Amax Fact Ideal

variable {p} [ThePrime p] {d : Type} (c : Chart) [Fintype d] (U : Matrix d d BPlus) (h : ℕ) (v :
  Ainfˣ)

namespace Chart

attribute [local simp] mul_assoc mul_pow funext_iff pow_add mulVec_sum smul_sub

attribute [local simp↓] mulVec_smul E_ne_zero dotProduct_smul extendToBPlus_ainfToBPlus
  extendToBPlus_mul mulVec_sub Units.smul_def

variable {c U h v} (hU : c.IsPeriodMatrix U h v)

include hU

namespace IsPeriodMatrix
```
