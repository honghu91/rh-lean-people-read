# Mathematical notes on `CrystallineLimit.lean`

Source file `src/Lib/PadicHodge/Comparison/CrystallineLimit.lean`

Declarations identified: 10.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Dwork's trick, as an integral crystalline comparison with a uniform denominator. The statement
> here is integral over A_max. It uses one multiplier, invertible in B_max, that depends only on the
> field and the range of weights, and not on the lattice or its rank. Source: M. Kisin, Crystalline
> representations and F-crystals, Progr. Math. 253 (2006), Lemma 1.2.6; M. Kisin, Potentially
> semi-stable deformation rings, JAMS 21 (2008), Lemma 2.2; B. Bhatt, P. Scholze, Prismatic F-crystals
> and crystalline Galois representations (2023), proofs of Prop. 5.3 and Thm 7.9.
> 
> Part of: Limits of crystalline representations with bounded weights are crystalline (known result;
> see Lib.PadicHodge.Limit.LocalLimit).
> 
> This file: Dwork's trick: after Frobenius the frame is constant basis times unit over A_max. Uniform
> denominator for the integral crystalline comparison over A_max, independent of rank. Limit of
> crystalline representations of bounded weights is crystalline (Liu), group-ring form.

## `tau_mul_z_pow_dvd`

**Lemma**

For any parameter $n$, $h$, $a$, assuming $\mathord{\text{ainfToBPlus}}\left(\mathord{\text{tau}} \cdot \mathord{\text{c.z}}^{n}\right)$ divides $\mathord{\text{ainfToBPlus}}\left(\mathord{\text{c.E}}^{h} \cdot a\right)$ (denoted by $H$), $\mathord{\text{tau}} \cdot \mathord{\text{c.z}}^{n}$ divides $a$.

$$
\begin{gathered}
\forall\, n, h, a,\; H : \mathord{\text{ainfToBPlus}}\left(\mathord{\text{tau}} \cdot \mathord{\text{c.z}}^{n}\right) \mid \mathord{\text{ainfToBPlus}}\left(\mathord{\text{c.E}}^{h} \cdot a\right), \\
\mathord{\text{tau}} \cdot \mathord{\text{c.z}}^{n} \mid a
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
lemma tau_mul_z_pow_dvd {n h a} (H : ainfToBPlus (tau * c.z ^ n) ∣ ainfToBPlus (c.E ^ h * a)) :
  tau * c.z ^ n ∣ a
```

## `frobEnd_pow_ainfToBPlus`

**Lemma**

For any parameter $l$, $s$, $\left(\mathord{\text{frobEnd}}^{l}\right)\left(\mathord{\text{ainfToBPlus}}\left(\mathord{\text{s.1}}\right)\right)$ equals $\mathord{\text{ainfToBPlus}}\left(\left(\mathord{\text{c.φ}}^{l}\right)\left(s\right).1\right)$.

$$
\begin{gathered}
\forall\, l, s, \\
\left(\mathord{\text{frobEnd}}^{l}\right)\left(\mathord{\text{ainfToBPlus}}\left(\mathord{\text{s.1}}\right)\right) = \mathord{\text{ainfToBPlus}}\left(\left(\mathord{\text{c.φ}}^{l}\right)\left(s\right).1\right)
\end{gathered}
$$

**Lean declaration (line 37)**

```lean
lemma frobEnd_pow_ainfToBPlus l s : (frobEnd ^ l) (ainfToBPlus s.1) = ainfToBPlus ((c.φ ^ l) s).1
```

## `frobEnd_pow_ainfToBPlus_z`

**Lemma**

For any parameter $l$, $\left(\mathord{\text{frobEnd}}^{l}\right)\left(\mathord{\text{ainfToBPlus}}\left(\mathord{\text{c.z}}\right)\right)$ equals $\mathord{\text{ainfToBPlus}}\left(\mathord{\text{c.z}}\right)^{p^{l}}$.

$$
\begin{gathered}
\forall\, l, \\
\left(\mathord{\text{frobEnd}}^{l}\right)\left(\mathord{\text{ainfToBPlus}}\left(\mathord{\text{c.z}}\right)\right) = \mathord{\text{ainfToBPlus}}\left(\mathord{\text{c.z}}\right)^{p^{l}}
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
@[simp] lemma frobEnd_pow_ainfToBPlus_z l : (frobEnd ^ l) (ainfToBPlus c.z) =
  ainfToBPlus c.z ^ p ^ l
```

## `tau_mul_z_dvd_smul_sub`

**Lemma**

For any parameter $y$, assuming $y$ belongs to $\mathord{\text{c.bicommutant}}$ (denoted by $\mathord{\text{hy}}$), $\mathord{\text{ainfToBPlus}}\left(\mathord{\text{tau}} \cdot \mathord{\text{c.z}}\right)$ divides $t \cdot y - y$.

$$
\begin{gathered}
\forall\, y,\; \mathord{\text{hy}} : y \in \mathord{\text{c.bicommutant}}, \\
\mathord{\text{ainfToBPlus}}\left(\mathord{\text{tau}} \cdot \mathord{\text{c.z}}\right) \mid t \cdot y - y
\end{gathered}
$$

**Lean declaration (line 45)**

```lean
lemma tau_mul_z_dvd_smul_sub {y} (hy : y ∈ c.bicommutant) : ainfToBPlus (tau * c.z) ∣ t • y - y
```

## `radius_lemma`

> Radius lemma. Let t fix Λ, tz = [ε]z, Z'Z = E^h, Z over S_B, tZ = ZG with G over A_inf, 3e ≤
> p^l. Then φ^lZ = φ^l(E)^b·CV, V ∈ GL_d(A), C fixed by the fixer of Λ; if eA ≤ p^lδ, the y ∈
> S^d with Vy ∈ ℕ^d + E^A(B^+)^d span p^{4δ}S^d at least.
> 
> Known result: Dwork's trick: integral crystalline comparison with a uniform denominator.

This declaration is shown in the original Lean. Unsupported term [.

**Lean declaration (line 60)**

```lean
lemma radius_lemma (ht : t • c.z = teichmuller p epsTilt * c.z.1) {Z Z' : Matrix d d BPlus} {h}
  (hZ : ∀ i j, Z i j ∈ c.bicommutant) (e : Z' * Z = c.E ^ h • 1) {G} (hG : t • Z =
  Z * Matrix.map G ainfToBPlus) {l} (hl : 3 * c.e ≤ p ^ l) b : ∃ (V : (Matrix d d Amax)ˣ) (C :
  Matrix d d _), (∀ g : Gp p, FixesLambda c.f g → g • C = C) ∧ Z.map frobEnd^[l] =
  (c.frobE l).1 ^ b • (C * V.1.map (algebraMap ..)) ∧ ∀ A δ, c.e * A ≤ p ^ l * δ → ∀ x : d
  → c.S, p ^ (4 * δ) • x ∈ Submodule.span c.S {y | ∃ r : d → ℕ, ∀ i, ainfToBPlus c.E ^ A ∣ (V.1.map
  (algebraMap _ BPlus) *ᵥ fun i ↦ ainfToBPlus (y i)) i - r i} := by
  have P {n N} (h : c.e * n ≤ N) : ∃ y, ainfToBPlus c.z ^ N = p ^ n * ofId _ _ y :=
    ((pow_dvd_pow_of_dvd (by
    simpa [(c.unitSeries.isUnit.map _).map] using dvd_trans ⟨_, p_mul_X.symm⟩ (map_dvd _ c.7.dvd'))
    n).trans (by grw [← pow_mul, h])).imp fun y e ↦ by simpa using! congr(ofId _ BPlus $e)
  obtain ⟨⟨T, _⟩, hp, ⟨r, hr⟩, ⟨u, hu, U⟩, q, hq⟩ := P (mul_comm 3 _ ▸ hl), isUnit_p.pow,
    c.z_dvd_E_sub_p, c.exists_bicommutant_mul_p_eq_one,
    c.z_dvd_E_sub_p.trans (sub_dvd_pow_sub_pow _ _ h)
  have ⟨ev₀, h₀⟩ := exists_algHom_X_eq c.S (mem_span_singleton.2 (dvd_mul_right ↑p T))
  let ev := (algHom _ _ BPlus).comp ev₀
  have hX : ainfToBPlus c.z ^ p ^ l = p ^ 2 * ev X := by simp [ev, algHom, *]; ring
  choose m w y hy f using (u ^ h * Z' · · |> c.extendedCoord_mem_bicommutant c.oneIndex |>
    c.eventually_exists_pow_mul_eq_add_z_mul |>.exists)
  let B := of ((u ^ m · ·) * (ainfToBPlus <| ofId _ _ <| w · ·))
  have H (g : Gp p) := by simpa [mul_assoc, mul_eq_one_symm U] using congr(g • $U * u)
  let W := (u ^ h * ainfToBPlus q) • 1 - of ((u ^ m · ·) * y) * Z
  have hW : B * Z = 1 + ainfToBPlus c.z • W := by
    ext i j; linear_combination (norm := (simp +zetaDelta [mul_apply, ← sub_eq_of_eq_add (f ..),
      mul_sub, mul_add, ← mul_assoc, ← mul_pow, U, mul_sum, hu, hZ, mul_comm (Z' ..),
      smul_def (A := BPlus), mul_right_comm _ (Z ..)]; split <;> ring_nf))
      congr(u ^ h * (c.extendedCoord c.oneIndex ($e i j) + ainfToBPlus ($hq) * row 1 i j))
  have hY : t • (B * Z) = B * Z * G.map ainfToBPlus := (by simp [↓mul_assoc, ← hG, B, entrywise,
    smul_sum, H, hΛ])
  have hG i j : tau * c.z ∣ (G - 1) i j := pow_one c.z ▸ tau_mul_z_pow_dvd (by
    simpa [mul_sub, ← mul_assoc, *, smul_def (A := BPlus), apply_ite] using show _ ∣
    (Z' * (t • Z - Z)) i j from dvd_sum fun k _ ↦ (tau_mul_z_dvd_smul_sub hΛ (hZ k j)).mul_left _)
  have := IsHausdorff.mk fun x h ↦ c.eq_zero_of_z_pow_dvd (by grw [(hp 2).dvd_mul_left.1
    ((dvd_pow_self _ out).trans hX.dvd), smodEq_span_pow_iff_dvd.1 <| h ·, sub_zero])
  -- the entries of `φ ^ l (B Z)` are values of power series, by successive approximation
  choose F hF using fun i j ↦ mem_range_of_approx ev.toAddMonoidHom (ev.toSemilinearMap.2 X)
    (X := {x : ℕ × (d → _) // ∃ q : ℕ, ∃ A : d → _, ∀ j, x.2 j ∈ c.bicommutant ∧ ainfToBPlus (A j) =
    q • (B * Z) i j - ainfToBPlus c.z ^ x.1.succ * x.2 j}) (fun ⟨(n, W), _⟩ ↦
    p ^ (n - padicValNat p n ! + 2) * (frobEnd ^ l) (W j)) (fun ⟨(n, W), q, A, e⟩ ↦ by
    have ⟨α, β, f⟩ := c.exists_tau_mul_E_eq_mul_epsTilt_pow_sub n.succ_ne_zero
    set v := padicValNat p n.succ
    let a := n.succ - padicValNat p n.succ !
    choose s W' hW' H using fun j ↦ show ∃ s : c.S, ∃ W' ∈ c.bicommutant, ainfToBPlus s =
      p ^ v.succ * W j - ainfToBPlus c.z * W' from ((univ.dvd_sum fun l _ ↦
      (map_dvd ainfToBPlus (hG l j)).mul_left (W l)).sub ((tau_mul_z_dvd_smul_sub hΛ
      (e j).1).mul_left (ainfToBPlus (mu + 1) ^ n.succ))).rec fun D hD ↦
      have hV : ainfToBPlus (c.E ^ 0 * (α * (∑ l, A l * G l j - t • A j))) = ainfToBPlus (tau *
        c.z ^ n.succ) * (p ^ v.succ • W j - ainfToBPlus c.z * (ainfToBPlus α * D + -ainfToBPlus (p ^
        v • r + β * c.E) * W j)) := by linear_combination (norm :=
        (simp [← smul_algebraMap_eq_algebraMap_smul t (A _), smul_sub, e, ht, mu, mul_sub,
        mul_assoc, mul_apply, ← mul_sum]; ring)) -ainfToBPlus c.z ^ n.succ * (ainfToBPlus α * hD
        + W j * congr(ainfToBPlus ($f - p ^ v • tau * $hr))) - ainfToBPlus α * congr(q • $hY i j)
      (tau_mul_z_pow_dvd ⟨_, hV⟩).rec fun x hx ↦ ⟨_, _, c.extendedCoord_mem_bicommutant _ _, by
        simp [hx, ne_zero_of_map c.theta_z_ne_zero] at hV
        simpa [e, extendToBPlus_ainfToBPlus, -map_add] using congr(c.extendedCoord c.oneIndex $hV)⟩
    use C (p ^ a * (c.φ ^ l) (s j)), ⟨(n.succ, W'), p ^ v.succ * q, p ^ v.succ • A + (c.z.1 ^
      n.succ * s ·), by simp; grind⟩
    simp [show n - padicValNat p n ! + 2 = a + v + 1 by clear * -; grind [padicValNat_factorial_le,
      factorial, padicValNat.mul], ← frobEnd_pow_ainfToBPlus, hX, H]; ring) ⟨(0, W i), 1, row 1
    i, by simp (maxDischargeDepth := 5) [↓hW, W, mul_apply, sub_mem, _root_.sum_mem, mul_mem, *]⟩
  have ⟨⟨V, hV⟩, ε, hε⟩ : IsUnit (1 + @X c.S _ • of F) ∧ IsUnit (1 + X * C (p * (c.φ ^ l) r))
    := by simp [isUnit_iff_isUnit_det, det_one_add_smul X, isUnit_iff_constantCoeff]
  have hD := Matrix.map_mul.symm.trans (show (B * Z).map (frobEnd ^ l) = ev.mapMatrix V by
    ext; simp [hW, hV, hX, by simpa using hF]; ring)
  obtain ⟨⟨D, e⟩, V, rfl⟩ := (isUnit_of_mul_isUnit_left (hD ▸ V.isUnit.map _)).smul
    (hp b).unit, MulAction.surjective (ε ^ b) V
  refine ⟨V.map ev₀.mapMatrix.1.1, _, fun g hg ↦ congrArg (·⁻¹.1) (show
    D.map (MulSemiringAction.toRingHom ..).mapMatrix.1 = D by ext; simp [B, *,
    coe_pow, Commute.iterate_right (smul_frobEnd g) l _]), by
    erw [← mul_smul_comm, D.eq_inv_mul_iff_mul_eq, e, smul_mul_assoc, hD]; ext
    simp [frobE, hε, hX, eq_add_of_sub_eq' hr, ← mul_pow, ← mul_assoc, smul_def (A := BPlus),
      Units.smul_def, ← frobEnd_pow_ainfToBPlus]; ring!, fun A δ hA x ↦
    Submodule.mem_span.2 fun T hT ↦ (P hA).rec fun y hy ↦ ?_⟩
  -- a unit over `S⟦X⟧`, evaluated at `X = z ^ p ^ l / p ^ 2`, is nearly a matrix over `S`
  choose s G' e using fun D G ↦ show ∃ s : c.S, ∃ G', p ^ (2 * D) * ev G =
    ainfToBPlus s + ainfToBPlus c.z ^ (p ^ l
    * D) * ev G' from D.rec ⟨0, by simp⟩ fun D ⟨s, G', e⟩ ↦ ⟨p ^ 2 * (s + constantCoeff G' * c.z ^
    (p ^ l * D)), .mk _, by rw [G'.eq_X_mul_shift_add_const] at e
                            linear_combination (norm := (simp [pow_mul, hX]; ring)) p ^ 2 * e⟩
  choose a _ k using fun G ↦
    c.exists_pow_mul_extendedCoord_eq_add c.E ⟨0, by simp⟩ (y * ev₀ (G' δ G)) A
  let f := ((Ideal.Quotient.mk (span {ainfToBPlus c.E ^ A})).comp ev.1).mapMatrix (m := d)
  let g := f.comp C.mapMatrix
  choose N H using fun F ↦ show ∃ N, g N = p ^ (2 * δ) • f F from ⟨F.map (s δ + a), ext fun i j ↦
    Ideal.Quotient.eq.2 (have k := k (F i j)
    by erw [map_mul, ← map_p_pow_mul, ← mul_assoc, ← hy, extendToBPlus_mul, fun G ↦
      (sub_eq_zero.1 (c.eq_zero_of_z_pow_dvd fun n ↦ by
      grw [Nat.le_mul_of_pos_left n (pos (p ^ l)), ← (hp (2 * n)).dvd_mul_left]
      simp [mul_sub, ← map_p_pow_mul, e, _root_.dvd_sub]) :
      c.extendToBPlus _ (ev G) = ev G)] at k <;> simp [mem_span_singleton, e, k])⟩
  have K N (r : ℕ) (h : f V * g N = r) := (range_mulVecLin N).trans_le (T.span_le.2 fun
    | _, ⟨k, rfl⟩ => hT ⟨col r k, (by simpa +zetaDelta [entrywise,
      Matrix.natCast_apply, apply_ite, ← Quotient.eq_zero_iff_dvd] using! congr($h · k))⟩)
  convert add_mem (K (p ^ (4 * δ) • 1 - N V⁻¹ * N V) 0 ?_ ⟨x, rfl⟩)
    (K (N V⁻¹) (p ^ (2 * δ)) ?_ ⟨N V *ᵥ x, rfl⟩) <;>
    simp [H, ← f.map_mul, -nsmul_eq_mul, ← nsmul_one, smul_smul, ← pow_add, ← add_mul]
```

## `Lift.uniform_period_bound`

> For toGp : Γ → Gp p (from OverGp) with open image and h ≥ 0, some a in A, invertible in B,
> serves every crystalline Z_p-lattice T with jumps in [0, h]: a⊗T lies in the A-span of (A⊗T)^Γ, and
> UU' = a for matrices over A, U with Γ-invariant columns.
> 
> Known result: Dwork's trick: integral crystalline comparison with a uniform denominator.

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 168)**

```lean
lemma Lift.uniform_period_bound {p} [ThePrime p] Γ [Group Γ] [OverGp Γ p] h : ∃ a : Amax, IsUnit
  (a : Bcris) ∧ ∀ {T ι : Type} [AddCommGroup T] [Module ℤ_[p] T] [Fintype ι] (e : Basis ι ℤ_[p] T)
  {ρ}, IsCrystallineUpTo h ρ → (∀ t, a ⊗ₜ t ∈ span Amax (fixedPeriods ρ _ ⊤)) ∧ ∃ U U', U * U' =
  a • 1 ∧ ∀ g : Γ, ((ρ g).toMatrix e e).map ((↑) : _ → Amax) * U.map (toGp g • ·) =
  U := let ⟨k, hf, _⟩ := exists_kummer_chart Γ
  let m := (.ofAdd (p.clog (3 * k.e)), 1)
  let α := (algebraMap ..).comp (toRingHom FrobGal _ m)
  ⟨α (k.E * tau) ^ h, by simpa using! (isUnit_smul_of_dvd_mu m k.associated_E_mul_tau_mu.dvd).pow h,
    fun e ρ ⟨c, J⟩ ↦ (iff_and_self.2 fun H t ↦ let b := e.baseChange _
    let ⟨y, M, eV, H⟩ := (reindex_equiv (toLinAlgEquiv b).symm).2.1.1 H
    Eq.subst (by simpa [toLinAlgEquiv_apply, smul_tmul'] using
      congr(toLinAlgEquiv b $eV (1 ⊗ₜ t))) (sum_smul_mem _ _ fun _ _ ↦ subset_span
      (b.equivFun.injective <| (equivFun_tensorAction ..).trans congr(col $(H ·) _)))).1 (by
  choose M H _ U hU eU using by simpa using k.chart_isChartOf.exists_isPeriodMatrix 0 _ c e (J _)
  choose Q L Z _ _ hL hZ _ e' _ _ hG using hU.exists_frame
  choose V C hC eV _ using k.radius_lemma (hf _) (by simpa using
    (k.exists_smul_z 1).choose_spec) hZ e' (hG _ (hf _)) (p.le_pow_clog Fact.out _) 0
  exact let s m := (toRingHom _ _ m).mapMatrix
    let i := RingHom.mapMatrix _
    let q := (k.E.1 ^ h • Q).map α
    have E : i q = s m (U * Z) := Matrix.ext (by
      simp [*, i, s, q, @Algebra.smul_def _ BPlus]
      tauto)
    ⟨q * V.2, V * _, by simpa [q, mul_assoc, Matrix.map_smul', mul_pow, mul_smul] using
      congr(_ • ($hL).map α), fun g ↦ Matrix.map_injective injective_Amax_BPlus (by
      simpa [map_mul, ← (Matrix.ext fun _ _ ↦ smul_algebraMap_eq_algebraMap_smul (toGp g) (_ :
        Amax) : s _ (i _) = i (.map _ (toGp g • ·))), E, mul_assoc, ← map_mul i, show s (1, _) C =
        C from hC _ (hf g).1, s, m, comp_def, smul_smul, show s m Z =
        C * i V by simpa [← ext_iff, FrobGal.smul_def] using! eV] using! congr(s m
        ($((Matrix.map_injective injective_BPlus_Bcris (by simpa [← eU, comp_def] using! H g) :
      (repMatrix ρ e g).map (↑) * s (1, _) U = U))) * C) : i _ = i _)⟩)⟩
```

## `groupRingHom`

> For a matrix representation σ: G→GL_m(Q̄_p), the Z_p-algebra homomorphism from the group
> ring Z_p[G] to m×m matrices over Q̄_p extending σ.

**Abbreviation**

define $\mathord{\text{groupRingHom}}$ as $\mathord{\text{lift}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{Units.coeHom}}\left(\mathord{\text{\_}}\right).\mathord{\text{comp}}\left(\mathord{\text{σ.rep}}\right)\right)$.

$$
\mathord{\text{groupRingHom}} = \mathord{\text{lift}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{Units.coeHom}}\left(\mathord{\text{\_}}\right).\mathord{\text{comp}}\left(\mathord{\text{σ.rep}}\right)\right)
$$

**Lean declaration (line 211)**

```lean
noncomputable abbrev groupRingHom := lift ℤ_[p] _ _ ((Units.coeHom _).comp σ.rep)
```

## `viaGroupRing`

> For a multiplicative map w: Δ→Z_p[G] and a matrix representation σ of G over Q̄_p, the matrix
> representation of Δ sending g to σ(w(g)), σ extended linearly.

**Abbreviation**

define $\mathord{\text{viaGroupRing}}$ as $\mathord{\text{matrixRep}}\left(\mathord{\text{groupRingHom}}\left(\sigma\right).\mathord{\text{toMonoidHom.comp}}\left(w\right).\mathord{\text{toHomUnits}}\right)$.

$$
\mathord{\text{viaGroupRing}} = \mathord{\text{matrixRep}}\left(\mathord{\text{groupRingHom}}\left(\sigma\right).\mathord{\text{toMonoidHom.comp}}\left(w\right).\mathord{\text{toHomUnits}}\right)
$$

**Lean declaration (line 215)**

```lean
noncomputable abbrev viaGroupRing := matrixRep ((groupRingHom σ).toMonoidHom.comp w).toHomUnits
```

## `exists_finite_groupRing_quotient`

> For finitely many continuous representations τ_s of a compact group G over Q̄_p, there is a
> finite free Z_p-algebra T, a quotient of Z_p[G], through which all τ_s factor by jointly
> injective algebra maps.

**Lemma**

For any parameter of type $\kappa \to \mathord{\text{PadicRep}}\left(G, p\right)$ $\tau$, parameter of type $\forall\, s,\quad \mathord{\text{Continuous}}\left(\tau\left(s\right).\mathord{\text{rep}}\right)$ $\mathord{\text{hτ}}$, assuming an instance of $\mathord{\text{Finite}}\left(\kappa\right)$ is available, There exists parameter of type $\mathord{\text{AlgCat}}\left(\mathord{\text{ℤ\_}}\left[p\right]\right)$ $T$, parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₐ}_{\mathord{\text{ℤ\_}}\left[p\right]}} T$ $q$, parameter of type $\forall\, \mathord{\text{\_}},\quad T \mathbin{\text{→ₐ}_{\mathord{\text{ℤ\_}}\left[p\right]}} \mathord{\text{\_}}$ $u$ such that $\mathord{\text{Free}}\left(\mathord{\text{ℤ\_}}\left[p\right], T\right)$ holds and ($\mathord{\text{Module.Finite}}\left(\mathord{\text{ℤ\_}}\left[p\right], T\right)$ holds and ($\Uparrow q.\mathord{\text{Surjective}}$ holds and ((For any parameter $s$, $y$, $u\left(s, q\left(y\right)\right)$ equals $\mathord{\text{groupRingHom}}\left(\tau\left(s\right), y\right)$) and ((For any parameter $y$, $q\left(y\right)$ equals $0$ if and only if (For any parameter $s$, $\mathord{\text{groupRingHom}}\left(\tau\left(s\right), y\right)$ equals $0$)) and (For any parameter $h$, $w$, if (For any parameter $s$, $\mathord{\text{IsCrystallineUpTo}}\left(\left(\Gamma := \Delta\right), h, \mathord{\text{viaGroupRing}}\left(w, \tau\left(s\right)\right)\right)$ holds), then $\mathord{\text{IsCrystallineUpTo}}\left(h, \mathord{\text{actionRep}}\left(\mathord{\text{ℤ\_}}\left[p\right], T, \mathord{\text{q.toMonoidHom.comp}}\left(w\right)\right)\right)$ holds))))).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Finite}}\left(\kappa\right)\right],\; \tau : \kappa \to \mathord{\text{PadicRep}}\left(G, p\right),\; \mathord{\text{hτ}} : \forall\, s,\quad \mathord{\text{Continuous}}\left(\tau\left(s\right).\mathord{\text{rep}}\right), \\
\exists\, T : \mathord{\text{AlgCat}}\left(\mathord{\text{ℤ\_}}\left[p\right]\right),\;q : \mathord{\text{\_}} \mathbin{\text{→ₐ}_{\mathord{\text{ℤ\_}}\left[p\right]}} T,\;u : \forall\, \mathord{\text{\_}},\quad T \mathbin{\text{→ₐ}_{\mathord{\text{ℤ\_}}\left[p\right]}} \mathord{\text{\_}},\quad \mathord{\text{Free}}\left(\mathord{\text{ℤ\_}}\left[p\right], T\right) \land \mathord{\text{Module.Finite}}\left(\mathord{\text{ℤ\_}}\left[p\right], T\right) \land \Uparrow q.\mathord{\text{Surjective}} \land \left(\forall\, s, y,\quad u\left(s, q\left(y\right)\right) = \mathord{\text{groupRingHom}}\left(\tau\left(s\right), y\right)\right) \land \left(\forall\, y,\quad q\left(y\right) = 0 \iff \left(\forall\, s,\quad \mathord{\text{groupRingHom}}\left(\tau\left(s\right), y\right) = 0\right)\right) \land \left(\forall\, h, w,\quad \left(\forall\, s,\quad \mathord{\text{IsCrystallineUpTo}}\left(\left(\Gamma := \Delta\right), h, \mathord{\text{viaGroupRing}}\left(w, \tau\left(s\right)\right)\right)\right) \Longrightarrow \mathord{\text{IsCrystallineUpTo}}\left(h, \mathord{\text{actionRep}}\left(\mathord{\text{ℤ\_}}\left[p\right], T, \mathord{\text{q.toMonoidHom.comp}}\left(w\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 221)**

```lean
lemma exists_finite_groupRing_quotient [Finite κ] {τ : κ → PadicRep G p} (hτ : ∀ s, Continuous
  (τ s).rep) : ∃ (T : AlgCat ℤ_[p]) (q : _ →ₐ[ℤ_[p]] T) (u : ∀ _, T →ₐ[ℤ_[p]] _), Free ℤ_[p] T ∧
  Module.Finite ℤ_[p] T ∧ (⇑q).Surjective ∧ (∀ s y, u s (q y) = groupRingHom (τ s) y) ∧ (∀ y,
  q y = 0 ↔ ∀ s, groupRingHom (τ s) y = 0) ∧ ∀ {h w}, (∀ s, IsCrystallineUpTo (Γ := Δ) h
  (viaGroupRing w (τ s))) → IsCrystallineUpTo h (actionRep ℤ_[p] T (q.toMonoidHom.comp w))
```

## `isCrystalline_of_trace_limit`

> Limits of crystalline representations. G compact, toGp : Δ → Gp p (from OverGp) of open image,
> w: Δ → Z_p[G] multiplicative, R continuous with `IsTraceNondeg`; X finite families of continuous
> representations, crystalline along w with jumps in [0, h]. If ‖tr R‖ ≤ ε on the kernel in Z_p[G] of
> some family, for each ε > 0, then R∘w is crystalline.
> 
> Known result: Limits of crystalline representations with bounded weights are crystalline.

**Lemma**

For any parameter $h$, parameter of type $\mathord{\text{Continuous}}\left(\mathord{\text{R.rep}}\right)$ $\mathord{\text{hR}}$, parameter of type $\mathord{\text{IsTraceNondeg}}\left(\mathord{\text{R.rep}}\right)$ $\mathord{\text{hn}}$, parameter of type $\forall\, \eta,\quad \iota\left(\eta\right) \Longrightarrow \mathord{\text{\_}}$ $X$, parameter of type $\forall\, \eta, x,\quad \mathord{\text{IsCrystallineUpTo}}\left(h, \mathord{\text{viaGroupRing}}\left(w, X\left(\eta, x\right)\right)\right)$ $\mathord{\text{hc}}$, parameter of type $\forall\, \eta, x,\quad \mathord{\text{Continuous}}\left(X\left(\eta, x\right).\mathord{\text{rep}}\right)$ $\mathord{\text{hX}}$, assuming For any parameter $\varepsilon$, if $\varepsilon$ is greater than $0$, then There exists parameter $\eta$ such that For any parameter $y$, if (For any parameter $x$, $\mathord{\text{groupRingHom}}\left(X\left(\eta, x\right), y\right)$ equals $0$), then $\left\lVert \mathord{\text{groupRingHom}}\left(R, y\right).\mathord{\text{trace}} \right\rVert$ is less than or equal to $\varepsilon$ (denoted by $H$), $\mathord{\text{IsCrystalline}}\left(\mathord{\text{viaGroupRing}}\left(w, R\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h,\; \mathord{\text{hR}} : \mathord{\text{Continuous}}\left(\mathord{\text{R.rep}}\right),\; \mathord{\text{hn}} : \mathord{\text{IsTraceNondeg}}\left(\mathord{\text{R.rep}}\right),\; X : \forall\, \eta,\quad \iota\left(\eta\right) \Longrightarrow \mathord{\text{\_}},\; \mathord{\text{hc}} : \forall\, \eta, x,\quad \mathord{\text{IsCrystallineUpTo}}\left(h, \mathord{\text{viaGroupRing}}\left(w, X\left(\eta, x\right)\right)\right),\; \mathord{\text{hX}} : \forall\, \eta, x,\quad \mathord{\text{Continuous}}\left(X\left(\eta, x\right).\mathord{\text{rep}}\right),\; H : \forall\, \varepsilon,\quad \varepsilon > 0 \Longrightarrow \left(\exists\, \eta,\quad \forall\, y,\quad \left(\forall\, x,\quad \mathord{\text{groupRingHom}}\left(X\left(\eta, x\right), y\right) = 0\right) \Longrightarrow \left\lVert \mathord{\text{groupRingHom}}\left(R, y\right).\mathord{\text{trace}} \right\rVert \le \varepsilon\right), \\
\mathord{\text{IsCrystalline}}\left(\mathord{\text{viaGroupRing}}\left(w, R\right)\right)
\end{gathered}
$$

**Lean declaration (line 247)**

```lean
lemma isCrystalline_of_trace_limit {h} (hR : Continuous R.rep) (hn : IsTraceNondeg R.rep) {X : ∀ η,
  ι η → _} (hc : ∀ η x, IsCrystallineUpTo h (viaGroupRing w (X η x))) (hX : ∀ η x, Continuous (X η
  x).rep) (H : ∀ ε > 0, ∃ η, ∀ y, (∀ x, groupRingHom (X η x) y = 0) → ‖(groupRingHom R y).trace‖ ≤
  ε) : IsCrystalline (viaGroupRing w R)
```

## Lean context

```lean
namespace Lift.Chart

open BPlus Matrix Algebra PowerSeries WittVector Ideal Function NeZero RingHom Finset Nat

variable {p} [ThePrime p] {c : Chart} {d : Type} [Fintype d] {t} (hΛ : c.FixesThetaZ t)

attribute [-simp] isUnit_map_iff smul_of algebraMap_smul RingHom.coe_pow map_smul
  LinearMap.map_smul_of_tower

attribute [local simp] C_eq_algebraMap Subalgebra.algebraMap_def pow_mem extendToBPlus_mul
  extendedCoord_oneIndex_eq_self ite_mem sub_mul Associated.dvd associated_E_xi

include hΛ

end Lift.Chart

open TensorProduct Matrix Module Submodule MulSemiringAction Function algebraMap MonoidAlgebra
  Finset LinearMap Algebra Lift nsmulRange NeZero ContinuousMap Set Metric IsLocalRing PadicInt
  WittVector

attribute [-simp] map_eq_zero

attribute [-instance] LieRinehartAlgebra.toIsScalarTower

variable {p} [ThePrime p] {G Δ κ I : Type} [Group G] [Group Δ] [OverGp Δ p] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {ι : I → Type} [∀ η, Finite (ι η)] (w : Δ →* ℤ_[p][G])
  (σ : PadicRep G p) {R : PadicRep G p}

variable (Δ) in
```
