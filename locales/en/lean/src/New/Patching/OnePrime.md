# Mathematical notes on `OnePrime.lean`

Source file `src/New/Patching/OnePrime.lean`

Declarations identified: 5.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Deformed trace at one auxiliary level bounds the denominator (see
> New.Patching.OnePrimeTie).
> 
> This file: Transfer to finite GL_n of a line-stabiliser character factors through the determinant.
> First-order deformation of the trace at one prime via logarithm and transfer, abstract ring form.

## `exists_line_stabilizer_log`

> Let m ∣ q − 1 and u generate k_w^×. The stabiliser H of the first coordinate line in
> GL_N(k_w) has a character a to Z/m, a function of the first entry sending u to 1; its
> transfer is a function d of det; both kill the pro-p Iwahori group; some γ has transfer
> d(u), and N!·d(u) = N!.

This declaration is shown in the original Lean. Unsupported symbol !.

**Lean declaration (line 15)**

```lean
lemma exists_line_stabilizer_log {E} [Field E] [NumberField E] {w : FinPlace E} N [NeZero N] {m}
  (hm : m ∣ w.q - 1) {u h} (hu : ∀ z, z ∈ Subgroup.zpowers ((LocInt w).unitGroupToResidueFieldUnits
  ⟨u, h⟩)) : ∃ (H : Subgroup (GL (Fin N) (ResField w))) (a : H →* Multiplicative (ZMod m)) (lg d :
  _ → _), ∃ γ, (∀ g : Kw _ w, (reduceGL g ∈ H ↔ g.1 ∈ blockParahoric (min 1)) ∧
  (∀ h, a ⟨reduceGL g, h⟩ = lg (g.1 0 0)) ∧ a.transfer (reduceGL g) = d g.1.1.det ∧
  (g.1 ∈ proIwahori → a.transfer (reduceGL g) = 1 ∧ ∀ h, a ⟨reduceGL g, h⟩ = 1)) ∧
  lg u = .ofAdd 1 ∧ a.transfer γ = d u ∧ N ! * (a.transfer γ).toAdd = N ! := by
  let H := parabolic (R := ResField w) (min 1 ∘ @Fin.val N)
  choose! Λ L using (@id <| IsUnit <| residueOrZero (w := w) ·)
  have K {x y z} : residue _ y = x.1 → ↑y = z → x =
    Λ z := by grind [residueOrZero_coe, x.ext, IsUnit]
  have ⟨l, hz⟩ : ∃ l : _ →* Multiplicative (ZMod m), l (Λ u) = .ofAdd 1 :=
    ⟨_, (@K _ _ u rfl rfl).rec (monoidHomOfForallMemZpowers_apply_gen hu
    (by simpa [orderOf_eq_card_of_forall_mem_zpowers hu, card_units, ← card_ResField] using! hm))⟩
  let a := l.comp (⟨⟨(·.1 0 0), by simp⟩, fun _ h ↦ mul_apply.trans
    (Fintype.sum_eq_single 0 fun x hx ↦ by
    simp [@h.2 x 0 (by simpa [Fin.pos_iff_ne_zero] using hx)])⟩ : H →* _).toHomUnits; let d :=
      a.transfer.comp (diagGL.comp (.mulSingle _ 0))
  simp [← card_ResField, ← ZMod.natCast_eq_zero_iff] at hm
  have D {g} : g ∈ a.transfer.eqLocusM (d.comp det) := (Submonoid.mem_map_iff_mem
    coeHom_injective).1 (diagonal_transvection_induction_of_det_ne_zero _ _ g.det_ne_zero (fun D h ↦
    ⟨_, mulSingle_induction (diagGL · ∈ _) (fun i ↦ mk0 (D i) (by simp_all [prod_eq_zero_iff])) (by
    simp) (by simp_all) fun i x ↦ .trans (by simp [mul_assoc, d, mulSingle_comp_equiv,
    eq_mul_inv_of_mul_eq (diagGL_mul_permGL (mulSingle i _) (.swap 0 i))]) congr(d $(x.ext (by
    simp [← Units.coe_prod]))), rfl⟩) (fun t ↦ ⟨t.toSpecialLinearGroup, by simpa [*, ↓map_nsmul]
    using! (congr(AddMonoidHom.mk' (fun c ↦ (a.transfer (toGL (transvection t.3 c))).toAdd) (by
    simp [transvection_add]) $card_nsmul_eq_zero')), rfl⟩) (by bound))
  refine ⟨_, a, l ∘ Λ, d ∘ Λ, _, fun g ↦ by
    simpa [blockParahoric, proIwahori, residuePreimage, ↓Subgroup.copy_eq] using ⟨by bound, fun _ ↦
      congrArg l (K rfl rfl), D.trans (congrArg d (K (RingHom.map_det ..) (𝒪[_].subtype.map_det
      _))), fun _ k ↦ ⟨D.trans (d.map_one ▸ congrArg d (ext (det_eq_one_of_unitriangular k))),
      fun _ ↦ l.map_one ▸ congrArg l (ext (by simpa using! k 0 0))⟩⟩, hz, rfl, ?_⟩
  simpa [*, index_stabilizer_line 0 (H := H) fun _ ↦ forall_congr' (by grind), mul_assoc,
    ← mul_factorial_pred NeZero.out, mul_comm N] using! congr(_ * ($(D.symm.trans
    ((a.transfer_eq_pow (scalar _ _) (by simp [← map_pow, ← GeneralLinearGroup.scalar_commute])
    ).trans congr(l $(ext (v := Λ u ^ H.index) (by simp [← map_pow])))))).toAdd)
```

## `weightedSum`

> The additive map sending an integer-valued function f on Z/m to the weighted sum ∑_g f(c(g))
> ρ(g) in R.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 61)**

```lean
def weightedSum : (ZMod m → ℤ) →+ R := .mk' (∑ g, · (c g).toAdd • ρ g) (by simp [add_smul])
```

## `mul_weightedSum`

**Lemma**

For any parameter $f$, $g$, $\rho\left(g\right) \cdot \mathord{\text{weightedSum}}\left(\rho, c, f\right)$ equals $\mathord{\text{weightedSum}}\left(\rho, c, \left(f \mathbin{<\!|} \mathord{\cdot} - c\left(g\right).\mathord{\text{toAdd}}\right)\right)$.

$$
\begin{gathered}
\forall\, f, g, \\
\rho\left(g\right) \cdot \mathord{\text{weightedSum}}\left(\rho, c, f\right) = \mathord{\text{weightedSum}}\left(\rho, c, \left(f \mathbin{<\!|} \mathord{\cdot} - c\left(g\right).\mathord{\text{toAdd}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 64)**

```lean
lemma mul_weightedSum f g : ρ g * weightedSum ρ c f = weightedSum ρ c (f <| · - (c g).toAdd)
```

## `map_eq_of_weights_modEq`

> Let σ: R → S be a ring homomorphism with m = 0 in S, and B an additive map from
> integer-valued functions to R. If f ≡ g modulo m pointwise, then σ(B(f)) = σ(B(g)).

**Lemma**

For any parameter $\iota$, parameter of type $\mathord{\text{\_}} \mathbin{\text{→+}} R$ $B$, parameter of type $\iota \to \mathbb{Z}$ $f$, $g$, assuming For any parameter $x$, $\left(g\left(x\right) : \mathord{\text{ZMod}}\left(m\right)\right)$ equals $f\left(x\right)$ (denoted by $h$), $\sigma\left(B\left(f\right)\right)$ equals $\sigma\left(B\left(g\right)\right)$.

$$
\begin{gathered}
\forall\, \iota,\; B : \mathord{\text{\_}} \mathbin{\text{→+}} R,\; f, g : \iota \to \mathbb{Z},\; h : \forall\, x,\quad \left(g\left(x\right) : \mathord{\text{ZMod}}\left(m\right)\right) = f\left(x\right), \\
\sigma\left(B\left(f\right)\right) = \sigma\left(B\left(g\right)\right)
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma map_eq_of_weights_modEq {ι} (B : _ →+ R) (f g : ι → ℤ) (h : ∀ x, (g x : ZMod m) = f x) :
    σ (B f) = σ (B g)
```

## `one_prime_first_order`

> Let σ kill m, N = ∑ρ(g), |Γ| regular, ρ(H) fix B1, LB1 = 0, Lρ(g) = L, ∑_H ρ(p⁻¹)Ψρ(p) = n,
> k·transfer(a)(γ) = k, B shift by a under H, 𝒜 contain ρ(Γ), im B and commute with ac. Then some
> F ∈ 𝒜 has σ(nF(ρ(g) − 1)) = σ(NZ_g), LZ_g = 0, and 2kσ(F·ac t) = 2kσ(Nr) under two weighted-sum
> identities linking t, t', r.

**Lemma**

For any parameter of type $H \mathbin{\text{→*}} \mathord{\text{Multiplicative}}\left(\mathord{\text{ZMod}}\left(m\right)\right)$ $a$, parameter of type $\mathord{\text{\_}} \mathbin{\text{→+}} R$ $B$, parameter of type $\mathord{\text{Subring}}\left(R\right)$ $\mathord{\text{𝒜}}$, parameter $A$, parameter of type $A \to R$ $\mathord{\text{ac}}$, parameter of type $\forall\, x,\quad x \in \mathord{\text{𝒜}} \Longrightarrow \left(\forall\, t,\quad \mathord{\text{Commute}}\left(\mathord{\text{ac}}\left(t\right), x\right)\right)$ $\mathord{\text{hc}}$, parameter $\Psi$, $L$, $\gamma$, natural number $n$, $k$, parameter of type $\mathord{\text{IsSMulRegular}}\left(R, \mathord{\text{Fintype.card}}\left(\Gamma\right)\right)$ $\mathord{\text{tf}}$, assuming For any parameter $f$, parameter of type $H$ $p$, $B\left(f\right) \cdot \rho\left(p\right)$ equals $B\left(\left(f \mathbin{<\!|} \mathord{\cdot} - a\left(p\right).\mathord{\text{toAdd}}\right)\right)$ (denoted by $\mathord{\text{hB}}$) and For any parameter $g$, $\rho\left(g\right)$ belongs to $\mathord{\text{𝒜}}$ (denoted by $\mathord{\text{hρ}}$) and For any parameter $f$, $B\left(f\right)$ belongs to $\mathord{\text{𝒜}}$ (denoted by $\mathord{\text{h𝒜}}$) and $\sum_{p : H} \rho\left(\uparrow p^{-1}\right) \cdot \Psi \cdot \rho\left(p\right)$ equals $n$ (denoted by $\mathord{\text{hΨ}}$) and For any parameter $p$, if $p$ belongs to $H$, then $\rho\left(p\right) \cdot B\left(1\right)$ equals $B\left(1\right)$ (denoted by $\mathord{\text{hX}}$) and $L \cdot B\left(1\right)$ equals $0$ (denoted by $h$) and For any parameter $g$, $L \cdot \rho\left(g\right)$ equals $L$ (denoted by $\mathord{\text{hL}}$) and $k \cdot \mathord{\text{a.transfer}}\left(\gamma\right).\mathord{\text{toAdd}}$ equals $k$ (denoted by $\mathord{\text{hn}}$), There exists parameter $F$ such that $F$ belongs to $\mathord{\text{𝒜}}$ and ((For any parameter $g$, There exists parameter $Z$ such that $\sigma\left(n \cdot \left(F \cdot \left(\rho\left(g\right) - 1\right)\right)\right)$ equals $\sigma\left(\left(\sum_{g} \rho\left(g\right)\right) \cdot Z\right)$ and $L \cdot Z$ equals $0$) and (For any parameter $t$, $t'$, $r$, if $\left(\forall\, f : \mathord{\text{ZMod}}\left(m\right) \to \mathbb{Z},\quad B\left(\left(\left(f \mathbin{<\!|} \mathord{\cdot} - k\right) - f\right)\right) \cdot \mathord{\text{ac}}\left(t\right) = \mathord{\text{weightedSum}}\left(\mathord{\text{ρ.comp}}\left(\mathord{\text{H.subtype}}\right), a, \left(\left(f \mathbin{<\!|} \mathord{\cdot} - k\right) - f\right)\right) \cdot \mathord{\text{ac}}\left(t'\right)\right)$ holds and (For any parameter $f$, $\mathord{\text{weightedSum}}\left(\rho, \mathord{\text{a.transfer}}, f\right) \cdot \mathord{\text{ac}}\left(t'\right)$ equals $\left(\rho\left(\gamma\right) - 1\right) \cdot \mathord{\text{weightedSum}}\left(\rho, \mathord{\text{a.transfer}}, f\right) \cdot r$), then $\left(2 \cdot k\right) \cdot \left(\sigma\left(F\right) \cdot \sigma\left(\mathord{\text{ac}}\left(t\right)\right)\right)$ equals $\left(2 \cdot k\right) \cdot \left(\sigma\left(\sum_{g} \rho\left(g\right)\right) \cdot \sigma\left(r\right)\right)$)).

$$
\begin{gathered}
\forall\, a : H \mathbin{\text{→*}} \mathord{\text{Multiplicative}}\left(\mathord{\text{ZMod}}\left(m\right)\right),\; B : \mathord{\text{\_}} \mathbin{\text{→+}} R,\; \mathord{\text{hB}} : \forall\, f,\;p : H,\quad B\left(f\right) \cdot \rho\left(p\right) = B\left(\left(f \mathbin{<\!|} \mathord{\cdot} - a\left(p\right).\mathord{\text{toAdd}}\right)\right),\; \mathord{\text{𝒜}} : \mathord{\text{Subring}}\left(R\right),\; \mathord{\text{hρ}} : \forall\, g,\quad \rho\left(g\right) \in \mathord{\text{𝒜}},\; \mathord{\text{h𝒜}} : \forall\, f,\quad B\left(f\right) \in \mathord{\text{𝒜}},\; A,\; \mathord{\text{ac}} : A \to R,\; \mathord{\text{hc}} : \forall\, x,\quad x \in \mathord{\text{𝒜}} \Longrightarrow \left(\forall\, t,\quad \mathord{\text{Commute}}\left(\mathord{\text{ac}}\left(t\right), x\right)\right),\; \Psi, L, \gamma,\; n, k\in \mathbb{N},\; \mathord{\text{hΨ}} : \sum_{p : H} \rho\left(\uparrow p^{-1}\right) \cdot \Psi \cdot \rho\left(p\right) = n,\; \mathord{\text{hX}} : \forall\, p,\quad p \in H \Longrightarrow \rho\left(p\right) \cdot B\left(1\right) = B\left(1\right),\; h : L \cdot B\left(1\right) = 0,\; \mathord{\text{hL}} : \forall\, g,\quad L \cdot \rho\left(g\right) = L,\; \mathord{\text{tf}} : \mathord{\text{IsSMulRegular}}\left(R, \mathord{\text{Fintype.card}}\left(\Gamma\right)\right),\; \mathord{\text{hn}} : k \cdot \mathord{\text{a.transfer}}\left(\gamma\right).\mathord{\text{toAdd}} = k, \\
\exists\, F,\quad F \in \mathord{\text{𝒜}} \land \left(\forall\, g,\quad \exists\, Z,\quad \sigma\left(n \cdot \left(F \cdot \left(\rho\left(g\right) - 1\right)\right)\right) = \sigma\left(\left(\sum_{g} \rho\left(g\right)\right) \cdot Z\right) \land L \cdot Z = 0\right) \land \left(\forall\, t, t', r,\quad \left(\forall\, f : \mathord{\text{ZMod}}\left(m\right) \to \mathbb{Z},\quad B\left(\left(\left(f \mathbin{<\!|} \mathord{\cdot} - k\right) - f\right)\right) \cdot \mathord{\text{ac}}\left(t\right) = \mathord{\text{weightedSum}}\left(\mathord{\text{ρ.comp}}\left(\mathord{\text{H.subtype}}\right), a, \left(\left(f \mathbin{<\!|} \mathord{\cdot} - k\right) - f\right)\right) \cdot \mathord{\text{ac}}\left(t'\right)\right) \Longrightarrow \left(\forall\, f,\quad \mathord{\text{weightedSum}}\left(\rho, \mathord{\text{a.transfer}}, f\right) \cdot \mathord{\text{ac}}\left(t'\right) = \left(\rho\left(\gamma\right) - 1\right) \cdot \mathord{\text{weightedSum}}\left(\rho, \mathord{\text{a.transfer}}, f\right) \cdot r\right) \Longrightarrow \left(2 \cdot k\right) \cdot \left(\sigma\left(F\right) \cdot \sigma\left(\mathord{\text{ac}}\left(t\right)\right)\right) = \left(2 \cdot k\right) \cdot \left(\sigma\left(\sum_{g} \rho\left(g\right)\right) \cdot \sigma\left(r\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 81)**

```lean
lemma one_prime_first_order (a : H →* Multiplicative (ZMod m)) (B : _ →+ R) (hB : ∀ f (p : H),
  B f * ρ p = B (f <| · - (a p).toAdd)) (𝒜 : Subring R) (hρ : ∀ g, ρ g ∈ 𝒜) (h𝒜 : ∀ f, B f ∈ 𝒜) {A}
  {ac : A → R} (hc : ∀ {x}, x ∈ 𝒜 → ∀ t, Commute (ac t) x) {Ψ L γ} {n k : ℕ} (hΨ : ∑ p : H,
  ρ ↑p⁻¹ * Ψ * ρ p = n) (hX : ∀ p ∈ H, ρ p * B 1 = B 1) (h : L * B 1 = 0) (hL : ∀ g, L * ρ g =
  L) (tf : IsSMulRegular R (Fintype.card Γ)) (hn : k * (a.transfer γ).toAdd = k) : ∃ F ∈ 𝒜, (∀ g,
  ∃ Z, σ (n • (F * (ρ g - 1))) = σ ((∑ g, ρ g) * Z) ∧ L * Z = 0) ∧ ∀ {t t' r}, (∀ f : ZMod m → ℤ,
  B ((f <| · - k) - f) * ac t = weightedSum (ρ.comp H.subtype) a ((f <| · - k) - f) * ac t') →
  (∀ f, weightedSum ρ a.transfer f * ac t' = (ρ γ - 1) * weightedSum ρ a.transfer f * r) →
  (2 * k) • (σ F * σ (ac t)) = (2 * k) • (σ (∑ g, ρ g) * σ r)
```

## Lean context

```lean
open Nat Valued Finset IsLocalRing Units Matrix Pi GeneralLinearGroup SpecialLinearGroup

open Subgroup IsComplement MulAction leftTransversals ZMod

attribute [-simp] zsmul_eq_mul zsmul_one

variable {Γ R} [Group Γ] [Fintype Γ] [Ring R] {m} [NeZero m] (ρ : Γ →* R) {H : Subgroup Γ}
  (c : Γ →* Multiplicative (ZMod m)) {S} [Ring S] (σ : R →+* S) (hm : (m : S) = 0)

omit [NeZero m] in

include hm

omit [NeZero m] in

omit [NeZero m] in
```
