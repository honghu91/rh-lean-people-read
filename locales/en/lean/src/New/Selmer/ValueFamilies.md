# Mathematical notes on `ValueFamilies.lean`

Source file `src/New/Selmer/ValueFamilies.lean`

Declarations identified: 6.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: general results applied to the objects of this proof.
> 
> Also holds known results stated on this proof's data: Integral group-ring elements interpolating
> twisted Hecke L-values, with norm relations. Source: N. Katz, p-adic L-functions for CM fields,
> Invent. Math. 49 (1978); construction as theta elements: Bertolini, Darmon, Invent. Math. 126
> (1996), adelic form Chida, Hsieh, J. reine angew. Math. 741 (2018); Euler factor: Tamagawa, Ann. of
> Math. 77 (1963). Form here: Tame anticyclotomic twists of a fixed modulus, integral at all primes
> away from it at once. At integers from 2 on the element is the squared norm of a theta lift from
> U(1); at 1 it is a theta period on U(2) times its conjugate and gives the squared value. Adding a
> place multiplies by Euler factors.
> 
> This file: Group-ring interpolation of twisted Hecke values, carried to the Galois side as
> families.

## `Data.Pair.exists_isIntegralMeasure`

> For a ramified pair (ν, z) there are F on tame characters, K ⊆ {0, 1} and m with: F(1) ≠ 0;
> F is an integral measure at each modulus; adding v to the modulus of ϑ multiplies F by
> ∏_{k∈K} ∏_± (1 − y^{±1}q_v^{k−z}), y the base change of νϑ at v; on twists F(ϑ) =
> F(1)·N(Q)^m·ρ(ϑ)^{m+1}, ρ = `Data.Pair.ratio`.
> 
> Known result: Integral group-ring elements interpolating twisted Hecke L-values, with norm
> relations.

**Lemma**

For any parameter of type $\mathord{\text{D.Pair}}$ $p$, parameter of type $\mathord{\text{p.IsRamified}}$ $r$, There exists parameter $F$, $K$, $m$ such that $F\left(\mathord{\text{.one}}\right)$ does not equal $0$ and ((For any parameter of type $\mathord{\text{D.TameChar}}$ $\mathord{\text{ϑ}}$, $\mathord{\text{ϑ.IsIntegralMeasure}}\left(F\right)$ holds) and ((For any parameter $\mathord{\text{ϑ}}$, $\mathord{\text{ϑ'}}$, For any parameter $v$, if $v$ does not belong to $\mathord{\text{ϑ.Q}}$ and $\mathord{\text{ϑ'.Q}}$ equals $\mathord{\text{insert}}\left(v, \mathord{\text{ϑ.Q}}\right)$ and $\mathord{\text{ϑ'.toAutChar}}$ equals $\mathord{\text{ϑ.toAutChar}}$ and $\mathord{\text{ϑ'.ψ}}$ equals $\mathord{\text{ϑ.ψ}}$, then $F\left(\mathord{\text{ϑ'}}\right)$ equals $F\left(\mathord{\text{ϑ}}\right) \cdot \left(\prod_{k \in K} \prod_{\varepsilon : \mathord{\text{ℤˣ}}} \left(1 - \frac{\left(\mathord{\text{p.ν}} \cdot \mathord{\text{ϑ.toAutChar}}\right).\mathord{\text{baseChange.atUnif}}\left(v\right)^{\mathord{\text{ε.1}}}}{\mathord{\text{v.q}}^{\mathord{\text{p.z}} - \mathord{@}\mathord{\text{Fin.val}}\left(2, k\right)}}\right)\right)$) and (For any parameter of type $\mathord{\text{D.Twist}}$ $\mathord{\text{ϑ}}$, $F\left(\mathord{\text{ϑ}}\right)$ equals $F\left(\mathord{\text{.one}}\right) \cdot \left(\mathord{\text{ϑ.levelNorm}}^{m} \cdot \mathord{\text{p.ratio}}\left(\mathord{\text{ϑ}}\right)^{m + 1}\right)$))).

$$
\begin{gathered}
\forall\, p : \mathord{\text{D.Pair}},\; r : \mathord{\text{p.IsRamified}}, \\
\exists\, F, K, m,\quad F\left(\mathord{\text{.one}}\right) \ne 0 \land \left(\forall\, \mathord{\text{ϑ}} : \mathord{\text{D.TameChar}},\quad \mathord{\text{ϑ.IsIntegralMeasure}}\left(F\right)\right) \land \left(\forall\, \mathord{\text{ϑ}}, \mathord{\text{ϑ'}},\quad \forall\, v,\quad v \notin \mathord{\text{ϑ.Q}} \Longrightarrow \mathord{\text{ϑ'.Q}} = \mathord{\text{insert}}\left(v, \mathord{\text{ϑ.Q}}\right) \Longrightarrow \mathord{\text{ϑ'.toAutChar}} = \mathord{\text{ϑ.toAutChar}} \Longrightarrow \mathord{\text{ϑ'.ψ}} = \mathord{\text{ϑ.ψ}} \Longrightarrow F\left(\mathord{\text{ϑ'}}\right) = F\left(\mathord{\text{ϑ}}\right) \cdot \left(\prod_{k \in K} \prod_{\varepsilon : \mathord{\text{ℤˣ}}} \left(1 - \frac{\left(\mathord{\text{p.ν}} \cdot \mathord{\text{ϑ.toAutChar}}\right).\mathord{\text{baseChange.atUnif}}\left(v\right)^{\mathord{\text{ε.1}}}}{\mathord{\text{v.q}}^{\mathord{\text{p.z}} - \mathord{@}\mathord{\text{Fin.val}}\left(2, k\right)}}\right)\right)\right) \land \left(\forall\, \mathord{\text{ϑ}} : \mathord{\text{D.Twist}},\quad F\left(\mathord{\text{ϑ}}\right) = F\left(\mathord{\text{.one}}\right) \cdot \left(\mathord{\text{ϑ.levelNorm}}^{m} \cdot \mathord{\text{p.ratio}}\left(\mathord{\text{ϑ}}\right)^{m + 1}\right)\right)
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma Data.Pair.exists_isIntegralMeasure (p : D.Pair) (r : p.IsRamified) : ∃ F K m, F .one ≠ 0 ∧
    (∀ ϑ : D.TameChar, ϑ.IsIntegralMeasure F) ∧ (∀ ϑ ϑ', ∀ v ∉ ϑ.Q, ϑ'.Q = insert v ϑ.Q →
  ϑ'.toAutChar = ϑ.toAutChar → ϑ'.ψ = ϑ.ψ → F ϑ' = F ϑ * ∏ k ∈ K, ∏ ε : ℤˣ,
  (1 - (p.ν * ϑ.toAutChar).baseChange.atUnif v ^ ε.1 / v.q ^ (p.z - @Fin.val 2 k))) ∧
  ∀ ϑ : D.Twist, F ϑ = F .one * (ϑ.levelNorm ^ m * p.ratio ϑ ^ (m + 1))
```

## `coprime_q_of_isAuxiliary`

**Lemma**

For any parameter $I$, parameter of type $\mathord{\text{IsAuxiliary}}\left(\mathord{\text{badPlaces}}\left(D, \mathord{\text{ℓ}}\right), I\right)$ $c$, $\mathord{\text{ℓ.Coprime}}\left(\prod_{w \in I} \mathord{\text{w.q}}\right)$ holds and $\left(\mathord{\text{D.gProd}} \cdot \mathord{\text{D.N}}\right).\mathord{\text{Coprime}}\left(\prod_{w \in I} \mathord{\text{w.q}}\right)$ holds.

$$
\begin{gathered}
\forall\, I,\; c : \mathord{\text{IsAuxiliary}}\left(\mathord{\text{badPlaces}}\left(D, \mathord{\text{ℓ}}\right), I\right), \\
\mathord{\text{ℓ.Coprime}}\left(\prod_{w \in I} \mathord{\text{w.q}}\right) \land \left(\mathord{\text{D.gProd}} \cdot \mathord{\text{D.N}}\right).\mathord{\text{Coprime}}\left(\prod_{w \in I} \mathord{\text{w.q}}\right)
\end{gathered}
$$

**Lean declaration (line 82)**

```lean
lemma coprime_q_of_isAuxiliary {I} (c : IsAuxiliary (badPlaces D ℓ) I) :
    ℓ.Coprime (∏ w ∈ I, w.q) ∧ (D.gProd * D.N).Coprime (∏ w ∈ I, w.q)
```

## `tameCharOfAuxiliary`

> A weight-zero character χ whose tame part is trivial off an auxiliary set I, regarded as a
> tame character (`Data.TameChar`) for D with set of places Q = I.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 89)**

```lean
@[simp] noncomputable def tameCharOfAuxiliary I (c : IsAuxiliary (badPlaces D ℓ) I) (χ :
  tameChars I) : D.TameChar := ⟨_, I, _, χ.2.1, χ.2.2, by grind, (coprime_q_of_isAuxiliary c).2⟩
```

## `invAvatar_eq_of_artinMap_eq`

**Lemma**

For any parameter of type $\mathord{\text{D.TameChar}}$ $\tau$, parameter $x$, parameter of type $\mathord{\text{AbsGal}}\left(D\right)$ $g$, assuming an instance of $\mathord{\text{PadicIso}}\left(\mathord{\text{ℓ}}\right)$ is available and $\mathord{\text{artinMap}}\left(\mathord{\text{AbsGal}}\left(D\right), x\right)$ equals $g$ (denoted by $H$), $\mathord{\text{τ.invAvatar}}\left(g\right)$ equals $\mathord{\text{ιℓ}}\left(\mathord{\text{τ.toAutChar.baseChange.finPart}}\left(x\right)^{-1}\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{PadicIso}}\left(\mathord{\text{ℓ}}\right)\right],\; \tau : \mathord{\text{D.TameChar}},\; x,\; g : \mathord{\text{AbsGal}}\left(D\right),\; H : \mathord{\text{artinMap}}\left(\mathord{\text{AbsGal}}\left(D\right), x\right) = g, \\
\mathord{\text{τ.invAvatar}}\left(g\right) = \mathord{\text{ιℓ}}\left(\mathord{\text{τ.toAutChar.baseChange.finPart}}\left(x\right)^{-1}\right)
\end{gathered}
$$

**Lean declaration (line 92)**

```lean
lemma invAvatar_eq_of_artinMap_eq [PadicIso ℓ] {τ : D.TameChar} {x} {g : AbsGal D} (H :
  artinMap (AbsGal D) x = g) : τ.invAvatar g = ιℓ
  (τ.toAutChar.baseChange.finPart x)⁻¹
```

## `exists_tameChar_invAvatar_eq`

**Lemma**

For any parameter $I$, parameter of type $\mathord{\text{IsAuxiliary}}\left(\mathord{\text{badPlaces}}\left(D, \mathord{\text{ℓ}}\right), I\right)$ $\mathord{\text{hI}}$, parameter $\psi$, parameter of type $\mathord{\text{IsFromU1}}\left(\mathord{\text{placesDividing}}\left(\mathord{\text{\_}}, \mathord{\text{ℓ}}\right), I, \psi\right)$ $h$, assuming an instance of $\mathord{\text{PadicIso}}\left(\mathord{\text{ℓ}}\right)$ is available, There exists parameter of type $\mathord{\text{D.TameChar}}$ $\tau$ such that $\mathord{\text{τ.Q}}$ equals $I$ and $\psi$ equals $\mathord{\text{τ.invAvatar}}$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{PadicIso}}\left(\mathord{\text{ℓ}}\right)\right],\; I,\; \mathord{\text{hI}} : \mathord{\text{IsAuxiliary}}\left(\mathord{\text{badPlaces}}\left(D, \mathord{\text{ℓ}}\right), I\right),\; \psi,\; h : \mathord{\text{IsFromU1}}\left(\mathord{\text{placesDividing}}\left(\mathord{\text{\_}}, \mathord{\text{ℓ}}\right), I, \psi\right), \\
\exists\, \tau : \mathord{\text{D.TameChar}},\quad \mathord{\text{τ.Q}} = I \land \psi = \mathord{\text{τ.invAvatar}}
\end{gathered}
$$

**Lean declaration (line 97)**

```lean
lemma exists_tameChar_invAvatar_eq [PadicIso ℓ] {I} (hI : IsAuxiliary (badPlaces D ℓ) I) {ψ} (h :
  IsFromU1 (placesDividing _ ℓ) I ψ) : ∃ τ :
  D.TameChar, τ.Q = I ∧ ψ = τ.invAvatar
```

## `exists_isFamily`

> For chosen w ∤ ℓ with tame generator σ, ramified p and a sign s, some family (ν, L)
> (`IsFamily`) has all v(ν_i(σ) − 1) ≤ v(Nw − 1), and vL(Q, avatar of τ⁻¹) ≤ c + vL(∅,1)
> implies v(ιρ) ≤ c, for c ≥ 0, twists τ with Q auxiliary, ρ = `Data.Pair.ratio` p τ s.

This declaration is shown in the original Lean. Expected ), found ∅.

**Lean declaration (line 111)**

```lean
lemma exists_isFamily [PadicIso ℓ] {w} (hw : D.IsChosen w) (hℓ : w ∉ placesDividing _ ℓ) (p :
  D.Pair) s (hp : p.IsRamified) : ∃ ν val, IsFamily (T := Fin 2 × ℤˣ) (badPlaces D ℓ) ν val ∧
  (∀ i, ellVal ((ν i w.isPlaceOver_placeOver.tameGenerator).1 - 1) ≤ @ellVal ℓ _ (w.q - 1)) ∧ ∀ τ :
  D.Twist, IsAuxiliary (badPlaces D ℓ) τ.Q → ∀ c : NNReal, ellVal (val τ.Q τ.invAvatar) ≤
  c + ellVal (val ∅ 1) → ellVal (ιℓ (p.ratio τ s)) ≤ c := by
  obtain ⟨⟨_, U, h₀, o, hu⟩, F, K, m, n, H, law, hF⟩ :=
    w.isPlaceOver_placeOver.exists_localArtin_eq_tameGenerator, p.exists_isIntegralMeasure hp
  set γ : (ResField w)ˣ := (LocInt w).unitGroupToResidueFieldUnits _
  choose α _ u c hc b using (H <| tameCharOfAuxiliary · · 1⁻¹)
  choose y k using fun u ↦ (exists_divStar u).imp fun y k (τ : D.TameChar) ↦ show τ.toAutChar.1 u =
    (τ.toAutChar.baseChange.finPart
    y).1 by simpa [field] using! eq_of_mem_integralU1 τ.5 τ.4.2 _ (mem_integralU1_of_snd_eq_one _ k)
  let val I (χ : AbsGal D →* _) := ∑ᶠ h, ∑ a,
    ιℓ (c I h a) * χ ((artinMap _ (y (u I h a))).out ^ (-s.1))
  have key {I} h {τ} e : val I (TameChar.invAvatar τ) =
    ιℓ (F (tameCharOfAuxiliary I h (⟨(_, _), τ.4, e⟩ ^
    s.1))) := by simp [val, h, b I, ↓k, invAvatar_eq_of_artinMap_eq (Quotient.out_eq _).symm]
  have k : val ∅ 1 = ιℓ (F .one) := by simp [val, IsAuxiliary, b ∅ nofun, twist_one_spec]
  refine ⟨fun i ↦ ((p.hasWeight.zpow i.2).toAlgebraic 0 (-↑(p.z - i.1))).avatar, val, ⟨by fun_prop,
    fun I h ↦ ⟨_, _, _, _, by simpa using (hc I h · ℓ (coprime_q_of_isAuxiliary h).1 (complexToCp
    ιℓ)), fun _ ↦ finsum_eq_single _ h nofun⟩, ?_, by simpa [k]⟩, fun (i, e) ↦ ?_, fun τ c _ ↦ ?_⟩
  · introv _ hI hχ hA _ hc
    obtain ⟨J, _⟩ : IsAuxiliary (badPlaces D ℓ) I ∧ ↑ℓ ∉ P.1 ∧ ¬D.IsChosen P ∧ ¬D.IsChosen
      (star P) ∧ star P ∉ I := by clear * - hI; grind [isChosen_iff, placesAboveG, placesDividing]
    obtain ⟨⟨τ, rfl, rfl⟩, φ, rfl⟩ := exists_tameChar_invAvatar_eq J hχ, inv_surjective φ
    grw [key hI, law (tameCharOfAuxiliary _ J (⟨(_, _), τ.4, τ.5⟩ ^ s.1)), ← prod_product', map_mul,
      map_prod, ellVal_mul_le, apply_prod_le_sum_apply _ _ (by simp [ellVal]) (@ellVal_mul_le _ _),
      sum_le_card_nsmul _ _ _ fun (k, ε) _ ↦ (hc (k, -ε) (s * ε)).trans_eq' (by
     simp (maxDischargeDepth := 5) [TameChar.invAvatar, avatar_frob _ hA,
       HasWeight.charUnramifiedAt_toAlgebraic, τ.5, p.6, *]
     simp [atUnif, heckeCoeff, HasWeight.toAlgebraic, mul_zpow, _root_.zpow_mul, ↓← ofReal_zpow]
     ring), card_le_univ] <;> norm_num +contextual [τ.5, add_le_add, mul_le_mul', *]
  · apply ellVal_le_ellVal; simp [hu, HasWeight.toAlgebraic,
      avatar_localArtin _ w.isPlaceOver_placeOver (.inl hℓ) h₀, p.6, hw.not_star,
      p.hasWeight.baseChange_finPart_locIdele (hw.not_star <| ·.substr hw)]
    refine .trans (by simp [card_ResField, Nat.card_units])
      (norm_natCast_le_norm_sub_of_pow_eq_one (x := ιℓ (p.ψ w γ) ^ _) ?_
      (one_pow (.card (ResField w)ˣ)) ?_) <;> fin_cases e <;> simp [← map_pow,
      ← γ.val_pow_eq_pow_val, ιℓ.map_eq_one_iff, by simpa [MulChar.eq_iff o] using (hp w).2 hw]
  rw [ellVal_le_add_iff (k ▸ (H _).norm_apply_one_le _), key c τ.1.5,
    hF ⟨_, by fin_cases s <;> simpa using τ.2⟩]
  simp [k, (coprime_q_of_isAuxiliary c).1.norm_natCast_eq_one, -Nat.cast_prod]; field_simp [n]
  simpa [← norm_pow, ← ellVal_le_iff, add_mul, Pair.ratio, -map_div₀] using le_of_add_le_right
```

## Lean context

```lean
open AutChar AlgHeckeChar Complex Data Finset HeckeChar Matrix

variable {P} {D : Data P} {ℓ} [ThePrime ℓ]
```
