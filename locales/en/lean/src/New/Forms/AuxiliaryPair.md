# Mathematical notes on `AuxiliaryPair.lean`

Source file `src/New/Forms/AuxiliaryPair.lean`

Declarations identified: 16.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: general results applied to the objects of this proof.
> 
> Set-up for this proof: dictionaries between two encodings of the same objects.
> 
> This file: Finite test datum of the auxiliary pair: sum of translates and transformation law.
> Auxiliary pair: class-sum lift as conjugate descent; its polynomial is a joint harmonic.

## `LevelPlaces.TwistGL`

> The product of the groups GL_n(k_w) over the chosen places w in the family Q, k_w the
> residue field at w.

**Abbreviation**

Given parameter $E$, $E$ is a field, an instance of $\mathord{\text{CMType}}\left(E\right)$ is available, parameter of type $\mathord{\text{LevelPlaces}}\left(E\right)$ $S$, parameter $n$, $n$ is a finite type, define $\mathord{\text{LevelPlaces.TwistGL}}\left(E, S, n\right)$ as $\forall\, i,\quad \mathord{\text{GL}}\left(n, \mathord{\text{ResField}}\left(\mathord{\text{S.placeAt}}\left(\mathord{\text{.inr}}\left(i\right)\right)\right)\right)$.

$$
\mathord{\text{LevelPlaces.TwistGL}}\left(E, S, n\right) = \forall\, i,\quad \mathord{\text{GL}}\left(n, \mathord{\text{ResField}}\left(\mathord{\text{S.placeAt}}\left(\mathord{\text{.inr}}\left(i\right)\right)\right)\right)
$$

**Lean declaration (line 15)**

```lean
abbrev LevelPlaces.TwistGL {E} [Field E] [CMType E] (S : LevelPlaces E) n [Fintype n] :=
  ∀ i, GL n (ResField (S.placeAt (.inr i)))
```

## `Instance 1`

**Typeclass instance**

Given parameter of type $\mathord{\text{LevelPlaces}}\left(E\right)$ $S$, provide an instance of $\mathord{\text{Fintype}}\left(\mathord{\text{S.TwistGL}}\left(n\right)\right)$.

$$
\mathord{\text{Fintype}}\left(\mathord{\text{S.TwistGL}}\left(n\right)\right)
$$

**Lean declaration (line 20)**

```lean
noncomputable instance (S : LevelPlaces E) : Fintype (S.TwistGL n)
```

## `LevelPlaces.twistLift`

> For A in the product of GL_n(k_w) over Q, a chosen element of K₀ reducing to A⁻¹ at the
> places in Q and to 1 at those in M.

**Definition**

Given parameter of type $\mathord{\text{LevelPlaces}}\left(E\right)$ $S$, parameter of type $\mathord{\text{TwistGL}}\left(S, n\right)$ $A$, define $\mathord{\text{LevelPlaces.twistLift}}\left(S, A\right)$ as $\mathord{\text{liftResidue}}\left(\mathord{\text{Sum.rec}}\left(1, A^{-1}\right)\right)$.

$$
\mathord{\text{LevelPlaces.twistLift}}\left(S, A\right) = \mathord{\text{liftResidue}}\left(\mathord{\text{Sum.rec}}\left(1, A^{-1}\right)\right)
$$

**Lean declaration (line 24)**

```lean
noncomputable def LevelPlaces.twistLift (S : LevelPlaces E) (A : TwistGL S n) :=
  liftResidue (Sum.rec 1 A⁻¹)
```

## `AuxPair.levelIndicator`

> The indicator function of matrices y over O_E/MQ that reduce to the inclusion matrix of ι at
> places of M and whose ι-rows reduce to the identity at places of Q.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 29)**

```lean
noncomputable def AuxPair.levelIndicator
  y := let X i := map y (levelResidueAt (S := O.1) (c := 1) i)
  (ite ((∀ i, X (.inl i) = inclMatrix _ O.incl) ∧ ∀ i,
    (X (.inr i)).submatrix O.incl id = 1) 1 0 : ℂ)
```

## `AuxPair.upsilon_eq_sum`

> The datum Υ of an auxiliary pair (W, V) is the sum, over A in ∏_{w∈Q} GL(k_w) of rank rk W,
> of the datum `modDatum` of `AuxPair.levelIndicator` with Gaussian real part, moved by the point
> `LevelPlaces.twistLift` A of U(W), a lift of A⁻¹.

**Lemma**

$\uparrow \mathord{\text{O.auxDatum}}$ equals $\sum_{A} \mathord{\text{O.pairThetaKernel.ω}}\left(\left(\left(1, \mathord{\text{O.twistLift}}\left(A\right).1\right), 1\right), \mathord{\text{modDatum}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{O.levelIndicator}}, \mathord{\text{vacVector}}\right)\right)$.

$$
\uparrow \mathord{\text{O.auxDatum}} = \sum_{A} \mathord{\text{O.pairThetaKernel.ω}}\left(\left(\left(1, \mathord{\text{O.twistLift}}\left(A\right).1\right), 1\right), \mathord{\text{modDatum}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{O.levelIndicator}}, \mathord{\text{vacVector}}\right)\right)
$$

**Lean declaration (line 39)**

```lean
lemma AuxPair.upsilon_eq_sum : ↑O.auxDatum = ∑ A,
  O.pairThetaKernel.ω ((1, (O.twistLift A).1), 1) (modDatum _ _ _ O.levelIndicator vacVector)
```

## `AuxPair.pairWeil_upsilon`

> Let k, k' lie in K₀ for W, V, with k' reducing to diag(k, 1) at M, 1 at Q, times j in
> `auxLevel` (first block 1 at M). Then (k, k') multiplies Υ by ∏_M ψ_w(det k)⁻¹ ∏_Q ψ_w(det
> j₀₀)⁻¹.

**Lemma**

For any parameter $k$, $k'$, $j$, assuming $\mathord{\text{reduceFamily}}\left(\mathord{\text{\_}}, k'\right)$ equals $\mathord{\text{firstBlockHom}}\left(\mathord{\text{\_}}, \mathord{\text{O.incl}}, \mathord{\text{reduceFamily}}\left(\mathord{\text{O.chosenPlace}}, k\right)\right) \cdot \mathord{\text{j.1}}$ (denoted by $h$), $\mathord{\text{O.pairThetaKernel.ω}}\left(\left(k, k'\right), \mathord{\text{O.auxDatum.1}}\right)$ equals $\left(\left(\prod_{i} \mathord{\text{O.ψ}}\left(\mathord{\text{\_}}, \mathord{\text{reduceFamily}}\left(\mathord{\text{O.chosenPlace}}, k, i\right).1.\mathord{\text{det}}\right)\right)^{-1} \cdot \mathord{\text{O.auxLevelChar}}\left(j\right)\right) \cdot \mathord{\text{O.auxDatum}}$.

$$
\begin{gathered}
\forall\, k, k', j,\; h : \mathord{\text{reduceFamily}}\left(\mathord{\text{\_}}, k'\right) = \mathord{\text{firstBlockHom}}\left(\mathord{\text{\_}}, \mathord{\text{O.incl}}, \mathord{\text{reduceFamily}}\left(\mathord{\text{O.chosenPlace}}, k\right)\right) \cdot \mathord{\text{j.1}}, \\
\mathord{\text{O.pairThetaKernel.ω}}\left(\left(k, k'\right), \mathord{\text{O.auxDatum.1}}\right) = \left(\left(\prod_{i} \mathord{\text{O.ψ}}\left(\mathord{\text{\_}}, \mathord{\text{reduceFamily}}\left(\mathord{\text{O.chosenPlace}}, k, i\right).1.\mathord{\text{det}}\right)\right)^{-1} \cdot \mathord{\text{O.auxLevelChar}}\left(j\right)\right) \cdot \mathord{\text{O.auxDatum}}
\end{gathered}
$$

**Lean declaration (line 55)**

```lean
lemma AuxPair.pairWeil_upsilon k k' j (h : reduceFamily _ k' = firstBlockHom _ O.incl
  (reduceFamily O.chosenPlace k) * j.1) : O.pairThetaKernel.ω (k, k') O.auxDatum.1 =
  ((∏ i, O.ψ _ (reduceFamily O.chosenPlace k i).1.det)⁻¹ * O.auxLevelChar j) • O.auxDatum
```

## `AuxPair.paramV`

> Twice the Harish-Chandra parameter λ + ρ of the weight (κ, e) of O on V, at the place w,
> listed along the standard numbering of the basis.

**Definition**

Given parameter $w$, $i$, define $\mathord{\text{AuxPair.paramV}}\left(w, i\right)$ as $\mathord{\text{hcParameter}}\left(\mathord{\text{O.κ}}, \mathord{\text{O.detExp}}, \mathord{\text{card}}\left(n\right), w, \mathord{\text{equivFin}}\left(n, i\right)\right)$.

$$
\mathord{\text{AuxPair.paramV}}\left(w, i\right) = \mathord{\text{hcParameter}}\left(\mathord{\text{O.κ}}, \mathord{\text{O.detExp}}, \mathord{\text{card}}\left(n\right), w, \mathord{\text{equivFin}}\left(n, i\right)\right)
$$

**Lean declaration (line 74)**

```lean
noncomputable def AuxPair.paramV w i := hcParameter O.κ O.detExp (card n) w (equivFin n i)
```

## `AuxPair.isHCParam_paramV`

> For an auxiliary pair O, at each infinite place the entries of `AuxPair.paramV` are distinct and
> each is an entry of twice the Harish-Chandra parameter of the weight (κ, e) of O on V
> (`IsHCParam`).

**Lemma**

$\mathord{\text{IsHCParam}}\left(\mathord{\text{O.κ}}, \mathord{\text{O.detExp}}, \mathord{\text{O.paramV}}\right)$ holds.

$$
\mathord{\text{IsHCParam}}\left(\mathord{\text{O.κ}}, \mathord{\text{O.detExp}}, \mathord{\text{O.paramV}}\right)
$$

**Lean declaration (line 79)**

```lean
lemma AuxPair.isHCParam_paramV : IsHCParam O.κ O.detExp O.paramV
```

## `AuxPair.FitsParams`

> The parameter l on W fits O: it corresponds to `AuxPair.paramV` for the weights r₋ and ⌊n/2⌋ +
> wt(μ), O numbers vectors of sign ± by decreasing ±l, and k^± has length at most r_±
> (r_± the number of signs ± on W; k^±(τ, i) = `colsPlus`, `colsMinus`, numbers of columns of
> height i).

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 85)**

```lean
structure AuxPair.FitsParams l where
  paramsCorrespond :
    ParamsCorrespond (fun _ ↦ negCount O.signs) ((card n / 2 : ℕ) + O.weight ·) l O.paramV O.signs 1
  ord_eq w c : O.ord c = #{c' | O.signs c' = O.signs c ∧ O.signs c * l w c < O.signs c * l w c'}
  colsPlus_eq_zero τ i : card {c // O.signs c = 1} < i → O.colsPlus τ i = 0
  colsMinus_eq_zero τ i : negCount O.signs < i → O.colsMinus τ i = 0
```

## `realPairWeil_fockLetters`

> If the first weight is the number of negative signs of s, then (1, y), y in ∏_w U(n), acts
> on the Fock vector of `fockLetters` of F for sign c by substituting yᵀ (c = 1) or y⁻¹ (c =
> −1) in F.

**Lemma**

For any parameter of type $r \to \mathord{\text{\_}}$ $s$, parameter $\mathord{\text{ord}}$, $\mathord{\text{γ'}}$, parameter of type $\mathord{\text{GInf}}\left(E, 1\right)$ $y$, parameter $c$, $F$, $\mathord{\text{realPairWeil}}\left(\left(n' := n\right), \left(s := s\right), \mathord{\text{\_}} \mapsto \mathord{\text{negCount}}\left(s\right), \mathord{\text{γ'}}, \left(1, y\right), \mathord{\text{fockLetters}}\left(s, \mathord{\text{ord}}, c, F\right)\right)$ equals $\mathord{\text{fockLetters}}\left(s, \mathord{\text{ord}}, c, \mathord{\text{rowSubst}}\left(\tau \mapsto \mathord{\text{ite}}\left(c = 1, y\left(\tau\right).1.1, \mathord{\text{ᵀ}}, y\left(\tau\right)^{-1}.1.1\right), F\right)\right)$.

$$
\begin{gathered}
\forall\, s : r \to \mathord{\text{\_}},\; \mathord{\text{ord}}, \mathord{\text{γ'}},\; y : \mathord{\text{GInf}}\left(E, 1\right),\; c, F, \\
\mathord{\text{realPairWeil}}\left(\left(n' := n\right), \left(s := s\right), \mathord{\text{\_}} \mapsto \mathord{\text{negCount}}\left(s\right), \mathord{\text{γ'}}, \left(1, y\right), \mathord{\text{fockLetters}}\left(s, \mathord{\text{ord}}, c, F\right)\right) = \mathord{\text{fockLetters}}\left(s, \mathord{\text{ord}}, c, \mathord{\text{rowSubst}}\left(\tau \mapsto \mathord{\text{ite}}\left(c = 1, y\left(\tau\right).1.1, \mathord{\text{ᵀ}}, y\left(\tau\right)^{-1}.1.1\right), F\right)\right)
\end{gathered}
$$

**Lean declaration (line 97)**

```lean
lemma realPairWeil_fockLetters (s : r → _) ord γ' (y : GInf E 1) c F :
    realPairWeil (n' := n) (s := s) (fun _ ↦ negCount s) γ' (1, y) (fockLetters s ord c F) =
  fockLetters s ord c (rowSubst (fun τ ↦ ite (c = 1) (y τ).1.1ᵀ (y τ)⁻¹.1.1) F)
```

## `AuxPair.realPairWeil_harmonicPoly`

> In the real Weil representation of the auxiliary pair with weights r₋ and any γ', a real
> point y of U(V) sends the Fock vector of the harmonic polynomial P at conj(ξ) to that of P
> at conj(ρ(y)ξ), ρ = `conjWeylRep`.

**Lemma**

For any parameter $\mathord{\text{γ'}}$, parameter $y$, $\xi$, $\mathord{\text{realPairWeil}}\left(\left(s := \mathord{\text{O.signs}}\right), \left(s' := 1\right), \mathord{\text{\_}} \mapsto \mathord{\text{negCount}}\left(\mathord{\text{O.signs}}\right), \mathord{\text{γ'}}, \left(1, y\right), \mathord{\text{O.harmonicPoly}}\left(\mathord{\text{star}}\left(\xi\right)\right)\right)$ equals $\mathord{\text{O.harmonicPoly}}\left(\mathord{\text{star}}\left(\mathord{\text{conjWeylRep}}\left(\mathord{\text{\_}}, \mathord{\text{O.detExp}}, y, \xi\right)\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{γ'}},\; y, \xi, \\
\mathord{\text{realPairWeil}}\left(\left(s := \mathord{\text{O.signs}}\right), \left(s' := 1\right), \mathord{\text{\_}} \mapsto \mathord{\text{negCount}}\left(\mathord{\text{O.signs}}\right), \mathord{\text{γ'}}, \left(1, y\right), \mathord{\text{O.harmonicPoly}}\left(\mathord{\text{star}}\left(\xi\right)\right)\right) = \mathord{\text{O.harmonicPoly}}\left(\mathord{\text{star}}\left(\mathord{\text{conjWeylRep}}\left(\mathord{\text{\_}}, \mathord{\text{O.detExp}}, y, \xi\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 106)**

```lean
lemma AuxPair.realPairWeil_harmonicPoly {γ'} y ξ : realPairWeil (s := O.signs) (s' := 1) (fun _ ↦
  negCount O.signs) γ' (1, y) (O.harmonicPoly (star ξ))
  = O.harmonicPoly (star (conjWeylRep _ O.detExp y ξ))
```

## `AuxPair.FitsParams.exists_isJointHarmonic`

> If l fits O and l' = `AuxPair.paramV`, then P_{v⁺} is a product over infinite places w of joint
> harmonics for (V, W) with weights r₋, −(⌊n/2⌋ + wt_w) and parameters l'_w, −l_w; the weight
> Λ of −l_w is given by `staircaseWeight`.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 120)**

```lean
lemma AuxPair.FitsParams.exists_isJointHarmonic {l} (h : O.FitsParams l) : ∃ Φ : _ → _,
    (∀ w, IsJointHarmonic (.std 1 O.signs (negCount O.signs) (-((card n / 2 : ℕ) + O.weight w)))
  (O.paramV w) (-l w) (Φ w)) ∧ O.harmonicPoly (highestVector _ O.paramV) = ∏ w,
  (Φ w).rename (w, ·) ∧ ∀ w c, (toHCParam O.signs (-l w)).lowestKType c = staircaseWeight n O.signs
  O.ord (if · = 1 then O.colsPlus w else O.colsMinus w) (-((card n / 2 : ℕ) + O.weight w)) c := by
  obtain ⟨⟨p, o⟩, t⟩ := h, O.isHCParam_paramV
  choose f u _ using (exists_equiv_decrPosition <| t · |>.1)
  exact (fun S ↦ (fun J ↦ ⟨_, fun w ↦ ⟨p w, funext (J w) ▸ S w⟩, by
    simp [*, ← (hcParameter_strictAnti.injective <| u _ _ ▸ t.eq_hcParameter · ·), harmonicPoly,
      highestVector, MixedCartanEmbedding.top]
    simp [letterPoly, weylKernel, highestPoly, permArray, Matrix.map, tableauPoly, minor,
      AlgHom.map_det, rowSubst, ite_and, fockLetters, apply_ite, sum_filter], J⟩) fun w a ↦
    (p w).exists_isJointHarmonic.elim fun _ J ↦ by
    rw [← @Int.cast_inj ℂ, ← smul_left_inj J.2.1, ← J.2.2.1.1, (J.unique J.2.isPreJointHarmonic
      (S w).isPreJointHarmonic).choose_spec, map_smul, (S w).2.1.1, smul_comm]) fun w ↦
    staircase_harmonic_highest (p w).2.1 (t w).1 (o w) _ (by fin_cases · <;> tauto) (by grind
    [O.rank_lt, negCount, neg_units_ne_self, by simpa using card_congr (.sigmaFiberEquiv O.signs)])
    (by simp [subtype_card, Int.units_ne_iff_eq_neg, vacuumWeight, detExp, sum_Ico_reflect,
    diagramWeight_apply, ← Ico_succ_left_eq_Ioo, t.lowestKType_eq]; grind [sum_Ico_eq_sub])
```

## `AuxPair.FitsParams.isEdge`

> If W ≠ 0 and l fits O, then P_{v⁺}, with v⁺ = `highestVector` for l' = `AuxPair.paramV`, is an
> edge e_l → e_{l'} for the real Weil representation `realPairWeil` of weights r₋ and ⌊n/2⌋ plus the
> weight of μ (edge: `IsEdge`; e_l = `typeKernel` l).

**Lemma**

For any parameter $l$, parameter of type $\mathord{\text{O.FitsParams}}\left(l\right)$ $h$, assuming an instance of $\mathord{\text{Nonempty}}\left(r\right)$ is available, $\mathord{\text{IsEdge}}\left(\left(\mathord{\text{realPairWeil}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{negCount}}\left(\mathord{\text{O.signs}}\right), \left(\left(\frac{\mathord{\text{card}}\left(n\right)}{2} : \mathbb{N}\right) + \mathord{\text{O.weight}}\left(\mathord{\cdot}\right)\right)\right)\right), \mathord{\text{typeKernel}}\left(l, \mathord{\text{O.signs}}\right), \mathord{\text{typeKernel}}\left(\mathord{\text{O.paramV}}, 1\right), \mathord{\text{O.harmonicPoly}}\left(\mathord{\text{highestVector}}\left(\mathord{\text{\_}}, \mathord{\text{O.paramV}}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Nonempty}}\left(r\right)\right],\; l,\; h : \mathord{\text{O.FitsParams}}\left(l\right), \\
\mathord{\text{IsEdge}}\left(\left(\mathord{\text{realPairWeil}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{negCount}}\left(\mathord{\text{O.signs}}\right), \left(\left(\frac{\mathord{\text{card}}\left(n\right)}{2} : \mathbb{N}\right) + \mathord{\text{O.weight}}\left(\mathord{\cdot}\right)\right)\right)\right), \mathord{\text{typeKernel}}\left(l, \mathord{\text{O.signs}}\right), \mathord{\text{typeKernel}}\left(\mathord{\text{O.paramV}}, 1\right), \mathord{\text{O.harmonicPoly}}\left(\mathord{\text{highestVector}}\left(\mathord{\text{\_}}, \mathord{\text{O.paramV}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 145)**

```lean
lemma AuxPair.FitsParams.isEdge [Nonempty r] {l} (h : O.FitsParams l) :
    IsEdge (realPairWeil (fun _ ↦ negCount O.signs) ((card n / 2 : ℕ) + O.weight ·))
  (typeKernel l O.signs) (typeKernel O.paramV 1) (O.harmonicPoly (highestVector _ O.paramV))
```

## `AuxPair.pairWeil_fockDatum`

> For x in the real group of V and k in the level of the auxiliary pair, ω(1, (x, k)) sends
> J(ξ) to χ(k) J(ρ(x)ξ), where J(ξ) is the datum `AuxPair.fockDatum` at the conjugate vector ξ̄, ρ =
> `conjWeylRep`, χ = `AuxPair.levelChar`.

**Lemma**

For any parameter $x$, $k$, $\xi$, $\mathord{\text{O.pairThetaKernel.ω}}\left(\left(1, x, \mathord{\text{k.1}}\right), \mathord{\text{O.fockDatum}}\left(\mathord{\text{star}}\left(\xi\right)\right)\right)$ equals $\mathord{\text{O.levelChar}}\left(k\right) \cdot \mathord{\text{O.fockDatum}}\left(\mathord{\text{star}}\left(\mathord{\text{conjWeylRep}}\left(\mathord{\text{\_}}, \mathord{\text{O.detExp}}, x, \xi\right)\right)\right)$.

$$
\begin{gathered}
\forall\, x, k, \xi, \\
\mathord{\text{O.pairThetaKernel.ω}}\left(\left(1, x, \mathord{\text{k.1}}\right), \mathord{\text{O.fockDatum}}\left(\mathord{\text{star}}\left(\xi\right)\right)\right) = \mathord{\text{O.levelChar}}\left(k\right) \cdot \mathord{\text{O.fockDatum}}\left(\mathord{\text{star}}\left(\mathord{\text{conjWeylRep}}\left(\mathord{\text{\_}}, \mathord{\text{O.detExp}}, x, \xi\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 153)**

```lean
lemma AuxPair.pairWeil_fockDatum x k ξ : O.pairThetaKernel.ω (1, x, k.1) (O.fockDatum (star ξ)) =
  O.levelChar k • O.fockDatum (star (conjWeylRep _ O.detExp x ξ))
```

## `AuxPair.conjKernel_equivariant`

> For γ in U(I_n)(E), x in G_f and k in the level subgroup, the kernel `AuxPair.conjKernel` at (g,
> γxk) applied to χ(k)ρ(γ)v equals the kernel at (g, x) applied to v, where χ = `AuxPair.levelChar`
> and ρ = `Space.weightRep`.

**Lemma**

For any parameter $\gamma$, $k$, $v$, $g$, $x$, $\mathord{\text{O.conjKernel}}\left(g, \mathord{\text{stdEmbFin}}\left(\gamma\right) \cdot x \cdot \mathord{\text{k.1}}, \mathord{\text{O.levelChar}}\left(k\right) \cdot \mathord{\text{stdSpace}}\,\ldots.\mathord{\text{weightRep}}\left(\mathord{\text{\_}}, \mathord{\text{O.detExp}}, \gamma, v\right)\right)$ equals $\mathord{\text{O.conjKernel}}\left(g, x, v\right)$.

$$
\begin{gathered}
\forall\, \gamma, k, v, g, x, \\
\mathord{\text{O.conjKernel}}\left(g, \mathord{\text{stdEmbFin}}\left(\gamma\right) \cdot x \cdot \mathord{\text{k.1}}, \mathord{\text{O.levelChar}}\left(k\right) \cdot \mathord{\text{stdSpace}}\,\ldots.\mathord{\text{weightRep}}\left(\mathord{\text{\_}}, \mathord{\text{O.detExp}}, \gamma, v\right)\right) = \mathord{\text{O.conjKernel}}\left(g, x, v\right)
\end{gathered}
$$

**Lean declaration (line 160)**

```lean
lemma AuxPair.conjKernel_equivariant γ k v g x : O.conjKernel g (stdEmbFin γ * x * k.1) (O.levelChar
  k • (stdSpace ..).weightRep _ O.detExp γ v) = O.conjKernel g x v
```

## `AuxPair.theta_eq_smul_star_lift_swap`

> For a form Ξ on V, the lift θΞ to W is dim V_λ' · [K₀ : level] times the complex conjugate
> of the descent of conj(F_Ξ) with datum P_{v⁺} ⊗ Υ, where F_Ξ and v⁺ are taken for the
> parameter `AuxPair.paramV`.

**Lemma**

For any parameter $\Xi$, $\mathord{\text{O.θ}}\left(\Xi\right)$ equals $\left(\mathord{\text{card}}\left(\mathord{\text{WeylIndex}}\left(n, \mathord{\text{O.κ}}\right)\right) \cdot \mathord{\text{stdLevelIndex}}\left(\mathord{\text{O.levelGroup}}\right) : \mathbb{C}\right) \cdot \mathord{\text{star}}\left(\mathord{\text{Space.lift}}\left(\mathord{\text{O.pairThetaKernel.swap}}, \mathord{\text{O.fockDatum}}\left(\mathord{\text{highestVector}}\left(\mathord{\text{\_}}, \mathord{\text{O.paramV}}\right)\right), \mathord{\text{star}}\left(\mathord{\text{ofAlgForm}}\left(\mathord{\text{O.paramV}}, 1, \mathord{\text{Ξ.1}}\right)\right)\right)\right)$.

$$
\begin{gathered}
\forall\, \Xi, \\
\mathord{\text{O.θ}}\left(\Xi\right) = \left(\mathord{\text{card}}\left(\mathord{\text{WeylIndex}}\left(n, \mathord{\text{O.κ}}\right)\right) \cdot \mathord{\text{stdLevelIndex}}\left(\mathord{\text{O.levelGroup}}\right) : \mathbb{C}\right) \cdot \mathord{\text{star}}\left(\mathord{\text{Space.lift}}\left(\mathord{\text{O.pairThetaKernel.swap}}, \mathord{\text{O.fockDatum}}\left(\mathord{\text{highestVector}}\left(\mathord{\text{\_}}, \mathord{\text{O.paramV}}\right)\right), \mathord{\text{star}}\left(\mathord{\text{ofAlgForm}}\left(\mathord{\text{O.paramV}}, 1, \mathord{\text{Ξ.1}}\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 169)**

```lean
lemma AuxPair.theta_eq_smul_star_lift_swap Ξ : O.θ Ξ = (card (WeylIndex n O.κ) * stdLevelIndex
  O.levelGroup : ℂ) • star (Space.lift O.pairThetaKernel.swap
  (O.fockDatum (highestVector _ O.paramV)) (star (ofAlgForm O.paramV 1 Ξ.1)))
```

## Lean context

```lean
open Finset Kf MatMul Matrix MulChar Fintype PolyRep

variable {E n n'} [Field E] [CMType E] [Fintype n] [Fintype n'] [WeilData E] (O : AuxPair E n n')

attribute [-simp] Sum.elim_inl Sum.elim_inr

variable {E : _} {r} {n : _} [Field E] [CMType E] [Fintype r] [Fintype n] (O :
  AuxPair E r n)

attribute [local simp] negCount

variable [WeilData E]
```
