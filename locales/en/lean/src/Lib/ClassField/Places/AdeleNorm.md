# Mathematical notes on `AdeleNorm.lean`

Source file `src/Lib/ClassField/Places/AdeleNorm.lean`

Declarations identified: 23.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic number theory (textbook or folklore).
> 
> Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes (known
> result; see Lib.ClassField.Places.LocalFrobenius).
> 
> Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus (known
> result; see Lib.Adelic.Adeles.IdeleHilbert90).
> 
> This file: Ideles to ideals and class group; large S; open subgroups that contain the principal
> ideles of totally positive elements have finite index.
> Dirichlet–Chevalley–Hasse S-unit theorem: finite generation and rank. Norm map on finite adeles of
> an extension and its basic properties.

## `fractionalIdeal_count_ext`

**Lemma**

For any parameter of type $\mathord{\text{\_ˣ}}$ $I$, $J$, assuming For any parameter of type $\mathord{\text{FinPlace}}\left(K\right)$ $v$, $\mathord{\text{count}}\left(K, v, \mathord{\text{I.1}}\right)$ equals $\mathord{\text{count}}\left(K, v, J\right)$ (denoted by $h$), $I$ equals $J$.

$$
\begin{gathered}
\forall\, I, J : \mathord{\text{\_ˣ}},\; h : \forall\, v : \mathord{\text{FinPlace}}\left(K\right),\quad \mathord{\text{count}}\left(K, v, \mathord{\text{I.1}}\right) = \mathord{\text{count}}\left(K, v, J\right), \\
I = J
\end{gathered}
$$

**Lean declaration (line 27)**

```lean
@[ext] lemma fractionalIdeal_count_ext {I J : _ˣ} (h : ∀ v : FinPlace K, count K v I.1 = count K v
  J) : I = J
```

## `exists_idele_divisor_hom`

This declaration is shown in the original Lean. Unsupported symbol ∅.

**Lean declaration (line 30)**

```lean
lemma exists_idele_divisor_hom : ∃ d : _ →* _ˣ, (∀ a w, v (a.1 w) ≤ 1 ↔ 0 ≤ count K w (d a)) ∧
  d.ker = idelesUnitOff ∅ ∧ (∀ v, d (locIdele v (uniformizer v)) = mk0 K ⟨v.1, by simp [ne_bot]⟩) ∧
  ∀ x, d (principalIdele x) = toPrincipalIdeal _ K x := by
  choose d hd using fun a : (𝔸f K)ˣ ↦ (⟨.mk0 _ (by simp [finprod_ne_zero, zpow_ne_zero, ne_bot]),
    (count_finprod K · _ (.mono (finite_idele_val_ne_one a) (by aesop)))⟩ :
    ∃ I, ∀ w, count K w (Units.val I) = -log (v (a.1 w)))
  refine ⟨.mk' d ?_, ?_, Subgroup.ext ?_, .symm ⟨?_, ?_⟩⟩ <;> simp_all [count_mul, count_one,
    mul_comm, isUnit_iff.1, count_maximal, fractionalIdeal_count_ext_iff, ← @exp_inj ℤ,
    ← @exp_le_exp ℤ]
  rintro ⟨x⟩ _; obtain ⟨a, b, hb, ⟨⟩⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have ha : a ≠ 0 := by aesop
  rw [count_well_defined K (a := b) (J := .span {a})]
  · simp_all [valuation_of_algebraMap, intValuation_def, inv_mul_eq_div, nonZeroDivisors.ne_zero hb]
  · exact spanSingleton_ne_zero_iff.2 (by simp_all [nonZeroDivisors.ne_zero hb])
  · rw [coeIdeal_span_singleton, ← map_mul, inv_mul_eq_div]
  · aesop (add simp [ne_comm])
```

## `exists_idele_classGroup_hom`

This declaration is shown in the original Lean. Unsupported symbol ∅.

**Lean declaration (line 47)**

```lean
lemma exists_idele_classGroup_hom : ∃ c : (𝔸f K)ˣ →* ClassGroup (𝓞 K), c.ker = principalIdele.range
  ⊔ idelesUnitOff ∅ := exists_idele_divisor_hom.imp' (ClassGroup.mk K).comp fun d h ↦
  h.2.1 ▸ Subgroup.ext (by simp [← (ClassGroup.equiv K).map_eq_one_iff, ↓← comap_map_eq, h])
```

## `pow_classNumber_mem_principal_sup`

> For every finite idele a of K, the power a^h, with h the class number of K, is a principal
> idele times an idele that is a unit at every prime.

This declaration is shown in the original Lean. Unsupported symbol ∅.

**Lean declaration (line 53)**

```lean
lemma pow_classNumber_mem_principal_sup a : a ^ classNumber K ∈ (@principalIdele K ..).range ⊔
  idelesUnitOff ∅ := exists_idele_classGroup_hom.choose_spec.le (by simp [classNumber])
```

## `exists_valuation_eq_of_mem_sup`

**Lemma**

For any parameter $a$, if $a$ belongs to $\mathord{\text{principalIdele.range}} \sqcup \mathord{\text{idelesUnitOff}}\left(S\right)$, then There exists parameter $x$ such that For any parameter $w$, if $w$ does not belong to $S$, then $\mathord{\text{w.valuation}}\left(K, \mathord{\text{Units.val}}\left(x\right)\right)$ equals $v\left(\mathord{\text{a.1}}\left(w\right)\right)$.

$$
\begin{gathered}
\forall\, a, \\
a \in \mathord{\text{principalIdele.range}} \sqcup \mathord{\text{idelesUnitOff}}\left(S\right)\;\Longrightarrow \\
\exists\, x,\quad \forall\, w,\quad w \notin S \Longrightarrow \mathord{\text{w.valuation}}\left(K, \mathord{\text{Units.val}}\left(x\right)\right) = v\left(\mathord{\text{a.1}}\left(w\right)\right)
\end{gathered}
$$

**Lean declaration (line 56)**

```lean
lemma exists_valuation_eq_of_mem_sup {a} : a ∈ principalIdele.range ⊔ idelesUnitOff S → ∃ x,
  ∀ w ∉ S, w.valuation K (Units.val x) = v (a.1 w)
```

## `exists_sup_idelesUnitOff_eq_top`

> For finite sets R, R' of finite places there is a finite S ⊃ R, meeting R' only inside R,
> such that every finite idele is a principal idele times a unit outside S.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 61)**

```lean
lemma exists_sup_idelesUnitOff_eq_top (hR : R.Finite) (R' : _ := ∅) (h : Set.Finite R' := by simp) :
  ∃ S, S.Finite ∧ R ⊆ S ∧ (∀ v ∈ R', v ∈ S → v ∈ R) ∧ principalIdele.range ⊔ idelesUnitOff S = ⊤ :=
  exists_idele_classGroup_hom.rec fun c e ↦ by
  choose x _ _ using fun y ↦ denseRange_algebraMap_finAdele.mem_nhds ((eventually_ne_nhds (invFun c
    y).ne_zero).and (h.eventually_all.2 fun v _ ↦ (continuous_evalAt v).continuousAt (locally_const
    (by simp [isUnit_iff.1]))))
  refine ⟨_, hR.union (Set.finite_iUnion fun y ↦ finite_idele_val_ne_one (principalIdele (.mk0 (x
    y)⁻¹ ?_) * invFun c y)), ?_, ?_, top_unique fun a _ ↦ (comap_map_eq_self (e.trans_le ?_)).le ⟨_,
    mem_sup.2 ⟨_, ⟨.mk0 (x (c a)) ?_, rfl⟩, _, ?_, mul_eq_of_eq_inv_mul rfl⟩, apply_invFun_apply⟩⟩
  repeat simp_all [isUnit_iff.1, idelesUnitOff_mono, ↓sup_le_sup]
```

## `finiteIndex_idele_subgroup_of_isOpen`

> An open subgroup H of the finite ideles of a number field K that contains the principal
> ideles of all totally positive elements of K^× has finite index.

**Lemma**

For any parameter $H$, parameter of type $\mathord{\text{H.IsOpen}}$ $h$, assuming For any parameter of type $\mathord{\text{Kˣ}}$ $x$, if $\mathord{\text{IsTotallyPositive}}\left(\mathord{\text{x.1}}\right)$ holds, then $\mathord{\text{principalIdele}}\left(x\right)$ belongs to $H$ (denoted by $h'$), $\mathord{\text{FiniteIndex}}\left(H\right)$ holds.

$$
\begin{gathered}
\forall\, H,\; h : \mathord{\text{H.IsOpen}},\; h' : \forall\, x : \mathord{\text{Kˣ}},\quad \mathord{\text{IsTotallyPositive}}\left(\mathord{\text{x.1}}\right) \Longrightarrow \mathord{\text{principalIdele}}\left(x\right) \in H, \\
\mathord{\text{FiniteIndex}}\left(H\right)
\end{gathered}
$$

**Lean declaration (line 74)**

```lean
lemma finiteIndex_idele_subgroup_of_isOpen H (h : H.IsOpen) (h' : ∀ x : Kˣ, IsTotallyPositive x.1 →
  principalIdele x ∈ H) : FiniteIndex H
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{NonarchimedeanGroup}}\left(\mathord{\text{𝔸f}}\left(K\right), \mathord{\text{ˣ}}\right)$.

$$
\mathord{\text{NonarchimedeanGroup}}\left(\mathord{\text{𝔸f}}\left(K\right), \mathord{\text{ˣ}}\right)
$$

**Lean declaration (line 83)**

```lean
instance : NonarchimedeanGroup (𝔸f K)ˣ
```

## `exists_valuation_eq_exp_mul`

> For a finite set S of primes of K there is an integer h ≥ 1 such that, for every d : S → ℤ,
> some S-unit has valuation exp(h·d(v)) at each v in S.

**Lemma**

For any parameter of type $\mathord{\text{S.Finite}}$ $\mathord{\text{hS}}$, There exists parameter $h$ such that $h$ does not equal $\left(0 : \mathbb{N}\right)$ and (For any parameter of type $S \to \mathbb{Z}$ $d$, There exists parameter of type $\mathord{\text{S.unit}}\left(K\right)$ $x$ such that For any parameter $v$, $\mathord{\text{v.1.valuation}}\left(K, \mathord{\text{x.1.1}}\right)$ equals $\mathord{\text{exp}}\left(h \cdot d\left(v\right)\right)$).

$$
\begin{gathered}
\forall\, \mathord{\text{hS}} : \mathord{\text{S.Finite}}, \\
\exists\, h,\quad h \ne \left(0 : \mathbb{N}\right) \land \left(\forall\, d : S \to \mathbb{Z},\quad \exists\, x : \mathord{\text{S.unit}}\left(K\right),\quad \forall\, v,\quad \mathord{\text{v.1.valuation}}\left(K, \mathord{\text{x.1.1}}\right) = \mathord{\text{exp}}\left(h \cdot d\left(v\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
lemma exists_valuation_eq_exp_mul (hS : S.Finite) : ∃ h ≠ (0 : ℕ), ∀ d : S → ℤ, ∃ x :
    S.unit K, ∀ v, v.1.valuation K x.1.1 = exp (h * d v)
```

## `SUnit.dirichlet_unit_theorem`

> Dirichlet's S-unit theorem: for a finite set S of finite places of K, the S-unit group is
> finitely generated of rank #S + (number of infinite places) − 1.

**Lemma**

For any parameter of type $\mathord{\text{S.Finite}}$ $\mathord{\text{hS}}$, $\mathord{\text{Module.Finite}}\left(\mathbb{Z}, \mathord{\text{Additive}}\left(\mathord{\text{S.unit}}\left(K\right)\right)\right)$ holds and $\mathord{\text{finrank}}\left(\mathbb{Z}, \mathord{\text{Additive}}\left(\mathord{\text{S.unit}}\left(K\right)\right)\right) + 1$ equals $\mathord{\text{S.ncard}} + \mathord{\text{Fintype.card}}\left(\mathord{\text{InfinitePlace}}\left(K\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hS}} : \mathord{\text{S.Finite}}, \\
\mathord{\text{Module.Finite}}\left(\mathbb{Z}, \mathord{\text{Additive}}\left(\mathord{\text{S.unit}}\left(K\right)\right)\right) \land \mathord{\text{finrank}}\left(\mathbb{Z}, \mathord{\text{Additive}}\left(\mathord{\text{S.unit}}\left(K\right)\right)\right) + 1 = \mathord{\text{S.ncard}} + \mathord{\text{Fintype.card}}\left(\mathord{\text{InfinitePlace}}\left(K\right)\right)
\end{gathered}
$$

**Lean declaration (line 99)**

```lean
lemma SUnit.dirichlet_unit_theorem (hS : S.Finite) : Module.Finite ℤ (Additive (S.unit K)) ∧
  finrank ℤ (Additive (S.unit K)) + 1 = S.ncard + Fintype.card (InfinitePlace K)
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{Free}}\left(\mathord{\text{𝔸f}}\left(K'\right), \mathord{\text{𝔸f}}\left(L\right)\right)$.

$$
\mathord{\text{Free}}\left(\mathord{\text{𝔸f}}\left(K'\right), \mathord{\text{𝔸f}}\left(L\right)\right)
$$

**Lean declaration (line 114)**

```lean
instance : Free (𝔸f K') (𝔸f L)
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{Module.Finite}}\left(\mathord{\text{𝔸f}}\left(K'\right), \mathord{\text{𝔸f}}\left(L\right)\right)$.

$$
\mathord{\text{Module.Finite}}\left(\mathord{\text{𝔸f}}\left(K'\right), \mathord{\text{𝔸f}}\left(L\right)\right)
$$

**Lean declaration (line 116)**

```lean
instance : Module.Finite (𝔸f K') (𝔸f L)
```

## `adeleNorm`

> For an extension L/K of number fields, the algebra norm from the finite adeles of L to the
> finite adeles of K, as a multiplicative map.

**Abbreviation**

define $\mathord{\text{adeleNorm}}$ as $\mathord{\text{norm}}\left(\left(S := \mathord{\text{𝔸f}}\left(L\right)\right), \mathord{\text{𝔸f}}\left(K'\right)\right)$.

$$
\mathord{\text{adeleNorm}} = \mathord{\text{norm}}\left(\left(S := \mathord{\text{𝔸f}}\left(L\right)\right), \mathord{\text{𝔸f}}\left(K'\right)\right)
$$

**Lean declaration (line 120)**

```lean
noncomputable abbrev adeleNorm := norm (S := 𝔸f L) (𝔸f K')
```

## `continuous_adeleNorm`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{adeleNorm}}\left(K', L\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{adeleNorm}}\left(K', L\right)\right)
$$

**Lean declaration (line 122)**

```lean
@[fun_prop] lemma continuous_adeleNorm : Continuous (adeleNorm K' L)
```

## `adeleNorm_algebraMap`

**Lemma**

For any parameter of type $L$ $x$, $\mathord{\text{adeleNorm}}\left(K', L, x\right)$ equals $\mathord{\text{norm}}\left(K', x\right)$.

$$
\begin{gathered}
\forall\, x : L, \\
\mathord{\text{adeleNorm}}\left(K', L, x\right) = \mathord{\text{norm}}\left(K', x\right)
\end{gathered}
$$

**Lean declaration (line 126)**

```lean
@[simp] lemma adeleNorm_algebraMap (x : L) : adeleNorm K' L x = norm K' x
```

## `adeleNorm_finAdeleIncl`

**Lemma**

For any parameter $a$, $\mathord{\text{adeleNorm}}\left(K', L, \mathord{\text{finAdeleIncl}}\left(K', L, a\right)\right)$ equals $a^{\mathord{\text{finrank}}\left(K', L\right)}$.

$$
\begin{gathered}
\forall\, a, \\
\mathord{\text{adeleNorm}}\left(K', L, \mathord{\text{finAdeleIncl}}\left(K', L, a\right)\right) = a^{\mathord{\text{finrank}}\left(K', L\right)}
\end{gathered}
$$

**Lean declaration (line 131)**

```lean
lemma adeleNorm_finAdeleIncl : ∀ a, adeleNorm K' L (finAdeleIncl K' L a) = a ^ finrank K' L
```

## `finAdeleIncl_adeleNorm`

**Lemma**

assuming an instance of $\mathord{\text{IsGalois}}\left(K', L\right)$ is available, For any parameter $y$, $\mathord{\text{finAdeleIncl}}\left(K', L, \mathord{\text{adeleNorm}}\left(K', L, y\right)\right)$ equals $\prod_{\sigma : \mathord{\text{Gal}}\left(\frac{L}{K'}\right)} \mathord{\text{adeleMap}}\left(\sigma, y\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsGalois}}\left(K', L\right)\right], \\
\forall\, y, \\
\mathord{\text{finAdeleIncl}}\left(K', L, \mathord{\text{adeleNorm}}\left(K', L, y\right)\right) = \prod_{\sigma : \mathord{\text{Gal}}\left(\frac{L}{K'}\right)} \mathord{\text{adeleMap}}\left(\sigma, y\right)
\end{gathered}
$$

**Lean declaration (line 134)**

```lean
lemma finAdeleIncl_adeleNorm [IsGalois K' L] : ∀ y, finAdeleIncl K' L (adeleNorm K' L y) = ∏ σ :
    Gal(L/K'), adeleMap σ y
```

## `localNorm`

> For an extension L/K and a finite place w of L above v, the local norm L_w^× → K_v^×: the
> v-component of the adelic norm of the idele supported at w.

**Definition**

define $\mathord{\text{localNorm}}$ as $\mathord{\text{ideleAt}}\left(\mathord{\text{w.below}}\left(K'\right)\right).\mathord{\text{comp}}\left(\mathord{\text{Units.map}}\left(\mathord{\text{adeleNorm}}\,\ldots\right)\right).\mathord{\text{comp}}\left(\mathord{\text{locIdele}}\left(w\right)\right)$.

$$
\mathord{\text{localNorm}} = \mathord{\text{ideleAt}}\left(\mathord{\text{w.below}}\left(K'\right)\right).\mathord{\text{comp}}\left(\mathord{\text{Units.map}}\left(\mathord{\text{adeleNorm}}\,\ldots\right)\right).\mathord{\text{comp}}\left(\mathord{\text{locIdele}}\left(w\right)\right)
$$

**Lean declaration (line 142)**

```lean
noncomputable def localNorm :=
  ((ideleAt (w.below K')).comp (Units.map (adeleNorm ..))).comp (locIdele w)
```

## `adeleNorm_mem_Ohat`

**Lemma**

For any parameter $y$, assuming $y$ belongs to $\mathord{\text{Ô}}\left(L\right)$ (denoted by $h$), $\mathord{\text{adeleNorm}}\left(K, L, y\right)$ belongs to $\mathord{\text{Ô}}\left(K\right)$.

$$
\begin{gathered}
\forall\, y,\; h : y \in \mathord{\text{Ô}}\left(L\right), \\
\mathord{\text{adeleNorm}}\left(K, L, y\right) \in \mathord{\text{Ô}}\left(K\right)
\end{gathered}
$$

**Lean declaration (line 145)**

```lean
lemma adeleNorm_mem_Ohat {y} (h : y ∈ Ô L) : adeleNorm K L y ∈ Ô K
```

## `adeleNorm_locIdele`

> For number fields L/K, a finite place w of L and y in L_w^×, the norm to K of the finite
> idele that is y at w and 1 elsewhere is 1 at every place except the one below w.

**Lemma**

For any parameter $y$, $\mathord{\text{locIdele}}\left(w, y\right).\mathord{\text{map}}\left(\mathord{\text{adeleNorm}}\left(K, L\right)\right)$ equals $\mathord{\text{locIdele}}\left(\mathord{\text{\_}}, \mathord{\text{localNorm}}\left(K, w, y\right)\right)$.

$$
\begin{gathered}
\forall\, y, \\
\mathord{\text{locIdele}}\left(w, y\right).\mathord{\text{map}}\left(\mathord{\text{adeleNorm}}\left(K, L\right)\right) = \mathord{\text{locIdele}}\left(\mathord{\text{\_}}, \mathord{\text{localNorm}}\left(K, w, y\right)\right)
\end{gathered}
$$

**Lean declaration (line 151)**

```lean
lemma adeleNorm_locIdele y : (locIdele w y).map (adeleNorm K L) = locIdele _ (localNorm K w y)
```

## `v_adeleNorm_eq_one`

This declaration is shown in the original Lean. Unsupported symbol ∅.

**Lean declaration (line 157)**

```lean
lemma v_adeleNorm_eq_one {y} (h : y ∈ idelesUnitOff ∅) v : Valued.v (adeleNorm K L y.1 v) = 1 :=
  mem_idelesUnitOff (a := y.map _).1 (coe_idelesUnitOff_empty.ge
  ((coe_idelesUnitOff_empty.le h).imp adeleNorm_mem_Ohat adeleNorm_mem_Ohat)) v id
```

## `adeleNorm_star`

**Lemma**

For any parameter $w$, $\mathord{\text{adeleNorm}}\left(K, L, \mathord{\text{star}}\left(w\right)\right)$ equals $\mathord{\text{star}}\left(\mathord{\text{adeleNorm}}\left(K, L, w\right)\right)$.

$$
\begin{gathered}
\forall\, w, \\
\mathord{\text{adeleNorm}}\left(K, L, \mathord{\text{star}}\left(w\right)\right) = \mathord{\text{star}}\left(\mathord{\text{adeleNorm}}\left(K, L, w\right)\right)
\end{gathered}
$$

**Lean declaration (line 163)**

```lean
@[simp] lemma adeleNorm_star w : adeleNorm K L (star w) = star (adeleNorm K L w)
```

## `units_map_adeleNorm_star`

**Lemma**

For any parameter $w$, $\mathord{\text{Units.map}}\left(\mathord{\text{adeleNorm}}\left(K, L\right), \mathord{\text{star}}\left(w\right)\right)$ equals $\mathord{\text{star}}\left(\mathord{\text{w.map}}\left(\mathord{\text{adeleNorm}}\,\ldots\right)\right)$.

$$
\begin{gathered}
\forall\, w, \\
\mathord{\text{Units.map}}\left(\mathord{\text{adeleNorm}}\left(K, L\right), \mathord{\text{star}}\left(w\right)\right) = \mathord{\text{star}}\left(\mathord{\text{w.map}}\left(\mathord{\text{adeleNorm}}\,\ldots\right)\right)
\end{gathered}
$$

**Lean declaration (line 166)**

```lean
lemma units_map_adeleNorm_star w : Units.map (adeleNorm K L) (star w) =
  star (w.map (adeleNorm ..))
```

## Lean context

```lean
open Algebra FractionalIdeal Function Module NumberField Subgroup Valued WithZero
  IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum NumberField.Units

variable {K} [Field K] [NumberField K] {R S : Set (FinPlace K)} (K' L) [Field K'] [NumberField K']
  [Field L] [NumberField L] [Algebra K' L] [Algebra K L] (w : FinPlace L)

attribute [-simp] WithZero.inv_exp

attribute [local simp] WithZero.exp_neg

variable {L}

variable [IsCMField K] [IsCMField L]
```
