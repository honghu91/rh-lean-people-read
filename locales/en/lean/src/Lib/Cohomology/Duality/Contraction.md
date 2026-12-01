# Mathematical notes on `Contraction.lean`

Source file `src/Lib/Cohomology/Duality/Contraction.lean`

Declarations identified: 69.
Declarations shown in the original Lean: 30.

See the Lean context at the end for file-level parameters and notation.

> Known result: Cup product with a degree-two class and closed supports, for mod-ℓ cohomology as
> Ext. Only the formal set-up is given here, for Ext on test rings, namely ℓ-torsion coefficient
> theories with closed supports cut out by families of ideals, and a degree-two class between flat
> functors tensored with every functor. No Chern class, Künneth formula, Gysin map or Poincaré duality
> is stated here. Source: for the setting, Milne, Étale Cohomology, Ch. VI.
> 
> Known result: The Leray–Hirsch theorem in Ext form, stating that a local basis of cohomology classes
> is a global basis. Here it takes an abstract form for Ext groups of functors and finitely many
> classes. If the Leray–Hirsch map is bijective on every representable functor, it is bijective on
> every functor. Source: Leray, Hirsch; Hatcher, Algebraic Topology, Thm 4D.1; SGA 5 VII (projective
> bundle formula).
> 
> Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
> result; see Lib.Cohomology.Etale.ContinuityAtlas).
> 
> This file: A degree-two Ext class between flat functors tensors naturally with every functor.
> Leray–Hirsch map on Ext groups: degree truncation, long exact ladders, local to global. Coefficient
> theories on test rings, closed supports, pushforward from zero loci, slices. Semilinear contraction
> on exterior algebras and its derivation rule.

## `pointFunctor`

> The constant functor on C with value the one-point set.

**Abbreviation**

Given parameter $C$, an instance of $\mathord{\text{Category}}\left(C\right)$ is available, define $\mathord{\text{pointFunctor}}\left(C\right)$ as $\mathord{\text{Functor.const}}\left(C, \mathord{\text{PUnit}}.\{\text{2}\}\right)$.

$$
\mathord{\text{pointFunctor}}\left(C\right) = \mathord{\text{Functor.const}}\left(C, \mathord{\text{PUnit}}.\{\text{2}\}\right)
$$

**Lean declaration (line 37)**

```lean
abbrev pointFunctor C [Category C] := Functor.const C PUnit.{2}
```

## `tensorPoint`

> For elements s(c) of K(c) compatible with all morphisms of C, the natural transformation N →
> N⊗K, x ↦ x⊗s(c), from the identity functor to −⊗K.

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 41)**

```lean
def tensorPoint (ρ : freeAb (pointFunctor C) ⟶ K) : 𝟭 _ ⟶ abTensor.flip K where app _ :=
  ⟨fun c ↦ ofHom ((TensorProduct.mk
  ℤ ..).flip (ρ c (.of ⟨⟩))).toAddMonoidHom, fun _ _ ↦ (ρ.naturality_apply · (.of ⟨⟩) ▸ rfl)⟩
```

## `exists_tensor_class`

> For N, K flat and ξ in Ext²(N, K) there are classes in Ext²(S⊗φ^*N, S⊗φ^*K), for all φ and
> S, that commute with every class from S to S', equal S⊗φ^*ξ when S is flat, and are
> compatible with restriction along functors.
> 
> Known result: Cup product with a degree-two class and closed supports, for mod-ℓ cohomology as
> Ext.

This declaration is shown in the original Lean. The quantifier or function is missing arguments or a delimiter.

**Lean declaration (line 51)**

```lean
lemma exists_tensor_class [HasFlatValues N] [HasFlatValues K] ξ : ∃ h : ∀ D [Category D] φ S,
  H _ (abTensor.flip (φ ⋙ K) S) 2, ∀ D [Category D] φ S,
  (∀ S' y, TotalH.comp (TotalH.map (abTensor.flip (φ ⋙ N)) y) (h D φ S').toTotalH = .comp (h D φ
  S).toTotalH (TotalH.map _ y)) ∧ (∀ [HasFlatValues S], (h D φ S).toTotalH =
  TotalH.map (abTensor S) (.map (restrictAlong φ) (.of _ 2 ξ))) ∧ ∀ E [Category E] (ψ : E ⥤ D),
  TotalH.map (restrictAlong ψ) (h D φ S).toTotalH = (h E (ψ ⋙ φ) (ψ ⋙ S)).toTotalH := by
  choose _ _ g h s using @exists_acyclic_cover C
  have f M : HasFlatValues (kerComplex (g M)).1 := have := @HasFlatValues.flat
    ⟨fun _ ↦ inferInstanceAs (Module.Flat _ (AddMonoidHom.toIntLinearMap _).ker)⟩
  obtain ⟨u, rfl⟩ := (s N _ _).comp ((s _ _ _).comp (Ext.mk₀_bijective ..).2) ξ
  have e {D} [Category D] φ N [HasFlatValues N] := @abTensor_shortExact D _ (φ ⋙ N) (φ ⋙ _) _
    (hS := (h N).map_of_exact (restrictAlong φ))
  use fun _ _ φ S ↦ (e ..).extClass.comp ((e _ (kerComplex _).1 _).extClass.comp (.mk₀
    ((abTensor.flip.map (φ.whiskerLeft u)).1 S)) rfl) rfl, fun _ _ φ _ ↦ ⟨fun _ ↦ (·.induction_on ?_
    ?_ ?_), by simp [↓TotalH.map_of, LongExactSeq.contravariant]; tauto⟩ <;> simp_all [← comp_of,
    TotalH.comp_assoc, naturality, smul_smul, comp_assoc_of_eq (extClass_sign_comm (e φ _) _),
    ← mul_pow, -TotalH.map_of, -Functor.flip_obj_obj, -Functor.flip_map_app]
```

## `lerayHirsch`

> For classes θ_i in Ext^{d_i}(ΦG, F), the Leray–Hirsch map w ↦ Σ θ_i∘Φ(w_i) from finitely
> supported families in total Ext(S, G) to total Ext(ΦS, F).

This declaration is shown in the original Lean. Unsupported term ₀.

**Lean declaration (line 78)**

```lean
def lerayHirsch S : (I →₀ TotalH S G) →ₗ[ℤ] TotalH (Φ S) F := lsum ℤ fun i ↦
  (mapThenComp Φ (θ i).toTotalH).toIntLinearMap
```

## `IsLerayHirschBasis`

> The Leray–Hirsch property for S: the map w ↦ Σ θ_i∘Φ(w_i) (`lerayHirsch`) from finitely
> supported families in total Ext(S, G) to total Ext(ΦS, F) is bijective.

**Abbreviation**

Given parameter $S$, define $\mathord{\text{IsLerayHirschBasis}}\left(S\right)$ as $\mathord{\text{Bijective}}\left(\mathord{\text{lerayHirsch}}\left(\theta, S\right)\right)$.

$$
\mathord{\text{IsLerayHirschBasis}}\left(S\right) = \mathord{\text{Bijective}}\left(\mathord{\text{lerayHirsch}}\left(\theta, S\right)\right)
$$

**Lean declaration (line 83)**

```lean
abbrev IsLerayHirschBasis S := Bijective (lerayHirsch θ S)
```

## `lerayHirsch_single`

**Lemma**

For any parameter $i$, $x$, $\mathord{\text{lerayHirsch}}\left(\theta, S, \mathord{\text{.single}}\left(i, x\right)\right)$ equals $\mathord{\text{.comp}}\left(\mathord{\text{.map}}\left(\Phi, x\right), \theta\left(i\right).\mathord{\text{toTotalH}}\right)$.

$$
\begin{gathered}
\forall\, i, x, \\
\mathord{\text{lerayHirsch}}\left(\theta, S, \mathord{\text{.single}}\left(i, x\right)\right) = \mathord{\text{.comp}}\left(\mathord{\text{.map}}\left(\Phi, x\right), \theta\left(i\right).\mathord{\text{toTotalH}}\right)
\end{gathered}
$$

**Lean declaration (line 85)**

```lean
lemma lerayHirsch_single i x : lerayHirsch θ S (.single i x) =
  .comp (.map Φ x) (θ i).toTotalH
```

## `lerayHirsch_naturality`

**Lemma**

For any parameter $A'$, $C'$, parameter $\mathord{\text{Φ'}}$, parameter $G'$, $T$, $F'$, $\mathord{\text{θ'}}$, parameter of type $\mathord{\text{TotalH}}\left(S, G\right) \mathbin{\text{→+}} \mathord{\text{TotalH}}\left(T, G'\right)$ $r$, parameter of type $\mathord{\text{\_}} \mathbin{\text{→+}} \mathord{\text{TotalH}}\left(\mathord{\text{\_}}, F'\right)$ $r'$, parameter $w$, assuming an instance of $\mathord{\text{Category}}\left(A'\right)$ is available and an instance of $\mathord{\text{Category}}\left(C'\right)$ is available and an instance of $\mathord{@}\mathord{\text{IsExactFunctor}}\left(A', C', \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{Φ'}}\right)$ is available and For any parameter $i$, $x$, $\mathord{\text{mapThenComp}}\left(\mathord{\text{Φ'}}, \mathord{\text{DirectSum.of}}\left(\mathord{\text{\_}}, d\left(i\right), \mathord{\text{θ'}}\left(i\right)\right), r\left(x\right)\right)$ equals $r'\left(\mathord{\text{mapThenComp}}\left(\Phi, \theta\left(i\right).\mathord{\text{toTotalH}}, x\right)\right)$ (denoted by $h$), $\mathord{\text{lerayHirsch}}\left(\mathord{\text{θ'}}, T, \mathord{\text{w.mapRange}}\left(r, \mathord{\text{r.map\_zero}}\right)\right)$ equals $r'\left(\mathord{\text{lerayHirsch}}\left(\theta, S, w\right)\right)$.

$$
\begin{gathered}
\forall\, A', C',\; \left[\mathord{\text{Category}}\left(A'\right)\right],\; \left[\mathord{\text{Category}}\left(C'\right)\right],\; \mathord{\text{Φ'}},\; \left[\mathord{@}\mathord{\text{IsExactFunctor}}\left(A', C', \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{Φ'}}\right)\right],\; G', T, F', \mathord{\text{θ'}},\; r : \mathord{\text{TotalH}}\left(S, G\right) \mathbin{\text{→+}} \mathord{\text{TotalH}}\left(T, G'\right),\; r' : \mathord{\text{\_}} \mathbin{\text{→+}} \mathord{\text{TotalH}}\left(\mathord{\text{\_}}, F'\right),\; h : \forall\, i, x,\quad \mathord{\text{mapThenComp}}\left(\mathord{\text{Φ'}}, \mathord{\text{DirectSum.of}}\left(\mathord{\text{\_}}, d\left(i\right), \mathord{\text{θ'}}\left(i\right)\right), r\left(x\right)\right) = r'\left(\mathord{\text{mapThenComp}}\left(\Phi, \theta\left(i\right).\mathord{\text{toTotalH}}, x\right)\right),\; w, \\
\mathord{\text{lerayHirsch}}\left(\mathord{\text{θ'}}, T, \mathord{\text{w.mapRange}}\left(r, \mathord{\text{r.map\_zero}}\right)\right) = r'\left(\mathord{\text{lerayHirsch}}\left(\theta, S, w\right)\right)
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
lemma lerayHirsch_naturality {A' C'} [Category A'] [Category C'] {Φ'} [@IsExactFunctor A' C' _ _ Φ']
  {G' T F' θ'} (r : TotalH S G →+ TotalH T G') {r' : _ →+ TotalH _ F'} (h : ∀ i x,
  mapThenComp Φ' (DirectSum.of _ (d i) (θ' i)) (r x) = r' (mapThenComp Φ (θ i).toTotalH x)) w :
  lerayHirsch θ' T (w.mapRange r r.map_zero) = r' (lerayHirsch θ S w)
```

## `lerayHirsch_mapRange_comp`

**Lemma**

For any parameter $\xi$, $\zeta$, parameter $w$, assuming $\mathord{\text{TotalH.map}}\left(\Phi, \xi\right)$ equals $\zeta$ (denoted by $k$), $\mathord{\text{lerayHirsch}}\left(\theta, S', \mathord{\text{w.mapRange}}\left(\mathord{\text{\_}}, \mathord{\text{TotalH.comp}}\left(\xi\right).\mathord{\text{map\_zero}}\right)\right)$ equals $\mathord{\text{.comp}}\left(\zeta, \mathord{\text{lerayHirsch}}\left(\theta, S, w\right)\right)$.

$$
\begin{gathered}
\forall\, \xi, \zeta,\; k : \mathord{\text{TotalH.map}}\left(\Phi, \xi\right) = \zeta,\; w, \\
\mathord{\text{lerayHirsch}}\left(\theta, S', \mathord{\text{w.mapRange}}\left(\mathord{\text{\_}}, \mathord{\text{TotalH.comp}}\left(\xi\right).\mathord{\text{map\_zero}}\right)\right) = \mathord{\text{.comp}}\left(\zeta, \mathord{\text{lerayHirsch}}\left(\theta, S, w\right)\right)
\end{gathered}
$$

**Lean declaration (line 94)**

```lean
lemma lerayHirsch_mapRange_comp {ξ ζ} (k : TotalH.map Φ ξ = ζ) w :
  lerayHirsch θ S' (w.mapRange _ (TotalH.comp ξ).map_zero) =
  .comp ζ (lerayHirsch θ S w)
```

## `degreeTrunc`

> The truncation of finitely supported families (w_i) in total Ext(S, G) to total degree below
> n: in w_i, keep the components of degree e with e + d_i < n.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 100)**

```lean
@[aesop simp] def degreeTrunc (d : I → ℕ) n := (finsuppLequivDFinsupp (M := TotalH S G) ℤ).symm.conj
  (DFinsupp.mapRange.linearMap fun i ↦ lmap (if · + d i < n then .id else 0))
```

## `degreeTrunc_comp_precomp`

This declaration is shown in the original Lean. Unsupported term have.

**Lean declaration (line 103)**

```lean
lemma degreeTrunc_comp_precomp (ξ : @H C _ M N e) : have φ := mapRange.linearMap (TotalH.comp (F :=
    F) ξ.toTotalH).toIntLinearMap; φ ∘ₗ degreeTrunc d n =
    degreeTrunc d (n + e) ∘ₗ φ := by aesop (add safe (by omega))
```

## `degreeTrunc_comp_lerayHirsch`

This declaration is shown in the original Lean. Unsupported term have.

**Lean declaration (line 107)**

```lean
lemma degreeTrunc_comp_lerayHirsch S n : have φ := lsingle () ∘ₗ lerayHirsch θ S; φ ∘ₗ degreeTrunc d
    n = degreeTrunc 0 n ∘ₗ φ := by aesop (add simp lerayHirsch)
```

## `truncMap`

> For a linear map φ of families commuting with the truncations `degreeTrunc`, its
> restriction from families of total degree below n to families of total degree below m.

This declaration is shown in the original Lean. Unsupported term show.

**Lean declaration (line 112)**

```lean
def truncMap {J b m φ} (h : φ ∘ₗ @degreeTrunc A _ G S I d n = @degreeTrunc C _ F N J b m ∘ₗ φ) :=
  show (.of (degreeTrunc d n).range : Ab) →+ (.of (degreeTrunc b m).range : Ab) from
  (φ.restrict (by simp_all [LinearMap.ext_iff])).toAddMonoidHom
```

## `bijective_lerayHirsch_iff`

**Lemma**

$\mathord{\text{IsLerayHirschBasis}}\left(\theta, S\right)$ holds if and only if $\mathord{\text{AllBijective}}\left(\left(\mathord{\text{truncMap}} \mathbin{<\!|} \mathord{\text{degreeTrunc\_comp\_lerayHirsch}}\left(\theta, S, \mathord{\cdot}\right)\right)\right)$ holds.

$$
\mathord{\text{IsLerayHirschBasis}}\left(\theta, S\right) \iff \mathord{\text{AllBijective}}\left(\left(\mathord{\text{truncMap}} \mathbin{<\!|} \mathord{\text{degreeTrunc\_comp\_lerayHirsch}}\left(\theta, S, \mathord{\cdot}\right)\right)\right)
$$

**Lean declaration (line 118)**

```lean
lemma bijective_lerayHirsch_iff : IsLerayHirschBasis θ S ↔ AllBijective (truncMap <|
  degreeTrunc_comp_lerayHirsch θ S ·)
```

## `truncMap.exact_of_exact`

**Lemma**

For any parameter $\xi$, $\zeta$, parameter of type $\mathord{\text{Exact}}\left(\mathord{\text{TotalH.comp}}\left(\mathord{\text{DirectSum.of}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \xi\right)\right), \mathord{@}\mathord{\text{TotalH.comp}}\left(C, \mathord{\text{\_}}, S, M, F, \mathord{\text{DirectSum.of}}\left(\mathord{\text{\_}}, n, \zeta\right)\right)\right)$ $h$, parameter $m$, $\mathord{\text{Exact}}\left(\mathord{\text{truncMap}}\left(\mathord{@}\mathord{\text{degreeTrunc\_comp\_precomp}}\left(C, \mathord{\text{\_}}, m, e, F, N, M, I, d, \xi\right)\right), \mathord{\text{truncMap}}\left(\mathord{\text{degreeTrunc\_comp\_precomp}}\left(\zeta\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \xi, \zeta,\; h : \mathord{\text{Exact}}\left(\mathord{\text{TotalH.comp}}\left(\mathord{\text{DirectSum.of}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \xi\right)\right), \mathord{@}\mathord{\text{TotalH.comp}}\left(C, \mathord{\text{\_}}, S, M, F, \mathord{\text{DirectSum.of}}\left(\mathord{\text{\_}}, n, \zeta\right)\right)\right),\; m, \\
\mathord{\text{Exact}}\left(\mathord{\text{truncMap}}\left(\mathord{@}\mathord{\text{degreeTrunc\_comp\_precomp}}\left(C, \mathord{\text{\_}}, m, e, F, N, M, I, d, \xi\right)\right), \mathord{\text{truncMap}}\left(\mathord{\text{degreeTrunc\_comp\_precomp}}\left(\zeta\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 127)**

```lean
lemma truncMap.exact_of_exact {ξ ζ} (h : Exact (TotalH.comp (DirectSum.of _ _ ξ)) (@TotalH.comp C _
  S M F (DirectSum.of _ n ζ))) m : Exact (truncMap (@degreeTrunc_comp_precomp C _ m e F N M I d ξ))
  (truncMap (degreeTrunc_comp_precomp ζ))
```

## `truncMap.longExact`

> For a short exact sequence X, the long exact sequence whose n-th terms are the finitely
> supported families in total Ext(X₃, G), Ext(X₂, G), Ext(X₁, G) of total degree below n.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 135)**

```lean
def truncMap.longExact := LongExactSeq.mk _ _ _ (by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ _; ext; aesop)
  (exact_of_exact (d := d) (exact_triangle h G).1) (exact_of_exact (exact_triangle h _).2.1)
  (exact_of_exact (exact_triangle ..).2.2)
```

## `lerayHirsch.longExact_hom`

> For a short exact sequence X, the Leray–Hirsch maps of θ, truncated to total degree below n,
> form a morphism from the long exact sequence `truncMap.longExact` of families in Ext(X, G) to
> that of total Ext(ΦX, F), truncated likewise.

This declaration is shown in the original Lean. Unsupported term have.

**Lean declaration (line 142)**

```lean
lemma lerayHirsch.longExact_hom : have t {S} n := truncMap (degreeTrunc_comp_lerayHirsch θ S
    n); (truncMap.longExact h).Hom (truncMap.longExact (h.map_of_exact Φ)) t t t :=
  by constructor <;> intros <;> apply_rules [Subtype.ext, Eq.trans _ mapRange_single.symm,
  congrArg (single _), lerayHirsch_mapRange_comp] <;> aesop
```

## `lerayHirsch.devissage`

> The Leray–Hirsch maps of θ, truncated to total degree below n, satisfy `Devissage`: the
> five lemma and the four lemmas hold for them along short exact sequences of functors S.

**Lemma**

$\mathord{\text{Devissage}}\left(\left(\mathord{\text{truncMap}} \mathbin{<\!|} \mathord{\text{degreeTrunc\_comp\_lerayHirsch}}\left(\theta, \mathord{\cdot}, \mathord{\cdot}\right)\right)\right)$ holds.

$$
\mathord{\text{Devissage}}\left(\left(\mathord{\text{truncMap}} \mathbin{<\!|} \mathord{\text{degreeTrunc\_comp\_lerayHirsch}}\left(\theta, \mathord{\cdot}, \mathord{\cdot}\right)\right)\right)
$$

**Lean declaration (line 149)**

```lean
lemma lerayHirsch.devissage : Devissage (truncMap <| degreeTrunc_comp_lerayHirsch θ · ·)
```

## `isClosedClass_lerayHirsch`

**Lemma**

$\mathord{\text{IsClosedClass}}\left(\left(\mathord{\text{IsLerayHirschBasis}}\left(\theta, \mathord{\cdot}\right)\right)\right)$ holds.

$$
\mathord{\text{IsClosedClass}}\left(\left(\mathord{\text{IsLerayHirschBasis}}\left(\theta, \mathord{\cdot}\right)\right)\right)
$$

**Lean declaration (line 154)**

```lean
lemma isClosedClass_lerayHirsch : IsClosedClass (IsLerayHirschBasis
  θ ·)
```

## `Devissage.bijective_of_sigma_repr`

> Dévissage: if maps f(S, n) satisfy `Devissage` and are bijective in all degrees for S =
> ℤ[Y], Y any disjoint union of representable functors, then they are bijective in all degrees
> for every S.

**Lemma**

For any parameter $A$, $B$, $f$, parameter of type $\mathord{@}\mathord{\text{Devissage}}\left(C, \mathord{\text{\_}}, A, B, f\right)$ $h$, parameter of type $\forall\, \iota,\;c : \iota \to C,\quad \mathord{\text{AllBijective}}\left(\left(f\left(\left(\mathord{\text{freeAb.obj}}\left(\left(\mathord{\text{sigma}}\left(\left(\mathord{\text{reprBy}} \mathbin{<\!|} c\left(\mathord{\cdot}\right)\right)\right)\right)\right)\right)\right)\right)\right)$ $k$, parameter $S$, $\mathord{\text{AllBijective}}\left(f\left(S\right)\right)$ holds.

$$
\begin{gathered}
\forall\, A, B, f,\; h : \mathord{@}\mathord{\text{Devissage}}\left(C, \mathord{\text{\_}}, A, B, f\right),\; k : \forall\, \iota,\;c : \iota \to C,\quad \mathord{\text{AllBijective}}\left(\left(f\left(\left(\mathord{\text{freeAb.obj}}\left(\left(\mathord{\text{sigma}}\left(\left(\mathord{\text{reprBy}} \mathbin{<\!|} c\left(\mathord{\cdot}\right)\right)\right)\right)\right)\right)\right)\right)\right),\; S, \\
\mathord{\text{AllBijective}}\left(f\left(S\right)\right)
\end{gathered}
$$

**Lean declaration (line 160)**

```lean
lemma Devissage.bijective_of_sigma_repr {A B f} (h : @Devissage C _ A B f) (k : ∀ ι (c : ι → C),
  AllBijective (f (freeAb.obj (sigma (reprBy <| c ·))))) S : AllBijective (f S)
```

## `lerayHirsch_bijective_of_repr`

> Let θ be a finite family of classes in Ext(G∘φ, F), for a functor φ. If the Leray–Hirsch map
> `lerayHirsch` is bijective at ℤ[h_c] for every object c of the target of φ, it is
> bijective at every S.
> 
> Known result: Leray–Hirsch theorem: a local basis of cohomology classes is a global basis (Ext
> form).

**Lemma**

For any parameter $\varphi$, parameter of type $\forall\, i,\quad H\left(\mathord{\text{restrictAlong}}\left(\varphi, G\right), F, d\left(i\right)\right)$ $\theta$, parameter of type $\forall\, c,\quad \mathord{\text{IsLerayHirschBasis}}\left(\theta, \mathord{\text{freeAb}}\left(\mathord{\text{reprBy}}\left(c\right)\right)\right)$ $h$, parameter $S$, assuming an instance of $\mathord{\text{Finite}}\left(I\right)$ is available, $\mathord{\text{IsLerayHirschBasis}}\left(\theta, S\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Finite}}\left(I\right)\right],\; \varphi,\; \theta : \forall\, i,\quad H\left(\mathord{\text{restrictAlong}}\left(\varphi, G\right), F, d\left(i\right)\right),\; h : \forall\, c,\quad \mathord{\text{IsLerayHirschBasis}}\left(\theta, \mathord{\text{freeAb}}\left(\mathord{\text{reprBy}}\left(c\right)\right)\right),\; S, \\
\mathord{\text{IsLerayHirschBasis}}\left(\theta, S\right)
\end{gathered}
$$

**Lean declaration (line 172)**

```lean
lemma lerayHirsch_bijective_of_repr [Finite I] {φ} {θ : ∀ i, H (restrictAlong φ G) F (d i)} (h :
  ∀ c, IsLerayHirschBasis θ (freeAb
  (reprBy c))) S : IsLerayHirschBasis θ S
```

## `surjective_and_dies_of_quotient_sieve`

> Let φ be fully faithful, R the sieve of f on A with φf factoring through q: φA → b, uniquely,
> and H(h_b, F) → H(h_b∘φ, F∘φ) bijective. If F(q) is onto, H^n(h_A, F∘φ) surjects onto H^n(R, F∘φ);
> sections killed by R are killed by q.

**Lemma**

For any parameter $A$, parameter of type $\mathord{\text{Subfunctor}}\left(\mathord{\text{reprBy}}\left(A\right)\right)$ $R$, parameter $b$, parameter of type $\varphi\left(A\right) \longrightarrow b$ $q$, parameter of type $\mathord{\text{IsAcyclicAt}}\left(\varphi, F, b\right)$ $h$, assuming an instance of $\mathord{\text{φ.Full}}$ is available and an instance of $\mathord{\text{φ.Faithful}}$ is available and For any parameter $d$, parameter $f$, if $\left\langle f \right\rangle$ belongs to $R\left(d\right)$, then There is a unique parameter $g$ such that $q \gg g$ equals $\mathord{\text{φ.map}}\left(f\right)$ (denoted by $r$) and For any parameter $d$, parameter $f$, $g$, if $q \gg g$ equals $\mathord{\text{φ.map}}\left(f\right)$, then $\left\langle f \right\rangle$ belongs to $R\left(d\right)$ (denoted by $z$), (if $\mathord{\text{Surjective}}\left(\mathord{\text{F.map}}\left(q\right)\right)$ holds, then For any parameter $n$, $\mathord{\text{Surjective}}\left(\mathord{\text{H.map}}\left(\varphi \mathbin{\text{⋙}} F, \mathord{\text{freeAb.map}}\left(\mathord{\text{R.ι}}\right), n\right)\right)$ holds) and (For any parameter $x$, if (For any parameter $d$, $f$, if $\left\langle f \right\rangle$ belongs to $R\left(d\right)$, then $\left(\varphi \mathbin{\text{⋙}} F\right).\mathord{\text{map}}\left(f, x\right)$ equals $0$), then $\mathord{\text{F.map}}\left(q, x\right)$ equals $0$).

$$
\begin{gathered}
\forall\, A,\; R : \mathord{\text{Subfunctor}}\left(\mathord{\text{reprBy}}\left(A\right)\right),\; \left[\mathord{\text{φ.Full}}\right],\; \left[\mathord{\text{φ.Faithful}}\right],\; b,\; q : \varphi\left(A\right) \longrightarrow b,\; r : \forall\, d,\;f,\quad \left\langle f \right\rangle \in R\left(d\right) \Longrightarrow \left(\exists!\, g,\quad q \gg g = \mathord{\text{φ.map}}\left(f\right)\right),\; z : \forall\, d,\;f, g,\quad q \gg g = \mathord{\text{φ.map}}\left(f\right) \Longrightarrow \left\langle f \right\rangle \in R\left(d\right),\; h : \mathord{\text{IsAcyclicAt}}\left(\varphi, F, b\right), \\
\left(\mathord{\text{Surjective}}\left(\mathord{\text{F.map}}\left(q\right)\right) \Longrightarrow \left(\forall\, n,\quad \mathord{\text{Surjective}}\left(\mathord{\text{H.map}}\left(\varphi \mathbin{\text{⋙}} F, \mathord{\text{freeAb.map}}\left(\mathord{\text{R.ι}}\right), n\right)\right)\right)\right) \land \left(\forall\, x,\quad \left(\forall\, d, f,\quad \left\langle f \right\rangle \in R\left(d\right) \Longrightarrow \left(\varphi \mathbin{\text{⋙}} F\right).\mathord{\text{map}}\left(f, x\right) = 0\right) \Longrightarrow \mathord{\text{F.map}}\left(q, x\right) = 0\right)
\end{gathered}
$$

**Lean declaration (line 201)**

```lean
lemma surjective_and_dies_of_quotient_sieve {A} {R :
  Subfunctor (reprBy A)} [φ.Full] [φ.Faithful] {b} (q : φ A ⟶ b) (r : ∀ {d} f,
  ⟨f⟩ ∈ R d → ∃! g, q ≫ g = φ.map f) (z : ∀ {d} f g, q ≫ g = φ.map f → ⟨f⟩ ∈ R d) (h : IsAcyclicAt φ
  F b) : (Surjective (F.map q) → ∀ n, Surjective (H.map (φ ⋙ F) (freeAb.map R.ι) n)) ∧ ∀ x, (∀ d f,
  ⟨f⟩ ∈ R d → (φ ⋙ F).map f x = 0) → F.map q x = 0
```

## `sectionLift`

> For φ: C' → C and a section q of X∘φ, the functor a ↦ (φ(a), q(a)) from C' to the category
> of elements of X.

**Definition**

Given parameter of type $\left(\varphi \mathbin{\text{⋙}} X\right).\mathord{\text{sections}}$ $q$, define $\mathord{\text{sectionLift}}\left(q\right)$ as $\mathord{\text{.mk}}\left(\left(\mathord{\text{X.elementsMk}}\left(\mathord{\text{\_}}\right) \mathbin{<\!|} \mathord{\text{q.1}}\left(\mathord{\cdot}\right)\right), \left(\left\langle \mathord{\text{\_}}, \mathord{\text{q.2}}\left(\mathord{\cdot}\right) \right\rangle\right)\right)$ with values of type $C' \mathbin{\text{⥤}} \mathord{\text{X.Elements}}$.

$$
\mathord{\text{sectionLift}}\left(q\right) = \mathord{\text{.mk}}\left(\left(\mathord{\text{X.elementsMk}}\left(\mathord{\text{\_}}\right) \mathbin{<\!|} \mathord{\text{q.1}}\left(\mathord{\cdot}\right)\right), \left(\left\langle \mathord{\text{\_}}, \mathord{\text{q.2}}\left(\mathord{\cdot}\right) \right\rangle\right)\right)
$$

**Lean declaration (line 217)**

```lean
def sectionLift (q : (φ ⋙ X).sections) : C' ⥤ X.Elements :=
  .mk (X.elementsMk _ <| q.1 ·) (⟨_, q.2 ·⟩)
```

## `sectionMap`

> For a section q of a set-valued functor X, the morphism from the constant one-point functor
> to X sending the point at c to q(c).

**Definition**

Given parameter of type $\mathord{\text{X.sections}}$ $q$, define $\mathord{\text{sectionMap}}\left(q\right)$ as $\mathord{\text{X.sectionsEquivHom}}\left(\mathord{\text{\_}}, q\right)$ with values of type $\mathord{\text{pointFunctor}}\left(C\right) \longrightarrow X$.

$$
\mathord{\text{sectionMap}}\left(q\right) = \mathord{\text{X.sectionsEquivHom}}\left(\mathord{\text{\_}}, q\right)
$$

**Lean declaration (line 222)**

```lean
def sectionMap (q : X.sections) : pointFunctor C ⟶ X := X.sectionsEquivHom _ q
```

## `elementsProj`

> For a set-valued functor X on C, the projection (c, x) ↦ c from the category of elements of
> X, pairs with x ∈ X(c), to C.

**Abbreviation**

Given parameter of type $C \mathbin{\text{⥤}} \mathord{\text{Type}}\left(1\right)$ $X$, define $\mathord{\text{elementsProj}}\left(X\right)$ as $\pi\left(X\right)$.

$$
\mathord{\text{elementsProj}}\left(X\right) = \pi\left(X\right)
$$

**Lean declaration (line 226)**

```lean
abbrev elementsProj (X : C ⥤ Type 1) := π X
```

## `Comparison.HasUnivPoints.on_elements`

**Lemma**

For any parameter $E'$, parameter of type $E' \longrightarrow \mathord{\text{\_}}$ $u$, parameter of type $\mathord{\text{c.HasUnivPoints}}\left(u\right)$ $h$, $\mathord{\text{HasUnivPoints}}\left(\left(F := \mathord{\text{\_root\_.elementsProj}}\left(X\right) \mathbin{\text{⋙}} F\right), \left\langle \mathord{\text{Functor.Elements.precomp}}\left(\mathord{\text{\_}}, X\right), \mathord{\text{\_root\_.elementsProj}}\left(\mathord{\text{\_}}\right).\mathord{\text{whiskerLeft}}\left(\mathord{\text{c.coeffHom}}\right) \right\rangle, \left(Y := \mathord{\text{\_root\_.elementsProj}}\left(X\right) \mathbin{\text{⋙}} E\right), \mathord{\text{\_root\_.elementsProj}}\left(\mathord{\text{\_}}\right).\mathord{\text{whiskerLeft}}\left(u\right)\right)$ holds.

$$
\begin{gathered}
\forall\, E',\; u : E' \longrightarrow \mathord{\text{\_}},\; h : \mathord{\text{c.HasUnivPoints}}\left(u\right), \\
\mathord{\text{HasUnivPoints}}\left(\left(F := \mathord{\text{\_root\_.elementsProj}}\left(X\right) \mathbin{\text{⋙}} F\right), \left\langle \mathord{\text{Functor.Elements.precomp}}\left(\mathord{\text{\_}}, X\right), \mathord{\text{\_root\_.elementsProj}}\left(\mathord{\text{\_}}\right).\mathord{\text{whiskerLeft}}\left(\mathord{\text{c.coeffHom}}\right) \right\rangle, \left(Y := \mathord{\text{\_root\_.elementsProj}}\left(X\right) \mathbin{\text{⋙}} E\right), \mathord{\text{\_root\_.elementsProj}}\left(\mathord{\text{\_}}\right).\mathord{\text{whiskerLeft}}\left(u\right)\right)
\end{gathered}
$$

**Lean declaration (line 228)**

```lean
lemma Comparison.HasUnivPoints.on_elements {E'} {u : E' ⟶ _} (h : c.HasUnivPoints u) :
  HasUnivPoints (F := _root_.elementsProj X ⋙ F) ⟨Functor.Elements.precomp _ X, (_root_.elementsProj
  _).whiskerLeft c.coeffHom⟩ (Y := _root_.elementsProj X ⋙ E) ((_root_.elementsProj _).whiskerLeft
  u)
```

## `hasUnivPoints_reprBy_elements`

> For an element a = (c, x) of E, the forgetful map from morphisms out of a to morphisms out
> of c has universal points (`Comparison.HasUnivPoints`) for the restriction of G to the category of
> elements of E.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 238)**

```lean
lemma hasUnivPoints_reprBy_elements (a : E.Elements) :
  HasUnivPoints (.restrict (elementsProj E) G) (Y := reprBy a.1) (Y' := reprBy a) {app _
  := ↾(⟨·.1.1⟩)} := (⟨E.elementsMk · _, ⟨⟨·.1, rfl⟩⟩, 𝟙 _, by aesop, by
  rintro _ ⟨_, e⟩ f ⟨⟩; use ⟨f, E.map_comp_apply .. ▸ e⟩; aesop, by simpa using! bijective_id⟩)
```

## `tautSection`

> The tautological section (c, x) ↦ x of the pull-back of X to its own category of elements.

**Definition**

define $\mathord{\text{tautSection}}$ as $\mathord{\text{sectionMap}}\left(\left\langle \mathord{\text{\_}}, \left(\mathord{\cdot}.2\right) \right\rangle\right)$ with values of type $\mathord{\text{pointFunctor}}\left(\mathord{\text{\_}}\right) \longrightarrow \mathord{\text{elementsProj}}\left(X\right) \mathbin{\text{⋙}} X$.

$$
\mathord{\text{tautSection}} = \mathord{\text{sectionMap}}\left(\left\langle \mathord{\text{\_}}, \left(\mathord{\cdot}.2\right) \right\rangle\right)
$$

**Lean declaration (line 244)**

```lean
def tautSection : pointFunctor _ ⟶ elementsProj X ⋙ X := sectionMap ⟨_, (·.2)⟩
```

## `hasUnivPoints_elements`

> For the restriction of a coefficient G to the category of elements (c, x) of X, the map from
> the one-point functor to the pull-back of X given by the tautological section (c, x) ↦ x has
> universal points (`Comparison.HasUnivPoints`).

**Lemma**

$\mathord{\text{HasUnivPoints}}\left(\mathord{\text{.restrict}}\left(\mathord{\text{elementsProj}}\left(X\right), G\right), \mathord{\text{tautSection}}\right)$ holds.

$$
\mathord{\text{HasUnivPoints}}\left(\mathord{\text{.restrict}}\left(\mathord{\text{elementsProj}}\left(X\right), G\right), \mathord{\text{tautSection}}\right)
$$

**Lean declaration (line 249)**

```lean
lemma hasUnivPoints_elements : HasUnivPoints (.restrict (elementsProj X) G) tautSection
```

## `isBijective_relFreeAb_taut`

**Lemma**

For any parameter $U$, $\mathord{\text{IsBijective}}\left(\mathord{\text{.restrict}}\left(\mathord{\text{elementsProj}}\left(X\right), G\right), \left(N := \mathord{\text{\_root\_.relFreeAb}}\left(U\right)\right), \mathord{\text{relFreeAb.map}}\left(\left(U := \mathord{\text{U.whisker}}\left(\mathord{\text{\_}}\right)\right), \mathord{\text{tautSection}}, \mathord{\text{le\_rfl}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, U, \\
\mathord{\text{IsBijective}}\left(\mathord{\text{.restrict}}\left(\mathord{\text{elementsProj}}\left(X\right), G\right), \left(N := \mathord{\text{\_root\_.relFreeAb}}\left(U\right)\right), \mathord{\text{relFreeAb.map}}\left(\left(U := \mathord{\text{U.whisker}}\left(\mathord{\text{\_}}\right)\right), \mathord{\text{tautSection}}, \mathord{\text{le\_rfl}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 253)**

```lean
lemma isBijective_relFreeAb_taut U : IsBijective (.restrict (elementsProj X) G) (N :=
  _root_.relFreeAb U) (relFreeAb.map (U := U.whisker _) tautSection le_rfl)
```

## `bijective_total_iff_isBijective`

**Lemma**

For any parameter of type $N' \longrightarrow \mathord{\text{c.φ}} \mathbin{\text{⋙}} N$ $\alpha$, $\mathord{\text{Bijective}}\left(x \mapsto \mathord{\text{pullbackAlong}}\left(\alpha, \mathord{\text{.mapThenComp}}\left(\mathord{\text{restrictAlong}}\left(\mathord{\text{\_}}\right), \mathord{\text{.homClass}}\left(\mathord{\text{c.coeffHom}}\right), x\right)\right)\right)$ holds if and only if $\mathord{\text{c.IsBijective}}\left(\alpha\right)$ holds.

$$
\begin{gathered}
\forall\, \alpha : N' \longrightarrow \mathord{\text{c.φ}} \mathbin{\text{⋙}} N, \\
\mathord{\text{Bijective}}\left(x \mapsto \mathord{\text{pullbackAlong}}\left(\alpha, \mathord{\text{.mapThenComp}}\left(\mathord{\text{restrictAlong}}\left(\mathord{\text{\_}}\right), \mathord{\text{.homClass}}\left(\mathord{\text{c.coeffHom}}\right), x\right)\right)\right) \iff \mathord{\text{c.IsBijective}}\left(\alpha\right)
\end{gathered}
$$

**Lean declaration (line 259)**

```lean
lemma bijective_total_iff_isBijective {α : N' ⟶ c.φ ⋙ N} :
  (Bijective fun x ↦ pullbackAlong α (.mapThenComp (restrictAlong _) (.homClass c.coeffHom) x)) ↔
  c.IsBijective α
```

## `sliceEquiv`

> The additive isomorphism from total Ext(N ⊗ ℤ[X], F) to total Ext(N, F) on the category of
> elements of X: restrict, then precompose with n ↦ n ⊗ [tautological point].

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 269)**

```lean
def sliceEquiv : TotalH (abTensor N (freeAb X)) F ≃+ TotalH (elementsProj X ⋙ N)
  (elementsProj X ⋙ F) := .ofBijective ((TotalH.comp _).comp (map (restrictAlong _)))
  (by simpa [mapThenComp] using! IsBijective.bijective_totalH ((devissage (.restrict ..)
  (abTensor.flip (freeAb X)) ((restrictAlong _).whiskerLeft
  (tensorPoint (freeAbMap tautSection)))).bijective_of_sigma_repr (fun _ _ ↦ (IsCohomEquiv.of_isIso
  (freeAb.prod ..)).bij.trans (hasUnivPoints_elements.isBijective_of_isPullback (v :=
  lift (𝟙 _) (toUnit _ ≫ tautSection)) (toUnit (_ ⋙ sigma _)) (snd ..) (isPullback_iff.2
  ⟨by tauto, fun _ _ _ ↦ (⟨_, ⟨rfl, Prod.ext rfl ·.symm⟩, by bound⟩)⟩))) N))
```

## `InvertsPrime`

> A is an absolutely integrally closed local domain (`IsAICLocal`) in which the prime
> number ℓ is invertible; a class that determines ℓ from A.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 282)**

```lean
class InvertsPrime (ℓ : outParam ℕ) extends ThePrime ℓ,
  IsAICLocal A where isUnit_prime : IsUnit (ℓ : A)
```

## `TestOver`

> The category of tests over A: the full subcategory of commutative A-algebras whose
> underlying rings are test rings.

**Abbreviation**

define $\mathord{\text{TestOver}}$ as $\mathord{@}\mathord{\text{FullSubcategory}}\left(\mathord{\text{CommAlg}}\left(A\right), \mathord{\text{\_}}, \left(\mathord{\text{IsTest}}\left(\mathord{\cdot}\right)\right)\right)$.

$$
\mathord{\text{TestOver}} = \mathord{@}\mathord{\text{FullSubcategory}}\left(\mathord{\text{CommAlg}}\left(A\right), \mathord{\text{\_}}, \left(\mathord{\text{IsTest}}\left(\mathord{\cdot}\right)\right)\right)
$$

**Lean declaration (line 287)**

```lean
abbrev TestOver := @FullSubcategory (CommAlg A) _ (IsTest ·)
```

## `TestOver.toTest`

> The functor from tests over A to test rings that forgets the A-algebra structure.

**Definition**

define $\mathord{\text{TestOver.toTest}}$ as $\mathord{\text{lift}}\left(\mathord{\text{\_}}, \iota\left(\mathord{\text{\_}}\right) \mathbin{\text{⋙}} \mathord{\text{forget₂}}\,\ldots, \left(\mathord{\cdot}.2\right)\right)$ with values of type $\mathord{\text{TestOver}}\left(A\right) \mathbin{\text{⥤}} \mathord{\text{TestRing}}$.

$$
\mathord{\text{TestOver.toTest}} = \mathord{\text{lift}}\left(\mathord{\text{\_}}, \iota\left(\mathord{\text{\_}}\right) \mathbin{\text{⋙}} \mathord{\text{forget₂}}\,\ldots, \left(\mathord{\cdot}.2\right)\right)
$$

**Lean declaration (line 290)**

```lean
def TestOver.toTest : TestOver A ⥤ TestRing := lift _ (ι _ ⋙ forget₂ ..) (·.2)
```

## `locConstAlong`

> For g from C to tests over A, the functor sending c to the abelian group of locally constant
> functions Spec g(c) → ℤ/ℓ.

**Abbreviation**

Given parameter $\mathord{\text{ℓ}}$, parameter of type $C \mathbin{\text{⥤}} \mathord{\text{TestOver}}\left(A\right)$ $g$, an instance of $\mathord{\text{InvertsPrime}}\left(A, \mathord{\text{ℓ}}\right)$ is available, define $\mathord{\text{locConstAlong}}\left(\mathord{\text{ℓ}}, g\right)$ as $g \mathbin{\text{⋙}} \mathord{\text{TestOver.toTest}}\left(A\right) \mathbin{\text{⋙}} \mathord{\text{locConstCoeff}}\left(\left\langle \mathord{\text{ZMod}}\left(\mathord{\text{ℓ}}\right) \right\rangle\right)$.

$$
\mathord{\text{locConstAlong}}\left(\mathord{\text{ℓ}}, g\right) = g \mathbin{\text{⋙}} \mathord{\text{TestOver.toTest}}\left(A\right) \mathbin{\text{⋙}} \mathord{\text{locConstCoeff}}\left(\left\langle \mathord{\text{ZMod}}\left(\mathord{\text{ℓ}}\right) \right\rangle\right)
$$

**Lean declaration (line 296)**

```lean
abbrev locConstAlong {ℓ} (g : C ⥤ TestOver A) [InvertsPrime A ℓ] :=
  g ⋙ TestOver.toTest A ⋙ locConstCoeff ⟨ZMod ℓ⟩
```

## `ringOf`

> For a functor g from C to tests over A, the functor sending c to the commutative ring
> underlying g(c).

**Abbreviation**

define $\mathord{\text{ringOf}}$ as $g \mathbin{\text{⋙}} \mathord{\text{TestOver.toTest}}\left(A\right) \mathbin{\text{⋙}} \mathord{\text{testIncl}}$.

$$
\mathord{\text{ringOf}} = g \mathbin{\text{⋙}} \mathord{\text{TestOver.toTest}}\left(A\right) \mathbin{\text{⋙}} \mathord{\text{testIncl}}
$$

**Lean declaration (line 303)**

```lean
abbrev ringOf := g ⋙ TestOver.toTest A ⋙ testIncl
```

## `TorsionCoeff`

> A coefficient along g: a functor F to abelian groups, killed by ℓ, that satisfies Zariski
> descent (`HasZariskiDescent`) for the rings g(c).

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 307)**

```lean
structure TorsionCoeff [InvertsPrime A ℓ] where
  F : AbFunctor C
  killed c (x : F c) : ℓ • x = 0
  zariski_descent : HasZariskiDescent (ringOf g) F
```

## `IdealFamily`

> For a functor ι from C to commutative rings, ideals I_c of ι(c) such that I_b is generated
> by the image of I_a for every morphism a → b.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 314)**

```lean
structure IdealFamily where
  I c : Ideal (ι c)
  map_eq {a b} f : (I a).map (ι.map f).hom = I b
```

## `killingMaps`

> For an ideal I of ι(c), the subfunctor of Hom(c, −) of the morphisms f: c → d such that ι(f)
> sends I to zero.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 320)**

```lean
def killingMaps {c} (I : Ideal (ι c)) : Subfunctor (reprFunctor ⟨c⟩) :=
  ⟨fun _ ↦ {f | I.map (ι.map f.1).hom = ⊥}, by simp_all [reprFunctor, ← I.map_map]⟩
```

## `Theory`

> A coefficient F such that H^n(Hom(c, −), F) surjects onto the cohomology of the maps killing
> an ideal I, and sections dying on those maps vanish near maximal ideals containing I.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 325)**

```lean
structure Theory extends TorsionCoeff g where
  restrict_surjective c I n :
    Surjective (H.map F (freeAb.map (@killingMaps _ _ (ringOf g) c I).ι) n)
  dies_near c I x : (∀ d f, ⟨f⟩ ∈ killingMaps _ I d → F.map f x = 0) → ∀ m, m.IsMaximal → I ≤ m →
    ∃ a ∉ m, ∀ d f, IsUnit ((ringOf g).map f a) → @F.map c d f x = 0
```

## `IdealFamily.whisker`

> The pull-back of a compatible family of ideals I along a functor φ: C' → C, with ideal
> I_{φ(c')} at the object c'.

**Definition**

Given parameter $\varphi$, define $\mathord{\text{IdealFamily.whisker}}\left(\varphi\right)$ as $\left\langle \mathord{\text{\_}}, \mathord{\text{\_}} \mapsto \mathord{\text{I.2}}\left(\mathord{\text{\_}}\right) \right\rangle$ with values of type $\mathord{@}\mathord{\text{IdealFamily}}\left(C', \mathord{\text{\_}}, \varphi \mathbin{\text{⋙}} \iota\right)$.

$$
\mathord{\text{IdealFamily.whisker}}\left(\varphi\right) = \left\langle \mathord{\text{\_}}, \mathord{\text{\_}} \mapsto \mathord{\text{I.2}}\left(\mathord{\text{\_}}\right) \right\rangle
$$

**Lean declaration (line 335)**

```lean
def IdealFamily.whisker φ : @IdealFamily C' _ (φ ⋙ ι) := ⟨_, fun _ ↦ I.2 _⟩
```

## `IdealFamily.botLocus`

> For a compatible family of ideals I, the subfunctor of the one-point functor that is
> non-empty exactly at the objects c with I_c = 0.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 339)**

```lean
def IdealFamily.botLocus : Subfunctor (pointFunctor C) :=
  ⟨({_x | I.I · = ⊥}), (by simp_all [← I.2 ·])⟩
```

## `IdealFamily.topLocus`

> For a compatible family of ideals I, the subfunctor of the one-point functor that is
> non-empty exactly at the objects c where I_c is the unit ideal.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 344)**

```lean
def IdealFamily.topLocus : Subfunctor (pointFunctor C) :=
  ⟨({_x | I.I · = ⊤}), (by grind [I.2 ·, Ideal.map_top])⟩
```

## `IdealFamily.exists_notMem_eq_top`

**Lemma**

For any parameter $c$, $m$, assuming it is not the case that $\mathord{\text{I.I}}\left(c\right)$ is less than or equal to $m$ (denoted by $h$), There exists parameter $a$ such that $a$ does not belong to $m$ and (For any parameter $d$, $f$, if $\mathord{\text{IsUnit}}\left(\mathord{@}\mathord{\text{ι.map}}\left(c, d, f, a\right)\right)$ holds, then $\mathord{\text{I.I}}\left(d\right)$ equals $\top$).

$$
\begin{gathered}
\forall\, c, m,\; h : \neg \mathord{\text{I.I}}\left(c\right) \le m, \\
\exists\, a,\quad a \notin m \land \left(\forall\, d, f,\quad \mathord{\text{IsUnit}}\left(\mathord{@}\mathord{\text{ι.map}}\left(c, d, f, a\right)\right) \Longrightarrow \mathord{\text{I.I}}\left(d\right) = \top\right)
\end{gathered}
$$

**Lean declaration (line 347)**

```lean
lemma IdealFamily.exists_notMem_eq_top {c m} (h : ¬I.I c ≤ m) : ∃ a ∉ m, ∀ d f,
  IsUnit (@ι.map c d f a) → I.I d = ⊤
```

## `IdealFamily.zerosCoeff`

> The quotient of G whose value at c is G(c) modulo the sections killed by every map c → d with
> I_d = 0.

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 353)**

```lean
def IdealFamily.zerosCoeff : AbFunctor C := .mk (fun c ↦ .of (_ ⧸ AddSubgroup.ofSub {x | ∀ d f,
  I.I d = ⊥ → @G.map c d f x = 0} ⟨0, by simp⟩ (by simp_all))) fun f ↦
  ofHom (QuotientAddGroup.map _ _ (G.map f).hom fun _ ↦ (by simpa using · · <| f ≫ ·))
```

## `IdealFamily.toZerosCoeff`

> The quotient morphism from G to `IdealFamily.zerosCoeff`, sending each section to its class.

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 358)**

```lean
def IdealFamily.toZerosCoeff : G ⟶ I.zerosCoeff G where app _ := ofHom (mk' _)
```

## `IdealFamily.bijective_toZerosCoeff`

**Lemma**

For any parameter $d$, assuming $\mathord{\text{I.I}}\left(d\right)$ equals $\bot$ (denoted by $h$), $\mathord{\text{Bijective}}\left(\mathord{\text{I.toZerosCoeff}}\left(G, d\right)\right)$ holds.

$$
\begin{gathered}
\forall\, d,\; h : \mathord{\text{I.I}}\left(d\right) = \bot, \\
\mathord{\text{Bijective}}\left(\mathord{\text{I.toZerosCoeff}}\left(G, d\right)\right)
\end{gathered}
$$

**Lean declaration (line 360)**

```lean
lemma IdealFamily.bijective_toZerosCoeff d (h : I.I d = ⊥) : Bijective (I.toZerosCoeff G d)
```

## `IsCohomDense.isCohomEquiv_of_bijective_on`

**Lemma**

For any parameter $V$, parameter of type $\mathord{@}\mathord{\text{IsCohomDense}}\left(C, \mathord{\text{\_}}, \mathord{\text{pointFunctor}}\left(C\right), F, V\right)$ $h$, parameter of type $\forall\, c,\quad \left\langle  \right\rangle \in V\left(c\right) \Longrightarrow \mathord{\text{Bijective}}\left(\alpha\left(c\right)\right)$ $k$, $\mathord{\text{IsCohomEquiv}}\left(F, \alpha\right)$ holds.

$$
\begin{gathered}
\forall\, V,\; h : \mathord{@}\mathord{\text{IsCohomDense}}\left(C, \mathord{\text{\_}}, \mathord{\text{pointFunctor}}\left(C\right), F, V\right),\; k : \forall\, c,\quad \left\langle  \right\rangle \in V\left(c\right) \Longrightarrow \mathord{\text{Bijective}}\left(\alpha\left(c\right)\right), \\
\mathord{\text{IsCohomEquiv}}\left(F, \alpha\right)
\end{gathered}
$$

**Lean declaration (line 363)**

```lean
lemma IsCohomDense.isCohomEquiv_of_bijective_on {V} (h : @IsCohomDense C _ (pointFunctor C) F V)
  (k : ∀ c, ⟨⟩ ∈ V c → Bijective (α c)) : IsCohomEquiv F α
```

## `TestOver.exists_quotient`

This declaration is shown in the original Lean. Unsupported term 𝟭.

**Lean declaration (line 368)**

```lean
lemma TestOver.exists_quotient B I : ∃ D π,
  RingHom.ker ((ringOf (𝟭 (TestOver A))).map (π : B ⟶ D)).hom = radical I ∧ Surjective
  π.1.1 ∧ (∀ E f, ⟨f⟩ ∈ killingMaps _ I E → ∃! k, π ≫ k = f) ∧ I.map π.1.1 = ⊥ := ⟨⟨_, B.2.quotient
  (by aesop_cat)⟩, ⟨ofHom (Quotient.mkₐ ..)⟩, mk_ker, mk_surjective, fun E f k ↦ ⟨⟨ofHom
  (Quotient.liftₐ _ _ fun _ ⟨n, h⟩ ↦ E.2.3.1 _ ⟨n, by simpa using! le_comap_of_map_le k.le h⟩)⟩,
  rfl, by rintro _ ⟨⟩; ext ⟨⟩; rfl⟩, map_mk_eq_bot_of_le le_radical⟩
```

## `exists_locConst_eq_const`

> For a locally constant s: Spec g(c) → ℤ/ℓ and a prime P there is a ∉ P such that s becomes
> the constant s(P) along every map c → d making a invertible.

**Lemma**

For any parameter $c$, parameter of type $\mathord{\text{locConstAlong}}\left(g, c\right)$ $s$, parameter $P$, There exists parameter $a$ such that $a$ does not belong to $\mathord{\text{P.1}}$ and (For any parameter $d$, $f$, if $\mathord{\text{IsUnit}}\left(\mathord{\text{ringOf}}\left(g\right).\mathord{\text{map}}\left(\left(Y := d\right), f, a\right)\right)$ holds, then $\mathord{\text{locConstAlong}}\left(g\right).\mathord{\text{map}}\left(f, s\right)$ equals $\left\langle \mathord{\text{.const}}\left(\mathord{\text{\_}}, \mathord{\text{s.1.1}}\left(P\right)\right) \right\rangle$).

$$
\begin{gathered}
\forall\, c,\; s : \mathord{\text{locConstAlong}}\left(g, c\right),\; P, \\
\exists\, a,\quad a \notin \mathord{\text{P.1}} \land \left(\forall\, d, f,\quad \mathord{\text{IsUnit}}\left(\mathord{\text{ringOf}}\left(g\right).\mathord{\text{map}}\left(\left(Y := d\right), f, a\right)\right) \Longrightarrow \mathord{\text{locConstAlong}}\left(g\right).\mathord{\text{map}}\left(f, s\right) = \left\langle \mathord{\text{.const}}\left(\mathord{\text{\_}}, \mathord{\text{s.1.1}}\left(P\right)\right) \right\rangle\right)
\end{gathered}
$$

**Lean declaration (line 377)**

```lean
lemma exists_locConst_eq_const {c} (s : locConstAlong g c) P : ∃ a ∉ P.1, ∀ d f,
  IsUnit ((ringOf g).map (Y := d) f a) →
  (locConstAlong g).map f s = ⟨.const _ (s.1.1 P)⟩
```

## `Theory.locallyConstant`

> The theory (`Theory`) on the category of tests over A whose coefficient sends B to
> the locally constant functions Spec B → ℤ/ℓ.

This declaration is shown in the original Lean. Unsupported term 𝟭.

**Lean declaration (line 385)**

```lean
def Theory.locallyConstant : Theory (𝟭 (TestOver A)) := ⟨⟨locConstAlong ..,
  fun _ _ ↦ congr(⟨⟨$(by aesop), _⟩⟩), HasPartitions.hasZariskiDescent ⟨fun B e ↦ (fun
  _ _ ↦ by peel B.exists_quotient (span {e}); aesop (add simp [IsIdemQuotient, killingMaps])) ∘
  B.2.isRadical_span_idempotent, fun _ _ ↦ by apply
  hasPartitions_locConstCoeff.2⟩ (𝟙 _) (by simp) (·.2.2)⟩, fun B I ↦
  (B.exists_quotient I).elim fun _ ⟨π, _, k, u, z⟩ ↦ (surjective_and_dies_of_quotient_sieve
  (𝟭 _) π @u (fun | _, g, rfl => (killingMaps ..).2 g z) (IsCohomEquiv.of_isIso _).bij).1
  (ULift.map_surjective.2 (locConst_comap_surjective _ (B.2.isComparableRing_of_associated
  (k.forall.2 (⟨·, .rfl⟩))))), fun B I s h m M e ↦ (exists_locConst_eq_const s
  (.comap _ ⊥)).imp fun _ ↦ .imp (mk_ker.ge ·).mt (· · · · |>.trans congr(⟨.const _ ($(h ⟨_,
  B.2.quotient M.isPrime.isRadical⟩ ⟨ofHom (Quotient.mkₐ ..)⟩ (map_mk_eq_bot_of_le e)).1.1 _)⟩))⟩
```

## `oneLocConst`

> The morphism from ℤ[pt], the constant functor ℤ, to the locally constant ℤ/ℓ-valued
> functions on Spec g(c), sending the generator to the constant function 1.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 401)**

```lean
def oneLocConst : freeAb (pointFunctor C) ⟶ locConstAlong g :=
  freeAb.desc (fun _ _ ↦ ⟨.const _ 1⟩) (by tauto)
```

## `TorsionCoeff.onElements`

> For a coefficient M along g and a set-valued functor X on C, the restriction of M to the
> category of elements of X along the projection (c, x) ↦ c.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 406)**

```lean
protected def TorsionCoeff.onElements : TorsionCoeff (elementsProj X ⋙ g) := ⟨_, (M.killed ·.1),
  fun Y U k a y ↦ ((hasUnivPoints_reprBy_elements a).isCohomEquiv_incl_iff ⟨fun b ↦ {f |
  ⟨⟨_, rfl⟩⟩ ∈ U.preimage (pointMap y) (X.elementsMk b (X.map f.1 a.2))}, fun g _ ↦
  ((U.preimage _).2
  (Functor.Elements.homMk (y := X.elementsMk _ _) g (by simp [reprBy, reprFunctor])) ·)⟩
  (by ext @⟨d, x⟩ ⟨_ : _ ⟶ d, rfl : X.map _ _ = x⟩; rfl)).1
  (IsCohomDense.isCohomEquiv (M.zariski_descent fun b f ↦ (k (X.elementsMk b (X.map f.1 a.2))
  (Y.map ⟨_, rfl⟩ y) · · |>.imp fun _ ↦ .imp_right fun h b f ↦ congr($(Y.4 ..) _ ∈ _).ge ∘
  h (X.elementsMk b _) ⟨f, by simp [reprBy, reprFunctor]⟩)))⟩
```

## `Theory.onElements`

> The restriction of a theory Θ on C to the category of elements of a set-valued functor X on
> C, along the projection to C.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 418)**

```lean
def Theory.onElements : Theory (_root_.elementsProj X ⋙ g) := ⟨.onElements _, fun a I n ↦
  (((hasUnivPoints_reprBy_elements a).isBijective_subfunctor ..).2.comp (Θ.restrict_surjective _
  I n)).forall.2 (⟨Equiv.ofBijective _ ((hasUnivPoints_reprBy_elements a).isBijective n) ·,
  map_pull_eq_pull_map ..⟩), fun a I x h ↦
  by peel Θ.dies_near _ I x (fun b f ↦ h (X.elementsMk b (X.map f _)) ⟨_, rfl⟩); tauto⟩
```

## `Theory.isLocallyEverything_ker_toZerosCoeff`

> Let x in F(c), F the coefficient of Θ, be killed by every c → d with I_d = 0. Each maximal
> ideal of g(c) misses some a such that every c → d making a invertible kills x or has I_d the
> unit ideal.

**Lemma**

$\mathord{\text{IsLocallyEverything}}\left(\mathord{\text{ringOf}}\left(g\right), \mathord{\text{zeroSection}}\left(\mathord{\text{kerComplex}}\left(\mathord{\text{I.toZerosCoeff}}\left(\mathord{\text{Θ.F}}\right)\right).\mathord{\text{X₁}}\right) \sqcup \mathord{\text{I.topLocus.preimage}}\left(\mathord{\text{toUnit}}\left(\mathord{\text{\_}}\right)\right)\right)$ holds.

$$
\mathord{\text{IsLocallyEverything}}\left(\mathord{\text{ringOf}}\left(g\right), \mathord{\text{zeroSection}}\left(\mathord{\text{kerComplex}}\left(\mathord{\text{I.toZerosCoeff}}\left(\mathord{\text{Θ.F}}\right)\right).\mathord{\text{X₁}}\right) \sqcup \mathord{\text{I.topLocus.preimage}}\left(\mathord{\text{toUnit}}\left(\mathord{\text{\_}}\right)\right)\right)
$$

**Lean declaration (line 427)**

```lean
lemma Theory.isLocallyEverything_ker_toZerosCoeff : IsLocallyEverything (ringOf g) (zeroSection
  (kerComplex (I.toZerosCoeff Θ.F)).X₁ ⊔ I.topLocus.preimage (toUnit _))
```

## `Theory.isCohomDense_botLocus`

> Let I.zerosCoeff Θ.F be the coefficient F of Θ modulo the sections at c killed by every map
> c → d with I_d = 0. For it, the locus where I_c = 0 (`IdealFamily.botLocus`) is cohomologically
> dense.

**Lemma**

$\mathord{\text{IsCohomDense}}\left(\mathord{\text{I.zerosCoeff}}\left(\mathord{\text{Θ.F}}\right), \mathord{\text{I.botLocus}}\right)$ holds.

$$
\mathord{\text{IsCohomDense}}\left(\mathord{\text{I.zerosCoeff}}\left(\mathord{\text{Θ.F}}\right), \mathord{\text{I.botLocus}}\right)
$$

**Lean declaration (line 435)**

```lean
lemma Theory.isCohomDense_botLocus : IsCohomDense (I.zerosCoeff Θ.F) I.botLocus
```

## `Theory.onZeros`

> The coefficient obtained from the theory Θ by dividing by the sections at c that are killed by
> every map c → d with I_d = 0 (`IdealFamily.zerosCoeff`).

This declaration is shown in the original Lean. Unsupported term '.

**Lean declaration (line 445)**

```lean
def Theory.onZeros : TorsionCoeff g :=
  ⟨_, (Quot.ind <| congrArg _ ∘' Θ.killed ·), fun _ _ hU ↦ ((Θ.isCohomDense_botLocus I).preimage
  (toUnit _)).trans fun _ z n ↦ (fun b ↦ (bijective_iff_of_comm_sq (map_push _ _)
  (push_bijective_of_points _ b n) (push_bijective_of_points _ (b ·
  ∘ val) n)).1 (Θ.zariski_descent hU ..)) (I.bijective_toZerosCoeff _ _ <| pointMap z · · |>.2)⟩
```

## `TorsionCoeff.nsmul_totalH_eq_zero`

**Lemma**

For any parameter of type $\mathord{\text{TotalH}}\left(N, \mathord{\text{M.F}}\right)$ $y$, $\mathord{\text{ℓ}} \cdot y$ equals $0$.

$$
\begin{gathered}
\forall\, y : \mathord{\text{TotalH}}\left(N, \mathord{\text{M.F}}\right), \\
\mathord{\text{ℓ}} \cdot y = 0
\end{gathered}
$$

**Lean declaration (line 451)**

```lean
lemma TorsionCoeff.nsmul_totalH_eq_zero (y : TotalH N M.F) :
  ℓ • y = 0
```

## `shortExact_nsmul_abCoker`

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 457)**

```lean
lemma shortExact_nsmul_abCoker : ∃ w,
  ShortComplex.ShortExact ⟨ℓ • 𝟙 N, abCoker.π (ℓ • 𝟙 N), w⟩ := have := @HasFlatValues.flat
  shortExact_of_app (fun _ ↦ (HasUniqueDiv.of_isTorsionFree ℤ _).1 NeZero.out)
                         (fun _ ↦ eq_zero_iff) fun _ ↦ mk_surjective
```

## `TorsionCoeff.comp_abCoker_surjective`

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 462)**

```lean
lemma TorsionCoeff.comp_abCoker_surjective : Surjective (pullbackAlong (G :=
  M.F) (abCoker.π (ℓ • 𝟙 N))) := ((exact_triangle shortExact_nsmul_abCoker.2 _).1 · |>.1 (by
  simp_rw [pullbackAlong, TotalH.homClass, ← addEquiv₀_symm_apply,
    map_nsmul]; apply M.nsmul_totalH_eq_zero))
```

## `IdealFamily.constToZeros`

> The map from (ℤ[pt]/ℤ[O])/ℓ, O the locus where I is the unit ideal, to locally constant
> ℤ/ℓ-valued functions modulo those dying where I = 0, sending the point to 1.

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 469)**

```lean
def IdealFamily.constToZeros : abCoker (ℓ • 𝟙 (_root_.relFreeAb I.topLocus)) ⟶ zerosCoeff
  (locConstAlong g) I := abCoker.desc (abCoker.desc (oneLocConst ≫ I.toZerosCoeff _) (freeAb.hom_ext
  fun _ u ↦ (eq_zero_iff _).2 fun _ f e ↦ congr(⟨$(funext (·.2.1.elim (eq_top_mono bot_le
  (e ▸ I.topLocus.2 f u.2)))), _⟩))) (relFreeAb.hom_ext fun _
  _ ↦ congr(⟦$(by rw [map_nsmul, Theory.locallyConstant.killed])⟧))
```

## `IdealFamily.isCohomEquiv_constToZeros`

**Lemma**

For any parameter of type $\mathord{\text{HasZariskiDescent}}\left(\mathord{\text{ringOf}}\left(\varphi \mathbin{\text{⋙}} g\right), F'\right)$ $\mathord{\text{hF}}$, assuming $\mathord{\text{Θ.F}}$ equals $\mathord{\text{locConstAlong}}\left(g\right)$ (denoted by $e$), $\mathord{\text{IsCohomEquiv}}\left(F', \mathord{\text{φ.whiskerLeft}}\left(\mathord{\text{I.constToZeros}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, e : \mathord{\text{Θ.F}} = \mathord{\text{locConstAlong}}\left(g\right),\; \mathord{\text{hF}} : \mathord{\text{HasZariskiDescent}}\left(\mathord{\text{ringOf}}\left(\varphi \mathbin{\text{⋙}} g\right), F'\right), \\
\mathord{\text{IsCohomEquiv}}\left(F', \mathord{\text{φ.whiskerLeft}}\left(\mathord{\text{I.constToZeros}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 476)**

```lean
lemma IdealFamily.isCohomEquiv_constToZeros (e : Θ.F = locConstAlong g) (hF :
  HasZariskiDescent (ringOf (φ ⋙ g)) F') : IsCohomEquiv F' (φ.whiskerLeft I.constToZeros)
```

## `TorsionCoeff.comp_oneLocConst_surjective`

> For a coefficient M, pull-back along `oneLocConst` from total Ext(L, M) to total Ext(ℤ, M)
> is surjective, where L(c) is the group of locally constant functions Spec g(c) → ℤ/ℓ.

**Lemma**

$\mathord{\text{Surjective}}\left(\mathord{@}\mathord{\text{pullbackAlong}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{locConstAlong}}\left(g\right), \mathord{\text{M.F}}, \mathord{\text{oneLocConst}}\right)\right)$ holds.

$$
\mathord{\text{Surjective}}\left(\mathord{@}\mathord{\text{pullbackAlong}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{locConstAlong}}\left(g\right), \mathord{\text{M.F}}, \mathord{\text{oneLocConst}}\right)\right)
$$

**Lean declaration (line 492)**

```lean
lemma TorsionCoeff.comp_oneLocConst_surjective : Surjective (@pullbackAlong _ _ _ (locConstAlong g)
  M.F oneLocConst)
```

## `algebraMapInv_exteriorMap`

**Lemma**

For any parameter of type $M \mathbin{\text{→ₛₗ}_{a}} M'$ $m$, parameter $x$, $\mathord{\text{algebraMapInv}}\left(\mathord{\text{exteriorMap}}\left(m, x\right)\right)$ equals $a\left(\mathord{\text{algebraMapInv}}\left(x\right)\right)$.

$$
\begin{gathered}
\forall\, m : M \mathbin{\text{→ₛₗ}_{a}} M',\; x, \\
\mathord{\text{algebraMapInv}}\left(\mathord{\text{exteriorMap}}\left(m, x\right)\right) = a\left(\mathord{\text{algebraMapInv}}\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 507)**

```lean
lemma algebraMapInv_exteriorMap (m : M →ₛₗ[a] M') x : algebraMapInv (exteriorMap m x) =
  a (algebraMapInv x)
```

## `contraction`

> For semilinear φ = (φ₀,φ₁): M → T' × M', contraction with φ₀: the map ⋀M → ⋀(T' × M')
> followed by contraction with the first projection and projection to ⋀M'.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 512)**

```lean
def contraction : ExteriorAlgebra T M →ₛₗ[a] ExteriorAlgebra T' M' :=
  ⟨⟨ExteriorAlgebra.map (.snd ..) ∘ contractLeft (.fst ..) ∘ exteriorMap φ, by simp⟩, by simp⟩
```

## `contraction_one`

**Lemma**

$\mathord{\text{contraction}}\left(\varphi, 1\right)$ equals $0$.

$$
\mathord{\text{contraction}}\left(\varphi, 1\right) = 0
$$

**Lean declaration (line 515)**

```lean
@[simp] lemma contraction_one : contraction φ 1 = 0
```

## `exteriorMapSnd`

> For semilinear φ: M→T'×M', the map of exterior algebras ΛM→ΛM' induced by the second
> component M→M' of φ.

**Abbreviation**

define $\mathord{\text{exteriorMapSnd}}$ as $\mathord{\text{exteriorMap}}\left(\mathord{\text{.snd}}\,\ldots \circ \mathord{\text{ₛₗ}}\left(\varphi\right)\right)$.

$$
\mathord{\text{exteriorMapSnd}} = \mathord{\text{exteriorMap}}\left(\mathord{\text{.snd}}\,\ldots \circ \mathord{\text{ₛₗ}}\left(\varphi\right)\right)
$$

**Lean declaration (line 519)**

```lean
abbrev exteriorMapSnd := exteriorMap (.snd .. ∘ₛₗ φ)
```

## `contraction_iota_mul`

**Lemma**

For any parameter $m$, $x$, $\mathord{\text{contraction}}\left(\varphi, \mathord{\text{ExteriorAlgebra.ι}}\left(T, m\right) \cdot x\right)$ equals $\varphi\left(m\right).1 \cdot \mathord{\text{exteriorMapSnd}}\left(\varphi, x\right) - \mathord{\text{ExteriorAlgebra.ι}}\left(T', \varphi\left(m\right).2\right) \cdot \mathord{\text{contraction}}\left(\varphi, x\right)$.

$$
\begin{gathered}
\forall\, m, x, \\
\mathord{\text{contraction}}\left(\varphi, \mathord{\text{ExteriorAlgebra.ι}}\left(T, m\right) \cdot x\right) = \varphi\left(m\right).1 \cdot \mathord{\text{exteriorMapSnd}}\left(\varphi, x\right) - \mathord{\text{ExteriorAlgebra.ι}}\left(T', \varphi\left(m\right).2\right) \cdot \mathord{\text{contraction}}\left(\varphi, x\right)
\end{gathered}
$$

**Lean declaration (line 521)**

```lean
@[simp] lemma contraction_iota_mul m x : contraction φ (ExteriorAlgebra.ι T m * x) =
  (φ m).1 • exteriorMapSnd φ x - ExteriorAlgebra.ι T' (φ m).2 * contraction φ x
```

## `contraction_mul`

**Lemma**

For any parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathord{\text{\_}}}} \mathord{\text{\_}}$ $s$, parameter $x$, $y$, assuming For any parameter $m$, $s\left(m\right)$ equals $-m$ (denoted by $h$), $\mathord{\text{contraction}}\left(\varphi, x \cdot y\right)$ equals $\mathord{\text{exteriorMap}}\left(s, \mathord{\text{exteriorMapSnd}}\left(\varphi, x\right)\right) \cdot \mathord{\text{contraction}}\left(\varphi, y\right) + \mathord{\text{contraction}}\left(\varphi, x\right) \cdot \mathord{\text{exteriorMapSnd}}\left(\varphi, y\right)$.

$$
\begin{gathered}
\forall\, s : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathord{\text{\_}}}} \mathord{\text{\_}},\; h : \forall\, m,\quad s\left(m\right) = -m,\; x, y, \\
\mathord{\text{contraction}}\left(\varphi, x \cdot y\right) = \mathord{\text{exteriorMap}}\left(s, \mathord{\text{exteriorMapSnd}}\left(\varphi, x\right)\right) \cdot \mathord{\text{contraction}}\left(\varphi, y\right) + \mathord{\text{contraction}}\left(\varphi, x\right) \cdot \mathord{\text{exteriorMapSnd}}\left(\varphi, y\right)
\end{gathered}
$$

**Lean declaration (line 525)**

```lean
lemma contraction_mul {s : _ →ₗ[_] _} (h : ∀ m, s m = -m) x y : contraction φ (x * y) =
  exteriorMap s (exteriorMapSnd φ x) * contraction φ y + contraction φ x * exteriorMapSnd φ
  y
```

## Lean context

```lean
noncomputable section

section

open CategoryTheory Abelian TotalH AddCommGrpCat Function DirectSum Finsupp H

variable {C} [Category C] {N K : AbFunctor C}

set_option backward.isDefEq.respectTransparency false

variable {A} {C : _} [Category A] [Category C] {Φ} [@IsExactFunctor A C _ _ Φ] {G S S' n e F} {N :
  _} {M I} {d
  : I → ℕ} (θ : ∀ i, H (Φ G) F (d i)) {X : ShortComplex (AbFunctor A)} (h : X.ShortExact)

attribute [local simp] mapThenComp lof_eq_of comp_of LinearMap.restrict_apply comp_homClass_eq
  funext_iff

variable {θ}

end

open CategoryTheory Function QuotientAddGroup AddCommGrpCat ObjectProperty Abelian.Ext
  CategoryOfElements Ideal CommAlgCat CartesianMonoidalCategory TotalH Comparison H Subtype

set_option backward.isDefEq.respectTransparency false

variable {C C'} [Category C] [Category C'] {F G M N : AbFunctor C} {α : M ⟶ N} {X E : C ⥤ Type 1}
  (φ : C' ⥤ C) {F' N' : AbFunctor C'} {c : Comparison F F'}

variable (A : Type) [CommRing A]

variable {A}

variable {ℓ} [InvertsPrime A ℓ] (g : C ⥤ TestOver A) (ι : C ⥤ CommRingCat.{0})

variable {g ι} (I : IdealFamily ι) (G)

variable (Θ : Theory g) (I : IdealFamily (ringOf g)) (M : TorsionCoeff g)

variable [NeZero ℓ] [HasFlatValues N]

omit [NeZero ℓ] in

open ExteriorAlgebra CliffordAlgebra

variable {T T' M M' : Type} [CommRing T] [CommRing T'] [AddCommGroup M] [AddCommGroup M']
  [Module T M] [Module T' M'] {a : T →+* T'} (φ : M →ₛₗ[a] T' × M')

attribute [local simp] Algebra.algebraMap_eq_smul_one mul_add add_mul sub_mul mul_assoc
```
