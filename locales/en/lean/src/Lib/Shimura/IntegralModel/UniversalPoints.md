# Mathematical notes on `UniversalPoints.lean`

Source file `src/Lib/Shimura/IntegralModel/UniversalPoints.lean`

Declarations identified: 32.
Declarations shown in the original Lean: 9.

See the Lean context at the end for file-level parameters and notation.

> Part of: Integral Kuga–Sato models for GU(1,n−1) with level covers and congruence relation
> (known result; see Lib.Shimura.IntegralModel.ModelExistence).
> 
> Part of: Eichler–Shimura congruence relation for GU(1,n−1) at a split place: the pointwise step
> (known result; see Lib.Shimura.CongruenceRelation.CongruenceStep).
> 
> This file: Deep principal levels for finitely many isogenies; finite torsion index sets. Hecke
> isogenies at a split place: multiplier, action on level points, kernel in w-torsion. Kuga–Sato fibre
> powers, their complex points up to isomorphism, and level covers as closures.

## `levelGU_inf_one`

**Lemma**

$\mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right) \sqcap \mathord{\text{levelGU}}\left(n, 1\right)$ equals $\mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right)$.

$$
\mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right) \sqcap \mathord{\text{levelGU}}\left(n, 1\right) = \mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right)
$$

**Lean declaration (line 20)**

```lean
@[simp] lemma levelGU_inf_one : levelGU n 𝔑 ⊓ levelGU n 1 = levelGU n 𝔑
```

## `exists_level_conj_mem`

> For 𝔑 ≠ 0 and a finite set s of pairs (𝔪, g), there is a level m with g⁻¹K(m)g ⊂ K(𝔑) ∩ K(𝔪)
> for all (𝔪, g) in s and for (1, 1) and (m, 1).

This declaration is shown in the original Lean. Expected ), found ⁰.

**Lean declaration (line 25)**

```lean
lemma exists_level_conj_mem (h : 𝔑 ≠ 0) (s : Finset ((𝓞 E)⁰ × GUPlus E n)) : ∃ m,
  ∀ x ∈ insert (m, 1) (insert 1 s), ∀ k ∈ levelGU n m.1, x.2.1⁻¹ * k * x.2 ∈ levelGU n 𝔑 ⊓ levelGU n
  x.1 := have ⟨M, _, H⟩ := (exists_congruenceGL_subset ((insert 1 s).eventually_all.2 fun x _ ↦
    (by fun_prop : ContinuousAt (x.2.1⁻¹ * · * x.2) 1) (((isOpen_congruenceGL_span h).inter
    (isOpen_congruenceGL_span (coe_ne_zero x.1))).mem_nhds (by simp))))
  ⟨⟨M, by simpa⟩, by
    simp_all [levelGU]; rintro _ _ _ ⟨a, b⟩ s k c d
    simp [mul_mem, inv_mem, *, (H k d).2 _ _ _ _ s]⟩
```

## `NonzeroTorsion`

> For a non-zero element 𝔪 of O_E, the set of non-zero elements of (𝔸_f / Ô)ⁿ ≅ (E / O_E)ⁿ
> killed by 𝔪.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 36)**

```lean
abbrev NonzeroTorsion n := {s : torsionBy _ (AdelicTorsion E n) 𝔪.1 // s ≠ 0}
```

## `finite_torsionBy`

**Typeclass instance**

provide an instance of $\mathord{\text{Finite}}\left(\mathord{\text{torsionBy}}\left(\mathord{\text{\_}}, \mathord{\text{AdelicTorsion}}\left(E, n\right), \mathord{\text{𝔪.1}}\right)\right)$.

$$
\mathord{\text{Finite}}\left(\mathord{\text{torsionBy}}\left(\mathord{\text{\_}}, \mathord{\text{AdelicTorsion}}\left(E, n\right), \mathord{\text{𝔪.1}}\right)\right)
$$

**Lean declaration (line 38)**

```lean
instance finite_torsionBy :
  Finite (torsionBy _ (AdelicTorsion E n) 𝔪.1)
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{levelGU}}\left(n, \mathord{\text{𝔪}}\right).\mathord{\text{subgroupOf}}\left(\mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right)\right).\mathord{\text{FiniteIndex}}$.

$$
\mathord{\text{levelGU}}\left(n, \mathord{\text{𝔪}}\right).\mathord{\text{subgroupOf}}\left(\mathord{\text{levelGU}}\left(n, \mathord{\text{𝔑}}\right)\right).\mathord{\text{FiniteIndex}}
$$

**Lean declaration (line 42)**

```lean
instance : ((levelGU n 𝔪).subgroupOf (levelGU n 𝔑)).FiniteIndex
```

## `exists_residue_torsion_emb`

> The `w`-torsion of `(𝔸_f / Ô)ⁿ` is a copy of `(𝓞 / w)ⁿ`, and an integral matrix kills a
> torsion point exactly when its reduction modulo `w` kills the corresponding vector.

**Lemma**

For any parameter $w$, There exists parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathord{\text{𝓞}}\left(E\right)}} \mathord{\text{\_}}$ $\rho$ such that $\Uparrow \rho.\mathord{\text{Injective}}$ holds and ($\mathord{\text{ρ.range}}$ equals $\mathord{\text{.torsionBySet}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{w.1}}\right)$ and (For any parameter $x$, There exists parameter $v$ such that $\rho\left(x\right)$ equals $\mathord{\text{torsionClass}}\left(v\right)$ and (For any parameter of type $\mathord{\text{Matrix}}\left(n, n, \mathord{\text{Ô}}\left(E\right)\right)$ $g$, $\mathord{\text{torsionClass}}\left(\left(\mathord{\text{g.map}}\left(\left(\mathord{\cdot}.1\right)\right) \cdot \mathord{\text{ᵥ}}\left(v\right)\right)\right)$ equals $0$ if and only if $x$ belongs to $\mathord{\text{residueKer}}\left(\left(\mathord{\text{g.map}}\left(\left(\mathord{\cdot}.1\left(w\right)\right)\right)\right)\right)$))).

$$
\begin{gathered}
\forall\, w, \\
\exists\, \rho : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathord{\text{𝓞}}\left(E\right)}} \mathord{\text{\_}},\quad \Uparrow \rho.\mathord{\text{Injective}} \land \mathord{\text{ρ.range}} = \mathord{\text{.torsionBySet}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{w.1}}\right) \land \left(\forall\, x,\quad \exists\, v,\quad \rho\left(x\right) = \mathord{\text{torsionClass}}\left(v\right) \land \left(\forall\, g : \mathord{\text{Matrix}}\left(n, n, \mathord{\text{Ô}}\left(E\right)\right),\quad \mathord{\text{torsionClass}}\left(\left(\mathord{\text{g.map}}\left(\left(\mathord{\cdot}.1\right)\right) \cdot \mathord{\text{ᵥ}}\left(v\right)\right)\right) = 0 \iff x \in \mathord{\text{residueKer}}\left(\left(\mathord{\text{g.map}}\left(\left(\mathord{\cdot}.1\left(w\right)\right)\right)\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 56)**

```lean
lemma exists_residue_torsion_emb w : ∃ ρ : _ →ₗ[𝓞 E] _, (⇑ρ).Injective ∧ ρ.range = .torsionBySet _ _
  w.1 ∧ ∀ x, ∃ v, ρ x = torsionClass v ∧ ∀ g : Matrix n n (Ô E), torsionClass (g.map (·.1) *ᵥ
  v) = 0 ↔ x ∈ residueKer (g.map (·.1 w))
```

## `smul_torsionClass_eq_zero_iff`

**Lemma**

For any parameter $a$, $a \cdot \mathord{\text{torsionClass}}\left(v\right)$ equals $0$ if and only if (For any parameter $i$, $u$, $\mathord{\text{u.intValuation}}\left(a\right) \cdot \mathord{\text{Valued.v}}\left(v\left(i, u\right)\right)$ is less than or equal to $1$).

$$
\begin{gathered}
\forall\, a, \\
a \cdot \mathord{\text{torsionClass}}\left(v\right) = 0 \iff \left(\forall\, i, u,\quad \mathord{\text{u.intValuation}}\left(a\right) \cdot \mathord{\text{Valued.v}}\left(v\left(i, u\right)\right) \le 1\right)
\end{gathered}
$$

**Lean declaration (line 79)**

```lean
lemma smul_torsionClass_eq_zero_iff {a} : a • torsionClass v = 0 ↔ ∀ i u,
  u.intValuation a * Valued.v (v i u) ≤ 1
```

## `heckeIsogeny_inv_at_eq_basicCosetRep`

**Lemma**

For any parameter $I$, parameter of type $\mathord{\text{IsSafe}}\left(I, \mathord{\text{w.1}}\right)$ $\mathord{\text{hw}}$, $\mathord{\text{heckeIsogeny}}\left(w, C\right)^{-1}.1.\mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(\mathord{\text{\_}}\right)\right)$ equals $\mathord{\text{basicCosetRep}}\left(C\right).1$.

$$
\begin{gathered}
\forall\, I,\; \mathord{\text{hw}} : \mathord{\text{IsSafe}}\left(I, \mathord{\text{w.1}}\right), \\
\mathord{\text{heckeIsogeny}}\left(w, C\right)^{-1}.1.\mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(\mathord{\text{\_}}\right)\right) = \mathord{\text{basicCosetRep}}\left(C\right).1
\end{gathered}
$$

**Lean declaration (line 83)**

```lean
lemma heckeIsogeny_inv_at_eq_basicCosetRep {I} (hw : IsSafe I w.1) : (heckeIsogeny w C)⁻¹.1.map
  (evalAt _) = (basicCosetRep C).1
```

## `heckeIsogeny_inv_mulVec_of_ne`

**Lemma**

For any parameter $u$, parameter $i$, assuming $u$ does not equal $\mathord{\text{w.1}}$ (denoted by $\mathord{\text{hu}}$) and $\mathord{\text{u.below}}\left(\mathord{\text{\_}}\right)$ does not equal $\mathord{\text{star}}\left(\mathord{\text{w.1.below}}\left(\mathord{\text{QuadField}}\left(\mathord{\text{d₀}}\right)\right)\right)$ (denoted by $\mathord{\text{hu'}}$), $\left(\mathord{\text{heckeIsogeny}}\left(w, C\right)^{-1}.1 \cdot \mathord{\text{ᵥ}}\left(v\right)\right)\left(i, u\right)$ equals $v\left(i, u\right)$.

$$
\begin{gathered}
\forall\, u,\; \mathord{\text{hu}} : u \ne \mathord{\text{w.1}},\; \mathord{\text{hu'}} : \mathord{\text{u.below}}\left(\mathord{\text{\_}}\right) \ne \mathord{\text{star}}\left(\mathord{\text{w.1.below}}\left(\mathord{\text{QuadField}}\left(\mathord{\text{d₀}}\right)\right)\right),\; i, \\
\left(\mathord{\text{heckeIsogeny}}\left(w, C\right)^{-1}.1 \cdot \mathord{\text{ᵥ}}\left(v\right)\right)\left(i, u\right) = v\left(i, u\right)
\end{gathered}
$$

**Lean declaration (line 87)**

```lean
lemma heckeIsogeny_inv_mulVec_of_ne {u} (hu : u ≠ w.1) (hu' :
  u.below _ ≠ star (w.1.below (QuadField d₀))) i : ((heckeIsogeny w C)⁻¹.1
  *ᵥ v) i u = v i u
```

## `isScalarFrame_heckeIsogeny`

**Lemma**

$\mathord{\text{IsScalarFrame}}\left(\mathord{\text{heckeIsogeny}}\left(w, C\right), \left(\mathord{\text{w.1.q}}^{\mathord{\text{Module.finrank}}\left(\mathord{\text{ResField}}\left(\mathord{\text{w.1}}\right), C\right)} : \mathbb{N}\right)\right)$ holds.

$$
\mathord{\text{IsScalarFrame}}\left(\mathord{\text{heckeIsogeny}}\left(w, C\right), \left(\mathord{\text{w.1.q}}^{\mathord{\text{Module.finrank}}\left(\mathord{\text{ResField}}\left(\mathord{\text{w.1}}\right), C\right)} : \mathbb{N}\right)\right)
$$

**Lean declaration (line 92)**

```lean
lemma isScalarFrame_heckeIsogeny : IsScalarFrame (heckeIsogeny w C)
  (w.1.q ^ Module.finrank (ResField w.1) C : ℕ)
```

## `heckeIsogeny_torsionClass`

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 97)**

```lean
lemma heckeIsogeny_torsionClass C v (hβ : D.β = algebraMap _ _ (c₀ d₀)) (hw :
  IsSafe D.𝔑 w) {b : ℤ} (co : IsCoprime (D.β - b) (star D.β - b)) (hb : D.β - b ∈
  w.1.1) : let s := torsionClass ((heckeIsogeny w C)⁻¹.1 *ᵥ v); (torsionClass v ∈ D.levelTorsion →
    s = torsionClass v) ∧ ∀ N, (D.β - b) ^ N • torsionClass v = 0 → s = 0 →
    torsionClass v ∈ torsionBySet (𝓞 E) _ w.1.1 := by
  simp [PEL.levelTorsion, smul_torsionClass_eq_zero_iff, mem_Ô, torsionClass_eq_iff]
  use fun hv i u ↦ if e : D.𝔑 ∈ u.1 then by simp [heckeIsogeny_inv_mulVec_of_ne (by grind [IsSafe])
    (hw.2.2 u · e)] else have H i := by simpa [intValuation_eq_one_iff.2 e] using! hv i u
    ((LocInt u).1.comap (evalAt u)).sub_mem (sum_mem fun a _ ↦
      mul_mem (mem_Ô.1 ((heckeIsogeny_mem_GUPlus ..).2 i a)
    u) (H a)) (H i), fun N hv h a ha i u ↦ if hu : u = w then hu ▸ mul_le_mul'
    ((intValuation_le_pow_iff_mem _ _ 1).2 (by simpa)) ((congrArg _ (by simp [RingHom.map_mulVec,
    heckeIsogeny_inv_at_eq_basicCosetRep hw] : _ = (_ *ᵥ fun _ ↦ evalAt _ _) i)).trans_le
    (v_matrix_mul_le (basicCosetRep_spec C).1.2.1 (fun _ ↦ h · w) i i)) else mul_le_one'
    (intValuation_le_one ..) (if e : D.β - b ∈ _ then heckeIsogeny_inv_mulVec_of_ne hu (fun h ↦
    w.1.2.notMem_of_isCoprime_of_mem co hb (cast (by simpa [hβ, ↓D.star_beta] using! congr(c₀ _ -
    b ∈ ($h).1)) e)) i ▸ h .. else by simpa [intValuation_eq_one_iff.2 e] using hv i u)
```

## `UniversalFamily`

> A universal family for D over a Dedekind ring R ⊂ E: projective smooth base of relative
> dimension |n| − 1, with complex objects modelling all analytic families holomorphically,
> dense in the base.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 126)**

```lean
structure UniversalFamily where
  isDedekindDomain : IsDedekindDomain R
  base : Over (Spec ⟨R⟩)
  family : ThetaFamily D _ (base.hom ≫ specMap (algebraMap ..))
  hasProjEmbedding : HasProjEmbedding base.hom
  smooth : SmoothOfRelativeDimension (card D.Index - 1) base.hom
  obj : AnalyticFamily D × _ → (specOver R ℂ ⟶ base)
  model a : TorusModel (X := family) (obj a).left (a.1.torus a.2).toPeriodMap
  holomorphic f : ∀ b ∈ f.U, ∀ z, HolomorphicAt (fun q ↦
    atGeneric (model (f, q.1)).uniformisation.expMap q.2 ≫ (toFamily (obj _).left).left) (b, z)
  dense : IsDenseFamily (obj · |>.left)
```

## `Instance 2`

**Typeclass instance**

Given parameter of type $\mathord{\text{Scheme}}$ $S$, parameter of type $\mathord{\text{Discrete}}\left(\kappa\right) \mathbin{\text{⥤}} \mathord{\text{Over}}\left(S\right)$ $F$, provide an instance of $\mathord{\text{HasLimit}}\left(F\right)$.

$$
\mathord{\text{HasLimit}}\left(F\right)
$$

**Lean declaration (line 143)**

```lean
instance {S : Scheme} {F : Discrete κ ⥤ Over S} : HasLimit F
```

## `ThetaFamily.fibrePower`

> For a family X and a finite index type κ, the fibre power over the base of X of κ copies of
> its abelian scheme.

This declaration is shown in the original Lean. The quantifier or function is missing arguments or a delimiter.

**Lean declaration (line 147)**

```lean
abbrev ThetaFamily.fibrePower κ [Finite.{1} κ] := ∏ᶜ fun _ : κ ↦ X.A
```

## `ThetaFamily.proj`

> The i-th projection from the fibre power `ThetaFamily.fibrePower` of the family X to its abelian
> scheme, as a morphism of the underlying schemes.

**Abbreviation**

Given parameter $i$, define $\mathord{\text{ThetaFamily.proj}}\left(i\right)$ as $\left(\mathord{\text{Pi.π}}\left(\mathord{\text{\_}}, i\right) : \mathord{\text{X.fibrePower}}\left(\kappa\right) \longrightarrow \mathord{\text{\_}}\right).\mathord{\text{left}}$.

$$
\mathord{\text{ThetaFamily.proj}}\left(i\right) = \left(\mathord{\text{Pi.π}}\left(\mathord{\text{\_}}, i\right) : \mathord{\text{X.fibrePower}}\left(\kappa\right) \longrightarrow \mathord{\text{\_}}\right).\mathord{\text{left}}
$$

**Lean declaration (line 151)**

```lean
abbrev ThetaFamily.proj i := (Pi.π _ i : X.fibrePower κ ⟶ _).left
```

## `ThetaObject.pointOf`

> The T-point of the fibre power `ThetaFamily.fibrePower` lying over the object y whose i-th
> component is the section Q_i of the abelian scheme of y.

**Definition**

define $\mathord{\text{ThetaObject.pointOf}}$ as $\left(\mathord{\text{Pi.lift}}\left(\left(\mathord{\text{y.isGroupBaseChange.pointEquiv}} \mathbin{<\!|} Q\left(\mathord{\cdot}\right)\right)\right)\right).\mathord{\text{left}}$ with values of type $T \longrightarrow \mathord{\text{X.fibrePower}}\left(\kappa\right).\mathord{\text{left}}$.

$$
\mathord{\text{ThetaObject.pointOf}} = \left(\mathord{\text{Pi.lift}}\left(\left(\mathord{\text{y.isGroupBaseChange.pointEquiv}} \mathbin{<\!|} Q\left(\mathord{\cdot}\right)\right)\right)\right).\mathord{\text{left}}
$$

**Lean declaration (line 155)**

```lean
def ThetaObject.pointOf : T ⟶ (X.fibrePower κ).left :=
  (Pi.lift (y.isGroupBaseChange.pointEquiv <| Q ·)).left
```

## `ThetaFamily.IsPointOf`

> t is `ThetaObject.pointOf` of an object modelled on the frame and line of a, with sections the
> images of the non-zero 𝔪-torsion classes and of the P_i under the model.

This declaration is shown in the original Lean. Inductive type declaration.

**Lean declaration (line 163)**

```lean
@[mk_iff] inductive ThetaFamily.IsPointOf : Prop | mk {x V} [FinComplexSpace V] {Y :
  PeriodMap D a.x a.reflection V} (m : TorusModel x Y)
  (h : t = x.pointOf ((m.fullStructure.torsionPoint ·.1) ⊕ᵥ (m.π <| a.P ·)))
```

## `ThetaObject.pointOf_hom`

**Lemma**

$\mathord{\text{y.pointOf}}\left(Q\right) \gg \mathord{\text{hom}}\left(\mathord{\text{\_}}\right)$ equals $y$.

$$
\mathord{\text{y.pointOf}}\left(Q\right) \gg \mathord{\text{hom}}\left(\mathord{\text{\_}}\right) = y
$$

**Lean declaration (line 167)**

```lean
@[reassoc (attr := simp)] lemma ThetaObject.pointOf_hom : y.pointOf Q ≫ hom _ =
  y
```

## `ThetaObject.pointOf_proj`

**Lemma**

For any parameter $i$, $\mathord{\text{y.pointOf}}\left(Q\right) \gg \mathord{\text{proj}}\left(i\right)$ equals $Q\left(i\right).\mathord{\text{left}} \gg \mathord{\text{y.toFamily.left}}$.

$$
\begin{gathered}
\forall\, i, \\
\mathord{\text{y.pointOf}}\left(Q\right) \gg \mathord{\text{proj}}\left(i\right) = Q\left(i\right).\mathord{\text{left}} \gg \mathord{\text{y.toFamily.left}}
\end{gathered}
$$

**Lean declaration (line 170)**

```lean
@[reassoc (attr := simp)] lemma ThetaObject.pointOf_proj i : y.pointOf Q ≫ proj i =
  (Q i).left ≫ y.toFamily.left
```

## `UniversalFamily.datumPoint`

> For a = (x, ℓ, P), a chosen complex point over R of the fibre power of the family: an object
> modelled on (x, ℓ), with its non-zero 𝔪-torsion points and the points P.

This declaration is shown in the original Lean. Expected ), found ▸.

**Lean declaration (line 175)**

```lean
def UniversalFamily.datumPoint := ((exists_ball_family a).elim fun f h ↦ h.2.1 ▸ ⟨homMk _, U.model
  (f, 0), rfl⟩ : ∃ t : specOver R ℂ ⟶ (Over.map U.base.hom) _, U.family.IsPointOf 𝔪 a t.1).choose
```

## `fibrePower_ext_iff`

**Lemma**

For any parameter of type $T \longrightarrow \mathord{\text{\_}}$ $t$, $t'$, $t$ equals $t'$ if and only if ($t \gg \mathord{\text{X.fibrePower}}\left(\kappa\right).\mathord{\text{hom}}$ equals $t' \gg \mathord{\text{hom}}\left(\mathord{\text{\_}}\right)$ and (For any parameter $i$, $t \gg \mathord{\text{proj}}\left(i\right)$ equals $t' \gg \mathord{\text{proj}}\left(i\right)$)).

$$
\begin{gathered}
\forall\, t, t' : T \longrightarrow \mathord{\text{\_}}, \\
t = t' \iff t \gg \mathord{\text{X.fibrePower}}\left(\kappa\right).\mathord{\text{hom}} = t' \gg \mathord{\text{hom}}\left(\mathord{\text{\_}}\right) \land \left(\forall\, i,\quad t \gg \mathord{\text{proj}}\left(i\right) = t' \gg \mathord{\text{proj}}\left(i\right)\right)
\end{gathered}
$$

**Lean declaration (line 178)**

```lean
lemma fibrePower_ext_iff {t t' : T ⟶ _} : t = t' ↔ t ≫ (X.fibrePower κ).hom = t' ≫ hom _ ∧ ∀ i, t ≫
  proj i = t' ≫ proj i
```

## `ThetaFamily.IsPointOf.of_generic`

> If the generic point of an O-point t of the fibre power, O an arc, is attached to a with its
> 𝔪-torsion (`ThetaFamily.IsPointOf`), then so is t.

**Lemma**

For any parameter of type $\mathord{\text{IsPointOf}}\left(\mathord{\text{𝔪}}, a, \mathord{\text{genericPt}} \gg t\right)$ $k$, $\mathord{\text{IsPointOf}}\left(\mathord{\text{𝔪}}, a, t\right)$ holds.

$$
\begin{gathered}
\forall\, k : \mathord{\text{IsPointOf}}\left(\mathord{\text{𝔪}}, a, \mathord{\text{genericPt}} \gg t\right), \\
\mathord{\text{IsPointOf}}\left(\mathord{\text{𝔪}}, a, t\right)
\end{gathered}
$$

**Lean declaration (line 188)**

```lean
lemma ThetaFamily.IsPointOf.of_generic (k : IsPointOf 𝔪 a (genericPt ≫ t)) : IsPointOf 𝔪 a t
```

## `ThetaFamily.IsPointOf.eq_iff`

> Let s, u be complex points of a fibre power of the family X, attached (`ThetaFamily.IsPointOf`)
> to a and b with their 𝔪-torsion. Then s = u iff some z is an isomorphism from a to b
> (`ModuliPoint.IsLevelIso`) at level K(𝔑) ∩ K(𝔪).

**Lemma**

For any parameter of type $\mathord{\text{X.IsPointOf}}\left(\mathord{\text{𝔪}}, a, s\right)$ $h$, parameter of type $\mathord{\text{IsPointOf}}\left(\mathord{\text{𝔪}}, b, u\right)$ $k$, $s$ equals $u$ if and only if (There exists parameter $z$ such that $\mathord{\text{a.IsLevelIso}}\left(\mathord{\text{levelGU}}\left(\mathord{\text{\_}}, \mathord{\text{D.𝔑}}\right) \sqcap \mathord{\text{levelGU}}\left(\mathord{\text{\_}}, \mathord{\text{𝔪}}\right), z, b\right)$ holds).

$$
\begin{gathered}
\forall\, h : \mathord{\text{X.IsPointOf}}\left(\mathord{\text{𝔪}}, a, s\right),\; k : \mathord{\text{IsPointOf}}\left(\mathord{\text{𝔪}}, b, u\right), \\
s = u \iff \left(\exists\, z,\quad \mathord{\text{a.IsLevelIso}}\left(\mathord{\text{levelGU}}\left(\mathord{\text{\_}}, \mathord{\text{D.𝔑}}\right) \sqcap \mathord{\text{levelGU}}\left(\mathord{\text{\_}}, \mathord{\text{𝔪}}\right), z, b\right)\right)
\end{gathered}
$$

**Lean declaration (line 196)**

```lean
lemma ThetaFamily.IsPointOf.eq_iff (h : X.IsPointOf 𝔪 a s) (k : IsPointOf 𝔪 b u) :
    s = u ↔ ∃ z, a.IsLevelIso (levelGU _ D.𝔑 ⊓ levelGU _ 𝔪) z b
```

## `GraphClosure`

> For a finite family γ of pairs (𝔪_j, g_j), the reduced closure, in a product of fibre
> powers, of the tuples of complex points of a·(g_j, 1) with their 𝔪_j-torsion.

**Abbreviation**

Given parameter $\nu$, define $\mathord{\text{GraphClosure}}\left(\nu\right)$ as $\mathord{\text{ReducedClosure}}\left(j, a \mapsto \mathord{\text{U.datumPoint}}\left(\left(\nu := \nu\right), \gamma\left(j\right).1, \mathord{\text{.act}}\left(a, \gamma\left(j\right).2\right)\right)\right)$.

$$
\mathord{\text{GraphClosure}}\left(\nu\right) = \mathord{\text{ReducedClosure}}\left(j, a \mapsto \mathord{\text{U.datumPoint}}\left(\left(\nu := \nu\right), \gamma\left(j\right).1, \mathord{\text{.act}}\left(a, \gamma\left(j\right).2\right)\right)\right)
$$

**Lean declaration (line 238)**

```lean
abbrev GraphClosure ν := ReducedClosure fun j a ↦ U.datumPoint (ν := ν) (γ j).1 (.act a (γ j).2)
```

## `isPointOf_datumPoint`

**Lemma**

$\mathord{\text{U.family.IsPointOf}}\left(\mathord{\text{𝔪}}, a, \mathord{\text{datumPoint}}\left(\mathord{\text{𝔪}}, a\right).1\right)$ holds.

$$
\mathord{\text{U.family.IsPointOf}}\left(\mathord{\text{𝔪}}, a, \mathord{\text{datumPoint}}\left(\mathord{\text{𝔪}}, a\right).1\right)
$$

**Lean declaration (line 242)**

```lean
lemma isPointOf_datumPoint : U.family.IsPointOf 𝔪 a (datumPoint 𝔪 a).1
```

## `IsPt.eq_datumPoint`

**Lemma**

For any parameter of type $\mathord{\text{U.family.IsPointOf}}\left(\mathord{\text{𝔪}}, a, u\right)$ $h$, $u$ equals $\mathord{\text{datumPoint}}\left(\mathord{\text{𝔪}}, a\right).1$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{U.family.IsPointOf}}\left(\mathord{\text{𝔪}}, a, u\right), \\
u = \mathord{\text{datumPoint}}\left(\mathord{\text{𝔪}}, a\right).1
\end{gathered}
$$

**Lean declaration (line 244)**

```lean
lemma IsPt.eq_datumPoint (h : U.family.IsPointOf 𝔪 a u) : u = (datumPoint 𝔪 a).1
```

## `datumPoint_eq_iff`

**Lemma**

$\mathord{\text{U.datumPoint}}\left(\mathord{\text{𝔪}}, a\right)$ equals $\mathord{\text{datumPoint}}\left(\mathord{\text{𝔪}}, b\right)$ if and only if (There exists parameter $z$ such that $\mathord{\text{a.IsLevelIso}}\left(\mathord{\text{levelGU}}\left(\mathord{\text{\_}}, \mathord{\text{D.𝔑}}\right) \sqcap \mathord{\text{levelGU}}\left(\mathord{\text{\_}}, \mathord{\text{𝔪}}\right), z, b\right)$ holds).

$$
\mathord{\text{U.datumPoint}}\left(\mathord{\text{𝔪}}, a\right) = \mathord{\text{datumPoint}}\left(\mathord{\text{𝔪}}, b\right) \iff \left(\exists\, z,\quad \mathord{\text{a.IsLevelIso}}\left(\mathord{\text{levelGU}}\left(\mathord{\text{\_}}, \mathord{\text{D.𝔑}}\right) \sqcap \mathord{\text{levelGU}}\left(\mathord{\text{\_}}, \mathord{\text{𝔪}}\right), z, b\right)\right)
$$

**Lean declaration (line 247)**

```lean
lemma datumPoint_eq_iff : U.datumPoint 𝔪 a = datumPoint 𝔪 b ↔ ∃ z, a.IsLevelIso (levelGU _ D.𝔑 ⊓
  levelGU _ 𝔪) z b
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{HasProjEmbedding}}\left(\mathord{\text{X.A.hom}}\right)$.

$$
\mathord{\text{HasProjEmbedding}}\left(\mathord{\text{X.A.hom}}\right)
$$

**Lean declaration (line 250)**

```lean
instance : HasProjEmbedding X.A.hom
```

## `Instance 4`

**Typeclass instance**

provide an instance of $\mathord{\text{HasProjEmbedding}}\left(\mathord{\text{X.fibrePower}}\left(\kappa\right).\mathord{\text{hom}}\right)$.

$$
\mathord{\text{HasProjEmbedding}}\left(\mathord{\text{X.fibrePower}}\left(\kappa\right).\mathord{\text{hom}}\right)
$$

**Lean declaration (line 252)**

```lean
instance : HasProjEmbedding (X.fibrePower κ).hom
```

## `Instance 5`

**Typeclass instance**

provide an instance of $\mathord{\text{HasProjEmbedding}}\left(\mathord{\text{C.W.hom}}\right)$.

$$
\mathord{\text{HasProjEmbedding}}\left(\mathord{\text{C.W.hom}}\right)
$$

**Lean declaration (line 254)**

```lean
instance : HasProjEmbedding C.W.hom
```

## `GraphClosure.exists_level_point_eq`

This declaration is shown in the original Lean. Unsupported symbol ⁰.

**Lean declaration (line 256)**

```lean
lemma GraphClosure.exists_level_point_eq : ∃ m : (𝓞 E)⁰, ∀ {a b z}, IsLevelIso (levelGU _ m) z a b →
  C.point a = C.point b := (exists_level_conj_mem D.level_ne_zero (.image γ .univ)).imp fun _ h _ _
  z r ↦ C.hom_ext fun j ↦ by simpa [datumPoint_eq_iff, -act] using
  ⟨z, by simpa [mul_assoc] using h _ (by simp) _ r.mem_level, r.reflection_eq,
  (by simpa using realVecAction_mem_frameLattice (A := 1) (by simpa using (γ j).2.2.2) <|
  r.sub_mem_lattice ·)⟩
```

## `fibrePower_spec`

> The ν-fold fibre power Z of the universal family is smooth over R of relative dimension |n|
> − 1 + ν|n|[E⁺:ℚ]; its complex points [a] (`UniversalFamily.datumPoint`, 𝔪 = 1) are dense, and
> R-endomorphisms m_α of Z send [a·(g,1)] to [a·(g,α)].

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 266)**

```lean
lemma fibrePower_spec ν : let Z := (Over.map U.base.hom) (fibrePower (_ ⊕ Fin ν))
  let c : _ → (_ ⟶ Z) := datumPoint 1; SmoothOfRelativeDimension (card D.Index - 1 + ν * abelianDim
    E D.Index) Z.hom ∧ IsDenseFamily (c · |>.1) ∧ ∃ m : _ → _, ∀ g α a, c (.act a g) ≫ m α =
    c (a.act g α) := suffices _ from ⟨Nat.add_comm .. ▸ smoothOfRelativeDimension_comp (hf := this)
    (hg := U.smooth) .., U.dense.of_fibres _ (s := this.smooth) fun a y h ↦ ⟨a.1.ballPoint 0 (_,
    fun i ↦ surjInv (U.model a).uniformisation.surjective ((ThetaObject.isGroupBaseChange
    _).pointEquiv.2 (homMk (y ≫ U.family.proj (.inr i))))), (IsPt.eq_datumPoint ⟨U.model a,
    fibrePower_ext_iff.2 (by simp_all [π, IsGroupBaseChange.pointEquiv, surjInv_eq])⟩).symm⟩,
    fun α ↦ (Over.map _).map (Limits.Pi.map (·.swap.elim α 1 • 𝟙 _)), fun g α a ↦
    isPointOf_datumPoint.rec fun m h ↦ by ext; exact IsPt.eq_datumPoint ⟨by exact m,
    (h =≫ _).trans (congrArg Hom.left (Pi.hom_ext (_ ≫ _) _ (by simp [π, m.equivariant])))⟩⟩
  Exists.elim (by refine ν.rec ⟨⟨Fan.mk (𝟙_ _) nofun, .mk (toUnit ·.1)⟩, ?_⟩ fun m ⟨F, H⟩ ↦
    ⟨⟨_, extendFanIsLimit _ F.2 (tensorProductIsBinaryProduct ..)⟩, ?_⟩ <;> simp [extendFan,
    add_mul, pullback.condition, add_comm] <;> infer_instance) fun F ↦
  (smoothOfRelativeDimension_isStableUnderBaseChange _).1 (.of_horiz_isIso ⟨(Pi.reindex
  (@Equiv.emptySum _ _ ⟨by simp⟩) (fun _ ↦ U.family.A) ≪≫ limit.isoLimitCone F).hom.3⟩)
```

## Lean context

```lean
noncomputable section

open NumberField Subgroup Submodule nonZeroDivisors

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] {𝔑 : 𝓞 E} (𝔪 : (𝓞 E)⁰)

open Matrix IsDedekindDomain HeightOneSpectrum Nat Set QuadField GeneralLinearGroup

attribute [-simp] coe_units_inv MonoidHom.coe_comp

section

variable {E n : Type} [Field E] [NumberField E] [Fintype n]

end

variable {E n : Type} [Field E] [CMBase E] [Fintype n] {D : PEL E} {d₀ : ℕ} [HasQuadSubfield d₀ E]
  {v : n → 𝔸f E} {w : SplitFinPlace E} {C : Submodule (ResField w.1) (n → ResField w.1)}

omit [Fintype n] in

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory ThetaFamily
  ThetaObject Obj Over Fintype TorusModel ValuativeArc ModuliPoint Fint Function

variable {E : Type} [Field E] [CMBase E] (D : PEL E)
  (R : Subalgebra (𝓞 E) E) {κ} {ν : ℕ} [Finite κ] {T : AlgebraicGeometry.Scheme}
  {Z : AlgebraicGeometry.Scheme}
  {τ : Z ⟶ AlgebraicGeometry.Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {X : ThetaFamily D Z τ} {O : Type} [CommRing O] [ValuativeArc O]

attribute [instance] UniversalFamily.hasProjEmbedding

variable {D R} {U : UniversalFamily D R} (𝔪 : (𝓞 E)⁰) (y : ThetaObject X T) (Q : κ →
  (𝟙_ _ ⟶ y.groupScheme))

variable {y Q} (a : ModuliPoint E D.Index ν) (t :
  Spec ⟨O⟩ ⟶ (X.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)).left)

variable {𝔪} {a} {b : ModuliPoint E D.Index ν} {t} {J : Type} [Finite J]
  (γ : J → (𝓞 E)⁰ × GUPlus E D.Index) {s u : Spec ⟨ℂ⟩ ⟶ _}

attribute [local simp] act isLevelIso_iff fibrePower_ext_iff

namespace UniversalFamily

variable {γ} (C : U.GraphClosure γ ν)
```
