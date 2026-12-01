# Mathematical notes on `BijectiveComparisons.lean`

Source file `src/Lib/Cohomology/Etale/BijectiveComparisons.lean`

Declarations identified: 33.
Declarations shown in the original Lean: 8.

See the Lean context at the end for file-level parameters and notation.

> Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
> result; see Lib.Cohomology.Etale.ContinuityAtlas).
> 
> This file: Covers by sums of representables; Ext commutes with products of coefficient functors. A
> pointwise bijection of functors induces isomorphisms on cohomology. Bijectivity criteria for
> comparison maps: representables, Čech descent, fibrewise and universal points.

## `kerComplex`

> For a morphism β: M→G of abelian-group-valued functors, the three-term complex ker β → M → G,
> with the kernel taken objectwise and included into M.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 16)**

```lean
def kerComplex : ShortComplex (AbFunctor C) :=
  .mk (X₁ := .mk _ fun f ↦ ofHom (((M.map f).hom.domRestrict
  _).codRestrict _ (by simp_all))) {app c := ofHom (β c).hom.ker.subtype} β (by ext _ ⟨⟩; tauto)
```

## `kerComplex_shortExact`

**Lemma**

For any parameter of type $M \longrightarrow G$ $\alpha$, parameter of type $\forall\, c,\quad \mathord{\text{Surjective}}\left(\alpha\left(c\right)\right)$ $h$, $\mathord{\text{kerComplex}}\left(\alpha\right).\mathord{\text{ShortExact}}$ holds.

$$
\begin{gathered}
\forall\, \alpha : M \longrightarrow G,\; h : \forall\, c,\quad \mathord{\text{Surjective}}\left(\alpha\left(c\right)\right), \\
\mathord{\text{kerComplex}}\left(\alpha\right).\mathord{\text{ShortExact}}
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma kerComplex_shortExact {α : M ⟶ G} (h : ∀ c, Surjective (α c)) : (kerComplex α).ShortExact
```

## `exists_acyclic_cover`

> Every functor M from C to abelian groups is a quotient of Z[⊔ h_{c_i}] for some objects c_i,
> with kernel K such that the connecting map Ext^n(K,F) → Ext^{n+1}(M,F) is surjective for all
> F and n.

**Lemma**

For any parameter $M$, There exists parameter $\iota$ such that There exists parameter of type $\iota \to C$ $c$, parameter of type $\mathord{\text{freeAb}}\left(\left(\mathord{\text{sigma}}\left(\left(\mathord{\text{reprBy}} \mathbin{<\!|} c\left(\mathord{\cdot}\right)\right)\right)\right)\right) \longrightarrow M$ $g$, parameter of type $\mathord{\text{kerComplex}}\left(g\right).\mathord{\text{ShortExact}}$ $h$ such that For any parameter $F$, $n$, $\mathord{\text{Surjective}}\left(\mathord{\text{contravariant}}\left(h, F\right).\delta\left(n\right)\right)$ holds.

$$
\begin{gathered}
\forall\, M, \\
\exists\, \iota,\quad \exists\, c : \iota \to C,\;g : \mathord{\text{freeAb}}\left(\left(\mathord{\text{sigma}}\left(\left(\mathord{\text{reprBy}} \mathbin{<\!|} c\left(\mathord{\cdot}\right)\right)\right)\right)\right) \longrightarrow M,\;h : \mathord{\text{kerComplex}}\left(g\right).\mathord{\text{ShortExact}},\quad \forall\, F, n,\quad \mathord{\text{Surjective}}\left(\mathord{\text{contravariant}}\left(h, F\right).\delta\left(n\right)\right)
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
lemma exists_acyclic_cover M : ∃ ι, ∃ (c : ι → C) (g : freeAb (sigma (reprBy <| c ·)) ⟶ M)
    (h : (kerComplex g).ShortExact), ∀ F n, Surjective ((contravariant h F).δ n)
```

## `piAbFunctor.lift`

> Given natural transformations N→F_i for each index i, the natural transformation from N to
> the pointwise product of the functors F_i having these as components.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 34)**

```lean
def piAbFunctor.lift (f : ∀ i, N ⟶ F i) : N ⟶ piAbFunctor F :=
  ⟨fun A ↦ ofHom (.pi (f · A |>.hom)), by aesop (add simp piAbFunctor)⟩
```

## `H.pi_bijective`

> Ext commutes with products in the coefficients: the map Ext^n(N, ∏ F_i) → ∏ Ext^n(N,F_i)
> induced by the projections is bijective.

**Lemma**

For any parameter $n$, $\mathord{\text{Bijective}}\left(x, i \mapsto \mathord{\text{push}}\left(N, \pi\left(F, i\right), n, x\right)\right)$ holds.

$$
\begin{gathered}
\forall\, n, \\
\mathord{\text{Bijective}}\left(x, i \mapsto \mathord{\text{push}}\left(N, \pi\left(F, i\right), n, x\right)\right)
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
lemma H.pi_bijective n : Bijective fun x i ↦ push N (π F i) n x
```

## `IsCohomEquiv.of_bijective`

**Lemma**

For any parameter $F$, parameter of type $\mathord{\text{AllBijective}}\left(\left(p\left(\mathord{\cdot}\right)\right)\right)$ $h$, $\mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{freeAb.map}}\left(p\right)\right)$ holds.

$$
\begin{gathered}
\forall\, F,\; h : \mathord{\text{AllBijective}}\left(\left(p\left(\mathord{\cdot}\right)\right)\right), \\
\mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{freeAb.map}}\left(p\right)\right)
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
lemma IsCohomEquiv.of_bijective {F} (h : AllBijective (p ·)) : IsCohomEquiv F (freeAb.map p)
```

## `isPullback_iff`

**Lemma**

$\mathord{\text{IsPullback}}\left(v, q, p, u\right)$ holds if and only if ((For any parameter $B$, $z$, $p\left(B, v\left(B, z\right)\right)$ equals $u\left(B, q\left(B, z\right)\right)$) and (For any parameter $B$, $w$, $x$, if $p\left(B, x\right)$ equals $u\left(B, w\right)$, then There is a unique parameter $z$ such that $q\left(B, z\right)$ equals $w$ and $v\left(B, z\right)$ equals $x$)).

$$
\mathord{\text{IsPullback}}\left(v, q, p, u\right) \iff \left(\forall\, B, z,\quad p\left(B, v\left(B, z\right)\right) = u\left(B, q\left(B, z\right)\right)\right) \land \left(\forall\, B, w, x,\quad p\left(B, x\right) = u\left(B, w\right) \Longrightarrow \left(\exists!\, z,\quad q\left(B, z\right) = w \land v\left(B, z\right) = x\right)\right)
$$

**Lean declaration (line 51)**

```lean
@[local simp] lemma isPullback_iff : IsPullback v q p u ↔ (∀ B z, p B (v B z) = u B
    (q B z)) ∧ ∀ B w x, p B x = u B w → ∃! z, q B z = w ∧ v B z = x
```

## `isPullback_fibreProd`

**Lemma**

$\mathord{\text{IsPullback}}\left(\mathord{\text{snd}}\left(u, p\right), \mathord{\text{fst}}\,\ldots, p, u\right)$ holds.

$$
\mathord{\text{IsPullback}}\left(\mathord{\text{snd}}\left(u, p\right), \mathord{\text{fst}}\,\ldots, p, u\right)
$$

**Lean declaration (line 55)**

```lean
lemma isPullback_fibreProd : IsPullback (snd u p) (fst ..) p u
```

## `isPullback_cech`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 58)**

```lean
lemma isPullback_cech {m} : IsPullback (proj p _ 0) (Y := cech ..) { app _ := ↾fun e ↦
    ⟨(e.1 ·.succ), by grind⟩ } p (proj p m 0 ≫ p) := by simpa [cech, proj, ExistsUnique]
      using ⟨by tauto, fun _ a _ x _ ↦ ⟨cons x a, by simp_all [funext_iff, forall_fin_succ]⟩⟩
```

## `Comparison.IsBijective`

> For a comparison (φ,β) from F to F' and α: N' → N∘φ, the property that Ext^n(N,F) →
> Ext^n(N',F') is bijective for every n.

**Definition**

Given parameter $N$, $N'$, parameter $\alpha$, define $\mathord{\text{Comparison.IsBijective}}\left(N, N', \alpha\right)$ as $\forall\, n,\quad \mathord{\text{Bijective}}\left(\mathord{\text{c.pull}}\left(\left(N := N\right), \left(N' := N'\right), \alpha, n\right)\right)$.

$$
\mathord{\text{Comparison.IsBijective}}\left(N, N', \alpha\right) = \forall\, n,\quad \mathord{\text{Bijective}}\left(\mathord{\text{c.pull}}\left(\left(N := N\right), \left(N' := N'\right), \alpha, n\right)\right)
$$

**Lean declaration (line 70)**

```lean
def Comparison.IsBijective {N N'} α := ∀ n, Bijective (c.pull (N := N) (N' := N') α n)
```

## `isCohomEquiv_iff_isBijective`

> A map α: N → G of functors from C to abelian groups is an equivalence for F if and only if
> the identity comparison from F to itself is bijective along α in every degree.

**Lemma**

For any parameter of type $N \longrightarrow G$ $\alpha$, $\mathord{\text{IsCohomEquiv}}\left(F, \alpha\right)$ holds if and only if $\mathord{\text{Comparison.id}}\left(F\right).\mathord{\text{IsBijective}}\left(\alpha\right)$ holds.

$$
\begin{gathered}
\forall\, \alpha : N \longrightarrow G, \\
\mathord{\text{IsCohomEquiv}}\left(F, \alpha\right) \iff \mathord{\text{Comparison.id}}\left(F\right).\mathord{\text{IsBijective}}\left(\alpha\right)
\end{gathered}
$$

**Lean declaration (line 74)**

```lean
lemma isCohomEquiv_iff_isBijective {α : N ⟶ G} : IsCohomEquiv F α ↔
  (Comparison.id F).IsBijective α
```

## `H.push_bijective_of_isIso`

**Lemma**

For any parameter of type $F \longrightarrow G$ $\gamma$, parameter of type $\mathord{\text{IsIso}}\left(\gamma\right)$ $\mathord{\text{\_}}$, parameter $n$, $\mathord{\text{Bijective}}\left(\mathord{\text{push}}\left(N, \gamma, n\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \gamma : F \longrightarrow G,\; \mathord{\text{\_}} : \mathord{\text{IsIso}}\left(\gamma\right),\; n, \\
\mathord{\text{Bijective}}\left(\mathord{\text{push}}\left(N, \gamma, n\right)\right)
\end{gathered}
$$

**Lean declaration (line 79)**

```lean
lemma H.push_bijective_of_isIso {γ : F ⟶ G} (_ : IsIso γ) n : Bijective (push N γ n)
```

## `pointMap_comp`

**Lemma**

For any parameter $y$, parameter of type $E \longrightarrow Y$ $p$, $\mathord{\text{pointMap}}\left(y\right) \gg p$ equals $\mathord{\text{pointMap}}\left(p\left(A, y\right)\right)$.

$$
\begin{gathered}
\forall\, y,\; p : E \longrightarrow Y, \\
\mathord{\text{pointMap}}\left(y\right) \gg p = \mathord{\text{pointMap}}\left(p\left(A, y\right)\right)
\end{gathered}
$$

**Lean declaration (line 82)**

```lean
lemma pointMap_comp y (p : E ⟶ Y) : pointMap y ≫ p =
  pointMap (p A y)
```

## `projective_and_eval_bijective`

**Lemma**

For any parameter $F$, parameter $B$, parameter $z$, parameter of type $\mathord{\text{AllBijective}}\left(\left(\mathord{\text{pointMap}}\left(z, \mathord{\cdot}\right)\right)\right)$ $\mathord{\text{hz}}$, $\mathord{\text{Projective}}\left(\mathord{\text{freeAb}}\left(Y\right)\right)$ holds and $\mathord{\text{Bijective}}\left(\left(\left(\mathord{\cdot}\left(B, \mathord{\text{.of}}\left(z\right)\right) : \left(\mathord{\text{freeAb}}\left(Y\right) \longrightarrow F\right) \to \mathord{\text{\_}}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, F,\; B,\; z,\; \mathord{\text{hz}} : \mathord{\text{AllBijective}}\left(\left(\mathord{\text{pointMap}}\left(z, \mathord{\cdot}\right)\right)\right), \\
\mathord{\text{Projective}}\left(\mathord{\text{freeAb}}\left(Y\right)\right) \land \mathord{\text{Bijective}}\left(\left(\left(\mathord{\cdot}\left(B, \mathord{\text{.of}}\left(z\right)\right) : \left(\mathord{\text{freeAb}}\left(Y\right) \longrightarrow F\right) \to \mathord{\text{\_}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 85)**

```lean
lemma projective_and_eval_bijective F {B} z (hz : AllBijective (pointMap z ·)) :
  Projective (freeAb Y) ∧ Bijective
  (· B (.of z) : (freeAb Y ⟶ F) → _)
```

## `pointMap_id_bijective_of_fullyFaithful`

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 90)**

```lean
lemma pointMap_id_bijective_of_fullyFaithful (ψ : C ⥤ C') [ψ.Full] [ψ.Faithful] c :
  AllBijective (@pointMap _ _ (ψ ⋙ reprBy _) c ⟨𝟙 _⟩ ·) := fun _ ↦
  ULift.map_bijective.2 ((homFromEquiv (.refl _)).bijective.comp ⟨by grind, ψ.map_surjective⟩)
```

## `homOfValue`

> For u: Y' → h_A∘φ, the homomorphism F(A) → Hom(Z[Y'],F') sending x to the section taking y
> in Y'(B) to β_B(F(u(y))x).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 98)**

```lean
noncomputable def homOfValue := AddMonoidHom.mk' (fun x ↦
  freeAbMap u ≫ whiskerLeft _ ((homReprEquiv ..).symm x) ≫ c.coeffHom) (by bound)
```

## `IsBijective.trans_iff`

> Let c, c' be comparisons from F to F' and F' to F'', with c' bijective in all degrees along
> α'. Then c is bijective along α exactly if the composite comparison is bijective along γ,
> the composite of α' with α∘φ'.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 106)**

```lean
lemma IsBijective.trans_iff (h : c'.IsBijective α') {γ} (e : α' ≫ whiskerLeft _ α =
  γ := by exact freeAb.hom_ext) : (c.trans c').IsBijective γ ↔
  c.IsBijective α := by simp [IsBijective, ← (h _).of_comp_iff', comp_def, pull_trans, e]
```

## `IsBijective.trans`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 110)**

```lean
lemma IsBijective.trans (h : c.IsBijective α) (h' : c'.IsBijective α') {γ} (e : α' ≫ whiskerLeft _
  α = γ := by exact freeAb.hom_ext) : (c.trans c').IsBijective γ := (h'.trans_iff e).2 h
```

## `isBijective_iff_of_coeff_iso`

**Lemma**

For any parameter $\beta$, parameter of type $F \longrightarrow G$ $\gamma$, parameter of type $\mathord{\text{\_}} \longrightarrow G'$ $\mathord{\text{γ'}}$, assuming an instance of $\mathord{\text{IsIso}}\left(\gamma\right)$ is available and an instance of $\mathord{\text{IsIso}}\left(\mathord{\text{γ'}}\right)$ is available and $\mathord{\text{whiskerLeft}}\left(\mathord{\text{\_}}, \gamma\right) \gg \beta$ equals $\mathord{\text{c.coeffHom}} \gg \mathord{\text{γ'}}$ (denoted by $w$), $\mathord{\text{c.IsBijective}}\left(\alpha\right)$ holds if and only if $\mathord{\text{IsBijective}}\left(\left\langle \mathord{\text{\_}}, \beta \right\rangle, \alpha\right)$ holds.

$$
\begin{gathered}
\forall\, \beta,\; \gamma : F \longrightarrow G,\; \mathord{\text{γ'}} : \mathord{\text{\_}} \longrightarrow G',\; \left[\mathord{\text{IsIso}}\left(\gamma\right)\right],\; \left[\mathord{\text{IsIso}}\left(\mathord{\text{γ'}}\right)\right],\; w : \mathord{\text{whiskerLeft}}\left(\mathord{\text{\_}}, \gamma\right) \gg \beta = \mathord{\text{c.coeffHom}} \gg \mathord{\text{γ'}}, \\
\mathord{\text{c.IsBijective}}\left(\alpha\right) \iff \mathord{\text{IsBijective}}\left(\left\langle \mathord{\text{\_}}, \beta \right\rangle, \alpha\right)
\end{gathered}
$$

**Lean declaration (line 113)**

```lean
lemma isBijective_iff_of_coeff_iso {β} (γ : F ⟶ G) (γ' : _ ⟶ G') [IsIso γ] [IsIso γ'] (w :
  whiskerLeft _ γ ≫ β = c.coeffHom ≫ γ') : c.IsBijective α ↔ IsBijective ⟨_, β⟩ α
```

## `homOfValue_app`

**Lemma**

For any parameter $x$, $B$, $y$, $\mathord{\text{c.homOfValue}}\left(u, x, B, \mathord{\text{.of}}\left(y\right)\right)$ equals $\mathord{\text{c.coeffHom}}\left(B, \mathord{\text{F.map}}\left(u\left(B, y\right).\mathord{\text{down}}, x\right)\right)$.

$$
\begin{gathered}
\forall\, x, B, y, \\
\mathord{\text{c.homOfValue}}\left(u, x, B, \mathord{\text{.of}}\left(y\right)\right) = \mathord{\text{c.coeffHom}}\left(B, \mathord{\text{F.map}}\left(u\left(B, y\right).\mathord{\text{down}}, x\right)\right)
\end{gathered}
$$

**Lean declaration (line 117)**

```lean
lemma homOfValue_app x B y : c.homOfValue u x B (.of y) = c.coeffHom B (F.map (u B y).down x)
```

## `isBijective_reprBy_iff`

> For u: Y' → h_A∘φ, the comparison H^n(h_A,F) → H^n(Y',F') is bijective for all n if and only
> if the induced map F(A) → Hom(Z[Y'],F') is bijective and H^n(Y',F') = 0 for all n ≥ 1.

**Lemma**

$\mathord{\text{c.IsBijective}}\left(\mathord{\text{freeAbMap}}\left(u\right)\right)$ holds if and only if ($\mathord{\text{Bijective}}\left(\mathord{\text{c.homOfValue}}\left(u\right)\right)$ holds and (For any parameter $n$, $\mathord{\text{Subsingleton}}\left(H\left(\mathord{\text{freeAb}}\left(Y'\right), F', n + 1\right)\right)$ holds)).

$$
\mathord{\text{c.IsBijective}}\left(\mathord{\text{freeAbMap}}\left(u\right)\right) \iff \mathord{\text{Bijective}}\left(\mathord{\text{c.homOfValue}}\left(u\right)\right) \land \left(\forall\, n,\quad \mathord{\text{Subsingleton}}\left(H\left(\mathord{\text{freeAb}}\left(Y'\right), F', n + 1\right)\right)\right)
$$

**Lean declaration (line 126)**

```lean
lemma isBijective_reprBy_iff : c.IsBijective (freeAbMap u) ↔ Bijective (c.homOfValue u) ∧ ∀ n,
  Subsingleton (H (freeAb Y') F' (n + 1))
```

## `isBijective_of_repr`

> Let u: Y' → h_A∘φ, with Y' represented by z in Y'(B). If the map F(A) → F(φB) → F'(B) given
> by u(z) and β is bijective, then the comparison along u is bijective in all degrees.

**Lemma**

For any parameter $z$, parameter of type $\mathord{\text{AllBijective}}\left(\left(\mathord{\text{pointMap}}\left(z, \mathord{\cdot}\right)\right)\right)$ $\mathord{\text{hz}}$, if $\mathord{\text{Bijective}}\left(\left(\mathord{\text{c.coeffHom}}\left(B\right) \mathbin{<\!|} \mathord{\text{F.map}}\left(u\left(B, z\right).\mathord{\text{down}}, \mathord{\cdot}\right)\right)\right)$ holds, then $\mathord{\text{c.IsBijective}}\left(\mathord{\text{freeAbMap}}\left(u\right)\right)$ holds.

$$
\begin{gathered}
\forall\, z,\; \mathord{\text{hz}} : \mathord{\text{AllBijective}}\left(\left(\mathord{\text{pointMap}}\left(z, \mathord{\cdot}\right)\right)\right), \\
\mathord{\text{Bijective}}\left(\left(\mathord{\text{c.coeffHom}}\left(B\right) \mathbin{<\!|} \mathord{\text{F.map}}\left(u\left(B, z\right).\mathord{\text{down}}, \mathord{\cdot}\right)\right)\right)\;\Longrightarrow \\
\mathord{\text{c.IsBijective}}\left(\mathord{\text{freeAbMap}}\left(u\right)\right)
\end{gathered}
$$

**Lean declaration (line 134)**

```lean
lemma isBijective_of_repr z (hz : AllBijective (pointMap z ·)) : Bijective (c.coeffHom B <| F.map (u
  B z).down ·) → c.IsBijective (freeAbMap u)
```

## `IsBijective.precomp_of_bijective`

**Lemma**

For any parameter of type $\mathord{\text{c.IsBijective}}\left(\mathord{\text{freeAbMap}}\left(u\right)\right)$ $h$, parameter $v$, parameter of type $E' \longrightarrow \mathord{\text{\_}}$ $p'$, assuming $p' \gg u$ equals $v$ (denoted by $w$), if $\mathord{\text{AllBijective}}\left(\left(p'\left(\mathord{\cdot}\right)\right)\right)$ holds, then $\mathord{\text{c.IsBijective}}\left(\mathord{\text{freeAbMap}}\left(v\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{c.IsBijective}}\left(\mathord{\text{freeAbMap}}\left(u\right)\right),\; v,\; p' : E' \longrightarrow \mathord{\text{\_}},\; w : p' \gg u = v, \\
\mathord{\text{AllBijective}}\left(\left(p'\left(\mathord{\cdot}\right)\right)\right)\;\Longrightarrow \\
\mathord{\text{c.IsBijective}}\left(\mathord{\text{freeAbMap}}\left(v\right)\right)
\end{gathered}
$$

**Lean declaration (line 141)**

```lean
lemma IsBijective.precomp_of_bijective (h : c.IsBijective (freeAbMap u)) {v} (p' : E' ⟶ _) (w :
  p' ≫ u = v) : AllBijective (p' ·) →
  c.IsBijective (freeAbMap v)
```

## `bijectiveUpTo_of_cech_pred`

> Let u lift to v between covers p', p. If the comparison along v is bijective in all degrees and
> those on all fibre powers of the covers satisfy `BijectiveUpTo` at level r, the comparison along u
> satisfies it at level r+1.

**Lemma**

For any parameter of type $\mathord{\text{IsCover}}\left(F, p\right)$ $\mathord{\text{hp}}$, parameter of type $\mathord{\text{IsCover}}\left(F', p'\right)$ $\mathord{\text{hp'}}$, parameter of type $\mathord{\text{c.IsBijective}}\left(\mathord{\text{freeAbMap}}\left(v\right)\right)$ $\mathord{\text{hv}}$, parameter of type $\forall\, m,\quad \mathord{\text{BijectiveUpTo}}\left(\left(\mathord{\text{c.pull}}\left(\mathord{\text{freeAbMap}}\left(\left(Y := \mathord{\text{cech}}\left(p, m\right)\right), \left(Y' := \mathord{\text{cech}}\left(p', m\right)\right), \mathord{\text{cechFunctor}}\left(m\right).\mathord{\text{map}}\left(\mathord{\text{homMk'}}\left(v, u, \mathord{\text{w.symm}}\right)\right)\right), \mathord{\cdot}\right)\right), r - 1\right)$ $H$, $\mathord{\text{BijectiveUpTo}}\left(\left(\mathord{\text{c.pull}}\left(\mathord{\text{freeAbMap}}\left(u\right), \mathord{\cdot}\right)\right), r\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hp}} : \mathord{\text{IsCover}}\left(F, p\right),\; \mathord{\text{hp'}} : \mathord{\text{IsCover}}\left(F', p'\right),\; \mathord{\text{hv}} : \mathord{\text{c.IsBijective}}\left(\mathord{\text{freeAbMap}}\left(v\right)\right),\; H : \forall\, m,\quad \mathord{\text{BijectiveUpTo}}\left(\left(\mathord{\text{c.pull}}\left(\mathord{\text{freeAbMap}}\left(\left(Y := \mathord{\text{cech}}\left(p, m\right)\right), \left(Y' := \mathord{\text{cech}}\left(p', m\right)\right), \mathord{\text{cechFunctor}}\left(m\right).\mathord{\text{map}}\left(\mathord{\text{homMk'}}\left(v, u, \mathord{\text{w.symm}}\right)\right)\right), \mathord{\cdot}\right)\right), r - 1\right), \\
\mathord{\text{BijectiveUpTo}}\left(\left(\mathord{\text{c.pull}}\left(\mathord{\text{freeAbMap}}\left(u\right), \mathord{\cdot}\right)\right), r\right)
\end{gathered}
$$

**Lean declaration (line 148)**

```lean
lemma bijectiveUpTo_of_cech_pred (hp : IsCover F p) (hp' : IsCover F' p') (hv :
  c.IsBijective (freeAbMap v)) (H : ∀ m, BijectiveUpTo (c.pull (freeAbMap (Y := cech p m) (Y' :=
  cech p' m) ((cechFunctor m).map (homMk' v u w.symm))) ·) (r - 1)) : BijectiveUpTo (c.pull
  (freeAbMap u) ·) r
```

## `isBijective_of_fibres`

> Let v: E' → E∘φ be the pull-back of u: Y' → Y∘φ along t: E → Y. If for all x ∈ E(A) the
> comparison is bijective along the fibre of u over t(x): h_A → Y, it is bijective along v.

**Lemma**

For any parameter $t$, parameter of type $\mathord{\text{IsPullback}}\left(v, p', \mathord{\text{whiskerLeft}}\left(\mathord{\text{\_}}, t\right), u\right)$ $s$, parameter of type $\forall\, A, x,\quad \mathord{\text{c.IsBijective}}\left(\mathord{\text{freeAbMap}}\left(\mathord{\text{snd}}\left(u, \mathord{\text{whiskerLeft}}\left(\mathord{\text{\_}}, \mathord{\text{pointMap}}\left(t\left(A, x\right)\right)\right)\right)\right)\right)$ $h$, $\mathord{\text{c.IsBijective}}\left(\mathord{\text{freeAbMap}}\left(v\right)\right)$ holds.

$$
\begin{gathered}
\forall\, t,\; s : \mathord{\text{IsPullback}}\left(v, p', \mathord{\text{whiskerLeft}}\left(\mathord{\text{\_}}, t\right), u\right),\; h : \forall\, A, x,\quad \mathord{\text{c.IsBijective}}\left(\mathord{\text{freeAbMap}}\left(\mathord{\text{snd}}\left(u, \mathord{\text{whiskerLeft}}\left(\mathord{\text{\_}}, \mathord{\text{pointMap}}\left(t\left(A, x\right)\right)\right)\right)\right)\right), \\
\mathord{\text{c.IsBijective}}\left(\mathord{\text{freeAbMap}}\left(v\right)\right)
\end{gathered}
$$

**Lean declaration (line 157)**

```lean
lemma isBijective_of_fibres t (s : IsPullback v p' (whiskerLeft _ t) u) (h : ∀ A x,
  c.IsBijective (freeAbMap (snd u (whiskerLeft _ (pointMap (t A x)))))) :
  c.IsBijective (freeAbMap v)
```

## `HasUnivPoints`

> For all y ∈ Y(A), the pairs (z ∈ Y'(D), f: A → φD) with u(z) = f(y) have a universal member
> (x, s: A → φB), and β∘F(s): F(A) → F'(B) is bijective.

**Definition of the proposition**

For any parameter $A$, parameter of type $Y\left(A\right)$ $y$, There exists parameter $B$, $x$, $s$ such that $u\left(B, x\right)$ equals $\mathord{\text{Y.map}}\left(s, y\right)$ and ((For any parameter $D$, $z$, $f$, if $u\left(D, z\right)$ equals $\mathord{\text{Y.map}}\left(f, y\right)$, then There is a unique parameter $g$ such that $\mathord{\text{Y'.map}}\left(g, x\right)$ equals $z$ and $s \gg \mathord{\text{c.φ.map}}\left(g\right)$ equals $f$) and $\mathord{\text{Bijective}}\left(a \mapsto \mathord{\text{c.coeffHom}}\left(B, \mathord{\text{F.map}}\left(s, a\right)\right)\right)$ holds).

$$
\begin{gathered}
\forall\, A,\; y : Y\left(A\right), \\
\exists\, B, x, s,\quad u\left(B, x\right) = \mathord{\text{Y.map}}\left(s, y\right) \land \left(\forall\, D, z, f,\quad u\left(D, z\right) = \mathord{\text{Y.map}}\left(f, y\right) \Longrightarrow \left(\exists!\, g,\quad \mathord{\text{Y'.map}}\left(g, x\right) = z \land s \gg \mathord{\text{c.φ.map}}\left(g\right) = f\right)\right) \land \mathord{\text{Bijective}}\left(a \mapsto \mathord{\text{c.coeffHom}}\left(B, \mathord{\text{F.map}}\left(s, a\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 177)**

```lean
def HasUnivPoints := ∀ A (y : Y A), ∃ B x s, u B x = Y.map s y ∧ (∀ D z f, u D z = Y.map f y →
  ∃! g, Y'.map g x = z ∧ s ≫ c.φ.map g = f) ∧ Bijective fun a ↦ c.coeffHom B (F.map s a)
```

## `HasUnivPoints.isBijective_of_isPullback`

> If u: Y' → Y∘φ has universal points (`Comparison.HasUnivPoints`), then for every t: E → Y the
> comparison is bijective in all degrees along the pull-back v: E' → E∘φ of u along t.

**Lemma**

For any parameter of type $\mathord{\text{c.HasUnivPoints}}\left(u\right)$ $h$, parameter $w$, $t$, parameter of type $\mathord{\text{IsPullback}}\left(v, w, \mathord{\text{whiskerLeft}}\left(\mathord{\text{\_}}, t\right), u\right)$ $s$, $\mathord{\text{c.IsBijective}}\left(\mathord{\text{freeAbMap}}\left(v\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{c.HasUnivPoints}}\left(u\right),\; w, t,\; s : \mathord{\text{IsPullback}}\left(v, w, \mathord{\text{whiskerLeft}}\left(\mathord{\text{\_}}, t\right), u\right), \\
\mathord{\text{c.IsBijective}}\left(\mathord{\text{freeAbMap}}\left(v\right)\right)
\end{gathered}
$$

**Lean declaration (line 182)**

```lean
lemma HasUnivPoints.isBijective_of_isPullback (h : c.HasUnivPoints u) w t (s :
  IsPullback v w (whiskerLeft _ t) u) : c.IsBijective (freeAbMap v)
```

## `HasUnivPoints.isBijective`

> If for each y ∈ Y(A) the pairs (z ∈ Y'(D), f: A → φD) with u(z) = f(y) have a universal
> member (x, s: A → φB) with β∘F(s): F(A) → F'(B) bijective, then H^n(Y,F) → H^n(Y',F') is
> bijective for all n.

**Lemma**

For any parameter of type $\mathord{\text{c.HasUnivPoints}}\left(u\right)$ $h$, $\mathord{\text{c.IsBijective}}\left(\mathord{\text{freeAbMap}}\left(u\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{c.HasUnivPoints}}\left(u\right), \\
\mathord{\text{c.IsBijective}}\left(\mathord{\text{freeAbMap}}\left(u\right)\right)
\end{gathered}
$$

**Lean declaration (line 191)**

```lean
lemma HasUnivPoints.isBijective (h : c.HasUnivPoints u) : c.IsBijective (freeAbMap u)
```

## `HasUnivPoints.isBijective_subfunctor`

> If u: Y' → Y∘φ has universal points (`Comparison.HasUnivPoints`), then for every subfunctor U of
> Y the comparison is bijective in all degrees along the restricted map u⁻¹(U∘φ) → U∘φ.

**Lemma**

For any parameter of type $\mathord{\text{c.HasUnivPoints}}\left(u\right)$ $h$, parameter $U$, $\mathord{\text{c.IsBijective}}\left(\mathord{\text{freeAbMap}}\left(\left(Y := \mathord{\text{toFunctor}}\left(U\right)\right), \mathord{\text{U.whisker}}\left(\mathord{\text{\_}}\right).\mathord{\text{fromPreimage}}\left(u\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{c.HasUnivPoints}}\left(u\right),\; U, \\
\mathord{\text{c.IsBijective}}\left(\mathord{\text{freeAbMap}}\left(\left(Y := \mathord{\text{toFunctor}}\left(U\right)\right), \mathord{\text{U.whisker}}\left(\mathord{\text{\_}}\right).\mathord{\text{fromPreimage}}\left(u\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 196)**

```lean
lemma HasUnivPoints.isBijective_subfunctor (h : c.HasUnivPoints u) U : c.IsBijective
  (freeAbMap (Y := toFunctor U) ((U.whisker _).fromPreimage u))
```

## `HasUnivPoints.isCohomEquiv_incl_iff`

**Lemma**

For any parameter of type $\mathord{\text{c.HasUnivPoints}}\left(u\right)$ $h$, parameter $U$, parameter $S$, assuming $S$ equals $\mathord{\text{whisker}}\left(U, \mathord{\text{\_}}\right).\mathord{\text{preimage}}\left(u\right)$ (denoted by $e$), $\mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{freeAb.map}}\left(\mathord{\text{U.ι}}\right)\right)$ holds if and only if $\mathord{\text{IsCohomEquiv}}\left(F', \mathord{\text{freeAb.map}}\left(\mathord{\text{S.ι}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{c.HasUnivPoints}}\left(u\right),\; U,\; S,\; e : S = \mathord{\text{whisker}}\left(U, \mathord{\text{\_}}\right).\mathord{\text{preimage}}\left(u\right), \\
\mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{freeAb.map}}\left(\mathord{\text{U.ι}}\right)\right) \iff \mathord{\text{IsCohomEquiv}}\left(F', \mathord{\text{freeAb.map}}\left(\mathord{\text{S.ι}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 200)**

```lean
lemma HasUnivPoints.isCohomEquiv_incl_iff (h : c.HasUnivPoints u) U {S} (e : S =
  (whisker U _).preimage u) : IsCohomEquiv F (freeAb.map U.ι) ↔ IsCohomEquiv F' (freeAb.map
  S.ι)
```

## `isBijective_of_adj`

This declaration is shown in the original Lean. Unsupported symbol ⊣.

**Lean declaration (line 205)**

```lean
lemma isBijective_of_adj {U} (a : φ ⊣ U) : IsBijective (F := φ ⋙ F) ⟨U,
  whiskerRight a.2 F⟩ (freeAbMap (𝟙 (U ⋙ Y'))) := HasUnivPoints.isBijective
  fun A y ↦ ⟨_, _, a.1 A, rfl, fun _ _ f _ ↦ ((a.homEquiv ..).bijective.existsUnique f).imp (by
  aesop (add simp a.homEquiv_unit)), by simpa [← map_comp_apply] using! bijective_id⟩
```

## `bijectiveUpTo_congr`

**Lemma**

$\mathord{\text{BijectiveUpTo}}\left(\left(\mathord{\text{c.pull}}\left(\mathord{\text{freeAbMap}}\left(u\right), \mathord{\cdot}\right)\right), r\right)$ holds if and only if $\mathord{\text{BijectiveUpTo}}\left(\left(\mathord{\text{c.pull}}\left(\mathord{\text{freeAbMap}}\left(v\right), \mathord{\cdot}\right)\right), r\right)$ holds.

$$
\mathord{\text{BijectiveUpTo}}\left(\left(\mathord{\text{c.pull}}\left(\mathord{\text{freeAbMap}}\left(u\right), \mathord{\cdot}\right)\right), r\right) \iff \mathord{\text{BijectiveUpTo}}\left(\left(\mathord{\text{c.pull}}\left(\mathord{\text{freeAbMap}}\left(v\right), \mathord{\cdot}\right)\right), r\right)
$$

**Lean declaration (line 212)**

```lean
lemma bijectiveUpTo_congr : BijectiveUpTo (c.pull (freeAbMap u) ·) r ↔ BijectiveUpTo
  (c.pull (freeAbMap v) ·) r
```

## `isBijective_congr`

**Lemma**

$\mathord{\text{c.IsBijective}}\left(\mathord{\text{freeAbMap}}\left(u\right)\right)$ holds if and only if $\mathord{\text{c.IsBijective}}\left(\mathord{\text{freeAbMap}}\left(v\right)\right)$ holds.

$$
\mathord{\text{c.IsBijective}}\left(\mathord{\text{freeAbMap}}\left(u\right)\right) \iff \mathord{\text{c.IsBijective}}\left(\mathord{\text{freeAbMap}}\left(v\right)\right)
$$

**Lean declaration (line 215)**

```lean
lemma isBijective_congr : c.IsBijective (freeAbMap u) ↔ c.IsBijective (freeAbMap v)
```

## Lean context

```lean
open CategoryTheory Abelian.Ext Comparison piAbFunctor LongExactSeq Function AddCommGrpCat Limits
  cech fibreProd Fin

variable {C} [Category C] {N I} {F : I → AbFunctor C} {M G : AbFunctor C} (β : M ⟶ G)

variable {C : _} [Category C] {Y E W V : C ⥤ Type 1} {p : E ⟶ Y} {u : W ⟶ Y} {q : V ⟶ W} {v}

open Abelian Functor Subfunctor Ext H IsCohomEquiv ConcreteCategory Arrow BijectiveUpTo sigma
  IsPointwiseSurjective Iso

variable {C : _} {C' C''} [Category C] [Category C'] [Category C''] {F G N :
  AbFunctor C} {F' G' N' : AbFunctor C'} {F'' N'' : AbFunctor C''} {Y E :
  C ⥤ Type 1} {Y' E' r φ} (c : Comparison F F') {A B} (u : Y' ⟶ c.φ ⋙ reprBy A)

namespace Comparison

variable {c} {c' : Comparison F' F''} {α : N' ⟶ _ ⋙ N} {α' : N'' ⟶ _}

attribute [instance] subsingleton_of_projective

variable {u}

variable {u : Y' ⟶ _ ⋙ Y} {v : E' ⟶ _ ⋙ E} {p : _} {p'} (w : p' ≫ u = v ≫ whiskerLeft _ p) (e :
  IsCohomEquiv F (freeAb.map p)) (e' : IsCohomEquiv F' (freeAb.map p'))

variable (c u) in

include w e e'
```
