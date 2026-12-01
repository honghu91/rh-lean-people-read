# Mathematical notes on `ArtinDefs.lean`

Source file `src/Lib/General/Groups/ArtinDefs.lean`

Declarations identified: 16.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of group theory (textbook or folklore).
> 
> This file: Pontryagin duality for the abelianisation of a profinite group; characters separate
> points. Definitions of algebraic Hecke characters and of the global Artin map.

## `ofZModCocycle`

> The additive map sending a continuous 1-cocycle of G in trivial Z/n to the Q/Z-valued
> character obtained by composing with the embedding Z/n → Q/Z.

**Abbreviation**

Given parameter $n$, $n$ is nonzero, define $\mathord{\text{ofZModCocycle}}\left(n\right)$ as $\mathord{\text{pairMapZ1}}\left(\mathord{\text{.id}}\left(G\right), \mathord{\text{ofZMod}}\left(n\right).\mathord{\text{toIntLinearMap}}\right)$ with values of type $\mathord{\text{Z1}}\left(\mathord{\text{.trivial}}\left(\mathbb{Z}, G, \mathord{\text{ZMod}}\left(n\right)\right)\right) \mathbin{\text{→+}} \mathord{\text{QZChar}}\left(G\right)$.

$$
\mathord{\text{ofZModCocycle}}\left(n\right) = \mathord{\text{pairMapZ1}}\left(\mathord{\text{.id}}\left(G\right), \mathord{\text{ofZMod}}\left(n\right).\mathord{\text{toIntLinearMap}}\right)
$$

**Lean declaration (line 18)**

```lean
noncomputable abbrev ofZModCocycle n [NeZero n] : Z1 (.trivial ℤ G (ZMod n)) →+ QZChar G :=
  pairMapZ1 (.id G) (ofZMod n).toIntLinearMap
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{Fact}}\left(\mathord{\text{toHom}}\left(\chi\right).\mathord{\text{ker.IsOpen}}\right)$.

$$
\mathord{\text{Fact}}\left(\mathord{\text{toHom}}\left(\chi\right).\mathord{\text{ker.IsOpen}}\right)
$$

**Lean declaration (line 23)**

```lean
instance : Fact (toHom χ).ker.IsOpen
```

## `abelianLift_mk`

**Lemma**

For any parameter of type $G$ $g$, $\mathord{\text{abelianLift}}\left(\chi, g\right)$ equals $\mathord{\text{.ofAdd}}\left(\mathord{\text{χ.1}}\left(g\right)\right)$.

$$
\begin{gathered}
\forall\, g : G, \\
\mathord{\text{abelianLift}}\left(\chi, g\right) = \mathord{\text{.ofAdd}}\left(\mathord{\text{χ.1}}\left(g\right)\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
@[simp] lemma abelianLift_mk (g : G) : abelianLift χ g = .ofAdd (χ.1 g)
```

## `continuous_abelianLift`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{abelianLift}}\left(\chi\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{abelianLift}}\left(\chi\right)\right)
$$

**Lean declaration (line 27)**

```lean
@[fun_prop] lemma continuous_abelianLift : Continuous (abelianLift χ)
```

## `isOpen_ker`

**Lemma**

$\mathord{\text{ker}}\left(\chi\right).\mathord{\text{IsOpen}}$ holds.

$$
\mathord{\text{ker}}\left(\chi\right).\mathord{\text{IsOpen}}
$$

**Lean declaration (line 30)**

```lean
lemma isOpen_ker : (ker χ).IsOpen
```

## `exists_apply_ne_zero_of_notMem_ker`

**Lemma**

For any parameter $G$, parameter of type $G \mathbin{\text{→*}} C$ $f$, parameter $\sigma$, parameter of type $\mathord{@}\mathord{\text{IsClosed}}\left(G, \mathord{\text{\_}}, \mathord{\text{f.ker}}\right)$ $h$, assuming $G$ is a group and an instance of $\mathord{\text{TopologicalSpace}}\left(G\right)$ is available and an instance of $\mathord{\text{NonarchimedeanGroup}}\left(G\right)$ is available and $\sigma$ does not belong to $\mathord{\text{f.ker}}$ (denoted by $n$), There exists parameter of type $\mathord{\text{QZChar}}\left(G\right)$ $\chi$ such that (For any parameter $g$, if $g$ belongs to $\mathord{\text{f.ker}}$, then $\mathord{\text{χ.1}}\left(g\right)$ equals $0$) and $\mathord{\text{χ.1}}\left(\sigma\right)$ does not equal $0$.

$$
\begin{gathered}
\forall\, G,\; \left[\mathord{\text{Group}}\left(G\right)\right],\; \left[\mathord{\text{TopologicalSpace}}\left(G\right)\right],\; \left[N : \mathord{\text{NonarchimedeanGroup}}\left(G\right)\right],\; f : G \mathbin{\text{→*}} C,\; \sigma,\; h : \mathord{@}\mathord{\text{IsClosed}}\left(G, \mathord{\text{\_}}, \mathord{\text{f.ker}}\right),\; n : \sigma \notin \mathord{\text{f.ker}}, \\
\exists\, \chi : \mathord{\text{QZChar}}\left(G\right),\quad \left(\forall\, g,\quad g \in \mathord{\text{f.ker}} \Longrightarrow \mathord{\text{χ.1}}\left(g\right) = 0\right) \land \mathord{\text{χ.1}}\left(\sigma\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma exists_apply_ne_zero_of_notMem_ker {G} [Group G] [TopologicalSpace G]
  [N : NonarchimedeanGroup G] (f : G →* C) σ (h : @IsClosed G _ f.ker) (n : σ ∉ f.ker) :
  ∃ χ : QZChar G, (∀ g ∈ f.ker, χ.1 g = 0) ∧ χ.1 σ ≠ 0
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{NonarchimedeanGroup}}\left(G\right)$.

$$
\mathord{\text{NonarchimedeanGroup}}\left(G\right)
$$

**Lean declaration (line 42)**

```lean
instance : NonarchimedeanGroup G
```

## `mem_of_forall_abelianLift`

> For profinite G and a closed subgroup H of G^ab, an element of G^ab killed by every
> continuous character G → ℚ/ℤ that kills H lies in H.

**Lemma**

For any parameter of type $\mathord{\text{Subgroup}}\left(\mathord{\text{\_}}\right)$ $H$, parameter of type $\mathord{\text{IsClosed}}\left(\mathord{\text{H.carrier}}\right)$ $c$, For any parameter $\sigma$, if (For any parameter of type $\mathord{\text{QZChar}}\left(G\right)$ $\chi$, if (For any parameter $g$, if $g$ belongs to $H$, then $\mathord{\text{abelianLift}}\left(\chi, g\right)$ equals $1$), then $\mathord{\text{abelianLift}}\left(\chi, \sigma\right)$ equals $1$), then $\sigma$ belongs to $H$.

$$
\begin{gathered}
\forall\, H : \mathord{\text{Subgroup}}\left(\mathord{\text{\_}}\right),\; c : \mathord{\text{IsClosed}}\left(\mathord{\text{H.carrier}}\right), \\
\forall\, \sigma, \\
\left(\forall\, \chi : \mathord{\text{QZChar}}\left(G\right),\quad \left(\forall\, g,\quad g \in H \Longrightarrow \mathord{\text{abelianLift}}\left(\chi, g\right) = 1\right) \Longrightarrow \mathord{\text{abelianLift}}\left(\chi, \sigma\right) = 1\right)\;\Longrightarrow \\
\sigma \in H
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma mem_of_forall_abelianLift {H : Subgroup _} (c : IsClosed H.carrier) : ∀ σ,
  (∀ χ : QZChar G, (∀ g ∈ H, abelianLift χ g = 1) → abelianLift χ σ = 1) →
  σ ∈ H
```

## `abelianization_ext`

> For a profinite group G, two elements of the topological abelianisation of G are equal if
> every continuous character χ : G → ℚ/ℤ takes the same value on them.

**Lemma**

For any parameter $g$, $g'$, assuming For any parameter of type $\mathord{\text{QZChar}}\left(G\right)$ $\chi$, $\mathord{\text{abelianLift}}\left(\chi, g\right)$ equals $\mathord{\text{abelianLift}}\left(\chi, g'\right)$ (denoted by $h$), $g$ equals $g'$.

$$
\begin{gathered}
\forall\, g, g',\; h : \forall\, \chi : \mathord{\text{QZChar}}\left(G\right),\quad \mathord{\text{abelianLift}}\left(\chi, g\right) = \mathord{\text{abelianLift}}\left(\chi, g'\right), \\
g = g'
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
@[ext] lemma abelianization_ext {g g'} (h : ∀ χ : QZChar G, abelianLift χ g = abelianLift χ g') :
  g = g'
```

## `exists_hom_abelianLift_eq`

> Pontryagin duality for profinite G: if s maps a group X homomorphically to the additive maps
> from continuous characters of G to ℚ/ℤ, some homomorphism f : X → G^ab has χ(f(x)) = s(x)(χ)
> for all χ, x.

**Lemma**

For any parameter $X$, parameter of type $\mathord{\text{Additive}}\left(X\right) \mathbin{\text{→+}} \mathord{\text{QZChar}}\left(G\right) \mathbin{\text{→+}} \mathord{\text{QZ}}$ $s$, assuming $X$ is a group, There exists parameter of type $X \mathbin{\text{→*}} \mathord{\text{\_}}$ $f$ such that For any parameter $\chi$, $x$, $\mathord{\text{abelianLift}}\left(\chi, f\left(x\right)\right)$ equals $\mathord{\text{.ofAdd}}\left(s\left(\mathord{\text{.ofMul}}\left(x\right), \chi\right)\right)$.

$$
\begin{gathered}
\forall\, X,\; \left[\mathord{\text{Group}}\left(X\right)\right],\; s : \mathord{\text{Additive}}\left(X\right) \mathbin{\text{→+}} \mathord{\text{QZChar}}\left(G\right) \mathbin{\text{→+}} \mathord{\text{QZ}}, \\
\exists\, f : X \mathbin{\text{→*}} \mathord{\text{\_}},\quad \forall\, \chi, x,\quad \mathord{\text{abelianLift}}\left(\chi, f\left(x\right)\right) = \mathord{\text{.ofAdd}}\left(s\left(\mathord{\text{.ofMul}}\left(x\right), \chi\right)\right)
\end{gathered}
$$

**Lean declaration (line 60)**

```lean
lemma exists_hom_abelianLift_eq {X} [Group X] (s : Additive X →+ QZChar G →+ QZ) :
    ∃ f : X →* _, ∀ χ x, abelianLift χ (f x) = .ofAdd (s (.ofMul x) χ)
```

## `continuous_iff_isOpen_ker`

**Lemma**

For any parameter of type $C \mathbin{\text{→*}} \mathord{\text{\_}}$ $f$, assuming an instance of $\mathord{\text{TopologicalSpace}}\left(C\right)$ is available and an instance of $\mathord{\text{IsTopologicalGroup}}\left(C\right)$ is available, $\mathord{\text{Continuous}}\left(f\right)$ holds if and only if (For any parameter of type $\mathord{\text{QZChar}}\left(G\right)$ $\chi$, $\mathord{\text{abelianLift}}\left(\chi\right).\mathord{\text{comp}}\left(f\right).\mathord{\text{ker.IsOpen}}$ holds).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{TopologicalSpace}}\left(C\right)\right],\; \left[\mathord{\text{IsTopologicalGroup}}\left(C\right)\right],\; f : C \mathbin{\text{→*}} \mathord{\text{\_}}, \\
\mathord{\text{Continuous}}\left(f\right) \iff \left(\forall\, \chi : \mathord{\text{QZChar}}\left(G\right),\quad \mathord{\text{abelianLift}}\left(\chi\right).\mathord{\text{comp}}\left(f\right).\mathord{\text{ker.IsOpen}}\right)
\end{gathered}
$$

**Lean declaration (line 71)**

```lean
lemma continuous_iff_isOpen_ker [TopologicalSpace C] [IsTopologicalGroup C] {f : C →* _} :
  Continuous f ↔ ∀ χ : QZChar G, ((abelianLift χ).comp f).ker.IsOpen
```

## `star_locIdele`

**Lemma**

For any parameter $E$, parameter of type $\mathord{\text{FinPlace}}\left(E\right)$ $v$, parameter $x$, assuming $E$ is a field and an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available and an instance of $\mathord{\text{NumberField.IsCMField}}\left(E\right)$ is available, $\mathord{\text{star}}\left(\mathord{\text{locIdele}}\left(v, x\right)\right)$ equals $\mathord{\text{locIdele}}\left(\mathord{\text{\_}}, \mathord{\text{x.map}}\left(\mathord{\text{conjLoc}}\left(\mathord{\text{rfl}}\right).1\right)\right)$.

$$
\begin{gathered}
\forall\, E,\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{NumberField}}\left(E\right)\right],\; \left[\mathord{\text{NumberField.IsCMField}}\left(E\right)\right],\; v : \mathord{\text{FinPlace}}\left(E\right),\; x, \\
\mathord{\text{star}}\left(\mathord{\text{locIdele}}\left(v, x\right)\right) = \mathord{\text{locIdele}}\left(\mathord{\text{\_}}, \mathord{\text{x.map}}\left(\mathord{\text{conjLoc}}\left(\mathord{\text{rfl}}\right).1\right)\right)
\end{gathered}
$$

**Lean declaration (line 79)**

```lean
lemma star_locIdele {E} [Field E] [NumberField E] [NumberField.IsCMField E] {v : FinPlace E} x :
  star (locIdele v x) = locIdele _ (x.map (conjLoc rfl).1)
```

## `algHeckeChars`

> The group of pairs (θ, n): θ a character of the finite ideles of K with open kernel, n ∈
> ℤ^{Hom(K,ℂ)}, and θ(x) = ∏_σ σ(x)^{−n_σ} on K^×.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 87)**

```lean
noncomputable def algHeckeChars : Subgroup (((𝔸f K)ˣ →* ℂˣ) × Multiplicative ((K →+* ℂ) → ℤ)) :=
  .ofDiv {θ | IsOpen (SetLike.coe _) ∧ ∀ x, θ.1 (principalIdele x) = ∏ σ,
  σ x ^ (-θ.2.toAdd σ)} ⟨1, by simp⟩ fun a h
  _ k ↦ ⟨(a.1.ker ⊓ _).isOpen_mono (by aesop_cat) (h.1.inter k.1), by simp_all [zpow_add₀, field]⟩
```

## `AlgHeckeChar`

> The type of algebraic Hecke characters of K: pairs (θ, n) of a character of the finite
> ideles and its infinity type, as in `algHeckeChars`.

This declaration is shown in the original Lean. Unsupported term ↥.

**Lean declaration (line 94)**

```lean
abbrev AlgHeckeChar := ↥(algHeckeChars K)
```

## `artinAt`

> The local Artin map K_v^× → Γ^ab: the Artin map to the abelianised decomposition group of
> the chosen place above v, followed by the map induced by inclusion.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 100)**

```lean
noncomputable def artinAt (v : FinPlace K) :=
  (QuotientGroup.map _ (_root_.commutator Γ).topologicalClosure
  (decompGroup ..).subtype (Set.MapsTo.closure (map_derivedSeries_le_derivedSeries _ 1 ⟨·, ·, rfl⟩)
  (by fun_prop))).comp (localArtin Γ (placeOver v) v)
```

## `artinMap`

> The global Artin map from finite ideles to Γ^ab, chosen so that χ(Art a) = ∑_v χ(Art_v a_v)
> for every continuous character χ of Γ.

This declaration is shown in the original Lean. Complex summation or product index.

**Lean declaration (line 107)**

```lean
noncomputable def artinMap := Classical.epsilon fun f : _ →* _ ↦ ∀ χ a,
  QZChar.abelianLift χ (f a) = ∏ᶠ v, QZChar.abelianLift χ (artinAt Γ v (ideleAt v a))
```

## Lean context

```lean
open Nat Subgroup Fact QuotientGroup MonoidHom QZ DFunLike

variable {G C} [Group G] [CommGroup C] [TopologicalSpace G] [IsTopologicalGroup G]

attribute [instance] isClosed_topologicalClosure

namespace QZChar

variable (χ : QZChar G)

omit [IsTopologicalGroup G] in

variable [CompactSpace G] [TotallyDisconnectedSpace G]

end QZChar

variable (Γ K : Type) [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K]

variable {K} [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
```
