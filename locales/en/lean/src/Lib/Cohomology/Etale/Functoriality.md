# Mathematical notes on `Functoriality.lean`

Source file `src/Lib/Cohomology/Etale/Functoriality.lean`

Declarations identified: 22.
Declarations shown in the original Lean: 7.

See the Lean context at the end for file-level parameters and notation.

> Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
> result; see Lib.Cohomology.Etale.ContinuityAtlas).
> 
> This file: Functoriality of Ext of abelian presheaves in both variables and along exact functors.

## `abbrev`

> exact functors

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 18)**

```lean
class abbrev IsExactFunctor := Additive Ξ, PreservesFiniteLimits Ξ, PreservesFiniteColimits Ξ
```

## `H.smul_eq_push`

**Lemma**

For any parameter of type $R$ $r$, parameter $x$, assuming an instance of $\mathord{\text{CoeffAction}}\left(R, F\right)$ is available, $r \cdot x$ equals $\mathord{\text{push}}\left(N, \left(\mathord{\text{CoeffAction.act}}\left(r\right) : \mathord{\text{End}}\left(F\right)\right).\mathord{\text{asHom}}, n, x\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{CoeffAction}}\left(R, F\right)\right],\; r : R,\; x, \\
r \cdot x = \mathord{\text{push}}\left(N, \left(\mathord{\text{CoeffAction.act}}\left(r\right) : \mathord{\text{End}}\left(F\right)\right).\mathord{\text{asHom}}, n, x\right)
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma H.smul_eq_push [CoeffAction R F] (r : R) x : r • x = push N
  (CoeffAction.act r : End F).asHom n x
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{IsGrothendieckAbelian}}.\{\text{1}\}\left(\mathord{\text{AbFunctor}}\left(C\right)\right)$.

$$
\mathord{\text{IsGrothendieckAbelian}}.\{\text{1}\}\left(\mathord{\text{AbFunctor}}\left(C\right)\right)
$$

**Lean declaration (line 27)**

```lean
instance : IsGrothendieckAbelian.{1} (AbFunctor C)
```

## `H.dimension_shift_induction`

> Induction on Ext classes out of N: a property holds for every class if it holds for
> morphisms N → F and, for each short exact 0 → S₁ → S₂ → S₃ → 0, passes from x in Ext^n(N,S₃)
> to its image in Ext^{n+1}(N,S₁).

**Lemma**

For any parameter of type $\forall\, F, n,\quad H\left(N, F, n\right) \Longrightarrow \mathord{\text{Prop}}$ $P$, parameter of type $\forall\, F, f,\quad \mathord{@}P\left(F, 0, \mathord{\text{mk₀}}\left(f\right)\right)$ $\mathord{\text{h₀}}$, parameter of type $\forall\, S,\;\mathord{\text{hS}} : \mathord{\text{ShortExact}}\left(S\right),\;n, x,\quad \mathord{@}P\left(\mathord{\text{\_}}, n, x\right) \Longrightarrow P\left(\mathord{\text{x.comp}}\left(\mathord{\text{hS.extClass}}, \mathord{\text{rfl}}\right)\right)$ $h$, $P\left(x\right)$ holds.

$$
\begin{gathered}
\forall\, P : \forall\, F, n,\quad H\left(N, F, n\right) \Longrightarrow \mathord{\text{Prop}},\; \mathord{\text{h₀}} : \forall\, F, f,\quad \mathord{@}P\left(F, 0, \mathord{\text{mk₀}}\left(f\right)\right),\; h : \forall\, S,\;\mathord{\text{hS}} : \mathord{\text{ShortExact}}\left(S\right),\;n, x,\quad \mathord{@}P\left(\mathord{\text{\_}}, n, x\right) \Longrightarrow P\left(\mathord{\text{x.comp}}\left(\mathord{\text{hS.extClass}}, \mathord{\text{rfl}}\right)\right), \\
P\left(x\right)
\end{gathered}
$$

**Lean declaration (line 33)**

```lean
@[induction_eliminator] lemma H.dimension_shift_induction {P : ∀ {F n}, H N F n → Prop} (h₀ : ∀ F f,
  @P F 0 (mk₀ f)) (h : ∀ S (hS : ShortExact S) n x, @P _ n x → P (x.comp hS.extClass rfl)) : P x
```

## `mapExactFunctor_mapExactFunctor`

**Lemma**

$\mathord{\text{x.mapExactFunctor}}\left(\Phi\right).\mathord{\text{mapExactFunctor}}\left(\Theta\right)$ equals $\mathord{\text{x.mapExactFunctor}}\left(\Phi \mathbin{\text{⋙}} \Theta\right)$.

$$
\mathord{\text{x.mapExactFunctor}}\left(\Phi\right).\mathord{\text{mapExactFunctor}}\left(\Theta\right) = \mathord{\text{x.mapExactFunctor}}\left(\Phi \mathbin{\text{⋙}} \Theta\right)
$$

**Lean declaration (line 43)**

```lean
lemma mapExactFunctor_mapExactFunctor : (x.mapExactFunctor Φ).mapExactFunctor Θ =
  x.mapExactFunctor (Φ ⋙ Θ)
```

## `mapExactFunctor_naturality`

**Lemma**

$\mathord{\text{push}}\left(\mathord{\text{\_}}, \eta\left(F\right), n, \mathord{\text{x.mapExactFunctor}}\left(\Phi\right)\right)$ equals $\mathord{\text{map}}\left(\mathord{\text{\_}}, \eta\left(N\right), n, \mathord{\text{x.mapExactFunctor}}\left(\Psi\right)\right)$.

$$
\mathord{\text{push}}\left(\mathord{\text{\_}}, \eta\left(F\right), n, \mathord{\text{x.mapExactFunctor}}\left(\Phi\right)\right) = \mathord{\text{map}}\left(\mathord{\text{\_}}, \eta\left(N\right), n, \mathord{\text{x.mapExactFunctor}}\left(\Psi\right)\right)
$$

**Lean declaration (line 46)**

```lean
lemma mapExactFunctor_naturality : push _ (η F) n (x.mapExactFunctor Φ) =
  map _ (η N) n (x.mapExactFunctor Ψ)
```

## `map_id`

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 53)**

```lean
@[simp] lemma map_id : map F (𝟙 N) n x = x := by simp
```

## `map_comp`

**Lemma**

$\mathord{\text{map}}\left(F, \mathord{\text{α'}} \gg \alpha, n, x\right)$ equals $\mathord{\text{map}}\left(F, \mathord{\text{α'}}, n, \mathord{\text{map}}\left(F, \alpha, n, x\right)\right)$.

$$
\mathord{\text{map}}\left(F, \mathord{\text{α'}} \gg \alpha, n, x\right) = \mathord{\text{map}}\left(F, \mathord{\text{α'}}, n, \mathord{\text{map}}\left(F, \alpha, n, x\right)\right)
$$

**Lean declaration (line 55)**

```lean
lemma map_comp : map F (α' ≫ α) n x = map F α' n (map F α n x)
```

## `push_comp`

**Lemma**

$\mathord{\text{push}}\left(N, \beta \gg \mathord{\text{β'}}, n, x\right)$ equals $\mathord{\text{push}}\left(N, \mathord{\text{β'}}, n, \mathord{\text{push}}\left(N, \beta, n, x\right)\right)$.

$$
\mathord{\text{push}}\left(N, \beta \gg \mathord{\text{β'}}, n, x\right) = \mathord{\text{push}}\left(N, \mathord{\text{β'}}, n, \mathord{\text{push}}\left(N, \beta, n, x\right)\right)
$$

**Lean declaration (line 57)**

```lean
lemma push_comp : push N (β ≫ β') n x = push N β' n (push N β n x)
```

## `mapHom`

> The additive map sending a morphism α: M → N to the pull-back Ext^n(N,F) → Ext^n(M,F).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 60)**

```lean
def mapHom F M N n := AddMonoidHom.mk' (@map C _ N M F · n) (by simp)
```

## `map_push`

**Lemma**

$\mathord{\text{map}}\left(G, \alpha, n, \mathord{\text{push}}\left(N, \beta, n, x\right)\right)$ equals $\mathord{\text{push}}\left(M, \beta, n, \mathord{\text{map}}\left(F, \alpha, n, x\right)\right)$.

$$
\mathord{\text{map}}\left(G, \alpha, n, \mathord{\text{push}}\left(N, \beta, n, x\right)\right) = \mathord{\text{push}}\left(M, \beta, n, \mathord{\text{map}}\left(F, \alpha, n, x\right)\right)
$$

**Lean declaration (line 62)**

```lean
lemma map_push : map G α n (push N β n x) = push M β n (map F α n x)
```

## `mapₗ`

> For a ring R acting on F and α: M → N, the pull-back Ext^n(N,F) → Ext^n(M,F) as an R-linear
> map.

This declaration is shown in the original Lean. Expected ,, found with.

**Lean declaration (line 66)**

```lean
def mapₗ F [CoeffAction R F] (α : M ⟶ N) n : H N F n →ₗ[R] H M F n :=
  { map .. with map_smul' _ := map_push α (End.asHom _) }
```

## `mapExactFunctor_restrictAlong_id`

This declaration is shown in the original Lean. Unsupported term 𝟭.

**Lean declaration (line 69)**

```lean
lemma mapExactFunctor_restrictAlong_id : x.mapExactFunctor (restrictAlong (𝟭 _)) =
  x := by induction x <;> aesop
```

## `IsCohomEquiv.of_isIso`

**Lemma**

assuming an instance of $\mathord{\text{IsIso}}\left(\alpha\right)$ is available, $\mathord{\text{IsCohomEquiv}}\left(F, \alpha\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsIso}}\left(\alpha\right)\right], \\
\mathord{\text{IsCohomEquiv}}\left(F, \alpha\right)
\end{gathered}
$$

**Lean declaration (line 74)**

```lean
lemma IsCohomEquiv.of_isIso [IsIso α] : IsCohomEquiv F α
```

## `Comparison.pull_push`

**Lemma**

For any parameter of type $\mathord{\text{\_}} \mathbin{\text{⋙}} G \longrightarrow G'$ $\beta$, parameter $\gamma$, $\mathord{\text{γ'}}$, parameter $\alpha$, $x$, assuming $\mathord{\text{whiskerLeft}}\left(\mathord{\text{\_}}, \gamma\right) \gg \beta$ equals $\mathord{\text{c.coeffHom}} \gg \mathord{\text{γ'}}$ (denoted by $h$), $\mathord{\text{pull}}\left(\left\langle \mathord{\text{\_}}, \beta \right\rangle, \alpha, n, \mathord{\text{push}}\left(N, \gamma, n, x\right)\right)$ equals $\mathord{\text{push}}\left(N', \mathord{\text{γ'}}, n, \mathord{\text{c.pull}}\left(\alpha, n, x\right)\right)$.

$$
\begin{gathered}
\forall\, \beta : \mathord{\text{\_}} \mathbin{\text{⋙}} G \longrightarrow G',\; \gamma, \mathord{\text{γ'}},\; h : \mathord{\text{whiskerLeft}}\left(\mathord{\text{\_}}, \gamma\right) \gg \beta = \mathord{\text{c.coeffHom}} \gg \mathord{\text{γ'}},\; \alpha, x, \\
\mathord{\text{pull}}\left(\left\langle \mathord{\text{\_}}, \beta \right\rangle, \alpha, n, \mathord{\text{push}}\left(N, \gamma, n, x\right)\right) = \mathord{\text{push}}\left(N', \mathord{\text{γ'}}, n, \mathord{\text{c.pull}}\left(\alpha, n, x\right)\right)
\end{gathered}
$$

**Lean declaration (line 77)**

```lean
lemma Comparison.pull_push (β : _ ⋙ G ⟶ G') γ γ' (h : whiskerLeft _ γ ≫ β = c.coeffHom ≫ γ') α x :
    pull ⟨_, β⟩ α n (push N γ n x) = push N' γ' n (c.pull α n x)
```

## `Comparison.id_pull`

**Lemma**

$\mathord{\text{id}}\left(F\right).\mathord{\text{pull}}\left(\alpha\right)$ equals $\mathord{\text{map}}\left(F, \alpha\right)$.

$$
\mathord{\text{id}}\left(F\right).\mathord{\text{pull}}\left(\alpha\right) = \mathord{\text{map}}\left(F, \alpha\right)
$$

**Lean declaration (line 80)**

```lean
@[simp] lemma Comparison.id_pull : (id F).pull α =
  map F α
```

## `Comparison.trans`

> The composite of comparisons (φ,β) from F to F' and (φ',β') from F' to F'': the functor φ∘φ'
> with the map Fφφ' → F'φ' → F''.

**Abbreviation**

define $\mathord{\text{Comparison.trans}}$ as $\left\langle \mathord{\text{\_}} \mathbin{\text{⋙}} \mathord{\text{\_}}, \mathord{\text{c'.φ.whiskerLeft}}\left(\mathord{\text{c.coeffHom}}\right) \gg \mathord{\text{c'.coeffHom}} \right\rangle$ with values of type $\mathord{\text{Comparison}}\left(F, F''\right)$.

$$
\mathord{\text{Comparison.trans}} = \left\langle \mathord{\text{\_}} \mathbin{\text{⋙}} \mathord{\text{\_}}, \mathord{\text{c'.φ.whiskerLeft}}\left(\mathord{\text{c.coeffHom}}\right) \gg \mathord{\text{c'.coeffHom}} \right\rangle
$$

**Lean declaration (line 85)**

```lean
abbrev Comparison.trans : Comparison F F'' := ⟨_ ⋙ _, c'.φ.whiskerLeft c.coeffHom ≫ c'.coeffHom⟩
```

## `IsCohomEquiv.comp_iff`

**Lemma**

For any parameter of type $\mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{α'}}\right)$ $h'$, $\mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{α'}} \gg \alpha\right)$ holds if and only if $\mathord{\text{IsCohomEquiv}}\left(F, \alpha\right)$ holds.

$$
\begin{gathered}
\forall\, h' : \mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{α'}}\right), \\
\mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{α'}} \gg \alpha\right) \iff \mathord{\text{IsCohomEquiv}}\left(F, \alpha\right)
\end{gathered}
$$

**Lean declaration (line 89)**

```lean
lemma IsCohomEquiv.comp_iff (h' : IsCohomEquiv F α') : IsCohomEquiv F (α' ≫ α) ↔
  IsCohomEquiv F α
```

## `pull_id_eq_push`

This declaration is shown in the original Lean. Unsupported term 𝟭.

**Lean declaration (line 94)**

```lean
lemma pull_id_eq_push : pull ⟨𝟭 C, β⟩ (𝟙 N) n =
  push N β n := by ext; simp [mapExactFunctor_restrictAlong_id]
```

## `pull_whiskerRight`

**Lemma**

For any parameter $\varphi$, $\psi$, parameter $\eta$, parameter of type $\mathord{\text{\_}} \longrightarrow F'$ $\beta$, parameter of type $N' \longrightarrow \mathord{\text{\_}}$ $\alpha$, $\mathord{\text{pull}}\left(\left\langle \varphi, \mathord{\text{whiskerRight}}\left(\eta, F\right) \gg \beta \right\rangle, \alpha, n\right)$ equals $\mathord{\text{pull}}\left(\left\langle \psi, \beta \right\rangle, \alpha \gg \mathord{\text{whiskerRight}}\left(\eta, N\right), n\right)$.

$$
\begin{gathered}
\forall\, \varphi, \psi,\; \eta,\; \beta : \mathord{\text{\_}} \longrightarrow F',\; \alpha : N' \longrightarrow \mathord{\text{\_}}, \\
\mathord{\text{pull}}\left(\left\langle \varphi, \mathord{\text{whiskerRight}}\left(\eta, F\right) \gg \beta \right\rangle, \alpha, n\right) = \mathord{\text{pull}}\left(\left\langle \psi, \beta \right\rangle, \alpha \gg \mathord{\text{whiskerRight}}\left(\eta, N\right), n\right)
\end{gathered}
$$

**Lean declaration (line 97)**

```lean
lemma pull_whiskerRight {φ ψ} η (β : _ ⟶ F') (α : N' ⟶ _) :
  pull ⟨φ, whiskerRight η F ≫ β⟩ α n = pull ⟨ψ, β⟩ (α ≫ whiskerRight η N) n
```

## `map_pull_eq_pull_map`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 101)**

```lean
lemma map_pull_eq_pull_map {b} (w : a' ≫ a = b ≫ whiskerLeft _ α := by exact freeAb.hom_ext) n x :
    map _ a' n (c.pull a n x) = c.pull b n (map F α n x) := by aesop
```

## `pull_trans`

**Lemma**

For any parameter of type $N'' \longrightarrow \mathord{\text{\_}}$ $\mathord{\text{α'}}$, parameter $x$, $\mathord{\text{c'.pull}}\left(\mathord{\text{α'}}, n, \mathord{\text{c.pull}}\left(a, n, x\right)\right)$ equals $\mathord{\text{c.trans}}\left(c'\right).\mathord{\text{pull}}\left(\mathord{\text{α'}} \gg \mathord{\text{whiskerLeft}}\left(\mathord{\text{\_}}, a\right), n, x\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{α'}} : N'' \longrightarrow \mathord{\text{\_}},\; x, \\
\mathord{\text{c'.pull}}\left(\mathord{\text{α'}}, n, \mathord{\text{c.pull}}\left(a, n, x\right)\right) = \mathord{\text{c.trans}}\left(c'\right).\mathord{\text{pull}}\left(\mathord{\text{α'}} \gg \mathord{\text{whiskerLeft}}\left(\mathord{\text{\_}}, a\right), n, x\right)
\end{gathered}
$$

**Lean declaration (line 104)**

```lean
lemma pull_trans {α' : N'' ⟶ _} x : c'.pull α' n (c.pull a n x) =
    (c.trans c').pull (α' ≫ whiskerLeft _ a) n x
```

## Lean context

```lean
noncomputable section

open CategoryTheory Limits Abelian.Ext Functor Function H ShortComplex ShortExact

variable {D C C' C''} [Category D] [Category C] [Category C'] [Category C''] {F G N M K :
  AbFunctor C} {F' G' N' M' : AbFunctor C'} {F'' N'' : AbFunctor C''} {n} (c :
  Comparison F F') (c' : Comparison F' F'') (a' : M' ⟶ N') (a : N' ⟶ c.φ ⋙ N) (α' : K ⟶ M) (α :
  M ⟶ N) (β : F ⟶ G) (β' : G ⟶ K) (Ξ : (D ⥤ Ab) ⥤ AbFunctor C') {R} [Ring R]

variable (R) {Φ Ψ} [@IsExactFunctor C C' _ _ Φ] [IsExactFunctor Ψ] {Θ}
  [@IsExactFunctor C' C'' _ _ Θ] (η : Φ ⟶ Ψ) (x : H N F n)

attribute [simp] mapExactFunctor_comp mapExactFunctor_mk₀ mapExactFunctor_extClass mapExtAddHom

attribute [local simp] H.map H.push Comparison.pull mk₀_add

set_option backward.isDefEq.respectTransparency false

namespace H

end H

variable {c c' a a' α' α}

namespace Comparison
```
