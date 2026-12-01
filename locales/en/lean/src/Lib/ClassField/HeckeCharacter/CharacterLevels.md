# Mathematical notes on `CharacterLevels.lean`

Source file `src/Lib/ClassField/HeckeCharacter/CharacterLevels.lean`

Declarations identified: 7.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM
> field (known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).
> 
> This file: Rational and tame-level points of U(1); finiteness of its ray class group.

## `rationalU1`

> The subgroup of rational points of U(1)(𝔸): the adeles u with uū = 1 that come from E.

This declaration is shown in the original Lean. Expected ), found ▸.

**Lean declaration (line 17)**

```lean
def rationalU1 :=
  mk (.comap (unitary (𝔸 E)).subtype toAdele.range.1.1) (.imp' star (star_toAdele · ▸ congrArg _))
```

## `integralU1`

> For a set S of finite places, the subgroup of U(1)(𝔸) of elements whose finite part is
> integral and congruent to 1 modulo every place of S.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 22)**

```lean
def integralU1 {E : Type _} [Field E] [NumberField E] [NumberField.IsCMField E]
    (S : Finset (FinPlace E)) :=
  ofDiv {u : unitary (𝔸 E) | ∃ h, ∀ w ∈ S, reduceAt w ⟨u.1.2, h⟩ = 1} ⟨1,
  one_mem _, by tauto⟩ fun _ ⟨a, _⟩ v ⟨b, _⟩ ↦ have := mul_mem a (star_mem_Ô b)
  ⟨this, fun w _ ↦ by simpa [v.2.1, *, mul_assoc, ← Prod.snd_mul,
    ← Prod.snd_star] using! (map_mul (reduceAt w) ⟨_, this⟩ ⟨_, b⟩).symm⟩
```

## `isOpen_integralU1`

**Lemma**

$\mathord{\text{integralU1}}\left(S\right).\mathord{\text{IsOpen}}$ holds.

$$
\mathord{\text{integralU1}}\left(S\right).\mathord{\text{IsOpen}}
$$

**Lean declaration (line 29)**

```lean
lemma isOpen_integralU1 : (integralU1 S).IsOpen
```

## `mem_integralU1_of_snd_eq_one`

**Lemma**

For any parameter of type $\mathord{\text{unitary}}\left(\mathord{\text{𝔸}}\left(E\right)\right)$ $u$, parameter $S$, if $\mathord{\text{u.1.2}}$ equals $1$, then $u$ belongs to $\mathord{\text{integralU1}}\left(S\right)$.

$$
\begin{gathered}
\forall\, u : \mathord{\text{unitary}}\left(\mathord{\text{𝔸}}\left(E\right)\right),\; S, \\
\mathord{\text{u.1.2}} = 1\;\Longrightarrow \\
u \in \mathord{\text{integralU1}}\left(S\right)
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma mem_integralU1_of_snd_eq_one (u : unitary (𝔸 E)) {S} : u.1.2 = 1 → u ∈ integralU1 S
```

## `exists_divStar`

> Hilbert 90 for finite ideles: for every norm-one adele u of the CM field E there is a finite
> idele y such that the finite part of u equals y/ȳ.

**Lemma**

For any parameter of type $\mathord{\text{unitary}}\left(\mathord{\text{𝔸}}\left(E\right)\right)$ $u$, There exists parameter $y$ such that $\frac{u}{\mathord{\text{divStar}}\left(\mathord{\text{finIdeleIncl}}\left(y\right)\right)}.1.2$ equals $1$.

$$
\begin{gathered}
\forall\, u : \mathord{\text{unitary}}\left(\mathord{\text{𝔸}}\left(E\right)\right), \\
\exists\, y,\quad \frac{u}{\mathord{\text{divStar}}\left(\mathord{\text{finIdeleIncl}}\left(y\right)\right)}.1.2 = 1
\end{gathered}
$$

**Lean declaration (line 41)**

```lean
lemma exists_divStar (u : unitary (𝔸 E)) : ∃ y, (u / divStar (finIdeleIncl y)).1.2 = 1
```

## `reduceU1`

> Reduction modulo w: the homomorphism from the elements of U(1)(𝔸) with integral finite part
> to the multiplicative group of the residue field at w.

This declaration is shown in the original Lean. Unsupported symbol ∅.

**Lean declaration (line 48)**

```lean
def reduceU1 {E : Type _} [Field E] [NumberField E] [NumberField.IsCMField E] (w : FinPlace E) :=
  ((reduceAt w).1.comp ⟨⟨fun u : integralU1 ∅ ↦ ⟨_, u.2.1⟩, rfl⟩, by simp⟩).toHomUnits
```

## `finite_u1_classGroup`

> The class group of `U(1)` of tame level `S` is finite.

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 52)**

```lean
instance finite_u1_classGroup :
  Finite (_ ⧸ rationalU1 ⊔ integralU1 S) := let f := divStar.1.comp finIdeleIncl
  have := finiteIndex_idele_subgroup_of_isOpen ((rationalU1 ⊔ _).comap f) ((isOpen_mono le_sup_right
    (isOpen_integralU1 S)).preimage (divStar.2.comp (.units_map _ (.prodMk_right 1)))) fun x _ ↦
    mem_sup.2 ⟨divStar (x.map _), (RingHom.range _).mul_mem ⟨x, rfl⟩ (by simp), _,
    mem_integralU1_of_snd_eq_one _ (divStar _).2.2, mul_div_cancel ..⟩
  .of_surjective (QuotientGroup.map _ _ f le_rfl) (Quot.ind (exists_divStar · |>.imp' (↑) fun y h ↦
    (QuotientGroup.eq_iff_div_mem.2 (mem_sup_right (mem_integralU1_of_snd_eq_one _ h))).symm))
```

## Lean context

```lean
noncomputable section

open Subgroup

variable {E : Type _} [Field E] [CMType E]
  (S : Finset (FinPlace E))

open NumberField IsCMField
```
