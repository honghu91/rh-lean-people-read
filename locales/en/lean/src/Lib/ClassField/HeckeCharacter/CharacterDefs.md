# Mathematical notes on `CharacterDefs.lean`

Source file `src/Lib/ClassField/HeckeCharacter/CharacterDefs.lean`

Declarations identified: 10.
Declarations shown in the original Lean: 7.

See the Lean context at the end for file-level parameters and notation.

> Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM
> field (known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).
> 
> This file: Unitary Hecke characters, characters of U(1), base change, weight and tame part.

## `circleChar_inv_apply`

**Lemma**

For any parameter of type $G \to \mathord{\text{ₜ}} \cdot \mathord{\text{Circle}}$ $\chi$, parameter $x$, $\chi^{-1}\left(x\right)$ equals $\chi\left(x\right)^{-1}$.

$$
\begin{gathered}
\forall\, \chi : G \to \mathord{\text{ₜ}} \cdot \mathord{\text{Circle}},\; x, \\
\chi^{-1}\left(x\right) = \chi\left(x\right)^{-1}
\end{gathered}
$$

**Lean declaration (line 14)**

```lean
@[simp] lemma circleChar_inv_apply (χ : G →ₜ* Circle) x : χ⁻¹ x = (χ x)⁻¹
```

## `charsTrivialOnRat`

> For a map f from a topological monoid G to the adeles of E, the group of continuous
> circle-valued characters of G trivial wherever f(x) lies in E.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 18)**

```lean
def charsTrivialOnRat (f : G → 𝔸 E) : Subgroup (G →ₜ* Circle) :=
  ⟨⟨⟨{χ | ∀ x, f x ∈ toAdele.range → χ x = 1}, by simp; grind⟩, by simp⟩, by simp⟩
```

## `HeckeChar`

> The group of unitary Hecke characters of E: continuous circle-valued characters of the idele
> group trivial on principal ideles.

This declaration is shown in the original Lean. Unsupported term ↥.

**Lean declaration (line 23)**

```lean
abbrev HeckeChar := ↥(charsTrivialOnRat E _ Units.val)
```

## `AutChar`

> The group of continuous circle-valued characters of U(1)(𝔸), the norm-one adeles of the CM
> field E, trivial on elements coming from E.

This declaration is shown in the original Lean. Unsupported term ↥.

**Lean declaration (line 27)**

```lean
abbrev AutChar := ↥(charsTrivialOnRat E (unitary _) Subtype.val)
```

## `HeckeChar.finPart`

> The homomorphism sending a unitary Hecke character of E to its restriction to the finite
> ideles, with values in ℂ^×.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 34)**

```lean
def HeckeChar.finPart : HeckeChar E →* (𝔸f E)ˣ →* ℂˣ :=
  .mk' (Circle.toUnits.comp <| ·.1.1.comp finIdeleIncl) (by aesop)
```

## `HeckeChar.atUnif`

> The value of the Hecke character χ at the local idele given by the chosen uniformiser at the
> finite place w.

**Definition**

Given parameter of type $\mathord{\text{HeckeChar}}\left(E\right)$ $\chi$, parameter $w$, define $\mathord{\text{HeckeChar.atUnif}}\left(\chi, w\right)$ as $\mathord{\text{χ.finPart}}\left(\mathord{\text{locIdele}}\left(w, \mathord{\text{uniformizer}}\left(w\right)\right)\right).1$.

$$
\mathord{\text{HeckeChar.atUnif}}\left(\chi, w\right) = \mathord{\text{χ.finPart}}\left(\mathord{\text{locIdele}}\left(w, \mathord{\text{uniformizer}}\left(w\right)\right)\right).1
$$

**Lean declaration (line 39)**

```lean
def HeckeChar.atUnif (χ : HeckeChar E) w := (χ.finPart (locIdele w (uniformizer w))).1
```

## `divStar`

> The continuous homomorphism x ↦ x/x̄ from the units of a commutative topological monoid R
> with involution to the elements u with uū = 1.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 43)**

```lean
def divStar : Rˣ →ₜ* unitary R := ⟨.mk' (fun x ↦ ⟨x * star _,
  (x.mul_inv_mem_unitary (star x)).2 (by simp [mul_comm])⟩) (by simp; grind), by fun_prop⟩
```

## `coe_divStar`

**Lemma**

For any parameter of type $\mathord{\text{Rˣ}}$ $x$, $\mathord{\text{divStar}}\left(x\right).1$ equals $x \cdot \mathord{\text{star}}\left(\uparrow x^{-1}\right)$.

$$
\begin{gathered}
\forall\, x : \mathord{\text{Rˣ}}, \\
\mathord{\text{divStar}}\left(x\right).1 = x \cdot \mathord{\text{star}}\left(\uparrow x^{-1}\right)
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma coe_divStar (x : Rˣ) : (divStar x).1 = x * star ↑x⁻¹
```

## `AutChar.baseChange`

> Base change: the homomorphism sending a character μ of U(1)(𝔸), trivial on rational points,
> to the Hecke character x ↦ μ(x/x̄) of E.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 50)**

```lean
@[simps! -isSimp] def AutChar.baseChange : AutChar E →* HeckeChar E := .mk' (fun μ ↦
  ⟨μ.1.comp divStar, fun x ⟨y, h⟩ ↦ μ.2 _ ⟨y / star y, (star x).eq_mul_inv_iff_mul_eq.2 (by
    simp [← h, ← map_mul, div_mul_cancel_of_imp])⟩⟩) (by tauto)
```

## `AutChar.HasWeight`

> μ has weight e and tame part ψ: almost all residue characters ψ_w are trivial, and μ(u) =
> ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) whenever u has integral finite part.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 56)**

```lean
class AutChar.HasWeight (μ : AutChar E) (e : outParam (_ → ℤ))
    (ψ : outParam (∀ w : FinPlace E, MulChar (ResField w) ℂ)) where
  finite_ramified : {w | ψ w ≠ 1}.Finite
  apply_eq u h : μ.1 u = (∏ v, u.1.1 v ^ e v) * ∏ᶠ w, ψ w (reduceAt w ⟨u.1.2, h⟩)
```

## Lean context

```lean
noncomputable section

variable (E : Type*) [Field E] [CMType E] (G) [Monoid G]
  [TopologicalSpace G]

variable {E} {R} [CommMonoid R] [StarMul R] [TopologicalSpace R] [ContinuousMul R]
  [ContinuousStar R]
```
