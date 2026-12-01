# Mathematical notes on `Frames.lean`

Source file `src/Lib/Shimura/Uniformisation/Frames.lean`

Declarations identified: 18.
Declarations shown in the original Lean: 8.

See the Lean context at the end for file-level parameters and notation.

> Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
> (known result; see Lib.Shimura.Uniformisation.AppellHumbert).
> 
> This file: Adelic unitary similitude group, torsion module, frames of hermitian forms, reflections,
> signatures.

## `CMBase`

> A choice of one complex embedding Φ_v for each infinite place v of E, together with a base
> place v₀; E has at least two infinite places.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 17)**

```lean
class CMBase E [Field E] extends CMType E, Nontrivial (InfinitePlace E) where v₀ : InfinitePlace E
```

## `AdelicTorsion`

> The torsion O_E-module (𝔸_f / Ô)ⁿ: n-tuples of finite adeles of E modulo integral ones, an
> adelic model of (E / O_E)ⁿ.

This declaration is shown in the original Lean. Unsupported symbol ⧸.

**Lean declaration (line 27)**

```lean
def AdelicTorsion := _ ⧸ Submodule.pi .univ fun _ : n ↦ Subalgebra.toSubmodule (R := 𝓞 E)
  ⟨(Ô E).1, (algebraMap_mem_Ô.2 ·.2)⟩ deriving AddCommGroup, Module (𝓞 E)
```

## `IsFrameFor`

> x in GL_n of the finite adeles of E is a frame for the matrix β over E: xᴴβx is a scalar
> matrix ε·1 with ε a unit of the profinite integers Ẑ.

**Definition of the proposition**

There exists parameter of type $\mathord{\text{Ô}}\left(\mathbb{Q}, \mathord{\text{ˣ}}\right)$ $\varepsilon$ such that $\mathord{\text{xᴴ}} \cdot \mathord{\text{β.map}}\left(\mathord{\text{algebraMap}}\,\ldots\right) \cdot \mathord{\text{x.1}}$ equals $\mathord{\text{finAdeleIncl}}\left(\mathbb{Q}, E, \varepsilon\right) \cdot 1$.

$$
\exists\, \varepsilon : \mathord{\text{Ô}}\left(\mathbb{Q}, \mathord{\text{ˣ}}\right),\quad \mathord{\text{xᴴ}} \cdot \mathord{\text{β.map}}\left(\mathord{\text{algebraMap}}\,\ldots\right) \cdot \mathord{\text{x.1}} = \mathord{\text{finAdeleIncl}}\left(\mathbb{Q}, E, \varepsilon\right) \cdot 1
$$

**Lean declaration (line 35)**

```lean
def IsFrameFor := ∃ ε : (Ô ℚ)ˣ, xᴴ * β.map (algebraMap ..) * x.1 = finAdeleIncl ℚ E ε • 1
```

## `IsScalarFrame`

> The rational number c is positive and x is a frame for the scalar matrix c·1: c·xᴴx = ε·1
> for some unit ε of Ẑ.

**Definition of the proposition**

For any rational number $c$, $0$ is less than $c$ and $\mathord{\text{IsFrameFor}}\left(\left(c : E\right) \cdot 1, x\right)$ holds.

$$
\begin{gathered}
\forall\, c\in \mathbb{Q}, \\
0 < c \land \mathord{\text{IsFrameFor}}\left(\left(c : E\right) \cdot 1, x\right)
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
@[simp] abbrev IsScalarFrame (c : ℚ) := 0 < c ∧ IsFrameFor ((c : E) • 1) x
```

## `IsFrameFor.mul_iff`

> If x is a frame for the form β, then for c in E and g in GL_n of the finite adeles, xg is a
> frame for cβ if and only if g is a frame for the scalar form c·1.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 43)**

```lean
lemma IsFrameFor.mul_iff {c : E} {g} : IsFrameFor β x → (IsFrameFor (c • β) (x * g) ↔ IsFrameFor
  (c • 1) g) | ⟨ε, h⟩ => (Equiv.mulLeft ε⁻¹).exists_congr' fun _ ↦ by
               simpa [map_smul', gram_mul, -conjTranspose_mul, h, mul_smul, smul_comm c] using
                 ((ε.isUnit.map (Ô ℚ).subtype).map _).smul_left_cancel
```

## `abelianDim`

> The number |n| times the number of infinite places of E; for a CM field E this is
> |n|·[E⁺:ℚ], with E⁺ the maximal real subfield.

**Definition**

define $\mathord{\text{abelianDim}}$ as $\mathord{\text{Fintype.card}}\left(n\right) \cdot \mathord{\text{Fintype.card}}\left(\mathord{\text{InfinitePlace}}\left(E\right)\right)$.

$$
\mathord{\text{abelianDim}} = \mathord{\text{Fintype.card}}\left(n\right) \cdot \mathord{\text{Fintype.card}}\left(\mathord{\text{InfinitePlace}}\left(E\right)\right)
$$

**Lean declaration (line 52)**

```lean
def abelianDim := Fintype.card n * Fintype.card (InfinitePlace E)
```

## `GU`

> The group of unitary similitudes: the g in GL_n of the finite adeles of E such that gᴴg is a
> scalar finite idele of ℚ.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 56)**

```lean
def GU := Subgroup.ofDiv {g : GL n (𝔸f E) | ∃ c, IsScalarFrame g c} ⟨1, 1,
  rfl, 1, by simp⟩ fun _ ⟨c, _, h⟩ _ ⟨d, b, k⟩ ↦
  ⟨d⁻¹ * c, by bound, by simpa [mul_smul, h.mul_iff, ← k.mul_iff, b.ne'] using ⟨1, by simp⟩⟩
```

## `GUPlus`

> The monoid of similitudes g in `GU` whose inverse has integral entries, that is,
> which enlarge the standard lattice.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 62)**

```lean
def GUPlus := @Submonoid.copy (GL n _) _ (_ ⊓ ((Ô E).matrix.1.1.comap (Units.coeHom _))⁻¹)
  {g ∈ GU .. | ∀ i j, g⁻¹ i j ∈ Ô E} rfl
```

## `torsionClass`

> The O_E-linear map sending a vector of finite adeles to its class in (𝔸_f / Ô)ⁿ.

**Definition**

Given type $E$, an instance of $\mathord{\text{Field}}.\{\text{0}\}\left(E\right)$ is available, an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available, type $n$, define $\mathord{\text{torsionClass}}\left(E, n\right)$ as $\mathord{\text{Submodule.mkQ}}\left(\mathord{\text{\_}}\right)$ with values of type $\left(n \to \mathord{\text{𝔸f}}\left(E\right)\right) \mathbin{\text{→ₗ}_{\mathord{\text{𝓞}}\left(E\right)}} \mathord{\text{AdelicTorsion}}\left(E, n\right)$.

$$
\mathord{\text{torsionClass}}\left(E, n\right) = \mathord{\text{Submodule.mkQ}}\left(\mathord{\text{\_}}\right)
$$

**Lean declaration (line 71)**

```lean
def torsionClass {E : Type} [Field.{0} E] [NumberField E] {n : Type} :
    (n → 𝔸f E) →ₗ[𝓞 E] AdelicTorsion E n := Submodule.mkQ _
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{Algebra}}\left(E, \mathbb{C}\right)$.

$$
\mathord{\text{Algebra}}\left(E, \mathbb{C}\right)
$$

**Lean declaration (line 74)**

```lean
instance : Algebra E ℂ
```

## `toFinGL`

> The diagonal embedding of GL_n(E) in GL_n of the finite adeles of E.

**Abbreviation**

Given type $E$, an instance of $\mathord{\text{Field}}.\{\text{0}\}\left(E\right)$ is available, an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available, type $n$, an instance of $\mathord{\text{Fintype}}.\{\text{0}\}\left(n\right)$ is available, define $\mathord{\text{toFinGL}}\left(E, n\right)$ as $\mathord{\text{map}}\left(\mathord{\text{algebraMap}}\,\ldots\right)$ with values of type $\mathord{\text{GL}}\left(n, E\right) \mathbin{\text{→*}} \mathord{\text{GL}}\left(n, \mathord{\text{𝔸f}}\left(E\right)\right)$.

$$
\mathord{\text{toFinGL}}\left(E, n\right) = \mathord{\text{map}}\left(\mathord{\text{algebraMap}}\,\ldots\right)
$$

**Lean declaration (line 77)**

```lean
abbrev toFinGL {E : Type} [Field.{0} E] [NumberField E] {n : Type} [Fintype.{0} n] :
    GL n E →* GL n (𝔸f E) := map (algebraMap ..)
```

## `IsReflection`

> J is a reflection: J = u wᵀ − 1 with w·u = 2, so J is 1 on the line of u and −1 on the
> kernel of w.

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 82)**

```lean
def IsReflection := ∃ u w, w ⬝ᵥ u = 2 ∧ J = vecMulVec u w - 1
```

## `IsSignedFrameFor`

> x is a frame for β (`IsFrameFor`), Φ_w(β) is positive definite for every infinite place w ≠ v₀,
> and Φ_{v₀}(β)·J is positive definite.

**Definition of the proposition**

For any parameter $\beta$, $\mathord{\text{IsFrameFor}}\left(\beta, x\right)$ holds and (For any parameter $w$, $\left(\mathord{\text{β.map}}\left(\Phi\left(w\right)\right) \cdot \mathord{\text{ite}}\left(w = \mathord{\text{v₀}}, J, 1\right)\right).\mathord{\text{PosDef}}$ holds).

$$
\begin{gathered}
\forall\, \beta, \\
\mathord{\text{IsFrameFor}}\left(\beta, x\right) \land \left(\forall\, w,\quad \left(\mathord{\text{β.map}}\left(\Phi\left(w\right)\right) \cdot \mathord{\text{ite}}\left(w = \mathord{\text{v₀}}, J, 1\right)\right).\mathord{\text{PosDef}}\right)
\end{gathered}
$$

**Lean declaration (line 86)**

```lean
abbrev IsSignedFrameFor β := IsFrameFor β x ∧ ∀ w, (β.map (Φ w) * ite (w = v₀) J 1).PosDef
```

## `IsSignedFrame`

> Some matrix β over E has x as a frame, Φ_w(β) positive definite for w ≠ v₀ and Φ_{v₀}(β)·J
> positive definite (`IsSignedFrameFor`).

**Definition of the proposition**

There exists parameter $\beta$ such that $\mathord{\text{IsSignedFrameFor}}\left(x, J, \beta\right)$ holds.

$$
\exists\, \beta,\quad \mathord{\text{IsSignedFrameFor}}\left(x, J, \beta\right)
$$

**Lean declaration (line 90)**

```lean
def IsSignedFrame := ∃ β, IsSignedFrameFor x J β
```

## `ratConj`

> The conjugate Φ_{v₀}(z)·J·Φ_{v₀}(z)⁻¹ of the complex matrix J by z in GL_n(E), taken through the
> embedding Φ v₀.

**Definition**

define $\mathord{\text{ratConj}}$ as $\mathord{\text{toConjAct}}\left(\mathord{\text{z.map}}\left(\Phi\left(\mathord{\text{v₀}}\right)\right)\right) \cdot J$.

$$
\mathord{\text{ratConj}} = \mathord{\text{toConjAct}}\left(\mathord{\text{z.map}}\left(\Phi\left(\mathord{\text{v₀}}\right)\right)\right) \cdot J
$$

**Lean declaration (line 94)**

```lean
def ratConj := toConjAct (z.map (Φ v₀)) • J
```

## `IsReflection.conj`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 96)**

```lean
lemma IsReflection.conj {J} (z : GL n ℂ) : IsReflection J →
  IsReflection (z.1 * J * z⁻¹.1) | ⟨u, w, _⟩ => ⟨z *ᵥ u, w ᵥ* z⁻¹, by
  simp [dotProduct_mulVec, mul_sub, sub_mul, mul_vecMulVec, vecMulVec_mul, *]⟩
```

## `IsFrameFor.conj_iff`

**Lemma**

$\mathord{\text{IsFrameFor}}\left(\mathord{\text{zᴴ}} \cdot \beta \cdot \mathord{\text{z.1}}, x\right)$ holds if and only if $\mathord{\text{IsFrameFor}}\left(\beta, \mathord{\text{toFinGL}}\left(z\right) \cdot x\right)$ holds.

$$
\mathord{\text{IsFrameFor}}\left(\mathord{\text{zᴴ}} \cdot \beta \cdot \mathord{\text{z.1}}, x\right) \iff \mathord{\text{IsFrameFor}}\left(\beta, \mathord{\text{toFinGL}}\left(z\right) \cdot x\right)
$$

**Lean declaration (line 100)**

```lean
lemma IsFrameFor.conj_iff : IsFrameFor (zᴴ * β * z.1) x ↔
  IsFrameFor β (toFinGL z * x)
```

## `IsSignedFrame.mul`

> If `IsSignedFrame` holds for (x, J), then for z in GL_n(E) and a unitary similitude g in
> `GU` it holds for (zxg, zJz⁻¹), with z acting on J through the embedding Φ v₀.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 105)**

```lean
lemma IsSignedFrame.mul {x J} (h : IsSignedFrame x J) z {g} : g ∈ GU E n →
  IsSignedFrame (toFinGL z * x * g) (ratConj z J) | ⟨c, a, k⟩ => h.rec fun _ ⟨h, H⟩ ↦
  ⟨_, ((IsFrameFor.conj_iff _ z⁻¹).2 (by simpa)).mul_iff.2 k, fun w ↦ by
  split <;> simpa [ratConj, units_smul_def, mul_assoc, ↓map_smul', ↓map_conjTranspose_mul_mul, *,
    ↓← val_map_apply] using! (z⁻¹.map _).isUnit.posDef_star_left_conjugate_iff.2 ((H w).smul a)⟩
```

## Lean context

```lean
noncomputable section

open NumberField ConjAct Matrix GeneralLinearGroup ComplexOrder Pointwise

section

variable (E : Type) [Field.{0} E] [NumberField E] (n : Type) [Fintype.{0} n] [IsCMField E]

variable {E n} (β : Matrix n n E) (x : GL n (𝔸f E))

variable (E n)

end

variable {E : Type} [Field.{0} E] [CMBase E] {n : Type} [Fintype.{0} n] {β : Matrix n n E}
  (x : GL n (𝔸f E)) (z : GL n E) (J : Matrix n n ℂ)
```
