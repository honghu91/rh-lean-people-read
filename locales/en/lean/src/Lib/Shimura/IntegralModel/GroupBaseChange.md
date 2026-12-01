# Mathematical notes on `GroupBaseChange.lean`

Source file `src/Lib/Shimura/IntegralModel/GroupBaseChange.lean`

Declarations identified: 17.
Declarations shown in the original Lean: 7.

See the Lean context at the end for file-level parameters and notation.

> Part of: Integral Kuga–Sato models for GU(1,n−1) with level covers and congruence relation
> (known result; see Lib.Shimura.IntegralModel.ModelExistence).
> 
> Part of: Abelian schemes: isogenies finite flat, [m]*L = L^{m²}, Cartier, unramified torsion (known
> result; see Lib.Shimura.AbelianScheme.ThetaFamily).
> 
> This file: PEL datum with theta group, Lagrangian and padding; good primes; class identities. Base
> change of group schemes with ring action: points, sections, homomorphisms.

## `xiForm`

> For ξ in E and vectors x, y of finite adeles of E, the finite adele ξ·∑ᵢ ȳᵢxᵢ.

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 21)**

```lean
noncomputable def xiForm {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] {m : Type}
    [Fintype.{0} m] ξ (x y : m → 𝔸f E) := algebraMap E _ ξ * Star.star y ⬝ᵥ x
```

## `HasPadding`

> The integer c of E has a padding to r: there are a₁, …, a_{r−3} spanning O_E over ℤ with c
> c̄ + 3 + ∑ a_l ā_l = r.

**Definition of the proposition**

For any parameter $E$, parameter $r$, $c$, assuming an instance of $\mathord{\text{Field}}.\{\text{0}\}\left(E\right)$ is available and an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available and an instance of $\mathord{\text{IsCMField}}\left(E\right)$ is available, There exists parameter of type $\mathord{\text{Fin}}\left(r - 3\right) \to \mathord{\text{𝓞}}\left(E\right)$ $a$ such that $\mathord{\text{span}}\left(\mathbb{Z}, \mathord{\text{.range}}\left(a\right)\right)$ equals $\top$ and $\mathord{\text{Star.star}}\left(c\right) \cdot c + 3 + \sum_{l} \mathord{\text{Star.star}}\left(a\left(l\right)\right) \cdot a\left(l\right)$ equals $r$.

$$
\begin{gathered}
\forall\, E,\; \left[\mathord{\text{Field}}.\{\text{0}\}\left(E\right)\right],\; \left[\mathord{\text{NumberField}}\left(E\right)\right],\; \left[\mathord{\text{IsCMField}}\left(E\right)\right],\; r, c, \\
\exists\, a : \mathord{\text{Fin}}\left(r - 3\right) \to \mathord{\text{𝓞}}\left(E\right),\quad \mathord{\text{span}}\left(\mathbb{Z}, \mathord{\text{.range}}\left(a\right)\right) = \top \land \mathord{\text{Star.star}}\left(c\right) \cdot c + 3 + \sum_{l} \mathord{\text{Star.star}}\left(a\left(l\right)\right) \cdot a\left(l\right) = r
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
def HasPadding E [Field.{0} E] [NumberField E] [IsCMField E] r c := ∃ a :
    Fin (r - 3) → 𝓞 E, span ℤ (.range a) = ⊤ ∧ Star.star c * c + 3 + ∑ l, Star.star (a l) * a l = r
```

## `PEL`

> PEL data: β = 1 − β̄, a level 𝔑 ≠ 0, ξ in E, r ≥ 3, a degree bound i, the group T of odd
> order dual to the integral vectors under ψ_f(ξ yᴴx), a self-annihilating L containing the
> r-torsion, and paddings of norms to r.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 32)**

```lean
structure PEL (E) [Field.{0} E] [CMBase E] where
  (β 𝔑 : 𝓞 E) ξ : E
  (rank r i) (T lagrangian : AddSubgroup (_root_.AdelicTorsion E (Fin rank))) star_beta :
    Star.star β = 1 - β
  three_le_r : 3 ≤ r
  level_ne_zero : 𝔑 ≠ 0
  degree_spec : IsCutDegree T i r (thetaRanks T r) ∧ ∀ j ≤ i, ∀ y, r ^ j • y ∈ T →
    y ∈ torsionBy _ _ 𝔑
  odd_card : Odd (Nat.card T)
  mem_T y : torsionClass y ∈ T ↔ ∀ z, torsionClass z = 0 → ψf E (xiForm ξ y z) = 1
  mem_lagrangian y : torsionClass y ∈ lagrangian ↔ ∀ z, torsionClass z ∈ lagrangian →
    ψf E (xiForm ξ y z) = 1
  torsion_mem_lagrangian s : r • s = 0 → s ∈ lagrangian
  exists_padding : HasPadding E r 1 ∧ HasPadding E r β
  nonempty : Nonempty (Fin rank)
  xi_im_pos_and_re_eq_zero v : 0 < (Φ v ξ).im ∧ (Φ v ξ).re = 0
  emb_beta_eq_of_ne : ∀ v ≠ v₀, Φ v β.val = Φ v₀ (Star.star β.val)
  emb_star_beta_ne : Φ v₀ (Star.star β.val) ≠ Φ v₀ β.val
```

## `PEL.Index`

> The index set {0, …, rk − 1} of the entries of vectors in E^rk, where rk is the rank in the
> data D.

**Abbreviation**

Given parameter of type $\mathord{\text{PEL}}\left(E\right)$ $D$, define $\mathord{\text{PEL.Index}}\left(D\right)$ as $\mathord{\text{Fin}}\left(\mathord{\text{D.rank}}\right)$.

$$
\mathord{\text{PEL.Index}}\left(D\right) = \mathord{\text{Fin}}\left(\mathord{\text{D.rank}}\right)
$$

**Lean declaration (line 53)**

```lean
abbrev PEL.Index (D : PEL E) := Fin D.rank
```

## `PEL.levelTorsion`

> The level module: the O_E-submodule of (𝔸_f / Ô)ⁿ of elements killed by the integer 𝔑 of E.

**Definition**

Given parameter of type $\mathord{\text{PEL}}\left(E\right)$ $D$, define $\mathord{\text{PEL.levelTorsion}}\left(D\right)$ as $\mathord{\text{torsionBy}}\left(\mathord{\text{\_}}, \mathord{\text{\_root\_.AdelicTorsion}}\left(E, \mathord{\text{D.Index}}\right), \mathord{\text{D.𝔑}}\right)$.

$$
\mathord{\text{PEL.levelTorsion}}\left(D\right) = \mathord{\text{torsionBy}}\left(\mathord{\text{\_}}, \mathord{\text{\_root\_.AdelicTorsion}}\left(E, \mathord{\text{D.Index}}\right), \mathord{\text{D.𝔑}}\right)
$$

**Lean declaration (line 56)**

```lean
noncomputable def PEL.levelTorsion (D : PEL E) := torsionBy _ (_root_.AdelicTorsion E D.Index) D.𝔑
```

## `PEL.T_le_levelTorsion`

**Lemma**

$\mathord{\text{D.T}}$ is less than or equal to $\mathord{\text{D.levelTorsion.toAddSubgroup}}$.

$$
\mathord{\text{D.T}} \le \mathord{\text{D.levelTorsion.toAddSubgroup}}
$$

**Lean declaration (line 63)**

```lean
lemma PEL.T_le_levelTorsion : D.T ≤
  D.levelTorsion.toAddSubgroup
```

## `PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT`

**Typeclass instance**

provide an instance of $\mathord{\text{Finite}}\left(\mathord{\text{D.T}}\right)$.

$$
\mathord{\text{Finite}}\left(\mathord{\text{D.T}}\right)
$$

**Lean declaration (line 68)**

```lean
instance PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT :
    Finite D.T
```

## `PEL.IsGoodAt`

> The ideal w of O_E contains neither r nor |T|; for some prime p and integer b, w and a
> nonzero prime other than w contain p and β − b, β − b is coprime to β̄ − b, and 𝔑 to w·(p,
> β̄ − b).

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 74)**

```lean
def PEL.IsGoodAt w := (↑D.r ∉ w ∧ ↑(Nat.card D.T) ∉ w) ∧ ∃ p b, Nat.Prime p ∧ ↑p ∈ w ∧
  D.β - (b : ℤ) ∈ w ∧ IsCoprime (D.β - b) (Star.star D.β - b) ∧ Ideal.span {D.𝔑} ⊔ w * .span
  {↑p, Star.star D.β - b} = ⊤ ∧ ∃ v : FinPlace E, v ≠ w ∧ ↑p ∈ v.1 ∧ D.β - b ∈ v.1
```

## `PEL.HasClassLaws`

> The class c in Pic A satisfies the parallelogram law `Pic.ParallelogramLaw` and, for all
> T-points x, y of A, ⟨βx, y⟩ = ⟨x, (1 − β)y⟩ and y^*c = ⟨βy, y⟩ + 0^*c, with the pairing
> `Pic.pairing`.

**Definition of the proposition**

For any parameter of type $\mathord{\text{Pic}}\left(\mathord{\text{\_}}\right)$ $c$, assuming an instance of $\mathord{\text{ModuleObj}}\left(\mathord{\text{𝓞}}\left(E\right), A\right)$ is available, $\mathord{\text{c.ParallelogramLaw}}$ holds and (For any parameter $T$, parameter of type $T \longrightarrow A$ $x$, $y$, $\mathord{\text{c.pairing}}\left(\mathord{\text{D.β}} \cdot x, y\right)$ equals $\mathord{\text{c.pairing}}\left(x, \left(1 - \mathord{\text{D.β}}\right) \cdot y\right)$ and $\mathord{\text{c.atPoint}}\left(y\right)$ equals $\mathord{\text{c.pairing}}\left(\mathord{\text{D.β}} \cdot y, y\right) + \mathord{\text{c.atPoint}}\left(0\right)$).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{ModuleObj}}\left(\mathord{\text{𝓞}}\left(E\right), A\right)\right],\; c : \mathord{\text{Pic}}\left(\mathord{\text{\_}}\right), \\
\mathord{\text{c.ParallelogramLaw}} \land \left(\forall\, T,\;x, y : T \longrightarrow A,\quad \mathord{\text{c.pairing}}\left(\mathord{\text{D.β}} \cdot x, y\right) = \mathord{\text{c.pairing}}\left(x, \left(1 - \mathord{\text{D.β}}\right) \cdot y\right) \land \mathord{\text{c.atPoint}}\left(y\right) = \mathord{\text{c.pairing}}\left(\mathord{\text{D.β}} \cdot y, y\right) + \mathord{\text{c.atPoint}}\left(0\right)\right)
\end{gathered}
$$

**Lean declaration (line 81)**

```lean
def PEL.HasClassLaws [ModuleObj (𝓞 E) A] (c : Pic _) := c.ParallelogramLaw ∧ ∀ ⦃T⦄ (x y : T ⟶ A),
  c.pairing (D.β • x) y =
  c.pairing x ((1 - D.β) • y) ∧ c.atPoint y = c.pairing (D.β • y) y + c.atPoint 0
```

## `IsGroupBaseChange.pointEquiv`

> For an O-compatible base change p : A' → A and an S'-scheme T, the O-linear bijection x ↦
> p∘x from T-points of A' over S' to T-points of A over S.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 87)**

```lean
@[simps! -isSimp apply] noncomputable def IsGroupBaseChange.pointEquiv {T} := LinearEquiv.mk (@h.2
  T).mk' (homMk <| h.1.lift _ _ ·.w) (by have := @h.1.hom_ext; cat_disch) (by cat_disch)
```

## `IsGroupBaseChange.pullSection`

> For a base change A' of A along b : S' → S, the O-linear map pulling sections of A over S
> back to sections of A' over S'.

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 92)**

```lean
noncomputable def IsGroupBaseChange.pullSection : (𝟙_ _ ⟶ A) →ₗ[O] 𝟙_ _ ⟶ A' :=
  h.pointEquiv.symm.1 ∘ₗ ⟨⟨_, comp_add (SemiCartesianMonoidalCategory.toUnit _)⟩, by simp⟩
```

## `IsGroupBaseChange.pullSection_comp`

**Lemma**

For any parameter $z$, $\mathord{\text{h.pullSection}}\left(z\right).\mathord{\text{left}} \gg \mathord{\text{p.left}}$ equals $b \gg \mathord{\text{z.left}}$.

$$
\begin{gathered}
\forall\, z, \\
\mathord{\text{h.pullSection}}\left(z\right).\mathord{\text{left}} \gg \mathord{\text{p.left}} = b \gg \mathord{\text{z.left}}
\end{gathered}
$$

**Lean declaration (line 95)**

```lean
@[reassoc] lemma IsGroupBaseChange.pullSection_comp z : (h.pullSection z).left ≫ p.left =
  b ≫ z.left
```

## `IsGroupBaseChange.atPoint_picClass_pull`

> For a base change p : A' → A, a line bundle N on A and a T-point x of A', the pull-back of
> the class of p*N along x equals the pull-back of the class of N along the point p∘x of A.

**Lemma**

For any parameter $T$, $\iota$, $N$, parameter $x$, $\mathord{@}\mathord{\text{Pic.atPoint}}\left(\mathord{\text{\_}}, A', T, \mathord{\text{N.pull}}\left(\mathord{\text{p.1}}\right).\mathord{\text{picClass}}, x\right)$ equals $\mathord{@}\mathord{\text{LineBundle.picClass}}\left(\mathord{\text{\_}}, \iota, N\right).\mathord{\text{atPoint}}\left(\mathord{\text{h.pointEquiv}}\left(x\right)\right)$.

$$
\begin{gathered}
\forall\, T, \iota, N,\; x, \\
\mathord{@}\mathord{\text{Pic.atPoint}}\left(\mathord{\text{\_}}, A', T, \mathord{\text{N.pull}}\left(\mathord{\text{p.1}}\right).\mathord{\text{picClass}}, x\right) = \mathord{@}\mathord{\text{LineBundle.picClass}}\left(\mathord{\text{\_}}, \iota, N\right).\mathord{\text{atPoint}}\left(\mathord{\text{h.pointEquiv}}\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 100)**

```lean
lemma IsGroupBaseChange.atPoint_picClass_pull {T ι N} x : @Pic.atPoint _ A' T (N.pull p.1).picClass
  x = (@LineBundle.picClass _ ι N).atPoint (h.pointEquiv x)
```

## `IsGroupBaseChange.smul_id_comp`

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 105)**

```lean
lemma IsGroupBaseChange.smul_id_comp (m : O) : (m • 𝟙 A').left ≫ p.left = p.left ≫ (m • 𝟙 A).left :=
    congr($(h.2.2 ..).1).trans (by simp [← comp_left])
```

## `IsGroupBaseChange.nsmul_id_comp`

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 108)**

```lean
lemma IsGroupBaseChange.nsmul_id_comp (m : ℕ) : (m • 𝟙 A').left ≫ p.left =
  p.left ≫ (m • 𝟙 A).left := mod_cast h.smul_id_comp m
```

## `IsGroupBaseChange.translation_comp`

**Lemma**

For any parameter $z$, $\mathord{\text{\_root\_.translation}}\left(\mathord{\text{h.pullSection}}\left(z\right)\right).\mathord{\text{left}} \gg \mathord{\text{p.left}}$ equals $\mathord{\text{p.left}} \gg \mathord{\text{\_root\_.translation}}\left(z\right).\mathord{\text{left}}$.

$$
\begin{gathered}
\forall\, z, \\
\mathord{\text{\_root\_.translation}}\left(\mathord{\text{h.pullSection}}\left(z\right)\right).\mathord{\text{left}} \gg \mathord{\text{p.left}} = \mathord{\text{p.left}} \gg \mathord{\text{\_root\_.translation}}\left(z\right).\mathord{\text{left}}
\end{gathered}
$$

**Lean declaration (line 111)**

```lean
lemma IsGroupBaseChange.translation_comp z : (_root_.translation (h.pullSection z)).left ≫ p.left =
  p.left ≫ (_root_.translation z).left
```

## `IsGroupBaseChange.exists_hom_baseChange`

> Let A', B' be base changes of A, B along b, c : S' → S, and F a natural map from c- to
> b-structures. An O-linear homomorphism χ : A → B induces one A' → B', acting on points
> through F and χ, compatible with pulled-back sections.

**Lemma**

For any parameter $c$, $B'$, $B$, parameter $q$, parameter of type $\mathord{\text{IsGroupBaseChange}}\left(c, q\right)$ $k$, parameter of type $\mathord{\text{Over.map}}\left(c\right) \longrightarrow \mathord{\text{\_}}$ $F$, parameter $\chi$, assuming an instance of $\mathord{\text{AddObj}}\left(B'\right)$ is available and an instance of $\mathord{\text{AddObj}}\left(B\right)$ is available and an instance of $\mathord{\text{ModuleObj}}\left(O, B'\right)$ is available and an instance of $\mathord{\text{ModuleObj}}\left(O, B\right)$ is available and an instance of $\mathord{\text{IsLinear}}\left(\chi\right)$ is available, There exists parameter of type $\mathord{\text{\_}} \longrightarrow B'$ $\psi$ such that (For any parameter $T$, parameter $u$, $\mathord{\text{k.pointEquiv}}\left(u \gg \psi\right)$ equals $\mathord{\text{F.1}}\left(T\right) \gg \mathord{\text{h.pointEquiv}}\left(u\right) \gg \chi$) and ($\mathord{\text{IsLinear}}\left(\psi\right)$ holds and (For any parameter $z$, $\mathord{\text{h.pullSection}}\left(z\right) \gg \psi$ equals $\mathord{\text{k.pullSection}}\left(z \gg \left(\chi : \mathord{\text{\_}} \longrightarrow B\right)\right)$)).

$$
\begin{gathered}
\forall\, c, B', B,\; \left[\mathord{\text{AddObj}}\left(B'\right)\right],\; \left[\mathord{\text{AddObj}}\left(B\right)\right],\; \left[\mathord{\text{ModuleObj}}\left(O, B'\right)\right],\; \left[\mathord{\text{ModuleObj}}\left(O, B\right)\right],\; q,\; k : \mathord{\text{IsGroupBaseChange}}\left(c, q\right),\; F : \mathord{\text{Over.map}}\left(c\right) \longrightarrow \mathord{\text{\_}},\; \chi,\; \left[\mathord{\text{IsLinear}}\left(\chi\right)\right], \\
\exists\, \psi : \mathord{\text{\_}} \longrightarrow B',\quad \left(\forall\, T,\;u,\quad \mathord{\text{k.pointEquiv}}\left(u \gg \psi\right) = \mathord{\text{F.1}}\left(T\right) \gg \mathord{\text{h.pointEquiv}}\left(u\right) \gg \chi\right) \land \mathord{\text{IsLinear}}\left(\psi\right) \land \left(\forall\, z,\quad \mathord{\text{h.pullSection}}\left(z\right) \gg \psi = \mathord{\text{k.pullSection}}\left(z \gg \left(\chi : \mathord{\text{\_}} \longrightarrow B\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 118)**

```lean
lemma IsGroupBaseChange.exists_hom_baseChange {c B' B} [AddObj B'] [AddObj B] [ModuleObj O B']
  [ModuleObj O B] {q} (k : IsGroupBaseChange c q) (F : Over.map c ⟶ _) χ [IsLinear χ] : ∃ ψ :
  _ ⟶ B', (∀ {T} u, k.pointEquiv (u ≫ ψ) = F.1 T ≫ h.pointEquiv u ≫ χ) ∧ IsLinear ψ ∧ ∀ z,
  h.pullSection z ≫ ψ = k.pullSection (z ≫ (χ : _ ⟶ B))
```

## Lean context

```lean
open CategoryTheory NumberField Submodule MonoidalCategory Over

variable {E : Type} [Field.{0} E] [CMBase E] {m : Type}
  [Fintype.{0} m]

variable (D : PEL E) {S : AlgebraicGeometry.Scheme} {S' : AlgebraicGeometry.Scheme} {b : S' ⟶ S}
  {O : Type} [CommRing O] {A' : CategoryTheory.Over S'} {A : CategoryTheory.Over S} [@AddObj S' A']
  [@AddObj S A] [ModuleObj O A'] [ModuleObj O A] {p : (CategoryTheory.Over.map b).obj A' ⟶ A}
  (h : IsGroupBaseChange (A := A) (B := A') b p)

attribute [instance] PEL.nonempty

include h
```
