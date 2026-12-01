# Mathematical notes on `CrystallineTests.lean`

Source file `src/Lib/PadicComparison/Crystalline/CrystallineTests.lean`

Declarations identified: 10.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Crystalline comparison: p-adic étale cohomology with good reduction is crystalline
> (known result; see Lib.PadicComparison.Crystalline.CrystallineClasses).
> 
> This file: Divided power ideal, p-complete torsion-free algebras, reduction modulo divided
> powers.

## `pdIdeal`

> The ideal 𝔡(S) of the elements x of S such that n! divides x^n for every n.

This declaration is shown in the original Lean. Expected }, found !.

**Lean declaration (line 15)**

```lean
def pdIdeal : Ideal S := ⟨⟨⟨{x | ∀ n, ↑n ! ∣ x ^ n}, fun a b n ↦ @add_pow .. ▸
  dvd_sum (by grw [← a ·, ← b _, ← choose_mul_factorial_mul_factorial <| mem_range_succ_iff.1 ·,
  mul_rotate]; simp)⟩, by rintro ⟨⟩ <;> simp⟩, by simp_all [mul_pow, Dvd.dvd.mul_left]⟩
```

## `pdIdeal_le_comap`

**Lemma**

$\mathord{\text{pdIdeal}}\left(B\right)$ is less than or equal to $\mathord{\text{comap}}\left(f, \mathord{\text{pdIdeal}}\left(k\right)\right)$.

$$
\mathord{\text{pdIdeal}}\left(B\right) \le \mathord{\text{comap}}\left(f, \mathord{\text{pdIdeal}}\left(k\right)\right)
$$

**Lean declaration (line 19)**

```lean
lemma pdIdeal_le_comap : pdIdeal B ≤ comap f (pdIdeal k)
```

## `pdQuotientMk`

> The quotient map S → S/𝔡(S), where 𝔡(S) = `pdIdeal` S is the ideal of the x with n!
> dividing x^n for all n.

**Abbreviation**

define $\mathord{\text{pdQuotientMk}}$ as $\mathord{\text{Ideal.Quotient.mk}}\left(\mathord{\text{pdIdeal}}\left(S\right)\right)$.

$$
\mathord{\text{pdQuotientMk}} = \mathord{\text{Ideal.Quotient.mk}}\left(\mathord{\text{pdIdeal}}\left(S\right)\right)
$$

**Lean declaration (line 24)**

```lean
abbrev pdQuotientMk := Ideal.Quotient.mk (pdIdeal S)
```

## `pdQuotientMap`

> For a ring homomorphism f: B → k, the induced homomorphism B/𝔡(B) → k/𝔡(k), where 𝔡 is the
> ideal `pdIdeal`.

**Abbreviation**

define $\mathord{\text{pdQuotientMap}}$ as $\mathord{\text{quotientMap}}\left(\mathord{\text{\_}}, f, \mathord{\text{pdIdeal\_le\_comap}}\left(f\right)\right)$.

$$
\mathord{\text{pdQuotientMap}} = \mathord{\text{quotientMap}}\left(\mathord{\text{\_}}, f, \mathord{\text{pdIdeal\_le\_comap}}\left(f\right)\right)
$$

**Lean declaration (line 28)**

```lean
abbrev pdQuotientMap := quotientMap _ f (pdIdeal_le_comap f)
```

## `IsCompleteTorsionFree`

> The ring S is p-torsion-free and p-adically complete.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 31)**

```lean
structure IsCompleteTorsionFree [ThePrime p] where
  (regular : IsSMulRegular S p) complete : IsAdicComplete (span {(p : S)}) S
```

## `CrysTest`

> The full subcategory of commutative S-algebras that are p-torsion-free and p-adically
> complete.

**Abbreviation**

define $\mathord{\text{CrysTest}}$ as $\mathord{@}\mathord{\text{FullSubcategory}}\left(\mathord{\text{CommAlg}}\left(S\right), \mathord{\text{\_}}, \left(\mathord{\text{IsCompleteTorsionFree}}\left(\mathord{\cdot}\right)\right)\right)$.

$$
\mathord{\text{CrysTest}} = \mathord{@}\mathord{\text{FullSubcategory}}\left(\mathord{\text{CommAlg}}\left(S\right), \mathord{\text{\_}}, \left(\mathord{\text{IsCompleteTorsionFree}}\left(\mathord{\cdot}\right)\right)\right)
$$

**Lean declaration (line 36)**

```lean
abbrev CrysTest := @FullSubcategory (CommAlg S) _ (IsCompleteTorsionFree ·)
```

## `pdReduction`

> For a ring map r: k → B/𝔡(B), the functor A ↦ A/𝔡(A) from p-torsion-free p-adically complete
> B-algebras to k-algebras, with 𝔡 the ideal `pdIdeal`.

This declaration is shown in the original Lean. Unsupported symbol ⧸.

**Lean declaration (line 40)**

```lean
def pdReduction (r : k →+* B ⧸ pdIdeal B) : CrysTest B ⥤ CommAlg k := by
  let (A : CrysTest B) := ((pdQuotientMap (algebraMap _ A.1)).comp r).toAlgebra
  refine ⟨(.of _ <| ·.1.1 ⧸ _), fun f ↦ ConcreteCategory.ofHom ⟨pdQuotientMap _, (by
  simp [algebraMap]; rcases r ·; exact congr($(f.1.1.2 _)))⟩, ?_, ?_⟩ <;> intros <;> ext ⟨⟩ <;> rfl
```

## `CrysTest.restrictScalars`

> Restriction of scalars along S → B, from p-torsion-free p-complete B-algebras to p-torsion-free
> p-complete S-algebras.

**Definition**

Given an instance of $\mathord{\text{Algebra}}\left(S, B\right)$ is available, define $\mathord{\text{CrysTest.restrictScalars}}$ as $\mathord{\text{lift}}\left(\mathord{\text{\_}}, \iota\left(\mathord{\text{\_}}\right) \mathbin{\text{⋙}} \mathord{\text{restrictAlg}}\,\ldots, \left(\mathord{\cdot}.2\right)\right)$ with values of type $\mathord{\text{CrysTest}}\left(B\right) \mathbin{\text{⥤}} \mathord{\text{CrysTest}}\left(S\right)$.

$$
\mathord{\text{CrysTest.restrictScalars}} = \mathord{\text{lift}}\left(\mathord{\text{\_}}, \iota\left(\mathord{\text{\_}}\right) \mathbin{\text{⋙}} \mathord{\text{restrictAlg}}\,\ldots, \left(\mathord{\cdot}.2\right)\right)
$$

**Lean declaration (line 47)**

```lean
def CrysTest.restrictScalars [Algebra S B] : CrysTest B ⥤ CrysTest S :=
  lift _ (ι _ ⋙ restrictAlg ..) (·.2)
```

## `PadicCompletion`

> For a commutative ring S, its completion with respect to the ideal generated by p.

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 51)**

```lean
abbrev PadicCompletion (p : ℕ) := AdicCompletion (span {(p : S)}) S
```

## `isCompleteTorsionFree_completion`

**Lemma**

For any parameter of type $\mathord{\text{IsSMulRegular}}\left(B, p\right)$ $h$, $\mathord{\text{IsCompleteTorsionFree}}\left(\mathord{\text{PadicCompletion}}\left(B, p\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsSMulRegular}}\left(B, p\right), \\
\mathord{\text{IsCompleteTorsionFree}}\left(\mathord{\text{PadicCompletion}}\left(B, p\right)\right)
\end{gathered}
$$

**Lean declaration (line 53)**

```lean
lemma isCompleteTorsionFree_completion (h : IsSMulRegular B p) :
  IsCompleteTorsionFree (PadicCompletion B p)
```

## Lean context

```lean
open CategoryTheory ObjectProperty Ideal Nat Finset

variable {p} [ThePrime p] (S) [CommRing.{0} S] {B k} [CommRing B] [CommRing k] (f : B →+* k)
```
