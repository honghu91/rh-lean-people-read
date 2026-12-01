# Mathematical notes on `RingActions.lean`

Source file `src/Lib/General/Algebra/RingActions.lean`

Declarations identified: 17.
Declarations shown in the original Lean: 8.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of commutative and general algebra (textbook or folklore).
> 
> This file: Functoriality of adic completion; extending monoid actions to completions, localisations,
> Witt vectors.

## `adicMap`

> For a ring homomorphism f: R → S carrying the ideal I into J, the induced ring homomorphism
> from the I-adic completion of R to the J-adic completion of S.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 18)**

```lean
@[irreducible] def adicMap : AdicCompletion I R →+* AdicCompletion J S := liftRingHom J (fun n ↦
  (quotientMap _ f (by grw [← le_comap_pow, ← h])).comp (evalₐ I n)) fun e ↦ by
  ext x; simp [evalₐ, ← x.2 e, eval]; rcases x.1 _; rfl
```

## `evalₐ_adicMap`

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 22)**

```lean
@[simp] lemma evalₐ_adicMap n x : evalₐ J n (adicMap f h x) = quotientMap _ f (by grw [h,
    le_comap_pow]) (evalₐ I n x) := by rw [adicMap]; generalize_proofs; aesop
```

## `adicMap_algebraMap`

**Lemma**

For any parameter of type $R$ $x$, $\mathord{\text{adicMap}}\left(f, h, x\right)$ equals $f\left(x\right)$.

$$
\begin{gathered}
\forall\, x : R, \\
\mathord{\text{adicMap}}\left(f, h, x\right) = f\left(x\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
@[simp] lemma adicMap_algebraMap (x : R) : adicMap f h x = f x
```

## `actionOfHoms`

> The action of a monoid M on a ring B by ring endomorphisms given by a family f(m) with f(1)
> the identity and f(ab) = f(a)∘f(b).

This declaration is shown in the original Lean. Expected ,, found with.

**Lean declaration (line 31)**

```lean
abbrev actionOfHoms (h1 : f 1 = 1) (hm : ∀ a b, f (a * b) = f a * f b) :=
  { compHom B ⟨⟨f, h1⟩, hm⟩ with smul := (f ·) }
```

## `smul_natCast'`

**Lemma**

For any natural number $n$, $m \cdot \left(n : R\right)$ equals $n$.

$$
\begin{gathered}
\forall\, n\in \mathbb{N}, \\
m \cdot \left(n : R\right) = n
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
@[simp] lemma smul_natCast' (n : ℕ) : m • (n : R) = n
```

## `extendAction`

> The M-action on B given by endomorphisms f(m) compatible with the action on R along i: R →
> B, when endomorphisms of B are determined on the image of i.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 38)**

```lean
abbrev extendAction (hf : ∀ m a, f m (i a) = i (m • a)) (h : ∀ {F G : B →+* B},
  (∀ a, F (i a) = G (i a)) → F = G) := actionOfHoms M f (by aesop) fun _ _ ↦ h (by simp [*])
```

## `locAction`

> The action of M on the localisation B = R[1/x] extending the action on R, given that the
> image in B of m·x is a unit for every m in M.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 43)**

```lean
abbrev locAction x [Algebra R B] [Away x B] (h : ∀ m,
  IsUnit ((algebraMap R B).comp (toRingHom M R m)
  x)) := extendAction M _ (Away.lift x <| h ·) (by simp) (ringHom_ext (.powers x) <| RingHom.ext ·)
```

## `Instance 1`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 47)**

```lean
instance (priority := 50) wittAction p [Fact p.Prime] : MulSemiringAction M (WittVector p R) :=
  actionOfHoms M (WittVector.map <| toRingHom M R ·) (by aesop) (by aesop)
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{SMulDistribClass}}\left(M, R, R\right)$.

$$
\mathord{\text{SMulDistribClass}}\left(M, R, R\right)
$$

**Lean declaration (line 52)**

```lean
instance : SMulDistribClass M R R
```

## `smul_algebraMap_eq_algebraMap_smul`

**Lemma**

For any parameter of type $A$ $a$, assuming an instance of $\mathord{\text{SMulDistribClass}}\left(M, A, R\right)$ is available, $m \cdot \left(a : R\right)$ equals $\uparrow \left(m \cdot a\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{SMulDistribClass}}\left(M, A, R\right)\right],\; a : A, \\
m \cdot \left(a : R\right) = \uparrow \left(m \cdot a\right)
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
@[simp] lemma smul_algebraMap_eq_algebraMap_smul [SMulDistribClass M A R] (a : A) : m • (a : R) =
  ↑(m • a)
```

## `smulDistribClass_of_tower`

**Lemma**

assuming an instance of $\mathord{\text{Algebra}}\left(A, B\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(B, R\right)$ is available and an instance of $\mathord{\text{IsScalarTower}}\left(A, B, R\right)$ is available and an instance of $\mathord{\text{MulSemiringAction}}\left(M, B\right)$ is available and an instance of $\mathord{\text{SMulDistribClass}}\left(M, A, B\right)$ is available and For any parameter of type $M$ $m$, parameter of type $B$ $b$, $m \cdot \left(b : R\right)$ equals $\uparrow \left(m \cdot b\right)$ (denoted by $h$), $\mathord{\text{SMulDistribClass}}\left(M, A, R\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Algebra}}\left(A, B\right)\right],\; \left[\mathord{\text{Algebra}}\left(B, R\right)\right],\; \left[\mathord{\text{IsScalarTower}}\left(A, B, R\right)\right],\; \left[\mathord{\text{MulSemiringAction}}\left(M, B\right)\right],\; \left[\mathord{\text{SMulDistribClass}}\left(M, A, B\right)\right],\; h : \forall\, m : M,\;b : B,\quad m \cdot \left(b : R\right) = \uparrow \left(m \cdot b\right), \\
\mathord{\text{SMulDistribClass}}\left(M, A, R\right)
\end{gathered}
$$

**Lean declaration (line 57)**

```lean
lemma smulDistribClass_of_tower [Algebra A B] [Algebra B R] [IsScalarTower A B R]
  [MulSemiringAction M B] [SMulDistribClass M A B] (h : ∀ {m : M} (b : B), m • (b : R) = ↑(m • b)) :
  SMulDistribClass M A R
```

## `evalₐ_eq_zero`

**Lemma**

For any parameter $n$, $\mathord{\text{cast}}\left(\pi\right)^{n}$ divides $x$ if and only if $\mathord{\text{evalₐ}}\left(\mathord{\text{\_}}, n, x\right)$ equals $0$.

$$
\begin{gathered}
\forall\, n, \\
\mathord{\text{cast}}\left(\pi\right)^{n} \mid x \iff \mathord{\text{evalₐ}}\left(\mathord{\text{\_}}, n, x\right) = 0
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
@[local simp] lemma evalₐ_eq_zero n : cast π ^ n ∣ x ↔ evalₐ _ n x = 0
```

## `exists_approx`

**Lemma**

For any parameter $n$, There exists parameter of type $R$ $y$ such that $\mathord{\text{cast}}\left(\pi\right)^{n}$ divides $x - y$.

$$
\begin{gathered}
\forall\, n, \\
\exists\, y : R,\quad \mathord{\text{cast}}\left(\pi\right)^{n} \mid x - y
\end{gathered}
$$

**Lean declaration (line 65)**

```lean
lemma exists_approx n : ∃ y : R, cast π ^ n ∣ x - y
```

## `pow_dvd_iff`

**Lemma**

For any parameter $n$, parameter of type $R$ $y$, $\left(\pi : \mathord{\text{type\_of}} \bmod x\right)^{n}$ divides $y$ if and only if $\pi^{n}$ divides $y$.

$$
\begin{gathered}
\forall\, n,\; y : R, \\
\left(\pi : \mathord{\text{type\_of}} \bmod x\right)^{n} \mid y \iff \pi^{n} \mid y
\end{gathered}
$$

**Lean declaration (line 69)**

```lean
lemma pow_dvd_iff {n} {y : R} : (π : type_of% x) ^ n ∣ y ↔ π ^ n ∣ y
```

## `eq_zero_of_forall_pow_dvd`

**Lemma**

assuming For any parameter $n$, $\mathord{\text{cast}}\left(\pi\right)^{n}$ divides $x$ (denoted by $h$), $x$ equals $0$.

$$
\begin{gathered}
\forall\, h : \forall\, n,\quad \mathord{\text{cast}}\left(\pi\right)^{n} \mid x, \\
x = 0
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma eq_zero_of_forall_pow_dvd (h : ∀ n, cast π ^ n ∣ x) : x = 0
```

## `isAdicComplete`

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 74)**

```lean
lemma isAdicComplete : IsAdicComplete (span {(π : type_of% x)}) (type_of% x) := by
  simpa using isAdicComplete_self (span {π}) ⟨{π}, by simp⟩
```

## `isSMulRegular_completion`

> If multiplication by the natural number n is injective on the R-module X, then it is
> injective on the n-adic completion of X.

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 79)**

```lean
lemma isSMulRegular_completion {n : ℕ} (h : IsSMulRegular X n) :
  IsSMulRegular (AdicCompletion (span {(n : R)}) X) n :=
  (map_ext _ (by tauto)).subst ((ofPowSMul_injective _ 1).comp (congr _ (.ofInjective
  (n : Module.End R X) h ≪≫ₗ .ofEq _ _ (by ext; simp [Submodule.ideal_span_singleton_smul,
  Submodule.pointwise_smul_def, Nat.cast_smul_eq_nsmul]))).injective)
```

## Lean context

```lean
noncomputable section

open Ideal MulSemiringAction AdicCompletion IsLocalization Algebra algebraMap

variable (M) {R S : Type*} [Monoid M] [CommRing R] [MulSemiringAction M R] [CommRing S] {I J}
  (f : R →+* S) (h : I ≤ comap f J) {π : R} (x : AdicCompletion (span {π}) R)

attribute [local simp] span_singleton_pow mem_span_singleton mul_smul

variable {A B} [CommRing A] [CommRing B] [Algebra A R] (i : R →+* B) (f : M → B →+* B) (m : M)

variable {M} [SMul M A]

variable {x} {X} [AddCommGroup X] [Module R X]
```
