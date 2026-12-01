# Mathematical notes on `TestRings.lean`

Source file `src/Lib/Cohomology/Etale/TestRings.lean`

Declarations identified: 13.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
> result; see Lib.Cohomology.Etale.ContinuityAtlas).
> 
> This file: Test rings: products, quotients, localisations; local rings are valuation rings of
> algebraically closed fields.

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{IsAICLocal}}\left(K\right)$.

$$
\mathord{\text{IsAICLocal}}\left(K\right)
$$

**Lean declaration (line 15)**

```lean
instance : IsAICLocal K
```

## `Instance 2`

**Typeclass instance**

Given parameter of type $\mathord{\text{ValuationSubring}}\left(K\right)$ $V$, provide an instance of $\mathord{\text{IsAICLocal}}\left(V\right)$.

$$
\mathord{\text{IsAICLocal}}\left(V\right)
$$

**Lean declaration (line 17)**

```lean
instance (V : ValuationSubring K) : IsAICLocal V
```

## `locallyConstant_mem_of_indicator`

> A subgroup S of the locally constant functions Spec A → Λ is the whole group if it contains,
> for all a in Λ and idempotents e of A, the function equal to a on D(e) and 0 elsewhere.

**Lemma**

For any parameter $\Lambda$, parameter of type $\mathord{\text{AddSubgroup}}\left(\mathord{\text{LocallyConstant}}\left(\mathord{\text{\_}}, \Lambda\right)\right)$ $S$, parameter $y$, assuming an instance of $\mathord{\text{AddCommGroup}}\left(\Lambda\right)$ is available and For any parameter $a$, parameter of type $A$ $e$, parameter $i$, $\mathord{\text{indicator}}\left(\mathord{\text{const}}\left(\mathord{\text{\_}}, a\right), \mathord{\text{PrimeSpectrum.isClopen\_iff.2}}\left(\left\langle e, i, \mathord{\text{rfl}} \right\rangle\right)\right)$ belongs to $S$ (denoted by $h$), $y$ belongs to $S$.

$$
\begin{gathered}
\forall\, \Lambda,\; \left[\mathord{\text{AddCommGroup}}\left(\Lambda\right)\right],\; S : \mathord{\text{AddSubgroup}}\left(\mathord{\text{LocallyConstant}}\left(\mathord{\text{\_}}, \Lambda\right)\right),\; h : \forall\, a,\;e : A,\;i,\quad \mathord{\text{indicator}}\left(\mathord{\text{const}}\left(\mathord{\text{\_}}, a\right), \mathord{\text{PrimeSpectrum.isClopen\_iff.2}}\left(\left\langle e, i, \mathord{\text{rfl}} \right\rangle\right)\right) \in S,\; y, \\
y \in S
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma locallyConstant_mem_of_indicator {Λ} [AddCommGroup Λ] {S :
  AddSubgroup (LocallyConstant _ Λ)} (h : ∀ a (e : A)
  i, indicator (const _ a) (PrimeSpectrum.isClopen_iff.2 ⟨e, i, rfl⟩) ∈ S) y : y ∈ S
```

## `exists_map_dvd_of_mem_map`

> Let φ: A → B be a ring map, where of any two elements of A one divides the other. Every x in
> the extended ideal φ(J)B is divisible by φ(i) for some i ∈ J.

**Lemma**

For any parameter $J$, $x$, assuming an instance of $\mathord{\text{PreValuationRing}}\left(A\right)$ is available, if $x$ belongs to $\mathord{\text{Ideal.map}}\left(f, J\right)$, then There exists parameter $i$ such that $i$ belongs to $J$ and $f\left(i\right)$ divides $x$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{PreValuationRing}}\left(A\right)\right],\; J, x, \\
x \in \mathord{\text{Ideal.map}}\left(f, J\right)\;\Longrightarrow \\
\exists\, i,\quad i \in J \land f\left(i\right) \mid x
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma exists_map_dvd_of_mem_map [PreValuationRing A] {J x} : x ∈ Ideal.map f J → ∃ i ∈ J,
  f i ∣ x
```

## `isTest_of_preValuationRing`

**Lemma**

assuming an instance of $\mathord{\text{IsDomain}}\left(A\right)$ is available and an instance of $\mathord{\text{PreValuationRing}}\left(A\right)$ is available and an instance of $\mathord{\text{IsAIC}}\left(A\right)$ is available, $\mathord{\text{IsTest}}\left(A\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsDomain}}\left(A\right)\right],\; \left[\mathord{\text{PreValuationRing}}\left(A\right)\right],\; \left[\mathord{\text{IsAIC}}\left(A\right)\right], \\
\mathord{\text{IsTest}}\left(A\right)
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma isTest_of_preValuationRing [IsDomain A] [PreValuationRing A] [IsAIC A] : IsTest A
```

## `IsTest.pi`

> A product of any family of test rings (`IsTest`) is a test ring.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 38)**

```lean
lemma IsTest.pi {ι} {K : ι → _} [∀ i, CommRing (K i)] (h : ∀ i, IsTest (K i) := by
    exact fun _ ↦ isTest_of_preValuationRing) : IsTest (∀ i, K i) := have := (h · |>.3)
  ⟨⟨fun P m d ↦ by simpa [P.eval₂_eq_sum_range, Polynomial.eval, funext_iff, skolem] using
    (h · |>.exists_eval₂_eq_zero (Pi.evalRingHom ..) m d)⟩, fun _ _ ↦ by simpa [IsIdempotentElem,
    funext_iff, pi_dvd_iff, skolem, forall_and] using (h · |>.2 ..), inferInstance⟩
```

## `IsTest.isComparableRing_of_associated`

**Lemma**

For any parameter of type $\mathord{\text{IsTest}}\left(A\right)$ $h$, assuming For any parameter $y$, There exists parameter $x$ such that $\mathord{\text{Associated}}\left(f\left(x\right), y\right)$ holds (denoted by $g$), $\mathord{\text{IsComparableRing}}\left(f\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsTest}}\left(A\right),\; g : \forall\, y,\quad \exists\, x,\quad \mathord{\text{Associated}}\left(f\left(x\right), y\right), \\
\mathord{\text{IsComparableRing}}\left(f\right)
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
lemma IsTest.isComparableRing_of_associated (h : IsTest A) (g : ∀ y, ∃ x, Associated (f x) y) :
  IsComparableRing f
```

## `IsComparableRing.id`

**Lemma**

if $\mathord{\text{IsComparableRing}}\left(f\right)$ holds, then $\mathord{\text{IsComparableRing}}\left(\mathord{@}\mathord{\text{\_root\_.id}}\left(B\right)\right)$ holds.

$$
\begin{gathered}
\mathord{\text{IsComparableRing}}\left(f\right)\;\Longrightarrow \\
\mathord{\text{IsComparableRing}}\left(\mathord{@}\mathord{\text{\_root\_.id}}\left(B\right)\right)
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma IsComparableRing.id : IsComparableRing f → IsComparableRing (@_root_.id B)
```

## `exists_associated_localization`

**Lemma**

For any parameter $y$, There exists parameter $x$ such that $\mathord{\text{Associated}}\left(\mathord{\text{algebraMap}}\left(A, \mathord{\text{Localization}}\left(M\right), x\right), y\right)$ holds.

$$
\begin{gathered}
\forall\, y, \\
\exists\, x,\quad \mathord{\text{Associated}}\left(\mathord{\text{algebraMap}}\left(A, \mathord{\text{Localization}}\left(M\right), x\right), y\right)
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma exists_associated_localization y : ∃ x, Associated (algebraMap A (Localization M) x) y
```

## `IsTest.localization`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 55)**

```lean
lemma IsTest.localization : IsTest A → IsTest (Localization M) | h@⟨_, _, _⟩ => ⟨of_isLocalization
  M, (h.isComparableRing_of_associated exists_associated_localization).id, inferInstance⟩
```

## `IsTest.quotient`

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 58)**

```lean
lemma IsTest.quotient (h : IsTest A) {J : Ideal A} : J.IsRadical → IsTest (A ⧸ J) :=
  (⟨h.of_surjective mk_surjective, .id (h.isComparableRing_of_associated
  (mk_surjective.forall.2 (⟨·, .rfl⟩))), J.isRadical_iff_quotient_reduced.1 ·⟩)
```

## `IsTest.exists_valuationSubring_atPrime`

> For a test ring A and a prime p, the local ring A_p is an absolutely integrally closed local
> domain, and some valuation ring of an algebraically closed field is a localisation of A at
> p.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 65)**

```lean
lemma IsTest.exists_valuationSubring_atPrime (h : IsTest A) (p :
  Ideal A) [p.IsPrime] : let L := Localization.AtPrime p
  IsAICLocal L ∧ PreValuationRing L ∧ ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K)
    (O : ValuationSubring K) (_ : Algebra A O), IsLocalization.AtPrime O p := by
  intro L; have ⟨_, c, _⟩ : IsTest L := h.localization
  have := PreValuationRing.iff_dvd_total.2
    ⟨(c · · |>.elim (by cases isUnit_or_isUnit_one_sub_self · <;> simp_all))⟩
  have := @NoZeroDivisors.to_isDomain L _ _ ⟨@fun x y e ↦ by
    simpa [e, ← sq] using (dvd_total y x).imp (mul_dvd_mul_left x) (mul_dvd_mul_right · y)⟩
  exact ⟨{}, ‹_›, FractionRing L, _, h.localization.localization.isAlgClosed,
    @Valuation.valuationSubring .., _,
    (isLocalization_iff_of_ringEquiv _ (@equivInteger L _ _ _ _ _ {} _)).1 inferInstance⟩
```

## `Instance 3`

**Typeclass instance**

Given an instance of $\mathord{\text{IsAICLocal}}\left(A\right)$ is available, provide an instance of $\mathord{\text{IsAlgClosed}}\left(\mathord{\text{ResidueField}}\left(A\right)\right)$.

$$
\mathord{\text{IsAlgClosed}}\left(\mathord{\text{ResidueField}}\left(A\right)\right)
$$

**Lean declaration (line 78)**

```lean
instance [IsAICLocal A] : IsAlgClosed (ResidueField A)
```

## Lean context

```lean
open IsLocalRing Classical ValuationRing IsLocalization IsAIC LocallyConstant Ideal.Quotient

universe u

variable {A : Type u} {B : Type*} [CommRing A] [CommRing B] {M : Submonoid A} {f : A →+* B}
  (K : Type*) [Field K] [IsAlgClosed K]
```
