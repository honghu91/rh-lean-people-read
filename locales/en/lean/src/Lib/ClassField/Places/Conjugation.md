# Mathematical notes on `Conjugation.lean`

Source file `src/Lib/ClassField/Places/Conjugation.lean`

Declarations identified: 16.

See the Lean context at the end for file-level parameters and notation.

> Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
> (known result; see Lib.ClassField.Places.LocalFrobenius).
> 
> Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM field
> (known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).
> 
> This file: Complex conjugation on Galois group, places, Frobenius, inertia; anticyclotomic
> characters locally.

## `star_mem_placesDividing`

**Lemma**

For any parameter $T$, $\mathord{\text{star}}\left(v\right)$ belongs to $\mathord{\text{placesDividing}}\left(E, T\right)$ if and only if $v$ belongs to $\mathord{\text{placesDividing}}\left(E, T\right)$.

$$
\begin{gathered}
\forall\, T, \\
\mathord{\text{star}}\left(v\right) \in \mathord{\text{placesDividing}}\left(E, T\right) \iff v \in \mathord{\text{placesDividing}}\left(E, T\right)
\end{gathered}
$$

**Lean declaration (line 17)**

```lean
@[simp, grind =] lemma star_mem_placesDividing {T} : star v ∈ placesDividing E T ↔
  v ∈ placesDividing E T
```

## `idOrConjInv`

> The element g if b is true, and g^{−c} = (g^c)⁻¹ if b is false.

**Definition**

define $\mathord{\text{idOrConjInv}}$ as $\mathord{\text{cond}}\left(b, g, \mathord{\text{conjGal}}\left(g\right)^{-1}\right)$.

$$
\mathord{\text{idOrConjInv}} = \mathord{\text{cond}}\left(b, g, \mathord{\text{conjGal}}\left(g\right)^{-1}\right)
$$

**Lean declaration (line 21)**

```lean
noncomputable def idOrConjInv := cond b g (conjGal g)⁻¹
```

## `conjGal_conjGal`

**Lemma**

$\mathord{\text{conjGal}}\left(\mathord{\text{conjGal}}\left(g\right)\right)$ equals $g$.

$$
\mathord{\text{conjGal}}\left(\mathord{\text{conjGal}}\left(g\right)\right) = g
$$

**Lean declaration (line 23)**

```lean
@[simp] lemma conjGal_conjGal : conjGal (conjGal g) = g
```

## `cmConj_conjGal_smul`

**Lemma**

For any parameter $x$, $\mathord{\text{cmConj.toRingHom}}\left(\mathord{\text{conjGal}}\left(g\right) \cdot x\right)$ equals $g \cdot \mathord{\text{cmConj.toRingHom}}\left(x\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{cmConj.toRingHom}}\left(\mathord{\text{conjGal}}\left(g\right) \cdot x\right) = g \cdot \mathord{\text{cmConj.toRingHom}}\left(x\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
lemma cmConj_conjGal_smul x : cmConj.toRingHom (conjGal g • x) = g • cmConj.toRingHom x
```

## `continuous_conjGal`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{conjGal}}\left(\left(E := E\right)\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{conjGal}}\left(\left(E := E\right)\right)\right)
$$

**Lean declaration (line 28)**

```lean
@[fun_prop] lemma continuous_conjGal : Continuous (conjGal (E := E))
```

## `cycChar_conjGal`

**Lemma**

$\mathord{\text{cycChar}}\left(\Omega, \mathord{\text{ℓ}}, \mathord{\text{conjGal}}\left(g\right)\right)$ equals $\mathord{\text{cycChar}}\left(\Omega, \mathord{\text{ℓ}}, g\right)$.

$$
\mathord{\text{cycChar}}\left(\Omega, \mathord{\text{ℓ}}, \mathord{\text{conjGal}}\left(g\right)\right) = \mathord{\text{cycChar}}\left(\Omega, \mathord{\text{ℓ}}, g\right)
$$

**Lean declaration (line 31)**

```lean
@[simp] lemma cycChar_conjGal : cycChar Ω ℓ (conjGal g) = cycChar Ω ℓ g
```

## `artinMap_star`

> For a CM field E: if the Artin symbol of the finite idele x is the class of g, then that of
> the conjugate idele x̄ is the class of g^c.

**Lemma**

For any parameter $x$, assuming $\mathord{\text{artinMap}}\left(\mathord{\text{Gal}}, \frac{\Omega}{E}, x\right)$ equals $g$ (denoted by $h$), $\mathord{\text{artinMap}}\left(\mathord{\text{Gal}}, \frac{\Omega}{E}, \mathord{\text{star}}\left(x\right)\right)$ equals $\mathord{\text{conjGal}}\left(g\right)$.

$$
\begin{gathered}
\forall\, x,\; h : \mathord{\text{artinMap}}\left(\mathord{\text{Gal}}, \frac{\Omega}{E}, x\right) = g, \\
\mathord{\text{artinMap}}\left(\mathord{\text{Gal}}, \frac{\Omega}{E}, \mathord{\text{star}}\left(x\right)\right) = \mathord{\text{conjGal}}\left(g\right)
\end{gathered}
$$

**Lean declaration (line 36)**

```lean
lemma artinMap_star {x} (h : artinMap Gal(Ω/E) x = g) : artinMap Gal(Ω/E) (star x) = conjGal g
```

## `conjPlace`

> The conjugate place: the preimage of the valuation subring A of Ω under the chosen complex
> conjugation.

**Definition**

Given parameter of type $\mathord{\text{ClosurePlace}}$ $A$, define $\mathord{\text{conjPlace}}\left(A\right)$ as $\mathord{\text{A.comap}}\left(\mathord{\text{cmConj.toRingHom}}\right)$.

$$
\mathord{\text{conjPlace}}\left(A\right) = \mathord{\text{A.comap}}\left(\mathord{\text{cmConj.toRingHom}}\right)
$$

**Lean declaration (line 44)**

```lean
noncomputable def conjPlace (A : ClosurePlace) := A.comap cmConj.toRingHom
```

## `conjPlace_conjPlace`

**Lemma**

$\mathord{\text{conjPlace}}\left(\mathord{\text{conjPlace}}\left(A\right)\right)$ equals $A$.

$$
\mathord{\text{conjPlace}}\left(\mathord{\text{conjPlace}}\left(A\right)\right) = A
$$

**Lean declaration (line 48)**

```lean
@[simp] lemma conjPlace_conjPlace : conjPlace (conjPlace A) = A
```

## `IsPlaceOver.conjPlace_star`

> Let E be a CM field. If the valuation subring A of Ω lies over the finite place v of E, then
> the conjugate place of A under the chosen complex conjugation lies over the conjugate prime
> v̄.

**Lemma**

For any parameter of type $\mathord{\text{IsPlaceOver}}\left(A, v\right)$ $h$, $\mathord{\text{IsPlaceOver}}\left(\mathord{\text{conjPlace}}\left(A\right), \mathord{\text{star}}\left(v\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsPlaceOver}}\left(A, v\right), \\
\mathord{\text{IsPlaceOver}}\left(\mathord{\text{conjPlace}}\left(A\right), \mathord{\text{star}}\left(v\right)\right)
\end{gathered}
$$

**Lean declaration (line 53)**

```lean
lemma IsPlaceOver.conjPlace_star (h : IsPlaceOver A v) : IsPlaceOver (conjPlace A) (star v)
```

## `IsFrob.conjPlace_conjGal`

**Lemma**

For any parameter $q$, if $\mathord{\text{IsFrob}}\left(A, q, g\right)$ holds, then $\mathord{\text{IsFrob}}\left(\mathord{\text{conjPlace}}\left(A\right), q, \mathord{\text{conjGal}}\left(g\right)\right)$ holds.

$$
\begin{gathered}
\forall\, q, \\
\mathord{\text{IsFrob}}\left(A, q, g\right)\;\Longrightarrow \\
\mathord{\text{IsFrob}}\left(\mathord{\text{conjPlace}}\left(A\right), q, \mathord{\text{conjGal}}\left(g\right)\right)
\end{gathered}
$$

**Lean declaration (line 56)**

```lean
lemma IsFrob.conjPlace_conjGal {q} : IsFrob A q g → IsFrob (conjPlace A) q (conjGal g)
```

## `conjGal_mem_inertiaGroup_iff`

> Let E be a CM field, g in Gal(Ω/E) and c the chosen complex conjugation. Then g^c = cgc lies
> in the inertia group of the conjugate place of A if and only if g lies in the inertia group
> of A.

**Lemma**

$\mathord{\text{conjGal}}\left(g\right)$ belongs to $\mathord{\text{inertiaGroup}}\left(\mathord{\text{\_}}, \mathord{\text{conjPlace}}\left(A\right)\right)$ if and only if $g$ belongs to $\mathord{\text{inertiaGroup}}\left(\mathord{\text{\_}}, A\right)$.

$$
\mathord{\text{conjGal}}\left(g\right) \in \mathord{\text{inertiaGroup}}\left(\mathord{\text{\_}}, \mathord{\text{conjPlace}}\left(A\right)\right) \iff g \in \mathord{\text{inertiaGroup}}\left(\mathord{\text{\_}}, A\right)
$$

**Lean declaration (line 62)**

```lean
@[simp] lemma conjGal_mem_inertiaGroup_iff : conjGal g ∈ inertiaGroup _ (conjPlace A) ↔
  g ∈ inertiaGroup _ A
```

## `cycChar_eq_one_of_mem_inertiaAbove`

**Lemma**

if $g$ belongs to $\mathord{\text{inertiaAbove}}\left(\mathord{\text{placesDividing}}\left(E, \mathord{\text{ℓ}}\right), \mathord{\text{ᶜ}}\right)$, then $\mathord{\text{cycChar}}\left(\Omega, \mathord{\text{ℓ}}, g\right)$ equals $1$.

$$
\begin{gathered}
g \in \mathord{\text{inertiaAbove}}\left(\mathord{\text{placesDividing}}\left(E, \mathord{\text{ℓ}}\right), \mathord{\text{ᶜ}}\right)\;\Longrightarrow \\
\mathord{\text{cycChar}}\left(\Omega, \mathord{\text{ℓ}}, g\right) = 1
\end{gathered}
$$

**Lean declaration (line 66)**

```lean
lemma cycChar_eq_one_of_mem_inertiaAbove : g ∈ inertiaAbove (placesDividing E ℓ)ᶜ →
  cycChar Ω ℓ g = 1
```

## `IsFromU1.apply_idOrConjInv`

> A character χ coming from U(1) in the sense of `IsFromU1` has χ(g^{−c}) = χ(g), where g^{−c}
> = (g^c)⁻¹; stated for both values of `idOrConjInv`.

**Lemma**

For any parameter $g$, $\chi\left(\mathord{\text{idOrConjInv}}\left(b, g\right)\right)$ equals $\chi\left(g\right)$.

$$
\begin{gathered}
\forall\, g, \\
\chi\left(\mathord{\text{idOrConjInv}}\left(b, g\right)\right) = \chi\left(g\right)
\end{gathered}
$$

**Lean declaration (line 75)**

```lean
lemma IsFromU1.apply_idOrConjInv g : χ (idOrConjInv b g) = χ g
```

## `IsFromU1.eq_one_of_mem_decompGroup`

> If χ satisfies `IsFromU1` for S and I (anticyclotomic of modulus I), then χ is trivial on
> the decomposition group of every place A of Ω lying over a place v in S.

**Lemma**

For any parameter of type $\mathord{\text{IsPlaceOver}}\left(A, v\right)$ $\mathord{\text{hA}}$, assuming $v$ belongs to $S$ (denoted by $a$) and $g$ belongs to $\mathord{\text{decompGroup}}\left(\mathord{\text{\_}}, A\right)$ (denoted by $c$), $\chi\left(g\right)$ equals $1$.

$$
\begin{gathered}
\forall\, a : v \in S,\; \mathord{\text{hA}} : \mathord{\text{IsPlaceOver}}\left(A, v\right),\; c : g \in \mathord{\text{decompGroup}}\left(\mathord{\text{\_}}, A\right), \\
\chi\left(g\right) = 1
\end{gathered}
$$

**Lean declaration (line 81)**

```lean
lemma IsFromU1.eq_one_of_mem_decompGroup (a : v ∈ S) (hA : IsPlaceOver A v) (c :
  g ∈ decompGroup _ A) : χ g = 1
```

## `IsFromU1.eq_one_of_mem_inertiaAbove`

> If χ satisfies `IsFromU1` for S and I (anticyclotomic of modulus I), then χ is unramified
> off I ∪ Ī: χ(g) = 1 for g in any inertia group above a finite place of E outside I and its
> conjugate.

**Lemma**

For any parameter $g$, if $g$ belongs to $\mathord{\text{inertiaAbove}}\left(\mathord{\text{I.conjClosureᶜ}}\right)$, then $\chi\left(g\right)$ equals $1$.

$$
\begin{gathered}
\forall\, g, \\
g \in \mathord{\text{inertiaAbove}}\left(\mathord{\text{I.conjClosureᶜ}}\right)\;\Longrightarrow \\
\chi\left(g\right) = 1
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
lemma IsFromU1.eq_one_of_mem_inertiaAbove g : g ∈ inertiaAbove I.conjClosureᶜ → χ g = 1
```

## Lean context

```lean
variable {ℓ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {A : ClosurePlace} {v : FinPlace E} (b : Bool) (g : Gal(Ω/E))

variable {g}

omit [NumberField.IsCMField E] in

variable {C} [CommMonoid C] {S I} {χ : Gal(Ω/E) →* C} (h : IsFromU1 S I χ)

include h
```
