# Mathematical notes on `ExtensionByZero.lean`

Source file `src/Lib/Adelic/Adeles/ExtensionByZero.lean`

Declarations identified: 6.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic number theory (textbook or folklore).
> 
> Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus (known
> result; see Lib.Adelic.Adeles.IdeleHilbert90).
> 
> This file: Projection of finite adeles to finitely many places has a continuous additive section.

## `evalPlaces`

> The ring homomorphism sending a finite adele to its components at the places of the finite
> set P.

**Definition**

define $\mathord{\text{evalPlaces}}$ as $\mathord{\text{.pi}}\left(\left(\mathord{\text{evalAt}}\left(\mathord{\cdot}.1\right)\right)\right)$ with values of type $\mathord{\text{𝔸f}}\left(E\right) \mathbin{\text{→+*}} \mathord{\text{LocProd}}\left(P\right)$.

$$
\mathord{\text{evalPlaces}} = \mathord{\text{.pi}}\left(\left(\mathord{\text{evalAt}}\left(\mathord{\cdot}.1\right)\right)\right)
$$

**Lean declaration (line 17)**

```lean
@[simps!] noncomputable def evalPlaces : 𝔸f E →+* LocProd P := .pi (evalAt ·.1)
```

## `adeleOfLocal`

> Extension by zero: the additive and multiplicative map from the product of the E_w, w in P, to
> the finite adeles, with component 0 outside P.

This declaration is shown in the original Lean. Unsupported term *.

**Lean declaration (line 21)**

```lean
noncomputable def adeleOfLocal :
  LocProd P →ₙ+* 𝔸f E := by use! fun y ↦ inclusion _ _ (𝓖 := .principal Pᶜ) ?_ (.mk
  (fun w ↦ if h : w ∈ P then y ⟨w, h⟩ else 0) ?_) <;> aesop (add safe (by congrm ⟨?_, _⟩))
```

## `continuous_adeleOfLocal`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{adeleOfLocal}}\left(P\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{adeleOfLocal}}\left(P\right)\right)
$$

**Lean declaration (line 25)**

```lean
@[fun_prop] lemma continuous_adeleOfLocal : Continuous (adeleOfLocal P)
```

## `continuous_evalPlaces`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{evalPlaces}}\left(P\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{evalPlaces}}\left(P\right)\right)
$$

**Lean declaration (line 29)**

```lean
@[fun_prop] lemma continuous_evalPlaces : Continuous (evalPlaces P)
```

## `evalPlaces_adeleOfLocal`

**Lemma**

For any parameter $x$, $\mathord{\text{evalPlaces}}\left(P, \mathord{\text{adeleOfLocal}}\left(P, x\right)\right)$ equals $x$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{evalPlaces}}\left(P, \mathord{\text{adeleOfLocal}}\left(P, x\right)\right) = x
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
@[simp] lemma evalPlaces_adeleOfLocal x : evalPlaces P (adeleOfLocal P x) = x
```

## `adeleOfLocal_evalPlaces`

**Lemma**

For any parameter $x$, $\mathord{\text{adeleOfLocal}}\left(P, \mathord{\text{evalPlaces}}\left(P, x\right)\right)$ equals $\mathord{\text{idem}}\left(P\right) \cdot x$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{adeleOfLocal}}\left(P, \mathord{\text{evalPlaces}}\left(P, x\right)\right) = \mathord{\text{idem}}\left(P\right) \cdot x
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma adeleOfLocal_evalPlaces x : adeleOfLocal P (evalPlaces P x) =
  idem P * x
```

## Lean context

```lean
open RestrictedProduct

variable {E : Type} [Field E] [NumberField E] (P : Finset (FinPlace E))
```
