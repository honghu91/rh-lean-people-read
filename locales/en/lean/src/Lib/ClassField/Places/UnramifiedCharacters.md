# Mathematical notes on `UnramifiedCharacters.lean`

Source file `src/Lib/ClassField/Places/UnramifiedCharacters.lean`

Declarations identified: 20.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
> (known result; see Lib.ClassField.Places.LocalFrobenius).
> 
> This file: Prime induced by a p-adic embedding; extension to the completion and finite adeles.
> Unique unramified character with given value at Frobenius; uniform local constancy.

## `norm_le_one_of_isIntegral`

**Lemma**

For any parameter $R$, parameter of type $R \mathbin{\text{→+*}} F$ $\iota$, parameter $x$, assuming $R$ is a commutative ring, if $\mathord{\text{IsIntegral}}\left(\mathbb{Z}, x\right)$ holds, then $\left\lVert \iota\left(x\right) \right\rVert$ is less than or equal to $1$.

$$
\begin{gathered}
\forall\, R,\; \left[\mathord{\text{CommRing}}\left(R\right)\right],\; \iota : R \mathbin{\text{→+*}} F,\; x, \\
\mathord{\text{IsIntegral}}\left(\mathbb{Z}, x\right)\;\Longrightarrow \\
\left\lVert \iota\left(x\right) \right\rVert \le 1
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma norm_le_one_of_isIntegral {R} [CommRing R] (ι : R →+* F) {x} : IsIntegral ℤ x → ‖ι x‖ ≤ 1
```

## `norm_ringOfIntegers_le`

**Lemma**

For any parameter of type $\mathord{\text{𝓞}}\left(E\right)$ $x$, $\left\lVert \sigma\left(x\right) \right\rVert$ is less than or equal to $1$.

$$
\begin{gathered}
\forall\, x : \mathord{\text{𝓞}}\left(E\right), \\
\left\lVert \sigma\left(x\right) \right\rVert \le 1
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
lemma norm_ringOfIntegers_le (x : 𝓞 E) : ‖σ x‖ ≤ 1
```

## `placeOfEmb`

> The prime of E above p induced by an embedding σ of E into an ultrametric normed field F
> over ℚ_p: the integers x of E with ‖σ x‖ < 1.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 28)**

```lean
noncomputable def placeOfEmb : FinPlace E := ⟨centrePrime E (valuation.comap σ).valuationSubring,
  .comap _, (NeZero.ne ↑p <| ·.le ((mem_maximalIdeal_iff ..).2 (by simpa using! norm_p_lt_one)))⟩
```

## `isEquiv_placeOfEmb`

**Lemma**

$\mathord{\text{valuation.comap}}\left(\sigma\right).\mathord{\text{IsEquiv}}\left(\mathord{\text{placeOfEmb}}\left(\sigma\right).\mathord{\text{valuation}}\left(E\right)\right)$ holds.

$$
\mathord{\text{valuation.comap}}\left(\sigma\right).\mathord{\text{IsEquiv}}\left(\mathord{\text{placeOfEmb}}\left(\sigma\right).\mathord{\text{valuation}}\left(E\right)\right)
$$

**Lean declaration (line 31)**

```lean
lemma isEquiv_placeOfEmb : (valuation.comap σ).IsEquiv ((placeOfEmb σ).valuation E)
```

## `mem_placeOfEmb`

> An integer x of the number field E lies in the prime `placeOfEmb` σ induced by an embedding σ
> of E into an ultrametric normed field over ℚ_p if and only if ‖σ x‖ < 1.

**Lemma**

For any parameter $x$, $x$ belongs to $\mathord{\text{placeOfEmb}}\left(\sigma\right).1$ if and only if $\left\lVert \sigma\left(x\right) \right\rVert$ is less than $1$.

$$
\begin{gathered}
\forall\, x, \\
x \in \mathord{\text{placeOfEmb}}\left(\sigma\right).1 \iff \left\lVert \sigma\left(x\right) \right\rVert < 1
\end{gathered}
$$

**Lean declaration (line 36)**

```lean
@[simp] lemma mem_placeOfEmb x : x ∈ (placeOfEmb σ).1 ↔ ‖σ x‖ < 1
```

## `complexToCp`

> The ring homomorphism from ℂ to ℂ_p obtained by composing an isomorphism ι from ℂ onto the
> algebraic closure of ℚ_p with the inclusion into ℂ_p.

**Abbreviation**

Given parameter of type $\mathbb{C} \mathbin{\text{≃+*}} \mathord{\text{PadicAlgCl}}\left(p\right)$ $\iota$, define $\mathord{\text{complexToCp}}\left(\iota\right)$ as $\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{ℂ\_}}\left[p\right]\right).\mathord{\text{comp}}\left(\mathord{\text{ι.toRingHom}}\right)$.

$$
\mathord{\text{complexToCp}}\left(\iota\right) = \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{ℂ\_}}\left[p\right]\right).\mathord{\text{comp}}\left(\mathord{\text{ι.toRingHom}}\right)
$$

**Lean declaration (line 44)**

```lean
noncomputable abbrev complexToCp (ι : ℂ ≃+* PadicAlgCl p) := (algebraMap _ ℂ_[p]).comp ι.toRingHom
```

## `inducedPrime`

> The prime of E above p induced by the complex embedding σ followed by the isomorphism ιℓ
> from ℂ to the algebraic closure of ℚ_p.

**Abbreviation**

Given an instance of $\mathord{\text{PadicIso}}\left(p\right)$ is available, parameter of type $E \mathbin{\text{→+*}} \mathbb{C}$ $\sigma$, define $\mathord{\text{inducedPrime}}\left(\sigma\right)$ as $\mathord{\text{placeOfEmb}}\left(\mathord{\text{ιℓ.toRingHom.comp}}\left(\sigma\right)\right)$.

$$
\mathord{\text{inducedPrime}}\left(\sigma\right) = \mathord{\text{placeOfEmb}}\left(\mathord{\text{ιℓ.toRingHom.comp}}\left(\sigma\right)\right)
$$

**Lean declaration (line 48)**

```lean
noncomputable abbrev inducedPrime [PadicIso p] (σ : E →+* ℂ) := placeOfEmb (ιℓ.toRingHom.comp σ)
```

## `natCast_mem_placeOfEmb`

> The rational prime p lies in the prime of E induced by an embedding σ of E into an
> ultrametric normed field F over ℚ_p.

**Lemma**

$\uparrow p$ belongs to $\mathord{\text{placeOfEmb}}\left(\sigma\right).1$.

$$
\uparrow p \in \mathord{\text{placeOfEmb}}\left(\sigma\right).1
$$

**Lean declaration (line 53)**

```lean
@[simp high] lemma natCast_mem_placeOfEmb : ↑p ∈ (placeOfEmb σ).1
```

## `instFiniteDimensionalPadicSubtypeMemIntermediateFieldAdjoinRangeCoeRingHom_new`

**Typeclass instance**

provide an instance of $\mathord{\text{FiniteDimensional}}\left(\mathord{\text{ℚ\_}}\left[p\right], \mathord{\text{adjoin}}\left(\mathord{\text{ℚ\_}}\left[p\right], \mathord{\text{.range}}\left(\sigma\right)\right)\right)$.

$$
\mathord{\text{FiniteDimensional}}\left(\mathord{\text{ℚ\_}}\left[p\right], \mathord{\text{adjoin}}\left(\mathord{\text{ℚ\_}}\left[p\right], \mathord{\text{.range}}\left(\sigma\right)\right)\right)
$$

**Lean declaration (line 55)**

```lean
instance instFiniteDimensionalPadicSubtypeMemIntermediateFieldAdjoinRangeCoeRingHom_new
    : FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (.range σ))
```

## `exists_placeOfEmb_extension`

> An embedding σ of E into an ultrametric normed field over ℚ_p extends to a continuous
> homomorphism φ on the completion at the induced prime, with values in ℚ_p(σ(E)) and ‖φ(x)‖ ≤
> ‖φ(y)‖ exactly when v(x) ≤ v(y).

**Lemma**

There exists parameter of type $\mathord{\text{LocField}}\left(\mathord{\text{placeOfEmb}}\left(\sigma\right)\right) \mathbin{\text{→+*}} F$ $\varphi$ such that $\mathord{\text{Continuous}}\left(\varphi\right)$ holds and ((For any parameter $x$, $\varphi\left(\mathord{\text{algebraMap}}\left(E, \mathord{\text{\_}}, x\right)\right)$ equals $\sigma\left(x\right)$) and ((For any parameter $x$, $\varphi\left(x\right)$ belongs to $\mathord{\text{adjoin}}\left(\mathord{\text{ℚ\_}}\left[p\right], \mathord{\text{.range}}\left(\sigma\right)\right)$) and $\mathord{\text{valuation.comap}}\left(\varphi\right).\mathord{\text{IsEquiv}}\left(v\right)$ holds)).

$$
\exists\, \varphi : \mathord{\text{LocField}}\left(\mathord{\text{placeOfEmb}}\left(\sigma\right)\right) \mathbin{\text{→+*}} F,\quad \mathord{\text{Continuous}}\left(\varphi\right) \land \left(\forall\, x,\quad \varphi\left(\mathord{\text{algebraMap}}\left(E, \mathord{\text{\_}}, x\right)\right) = \sigma\left(x\right)\right) \land \left(\forall\, x,\quad \varphi\left(x\right) \in \mathord{\text{adjoin}}\left(\mathord{\text{ℚ\_}}\left[p\right], \mathord{\text{.range}}\left(\sigma\right)\right)\right) \land \mathord{\text{valuation.comap}}\left(\varphi\right).\mathord{\text{IsEquiv}}\left(v\right)
$$

**Lean declaration (line 63)**

```lean
lemma exists_placeOfEmb_extension : ∃ φ : LocField (placeOfEmb σ) →+* F, Continuous φ ∧
  (∀ x, φ (algebraMap E _ x) = σ x) ∧ (∀ x, φ x ∈ adjoin ℚ_[p] (.range σ)) ∧
  (valuation.comap φ).IsEquiv v
```

## `adeleExtension`

> The ring homomorphism from the finite adeles of E to F: the component at the prime induced
> by σ : E → F, followed by a continuous extension of σ to the completion.

**Definition**

define $\mathord{\text{adeleExtension}}$ as $\mathord{\text{exists\_placeOfEmb\_extension}}\left(\sigma\right).\mathord{\text{choose.comp}}\left(\mathord{\text{evalAt}}\left(\mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{adeleExtension}} = \mathord{\text{exists\_placeOfEmb\_extension}}\left(\sigma\right).\mathord{\text{choose.comp}}\left(\mathord{\text{evalAt}}\left(\mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 79)**

```lean
noncomputable def adeleExtension := (exists_placeOfEmb_extension σ).choose.comp (evalAt _)
```

## `adeleExtension_algebraMap`

**Lemma**

For any parameter of type $E$ $x$, $\mathord{\text{adeleExtension}}\left(\sigma, x\right)$ equals $\sigma\left(x\right)$.

$$
\begin{gathered}
\forall\, x : E, \\
\mathord{\text{adeleExtension}}\left(\sigma, x\right) = \sigma\left(x\right)
\end{gathered}
$$

**Lean declaration (line 81)**

```lean
@[simp] lemma adeleExtension_algebraMap (x : E) : adeleExtension σ x = σ x
```

## `continuous_adeleExtension`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{adeleExtension}}\left(\sigma\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{adeleExtension}}\left(\sigma\right)\right)
$$

**Lean declaration (line 84)**

```lean
@[fun_prop] lemma continuous_adeleExtension :
  Continuous (adeleExtension σ)
```

## `norm_adeleExtension_eq_iff`

**Lemma**

For any parameter $y$, $\left\lVert \mathord{\text{adeleExtension}}\left(\sigma, x\right) \right\rVert$ equals $\left\lVert \mathord{\text{adeleExtension}}\left(\sigma, y\right) \right\rVert$ if and only if $v\left(x\left(\mathord{\text{placeOfEmb}}\left(\sigma\right)\right)\right)$ equals $v\left(y\left(\mathord{\text{placeOfEmb}}\left(\sigma\right)\right)\right)$.

$$
\begin{gathered}
\forall\, y, \\
\left\lVert \mathord{\text{adeleExtension}}\left(\sigma, x\right) \right\rVert = \left\lVert \mathord{\text{adeleExtension}}\left(\sigma, y\right) \right\rVert \iff v\left(x\left(\mathord{\text{placeOfEmb}}\left(\sigma\right)\right)\right) = v\left(y\left(\mathord{\text{placeOfEmb}}\left(\sigma\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 87)**

```lean
lemma norm_adeleExtension_eq_iff y : ‖adeleExtension σ x‖ = ‖adeleExtension σ y‖ ↔
  v (x (placeOfEmb σ)) = v (y (placeOfEmb σ))
```

## `norm_adeleExtension_le_one`

**Lemma**

if $x$ belongs to $\mathord{\text{Ô}}\left(E\right)$, then $\left\lVert \mathord{\text{adeleExtension}}\left(\sigma, x\right) \right\rVert$ is less than or equal to $1$.

$$
\begin{gathered}
x \in \mathord{\text{Ô}}\left(E\right)\;\Longrightarrow \\
\left\lVert \mathord{\text{adeleExtension}}\left(\sigma, x\right) \right\rVert \le 1
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
lemma norm_adeleExtension_le_one : x ∈ Ô E → ‖adeleExtension σ x‖ ≤ 1
```

## `placeOfEmb_comp_star`

**Lemma**

$\mathord{\text{placeOfEmb}}\left(\mathord{\text{σ.comp}}\left(\mathord{\text{conj}}\right)\right)$ equals $\mathord{\text{star}}\left(\mathord{\text{placeOfEmb}}\left(\sigma\right)\right)$.

$$
\mathord{\text{placeOfEmb}}\left(\mathord{\text{σ.comp}}\left(\mathord{\text{conj}}\right)\right) = \mathord{\text{star}}\left(\mathord{\text{placeOfEmb}}\left(\sigma\right)\right)
$$

**Lean declaration (line 98)**

```lean
lemma placeOfEmb_comp_star : placeOfEmb (σ.comp conj) = star (placeOfEmb σ)
```

## `adeleExtension_star`

> For a CM field E, the extension `adeleExtension` σ of a p-adic embedding σ to finite adeles
> takes at the conjugate of x the value that the extension of σ ∘ conj takes at x.

**Lemma**

For any parameter $x$, $\mathord{\text{adeleExtension}}\left(\sigma, \mathord{\text{star}}\left(x\right)\right)$ equals $\mathord{\text{adeleExtension}}\left(\mathord{\text{σ.comp}}\left(\mathord{\text{conj}}\right), x\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{adeleExtension}}\left(\sigma, \mathord{\text{star}}\left(x\right)\right) = \mathord{\text{adeleExtension}}\left(\mathord{\text{σ.comp}}\left(\mathord{\text{conj}}\right), x\right)
\end{gathered}
$$

**Lean declaration (line 102)**

```lean
lemma adeleExtension_star : ∀ x, adeleExtension σ (star x) = adeleExtension (σ.comp conj) x
```

## `weightEmbedding`

> For an infinite place v and ι : ℂ → F, the embedding x ↦ ι(Φ_v(x̄)) of E in F, with Φ the CM
> type.

**Abbreviation**

Given parameter of type $\mathbb{C} \mathbin{\text{→+*}} F$ $\iota$, parameter $v$, define $\mathord{\text{weightEmbedding}}\left(\iota, v\right)$ as $\mathord{\text{ι.comp}}\left(\Phi\left(v\right)\right).\mathord{\text{comp}}\left(\mathord{\text{starRingEnd}}\left(E\right)\right)$.

$$
\mathord{\text{weightEmbedding}}\left(\iota, v\right) = \mathord{\text{ι.comp}}\left(\Phi\left(v\right)\right).\mathord{\text{comp}}\left(\mathord{\text{starRingEnd}}\left(E\right)\right)
$$

**Lean declaration (line 109)**

```lean
noncomputable abbrev weightEmbedding (ι : ℂ →+* F) v :=
  (ι.comp (Φ v)).comp (starRingEnd E)
```

## `exists_openNormalSubgroup_apply_eq`

> For a profinite group Γ, a compact space Y, a discrete space X and a continuous f : Γ × Y →
> X, there is an open normal subgroup U of Γ with f(u, y) = f(1, y) for all u in U and all y.

**Lemma**

For any parameter $Y$, $X$, parameter of type $\Gamma \times Y \to X$ $f$, parameter of type $\mathord{\text{Continuous}}\left(f\right)$ $\mathord{\text{hf}}$, assuming an instance of $\mathord{\text{IsProGalois}}\left(\Gamma, k, \Omega\right)$ is available and an instance of $\mathord{\text{TopologicalSpace}}\left(Y\right)$ is available and an instance of $\mathord{\text{CompactSpace}}\left(Y\right)$ is available and an instance of $\mathord{\text{TopologicalSpace}}\left(X\right)$ is available and an instance of $\mathord{\text{DiscreteTopology}}\left(X\right)$ is available, There exists parameter of type $\mathord{\text{OpenNormalSubgroup}}\left(\Gamma\right)$ $U$ such that For any parameter $u$, if $u$ belongs to $U$, then For any parameter $y$, $f\left(\left(u, y\right)\right)$ equals $f\left(\left(1, y\right)\right)$.

$$
\begin{gathered}
\forall\, Y, X,\; \left[\mathord{\text{IsProGalois}}\left(\Gamma, k, \Omega\right)\right],\; \left[\mathord{\text{TopologicalSpace}}\left(Y\right)\right],\; \left[\mathord{\text{CompactSpace}}\left(Y\right)\right],\; \left[\mathord{\text{TopologicalSpace}}\left(X\right)\right],\; \left[\mathord{\text{DiscreteTopology}}\left(X\right)\right],\; f : \Gamma \times Y \to X,\; \mathord{\text{hf}} : \mathord{\text{Continuous}}\left(f\right), \\
\exists\, U : \mathord{\text{OpenNormalSubgroup}}\left(\Gamma\right),\quad \forall\, u,\quad u \in U \Longrightarrow \left(\forall\, y,\quad f\left(\left(u, y\right)\right) = f\left(\left(1, y\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 114)**

```lean
lemma exists_openNormalSubgroup_apply_eq {Y X} [IsProGalois Γ k Ω] [TopologicalSpace Y]
  [CompactSpace Y]
  [TopologicalSpace X] [DiscreteTopology X] {f : Γ × Y → X} (hf : Continuous f) : ∃ U :
  OpenNormalSubgroup Γ, ∀ u ∈ U, ∀ y, f (u, y) = f (1, y)
```

## `existsUnique_unramified_char`

> Let Γ be the absolute Galois group of a local field k and φ an arithmetic Frobenius. For
> every r in ℚ/ℤ there is exactly one continuous character χ : Γ → ℚ/ℤ that is trivial on
> inertia and has χ(φ) = r.

**Lemma**

For any parameter $\varphi$, parameter of type $\mathord{\text{IsFrob}}\left(A, \mathord{\text{residueCard}}\left(k, A\right), \varphi\right)$ $\mathord{\text{hφ}}$, parameter $r$, There is a unique parameter of type $\mathord{\text{QZChar}}\left(\Gamma\right)$ $\chi$ such that (For any parameter $g$, if $g$ belongs to $\mathord{\text{inertiaGroup}}\left(\Gamma, A\right)$, then $\mathord{\text{χ.1}}\left(g\right)$ equals $0$) and $\mathord{\text{χ.1}}\left(\varphi\right)$ equals $r$.

$$
\begin{gathered}
\forall\, \varphi,\; \mathord{\text{hφ}} : \mathord{\text{IsFrob}}\left(A, \mathord{\text{residueCard}}\left(k, A\right), \varphi\right),\; r, \\
\exists!\, \chi : \mathord{\text{QZChar}}\left(\Gamma\right),\quad \left(\forall\, g,\quad g \in \mathord{\text{inertiaGroup}}\left(\Gamma, A\right) \Longrightarrow \mathord{\text{χ.1}}\left(g\right) = 0\right) \land \mathord{\text{χ.1}}\left(\varphi\right) = r
\end{gathered}
$$

**Lean declaration (line 124)**

```lean
lemma existsUnique_unramified_char {φ} (hφ : IsFrob A (residueCard k A) φ) r :
    ∃! χ : QZChar Γ, (∀ g ∈ inertiaGroup Γ A, χ.1 g = 0) ∧ χ.1 φ = r
```

## Lean context

```lean
open ComplexConjugate IntermediateField IsDenseInducing Module NNReal NormedField NumberField
  Valuation Valued

variable {E : Type*} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime] {F : Type _} [NormedField F]
  [IsUltrametricDist F] [CharZero F] [PadicField F p] (σ : E →+* F) {x : 𝔸f E}

section

omit [CharZero F]

omit [NumberField E] in

end

attribute [irreducible] placeOfEmb

omit [CharZero F] in

variable [IsCMField E] {Γ Ω k : Type _} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω]
  [Algebra k Ω] [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} [L : IsLocalGalois Γ k A]

omit [CharZero F] in

variable {E : Type*} [Field E] [CMType E] {F : Type _} [NormedField F] [IsUltrametricDist F]
  [CharZero F] in
```
