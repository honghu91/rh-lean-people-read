# Mathematical notes on `LevelForms.lean`

Source file `src/Lib/Adelic/CuspForms/LevelForms.lean`

Declarations identified: 36.
Declarations shown in the original Lean: 9.

See the Lean context at the end for file-level parameters and notation.

> Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms
> (known result; see Lib.Adelic.CuspForms.Petersson).
> 
> This file: Algebraic modular forms on definite unitary groups: inner product, conjugate norms,
> integral lattice.

## `LevelPlaces`

> The chosen places (`chosenPlace`) and the places over the primes of a twist (`twistPlace`).

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 23)**

```lean
structure LevelPlaces where
  (ChosenIndex TwistIndex) [fintypeChosen : Fintype ChosenIndex] [fintypeTwist : Fintype TwistIndex]
  chosenPlace : ChosenIndex → _
  twistPlace : TwistIndex → FinPlace E
  apart : IsConjApart (chosenPlace ⊕ᵥ twistPlace)
```

## `maxCompactAt_le_levelOf`

**Lemma**

For any parameter $\iota$, parameter of type $\iota \to \mathord{\text{FinPlace}}\left(E\right)$ $u$, parameter $w$, $H$, assuming $w$ does not belong to $\mathord{\text{Set.range}}\left(u\right).\mathord{\text{conjClosure}}$ (denoted by $h$), $\mathord{\text{maxCompactAt}}\left(n, w\right)$ is less than or equal to $\mathord{\text{levelOf}}\left(u, H\right)$.

$$
\begin{gathered}
\forall\, \iota,\; u : \iota \to \mathord{\text{FinPlace}}\left(E\right),\; w, H,\; h : w \notin \mathord{\text{Set.range}}\left(u\right).\mathord{\text{conjClosure}}, \\
\mathord{\text{maxCompactAt}}\left(n, w\right) \le \mathord{\text{levelOf}}\left(u, H\right)
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
lemma maxCompactAt_le_levelOf {ι} {u : ι → FinPlace E} {w H} (h : w ∉ (Set.range u).conjClosure) :
  maxCompactAt n w ≤ levelOf u H
```

## `fockLetters`

> The algebra map sending the variable (τ, i, h) to the sum of the variables (τ, i, a) over
> the indices a with sign s(a) = c and ord(a) = h.

This declaration is shown in the original Lean. Expected ), found ,.

**Lean declaration (line 35)**

```lean
def fockLetters {Φ} (s : r → ℤˣ) (ord : r → ℕ) (c : ℤˣ) : MatrixPoly (Σ _ : Φ, n) ℂ →ₐ[ℂ]
    MvPolynomial (Φ × n × r) ℂ := aeval fun x ↦ ∑ a with s a = c ∧ ord a = x.2, X (x.1.1, x.1.2, a)
```

## `letterPoly`

> The linear map sending ξ of weight κ to its polynomial `toPoly` ξ, with each variable
> (τ, i, h) replaced by ∑ X(τ, i, a) over s(a) = c, ord(a) = h.

**Definition**

Given parameter $\Phi$, $\Phi$ is a finite type, parameter $s$, $\mathord{\text{ord}}$, $c$, $\kappa$, define $\mathord{\text{letterPoly}}\left(\Phi, s, \mathord{\text{ord}}, c, \kappa\right)$ as $\mathord{@}\mathord{\text{fockLetters}}\left(r, n, \mathord{\text{\_}}, \Phi, s, \mathord{\text{ord}}, c\right).\mathord{\text{toLinearMap}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{toPoly}}, \mathord{\text{\_}}, \kappa\right)$.

$$
\mathord{\text{letterPoly}}\left(\Phi, s, \mathord{\text{ord}}, c, \kappa\right) = \mathord{@}\mathord{\text{fockLetters}}\left(r, n, \mathord{\text{\_}}, \Phi, s, \mathord{\text{ord}}, c\right).\mathord{\text{toLinearMap}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{toPoly}}, \mathord{\text{\_}}, \kappa\right)
$$

**Lean declaration (line 40)**

```lean
def letterPoly {Φ} [Fintype Φ] s ord c κ := (@fockLetters r n _ Φ s ord c).toLinearMap ∘ₗ toPoly _ κ
```

## `stdClassSum`

> The class sum `classSum` for the rational points of the standard definite space I_n, as
> a function of the level K and the summand.

**Abbreviation**

Given parameter $X$, $X$ is an additive commutative monoid, an instance of $\mathord{\text{Module}}\left(\mathbb{Q}, X\right)$ is available, define $\mathord{\text{stdClassSum}}\left(X\right)$ as $\mathord{\text{classSum}}\left(\left(W := X\right), \mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{Γf}}\right)$.

$$
\mathord{\text{stdClassSum}}\left(X\right) = \mathord{\text{classSum}}\left(\left(W := X\right), \mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{Γf}}\right)
$$

**Lean declaration (line 48)**

```lean
abbrev stdClassSum {X} [AddCommMonoid X] [Module ℚ X] := classSum (W := X) (stdSpace E n).Γf
```

## `isConjApart_chosenPlace`

**Typeclass instance**

provide an instance of $\mathord{\text{IsConjApart}}\left(\mathord{\text{P.chosenPlace}}\right)$.

$$
\mathord{\text{IsConjApart}}\left(\mathord{\text{P.chosenPlace}}\right)
$$

**Lean declaration (line 58)**

```lean
instance isConjApart_chosenPlace : IsConjApart P.chosenPlace
```

## `placeAt`

> All places of P: those of `chosenPlace` and of `twistPlace`, indexed by the disjoint union.

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 62)**

```lean
abbrev placeAt := P.chosenPlace ⊕ᵥ P.twistPlace
```

## `places`

> The set of finite places that occur in the families `chosenPlace` or `twistPlace` of P.

**Abbreviation**

define $\mathord{\text{places}}$ as $\mathord{\text{Set.range}}\left(\mathord{\text{P.placeAt}}\right)$.

$$
\mathord{\text{places}} = \mathord{\text{Set.range}}\left(\mathord{\text{P.placeAt}}\right)
$$

**Lean declaration (line 65)**

```lean
abbrev places := Set.range P.placeAt
```

## `LevelForm`

> The space of algebraic forms of weight (κ, e) on I_n on which the level cut out by H at the
> places of S acts through the character χ.

This declaration is shown in the original Lean. Unsupported symbol ,.

**Lean declaration (line 74)**

```lean
def LevelForm : Type := levelSpace (algFormRep κ e) _ (χ.comp (levelOf.reduction ..))
  deriving AddCommGroup, Module ℂ, Module ℚ
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{CoeFun}}\left(\mathord{\text{S.LevelForm}}\left(H, \chi, \kappa, e\right), \mathord{\text{\_}} \mapsto \mathord{\text{Gf}}\left(E, n\right) \to \mathord{\text{WeylIndex}}\left(n, \kappa\right) \to \mathbb{C}\right)$.

$$
\mathord{\text{CoeFun}}\left(\mathord{\text{S.LevelForm}}\left(H, \chi, \kappa, e\right), \mathord{\text{\_}} \mapsto \mathord{\text{Gf}}\left(E, n\right) \to \mathord{\text{WeylIndex}}\left(n, \kappa\right) \to \mathbb{C}\right)
$$

**Lean declaration (line 77)**

```lean
instance : CoeFun (S.LevelForm H χ κ e) fun _ ↦ Gf E n → WeylIndex n κ → ℂ
```

## `LevelForm.algFormRep_eq_self_of_mem`

**Lemma**

For any parameter $k$, assuming $k$ belongs to $\mathord{\text{levelOf}}\left(\mathord{\text{S.placeAt}}, \bot\right)$ (denoted by $\mathord{\text{hk}}$), $\mathord{\text{algFormRep}}\left(\kappa, e, k, \mathord{\text{φ.1}}\right)$ equals $\mathord{\text{φ.1}}$.

$$
\begin{gathered}
\forall\, k,\; \mathord{\text{hk}} : k \in \mathord{\text{levelOf}}\left(\mathord{\text{S.placeAt}}, \bot\right), \\
\mathord{\text{algFormRep}}\left(\kappa, e, k, \mathord{\text{φ.1}}\right) = \mathord{\text{φ.1}}
\end{gathered}
$$

**Lean declaration (line 83)**

```lean
lemma LevelForm.algFormRep_eq_self_of_mem {k} (hk : k ∈ levelOf S.placeAt ⊥) :
  algFormRep κ e k φ.1 = φ.1
```

## `LevelForm.mem_sphericalAt`

**Lemma**

For any parameter $w$, assuming $w$ does not belong to $\mathord{\text{S.places.conjClosure}}$ (denoted by $\mathord{\text{hS}}$), $\mathord{\text{φ.1}}$ belongs to $\mathord{\text{sphericalAt}}\left(\mathord{\text{algFormRep}}\,\ldots, w\right)$.

$$
\begin{gathered}
\forall\, w,\; \mathord{\text{hS}} : w \notin \mathord{\text{S.places.conjClosure}}, \\
\mathord{\text{φ.1}} \in \mathord{\text{sphericalAt}}\left(\mathord{\text{algFormRep}}\,\ldots, w\right)
\end{gathered}
$$

**Lean declaration (line 86)**

```lean
lemma LevelForm.mem_sphericalAt {w} (hS : w ∉ S.places.conjClosure) : φ.1 ∈ sphericalAt
  (algFormRep ..) w
```

## `_root_.evalForm`

> Evaluation at g, as a complex-linear map on the level forms `S.LevelForm H χ κ e`.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 90)**

```lean
def _root_.evalForm g := (⟨⟨(· g), by tauto⟩, by tauto⟩ : S.LevelForm H χ κ e →ₗ[ℂ] _)
```

## `_root_.apply_eq_evalForm`

**Lemma**

For any parameter $g$, $\varphi\left(g\right)$ equals $\mathord{\text{evalForm}}\left(g, \varphi\right)$.

$$
\begin{gathered}
\forall\, g, \\
\varphi\left(g\right) = \mathord{\text{evalForm}}\left(g, \varphi\right)
\end{gathered}
$$

**Lean declaration (line 92)**

```lean
lemma _root_.apply_eq_evalForm g : φ g = evalForm g φ
```

## `LevelForm.toSmoothForm`

> An algebraic form φ on I_n of level H, viewed as a smooth form: it is fixed by a subgroup of
> finite index in K₀.

**Definition**

define $\mathord{\text{LevelForm.toSmoothForm}}$ as $\mathord{\text{Submodule.subtype}}\left(\mathord{\text{\_}}\right)$ with values of type $\mathord{\text{S.LevelForm}}\left(H, \chi, \kappa, e\right) \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{forms}}\left(\left(\kappa, e\right)\right)$.

$$
\mathord{\text{LevelForm.toSmoothForm}} = \mathord{\text{Submodule.subtype}}\left(\mathord{\text{\_}}\right)
$$

**Lean declaration (line 96)**

```lean
def LevelForm.toSmoothForm : S.LevelForm H χ κ e →ₗ[ℂ] (stdSpace E n).forms (κ, e) :=
  Submodule.subtype _
```

## `LevelForm.innerAt`

> For σ ∈ Aut ℂ, the index of the level in K₀ times the pairing `smoothPairing` of smooth forms
> for the Gram form with σ⁻¹ ∘ conj ∘ σ as conjugation.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 101)**

```lean
@[irreducible] def LevelForm.innerAt := ((stdLevelIndex (levelOf _ H) : ℂ) • smoothPairing
  (toLinearMapₛₗ₂' ℂ (.comp ↑σ⁻¹ ((starRingEnd ℂ).comp σ)) _ (weylGramOver (κ := κ)))
  (σ.injective <| by simpa [Int.cast_comm] using
  gramForm_map_weightRep σ · · ·)).compl₂ (toSmoothForm (χ := χ)) ∘ₛₗ toSmoothForm (χ := χ) (e := e)
```

## `LevelForm.innerAt_eq_stdClassSum`

> The pairing `LevelPlaces.LevelForm.innerAt` σ of φ and φ′ is σ⁻¹ of the class sum, over the
> level, of conj(σφ(g))ᵀ G σφ′(g), with G the integral Gram matrix of weight κ.

**Lemma**

$\mathord{\text{innerAt}}\left(\sigma, \varphi, \mathord{\text{φ'}}\right)$ equals $\sigma^{-1}\left(\mathord{\text{stdClassSum}}\left(\mathord{\text{levelOf}}\left(\mathord{\text{\_}}, H\right), g \mapsto \mathord{\text{gramForm}}\left(\sigma \circ \varphi\left(g\right), \sigma \circ \mathord{\text{φ'}}\left(g\right)\right)\right)\right)$.

$$
\mathord{\text{innerAt}}\left(\sigma, \varphi, \mathord{\text{φ'}}\right) = \sigma^{-1}\left(\mathord{\text{stdClassSum}}\left(\mathord{\text{levelOf}}\left(\mathord{\text{\_}}, H\right), g \mapsto \mathord{\text{gramForm}}\left(\sigma \circ \varphi\left(g\right), \sigma \circ \mathord{\text{φ'}}\left(g\right)\right)\right)\right)
$$

**Lean declaration (line 108)**

```lean
lemma LevelForm.innerAt_eq_stdClassSum : innerAt σ φ φ' =
  σ⁻¹ (stdClassSum (levelOf _ H) fun g ↦ gramForm (σ ∘ φ g) (σ ∘ φ' g))
```

## `LevelForm.conj_innerAt`

**Lemma**

$\sigma^{-1}\left(\mathord{\text{conj}}\left(\sigma\left(\mathord{\text{φ'.innerAt}}\left(\sigma, \varphi\right)\right)\right)\right)$ equals $\mathord{\text{φ.innerAt}}\left(\sigma, \mathord{\text{φ'}}\right)$.

$$
\sigma^{-1}\left(\mathord{\text{conj}}\left(\sigma\left(\mathord{\text{φ'.innerAt}}\left(\sigma, \varphi\right)\right)\right)\right) = \mathord{\text{φ.innerAt}}\left(\sigma, \mathord{\text{φ'}}\right)
$$

**Lean declaration (line 116)**

```lean
lemma LevelForm.conj_innerAt : σ⁻¹ (conj (σ (φ'.innerAt σ φ))) = φ.innerAt σ φ'
```

## `LevelForm.eq_zero_of_innerAt_self`

> Definiteness of the σ-conjugate pairing: if an algebraic form φ of weight (κ, e), level H
> and character χ has `LevelPlaces.LevelForm.innerAt` σ of φ with itself equal to 0, for an
> automorphism σ of ℂ, then φ = 0.

**Lemma**

assuming $\mathord{\text{φ.innerAt}}\left(\sigma, \varphi\right)$ equals $0$ (denoted by $h$), $\varphi$ equals $0$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{φ.innerAt}}\left(\sigma, \varphi\right) = 0, \\
\varphi = 0
\end{gathered}
$$

**Lean declaration (line 122)**

```lean
lemma LevelForm.eq_zero_of_innerAt_self (h : φ.innerAt σ φ = 0) : φ = 0
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{NormedAddCommGroup}}\left(\mathord{\text{S.LevelForm}}\left(H, \chi, \kappa, e\right)\right)$.

$$
\mathord{\text{NormedAddCommGroup}}\left(\mathord{\text{S.LevelForm}}\left(H, \chi, \kappa, e\right)\right)
$$

**Lean declaration (line 127)**

```lean
instance : NormedAddCommGroup (S.LevelForm H χ κ e)
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{InnerProductSpace}}\left(\mathbb{C}, \mathord{\text{S.LevelForm}}\left(H, \chi, \kappa, e\right)\right)$.

$$
\mathord{\text{InnerProductSpace}}\left(\mathbb{C}, \mathord{\text{S.LevelForm}}\left(H, \chi, \kappa, e\right)\right)
$$

**Lean declaration (line 132)**

```lean
instance : InnerProductSpace ℂ (S.LevelForm H χ κ e)
```

## `Instance 4`

**Typeclass instance**

provide an instance of $\mathord{\text{FiniteDimensional}}\left(\mathbb{C}, \mathord{\text{S.LevelForm}}\left(H, \chi, \kappa, e\right)\right)$.

$$
\mathord{\text{FiniteDimensional}}\left(\mathbb{C}, \mathord{\text{S.LevelForm}}\left(H, \chi, \kappa, e\right)\right)
$$

**Lean declaration (line 134)**

```lean
instance : FiniteDimensional ℂ (S.LevelForm H χ κ e)
```

## `isOfFinOrder_level_char`

**Lemma**

For any parameter $k$, $\mathord{\text{IsOfFinOrder}}\left(\mathord{\text{χ.comp}}\left(\mathord{\text{levelOf.reduction}}\,\ldots, k\right)\right)$ holds.

$$
\begin{gathered}
\forall\, k, \\
\mathord{\text{IsOfFinOrder}}\left(\mathord{\text{χ.comp}}\left(\mathord{\text{levelOf.reduction}}\,\ldots, k\right)\right)
\end{gathered}
$$

**Lean declaration (line 138)**

```lean
lemma isOfFinOrder_level_char k : IsOfFinOrder (χ.comp (levelOf.reduction ..) k)
```

## `Instance 5`

**Typeclass instance**

provide an instance of $\mathord{\text{Fact}}\left(\mathord{\text{χ.comp}}\left(\mathord{\text{levelOf.reduction}}\left(\mathord{\text{\_}}, H\right)\right) = \mathord{\text{ᶠ}}\left[\mathord{\text{nhds}}\left(1\right)\right]\left(1\right)\right)$.

$$
\mathord{\text{Fact}}\left(\mathord{\text{χ.comp}}\left(\mathord{\text{levelOf.reduction}}\left(\mathord{\text{\_}}, H\right)\right) = \mathord{\text{ᶠ}}\left[\mathord{\text{nhds}}\left(1\right)\right]\left(1\right)\right)
$$

**Lean declaration (line 143)**

```lean
instance : Fact (χ.comp (levelOf.reduction _ H) =ᶠ[nhds 1] 1)
```

## `map_inner_self_eq`

> Let φ, B be forms, σ ∈ Aut ℂ, p a permutation of the infinite places carrying the weight of φ to
> that of B. If always σ(φ(g)_i) = c·a(g)·B(g)_{p i}, conj σ(conj φ(g)_i) = c'·a'(g)·B(g)_{p i},
> a(g)·conj a'(g) = 1, then σ⟨φ,φ⟩ = conj(c')·c·⟨B,B⟩.

**Lemma**

For any parameter $\mathord{\text{χ'}}$, $l$, $p$, $c$, $c'$, parameter of type $\mathord{\text{S.LevelForm}}\left(H, \mathord{\text{χ'}}, \mathord{\text{\_}}, l\right)$ $B$, parameter of type $\mathord{\text{\_}} \to \mathbb{C}$ $a$, $a'$, assuming For any parameter $g$, $i$, $\sigma\left(\varphi\left(g, i\right)\right)$ equals $c \cdot a\left(g\right) \cdot B\left(g, \mathord{\text{Equiv.piCongrLeft'}}\left(\mathord{\text{\_}}, p, i\right)\right)$ (denoted by $h$) and For any parameter $g$, $i$, $\mathord{\text{star}}\left(\sigma\left(\mathord{\text{star}}\left(\varphi\left(g, i\right)\right)\right)\right)$ equals $c' \cdot a'\left(g\right) \cdot B\left(g, \mathord{\text{p.piCongrLeft'}}\left(\mathord{\text{\_}}, i\right)\right)$ (denoted by $h'$) and For any parameter $g$, $a\left(g\right) \cdot \mathord{\text{star}}\left(a'\left(g\right)\right)$ equals $1$ (denoted by $\mathord{\text{hc}}$), $\sigma\left(\mathord{\text{inner}}\left(\mathbb{C}, \varphi, \varphi\right)\right)$ equals $\mathord{\text{star}}\left(c'\right) \cdot c \cdot \mathord{\text{inner}}\left(\mathbb{C}, B, B\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{χ'}}, l, p, c, c',\; B : \mathord{\text{S.LevelForm}}\left(H, \mathord{\text{χ'}}, \mathord{\text{\_}}, l\right),\; a, a' : \mathord{\text{\_}} \to \mathbb{C},\; h : \forall\, g, i,\quad \sigma\left(\varphi\left(g, i\right)\right) = c \cdot a\left(g\right) \cdot B\left(g, \mathord{\text{Equiv.piCongrLeft'}}\left(\mathord{\text{\_}}, p, i\right)\right),\; h' : \forall\, g, i,\quad \mathord{\text{star}}\left(\sigma\left(\mathord{\text{star}}\left(\varphi\left(g, i\right)\right)\right)\right) = c' \cdot a'\left(g\right) \cdot B\left(g, \mathord{\text{p.piCongrLeft'}}\left(\mathord{\text{\_}}, i\right)\right),\; \mathord{\text{hc}} : \forall\, g,\quad a\left(g\right) \cdot \mathord{\text{star}}\left(a'\left(g\right)\right) = 1, \\
\sigma\left(\mathord{\text{inner}}\left(\mathbb{C}, \varphi, \varphi\right)\right) = \mathord{\text{star}}\left(c'\right) \cdot c \cdot \mathord{\text{inner}}\left(\mathbb{C}, B, B\right)
\end{gathered}
$$

**Lean declaration (line 150)**

```lean
lemma map_inner_self_eq {χ' l p c c'} {B : S.LevelForm H χ' _ l} {a a' : _ → ℂ} (h : ∀ g i,
  σ (φ g i) = c * a g * B g (Equiv.piCongrLeft' _ p i)) (h' : ∀ g i, star (σ (star (φ g i))) =
  c' * a' g * B g (p.piCongrLeft' _ i)) (hc : ∀ g, a g * star (a' g) = 1) :
  σ (inner ℂ φ φ) = star c' * c * inner ℂ B B
```

## `normSqAt`

> For σ ∈ Aut ℂ, the number ‖φ‖²_σ: the class sum of the squared Gram norms of the vectors
> σ(φ(g)).

**Definition**

define $\mathord{\text{normSqAt}}$ as $\mathord{\text{classSum}}\left(\mathord{\text{stdRatPoints}}, \mathord{\text{levelOf}}\left(\mathord{\text{\_}}, H\right), g \mapsto \mathord{\text{weylNormSq}}\left(\sigma \circ \varphi\left(g\right)\right)\right)$.

$$
\mathord{\text{normSqAt}} = \mathord{\text{classSum}}\left(\mathord{\text{stdRatPoints}}, \mathord{\text{levelOf}}\left(\mathord{\text{\_}}, H\right), g \mapsto \mathord{\text{weylNormSq}}\left(\sigma \circ \varphi\left(g\right)\right)\right)
$$

**Lean declaration (line 164)**

```lean
def normSqAt := classSum stdRatPoints (levelOf _ H) fun g ↦ weylNormSq (σ ∘ φ g)
```

## `norm_map_inner_le`

> Cauchy–Schwarz for conjugates: for algebraic forms x, y and σ ∈ Aut ℂ, |σ⟨y, x⟩| ≤
> ‖x‖_σ·‖y‖_{σ′}, where σ′ is σ conjugated by complex conjugation.

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 168)**

```lean
lemma norm_map_inner_le : ‖σ
  (inner ℂ φ' φ)‖ ≤ √(φ.normSqAt σ) * √(φ'.normSqAt ((starRingAut.trans σ).trans starRingAut)) := by
  simp_rw [inner, innerAt_eq_stdClassSum, normSqAt, classSum, finsum_eq_sum_of_fintype, map_sum]
  grw [norm_sum_le, ← sum_sqrt_mul_sqrt_le]; gcongr
  grw [← sqrt_mul, smul_mul_smul, weylNormSq, weylNormSq, ← posDef_cauchy_schwarz weylGram_posDef]
  repeat simp [-mul_sum]
```

## `_root_.gramForm_mem_embValRing`

> If u has gauge at most 1 for Weyl's lattice at g under j∘conj, and v has gauge at most 1
> under j, then the Gram pairing u*Gv is integral with respect to j: ℂ → ℂ_l.

**Lemma**

For any parameter $g$, $u$, $v$, assuming $\mathord{\text{weylGauge}}\left(\left(\iota := \left\langle \mathord{\text{j.ιₚ.comp}}\left(\mathord{\text{conj}}\right) \right\rangle\right), \kappa, e, g, u\right)$ is less than or equal to $1$ (denoted by $\mathord{\text{hu}}$) and $\mathord{\text{weylGauge}}\left(\left(\iota := j\right), \kappa, e, g, v\right)$ is less than or equal to $1$ (denoted by $\mathord{\text{hv}}$), $\mathord{\text{gramForm}}\left(\left(n := n\right), u, v\right)$ belongs to $\mathord{\text{embValRing}}\left(\left(\iota := j\right)\right)$.

$$
\begin{gathered}
\forall\, g, u, v,\; \mathord{\text{hu}} : \mathord{\text{weylGauge}}\left(\left(\iota := \left\langle \mathord{\text{j.ιₚ.comp}}\left(\mathord{\text{conj}}\right) \right\rangle\right), \kappa, e, g, u\right) \le 1,\; \mathord{\text{hv}} : \mathord{\text{weylGauge}}\left(\left(\iota := j\right), \kappa, e, g, v\right) \le 1, \\
\mathord{\text{gramForm}}\left(\left(n := n\right), u, v\right) \in \mathord{\text{embValRing}}\left(\left(\iota := j\right)\right)
\end{gathered}
$$

**Lean declaration (line 177)**

```lean
lemma _root_.gramForm_mem_embValRing {g u v} (hu :
  weylGauge (ι := ⟨j.ιₚ.comp conj⟩) κ e g u ≤ 1) (hv : weylGauge (ι := j) κ e g v ≤ 1) :
  gramForm (n := n) u v ∈ embValRing (ι := j)
```

## `integralForms`

> The module, over the valuation ring of j: ℂ → ℂ_l, of forms φ with every value φ(g) of gauge
> at most 1 for Weyl's lattice at g under j.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 186)**

```lean
def integralForms : Submodule embValRing (S.LevelForm H χ κ e) :=
  .copy ((integralFormsAt ⊤ 1).comap (toSmoothForm.restrictScalars _)) {φ | ∀ g,
  weylGauge κ e g (φ g) ≤ 1} (by unfold integralFormsAt GaugeLe; aesop (add simp top_inf_eq))
```

## `norm_inner_le_one`

> If x is integral at j∘conj, y is integral at j, and A is divisible by the orders of all
> stabilisers at the level, then |j(A·⟨x, y⟩)| ≤ 1.

**Lemma**

For any parameter $A$, assuming For any parameter $g$, $\mathord{\text{Nat.card}}\left(\mathord{\text{classAut}}\left(\mathord{\text{stdRatPoints}}, \mathord{\text{levelOf}}\left(\mathord{\text{\_}}, H\right), g\right)\right)$ divides $A$ (denoted by $\mathord{\text{hA}}$) and $\varphi$ belongs to $\mathord{\text{integralForms}}\left(\left\langle \mathord{\text{j.ιₚ.comp}}\left(\mathord{\text{conj}}\right) \right\rangle\right)$ (denoted by $a$) and $\mathord{\text{φ'}}$ belongs to $\mathord{\text{integralForms}}\left(j\right)$ (denoted by $b$), $\left\lVert \mathord{\text{j.ιₚ}}\left(A \cdot \mathord{\text{inner}}\left(\mathbb{C}, \varphi, \mathord{\text{φ'}}\right)\right) \right\rVert$ is less than or equal to $1$.

$$
\begin{gathered}
\forall\, A,\; \mathord{\text{hA}} : \forall\, g,\quad \mathord{\text{Nat.card}}\left(\mathord{\text{classAut}}\left(\mathord{\text{stdRatPoints}}, \mathord{\text{levelOf}}\left(\mathord{\text{\_}}, H\right), g\right)\right) \mid A,\; a : \varphi \in \mathord{\text{integralForms}}\left(\left\langle \mathord{\text{j.ιₚ.comp}}\left(\mathord{\text{conj}}\right) \right\rangle\right),\; b : \mathord{\text{φ'}} \in \mathord{\text{integralForms}}\left(j\right), \\
\left\lVert \mathord{\text{j.ιₚ}}\left(A \cdot \mathord{\text{inner}}\left(\mathbb{C}, \varphi, \mathord{\text{φ'}}\right)\right) \right\rVert \le 1
\end{gathered}
$$

**Lean declaration (line 192)**

```lean
lemma norm_inner_le_one {A} (hA : ∀ g, Nat.card (classAut stdRatPoints (levelOf _ H) g) ∣ A)
    (a : φ ∈ integralForms ⟨j.ιₚ.comp conj⟩) (b : φ' ∈ integralForms j) : ‖j.ιₚ (A • inner ℂ φ
  φ')‖ ≤ 1
```

## `pairingMatrix`

> For automorphisms σ_i of ℂ, the matrix whose (i, l) entry is the class sum over g of the
> Gram pairing of σ_i(y_i(g)) with σ_l(y_l(g)), conjugate linear in the first.

**Definition**

Given parameter of type $J \to \mathbb{C} \mathbin{\text{≃+*}} \mathbb{C}$ $\sigma$, define $\mathord{\text{pairingMatrix}}\left(\sigma\right)$ as $\mathord{\text{of}}\left(i, l \mapsto \mathord{\text{stdClassSum}}\left(\mathord{\text{levelOf}}\left(\mathord{\text{\_}}, H\right), g \mapsto \mathord{\text{gramForm}}\left(\sigma\left(i\right) \circ y\left(i, g\right), \sigma\left(l\right) \circ y\left(l, g\right)\right)\right)\right)$.

$$
\mathord{\text{pairingMatrix}}\left(\sigma\right) = \mathord{\text{of}}\left(i, l \mapsto \mathord{\text{stdClassSum}}\left(\mathord{\text{levelOf}}\left(\mathord{\text{\_}}, H\right), g \mapsto \mathord{\text{gramForm}}\left(\sigma\left(i\right) \circ y\left(i, g\right), \sigma\left(l\right) \circ y\left(l, g\right)\right)\right)\right)
$$

**Lean declaration (line 201)**

```lean
def pairingMatrix (σ : J → ℂ ≃+* ℂ) :=
  of fun i l ↦ stdClassSum (levelOf _ H) fun g ↦ gramForm (σ i ∘ y i g) (σ l ∘ y l g)
```

## `covolumeSq`

> The squared covolume of the family y at σ: the absolute value of the determinant of the
> matrix of products ⟨y_i, y_l⟩_σ of the σ-conjugated values.

**Definition**

Given parameter $\sigma$, define $\mathord{\text{covolumeSq}}\left(\sigma\right)$ as $\left\lVert \mathord{\text{pairingMatrix}}\left(y, \mathord{\text{\_}} \mapsto \sigma\right).\mathord{\text{det}} \right\rVert$.

$$
\mathord{\text{covolumeSq}}\left(\sigma\right) = \left\lVert \mathord{\text{pairingMatrix}}\left(y, \mathord{\text{\_}} \mapsto \sigma\right).\mathord{\text{det}} \right\rVert
$$

**Lean declaration (line 206)**

```lean
def covolumeSq σ := ‖(pairingMatrix y fun _ ↦ σ).det‖
```

## `posSemidef_pairingMatrix`

**Lemma**

For any parameter $\sigma$, $\mathord{\text{pairingMatrix}}\left(y, \sigma\right).\mathord{\text{PosSemidef}}$ holds.

$$
\begin{gathered}
\forall\, \sigma, \\
\mathord{\text{pairingMatrix}}\left(y, \sigma\right).\mathord{\text{PosSemidef}}
\end{gathered}
$$

**Lean declaration (line 211)**

```lean
lemma posSemidef_pairingMatrix {σ} : (pairingMatrix y σ).PosSemidef
```

## `norm_map_det_gram_le`

> If the squared covolume of y is at most e^V at every automorphism of ℂ, then |σ(det G)| ≤
> e^V for the Gram matrix G of y.

**Lemma**

assuming For any parameter $\sigma$, $\mathord{\text{covolumeSq}}\left(y, \sigma\right)$ is less than or equal to $\mathord{\text{exp}}\left(V\right)$ (denoted by $h$), $\left\lVert \sigma\left(\mathord{\text{Matrix.gram}}\left(\mathbb{C}, y\right).\mathord{\text{det}}\right) \right\rVert$ is less than or equal to $\mathord{\text{exp}}\left(V\right)$.

$$
\begin{gathered}
\forall\, h : \forall\, \sigma,\quad \mathord{\text{covolumeSq}}\left(y, \sigma\right) \le \mathord{\text{exp}}\left(V\right), \\
\left\lVert \sigma\left(\mathord{\text{Matrix.gram}}\left(\mathbb{C}, y\right).\mathord{\text{det}}\right) \right\rVert \le \mathord{\text{exp}}\left(V\right)
\end{gathered}
$$

**Lean declaration (line 219)**

```lean
lemma norm_map_det_gram_le (h : ∀ σ, covolumeSq y σ ≤ exp V) : ‖σ (Matrix.gram ℂ y).det‖ ≤
  exp V
```

## `covolumeSq_le`

> Hadamard's inequality: k forms of squared norm at most e^β at σ have squared covolume at
> most e^(kβ) at σ.

**Lemma**

$\mathord{\text{covolumeSq}}\left(z, \sigma\right)$ is less than or equal to $\mathord{\text{exp}}\left(k \cdot \beta\right)$.

$$
\mathord{\text{covolumeSq}}\left(z, \sigma\right) \le \mathord{\text{exp}}\left(k \cdot \beta\right)
$$

**Lean declaration (line 229)**

```lean
lemma covolumeSq_le : covolumeSq z σ ≤ exp (k * β)
```

## `covolumeSq_elim_le`

> Adjoining k forms of squared norm at most e^β at σ to a family of squared covolume at most
> e^V gives squared covolume at most e^(V + kβ).

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 237)**

```lean
lemma covolumeSq_elim_le (h : covolumeSq y σ ≤ exp V) : covolumeSq (y ⊕ᵥ z) σ ≤
  exp (V + k * β) := by grw [exp_add, ← h, ← covolumeSq_le hz]; exacts
  [fischer_det_inequality posSemidef_pairingMatrix, norm_nonneg _]
```

## Lean context

```lean
noncomputable section

open Matrix NumberField MvPolynomial ComplexConjugate ComplexOrder Subgroup Real PolyRep Finset

section

variable {E r n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype r] [Fintype n]

variable (E) in

end

variable {E n : Type} [Field E] [CMType E] [Fintype n] (P : LevelPlaces E)

namespace LevelPlaces

attribute [instance] fintypeChosen fintypeTwist apart

section

variable {E : Type} [Field E] [NumberField E] [IsCMField E] (P : LevelPlaces E)

end

variable (S : LevelPlaces E) (H : Subgroup (∀ i, GL n (ResField (S.placeAt i)))) (χ : H →* ℂ)
  (κ : NumberField.InfinitePlace E → ℕ → ℕ) (e : NumberField.InfinitePlace E → ℤ)

attribute [local simp] map_classSum mul_classSum mul_sum Rat.smul_def mul_nonneg gramForm_apply
  toLinearMapₛₗ₂'_apply dotProduct mulVec

variable {S H χ κ e} (σ : ℂ ≃+* ℂ) (φ φ' : S.LevelForm H χ κ e)

attribute [local simp] LevelForm.innerAt_eq_stdClassSum

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] {S : LevelPlaces E}
  {H : Subgroup (∀ i, GL n (ResField (S.placeAt i)))} {χ : H →* ℂ} in

namespace LevelForm

variable (σ : ℂ ≃+* ℂ) {l : ℕ} [Fact l.Prime] (j : PadicPlace l)

variable {J : Type} [Fintype J] (y : J → S.LevelForm H χ κ e) {V β : ℝ}

variable {y} {σ} {k : ℕ} {z : Fin k → S.LevelForm H χ κ e} (hz : ∀ a, (z a).normSqAt σ ≤ exp β)

open MatrixOrder in

include hz
```
