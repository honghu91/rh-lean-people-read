# Mathematical notes on `WeightRepBasic.lean`

Source file `src/Lib/GLn/SchurModule/WeightRepBasic.lean`

Declarations identified: 22.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Contravariant form on Weyl's lattice, Fischer product, irreducibility under U(n) (known
> result; see Lib.Adelic.CuspForms.DeltaForms).
> 
> This file: Unitary groups acting on Weyl modules, invariant metric, extremal vector, Harish-Chandra
> parameter. Algebraic modular forms on the standard definite unitary group; p-adic gauge. Weight
> representation: base change, integrality, unitary invariance of the contravariant form.

## `conjWeylMatrix`

> The matrix representation of the product over places of the unitary groups of the diagonal
> form of signs s: g acts by `weylRep` at the entrywise complex conjugate of g.

**Abbreviation**

define $\mathord{\text{conjWeylMatrix}}$ as $\mathord{\text{weylRep}}\left(\kappa, e\right).\mathord{\text{comp}}\left(\left(\mathord{\text{.pi}}\left(\left(\mathord{\text{GeneralLinearGroup.map}}\left(\mathord{\text{starRingEnd}}\left(\mathbb{C}\right)\right).\mathord{\text{comp}} \mathbin{<\!|} \mathord{\text{USign}}\left(s\right).\mathord{\text{subtype.comp}} \mathbin{<\!|} \mathord{\text{Pi.evalMonoidHom}}\left(\mathord{\text{\_}}, \mathord{\cdot}\right)\right)\right)\right)\right)$.

$$
\mathord{\text{conjWeylMatrix}} = \mathord{\text{weylRep}}\left(\kappa, e\right).\mathord{\text{comp}}\left(\left(\mathord{\text{.pi}}\left(\left(\mathord{\text{GeneralLinearGroup.map}}\left(\mathord{\text{starRingEnd}}\left(\mathbb{C}\right)\right).\mathord{\text{comp}} \mathbin{<\!|} \mathord{\text{USign}}\left(s\right).\mathord{\text{subtype.comp}} \mathbin{<\!|} \mathord{\text{Pi.evalMonoidHom}}\left(\mathord{\text{\_}}, \mathord{\cdot}\right)\right)\right)\right)\right)
$$

**Lean declaration (line 20)**

```lean
abbrev conjWeylMatrix := (weylRep κ e).comp (.pi ((GeneralLinearGroup.map (starRingEnd ℂ)).comp <|
  (USign s).subtype.comp <| Pi.evalMonoidHom _ ·))
```

## `conjWeylRep`

> The complex linear representation of the product over places of the unitary groups of signs
> s on coordinate vectors of weight κ, acting by the matrices `conjWeylMatrix`.

**Definition**

define $\mathord{\text{conjWeylRep}}$ as $\mathord{\text{toLinAlgEquiv'.toMonoidHom.comp}}\left(\mathord{\text{conjWeylMatrix}}\left(\kappa, e\right)\right)$ with values of type $\mathord{\text{Representation}}\left(\mathbb{C}, \Phi \to \mathord{\text{USign}}\left(s\right), \mathord{\text{WeylIndex}}\left(n, \kappa\right) \to \mathbb{C}\right)$.

$$
\mathord{\text{conjWeylRep}} = \mathord{\text{toLinAlgEquiv'.toMonoidHom.comp}}\left(\mathord{\text{conjWeylMatrix}}\left(\kappa, e\right)\right)
$$

**Lean declaration (line 25)**

```lean
def conjWeylRep : Representation ℂ (Φ → USign s) (WeylIndex n κ → ℂ) :=
  toLinAlgEquiv'.toMonoidHom.comp (conjWeylMatrix κ e)
```

## `decrPosition`

> For an integer vector l and an index i, the number of indices j with l_j > l_i.

**Definition**

Given parameter of type $n \to \mathbb{Z}$ $l$, parameter $i$, define $\mathord{\text{decrPosition}}\left(l, i\right)$ as $\#\left\{ j \;\middle|\; l\left(i\right) < l\left(j\right) \right\}$.

$$
\mathord{\text{decrPosition}}\left(l, i\right) = \#\left\{ j \;\middle|\; l\left(i\right) < l\left(j\right) \right\}
$$

**Lean declaration (line 29)**

```lean
def decrPosition (l : n → ℤ) i := #{j | l i < l j}
```

## `highestVector`

> The complex evaluation vector of weight κ at the array with entry 1 in row a of block w
> exactly in column #{j : l_w(j) > l_w(a)}, and 0 elsewhere.

**Definition**

define $\mathord{\text{highestVector}}$ as $\mathord{\text{weylEval}}\left(\mathord{\text{\_}}, \kappa, \left(\mathord{\text{\_root\_.permArray}}\left(\left(\left(l\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{decrPosition}}\right) \mathbin{<\!|} \mathord{\cdot}\right)\right)\right)\right)$ with values of type $\mathord{\text{WeylIndex}}\left(n, \kappa\right) \to \mathbb{C}$.

$$
\mathord{\text{highestVector}} = \mathord{\text{weylEval}}\left(\mathord{\text{\_}}, \kappa, \left(\mathord{\text{\_root\_.permArray}}\left(\left(\left(l\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{decrPosition}}\right) \mathbin{<\!|} \mathord{\cdot}\right)\right)\right)\right)
$$

**Lean declaration (line 33)**

```lean
def highestVector : WeylIndex n κ → ℂ := weylEval _ κ (_root_.permArray (l · |> decrPosition <| ·))
```

## `hcParameter`

> The integer 2λ_p + N − 1 − 2p, entry p (counted from 0) of twice λ + ρ in rank N, where λ_p
> = e_w + Σ_{p<h<N} κ_w(h) at the place w.

**Definition**

Given parameter $N$, $w$, $p$, define $\mathord{\text{hcParameter}}\left(N, w, p\right)$ as $2 \cdot \left(e\left(w\right) + \mathord{\text{diagramWeight}}\left(\mathord{\text{\_}} \mapsto N, \kappa, \left(w, p\right)\right)\right) + N - 1 - 2 \cdot p$.

$$
\mathord{\text{hcParameter}}\left(N, w, p\right) = 2 \cdot \left(e\left(w\right) + \mathord{\text{diagramWeight}}\left(\mathord{\text{\_}} \mapsto N, \kappa, \left(w, p\right)\right)\right) + N - 1 - 2 \cdot p
$$

**Lean declaration (line 37)**

```lean
def hcParameter N w p := 2 * (e w + diagramWeight (fun _ ↦ N) κ (w, p)) + N - 1 - 2 * p
```

## `IsHCParam`

> Each l_w is injective and is twice the Harish-Chandra parameter of (κ,e): l_w(i) =
> 2(e_w+λ(w,p)) + |n|−1−2p, p the number of j with l_w(j) > l_w(i).

**Definition of the proposition**

For any parameter $w$, $l\left(w\right).\mathord{\text{Injective}}$ holds and (For any parameter $i$, There exists parameter $p$ such that $p$ is less than $\mathord{\text{card}}\left(n\right)$ and $l\left(w, i\right)$ equals $\mathord{\text{hcParameter}}\left(\kappa, e, \mathord{\text{card}}\left(n\right), w, p\right)$).

$$
\begin{gathered}
\forall\, w, \\
l\left(w\right).\mathord{\text{Injective}} \land \left(\forall\, i,\quad \exists\, p,\quad p < \mathord{\text{card}}\left(n\right) \land l\left(w, i\right) = \mathord{\text{hcParameter}}\left(\kappa, e, \mathord{\text{card}}\left(n\right), w, p\right)\right)
\end{gathered}
$$

**Lean declaration (line 41)**

```lean
def IsHCParam := ∀ w, (l w).Injective ∧ ∀ i, ∃ p < card n, l w i = hcParameter κ e (card n) w p
```

## `gramForm`

> The sesquilinear form (ξ,η) ↦ ξ* G η on complex coordinate vectors of weight κ, conjugate
> linear in ξ, with G the integer Gram matrix.

**Definition**

define $\mathord{\text{gramForm}}$ as $\mathord{\text{dotProductBilin}}\,\ldots.\mathord{\text{compl₂}}\left(\mathord{\text{weylGramOver.mulVecLin}}\right) \circ \mathord{\text{ₛₗ}}\left(\mathord{\text{starLinearEquiv}}\left(\mathbb{C}\right).1\right)$ with values of type $\left(\mathord{\text{WeylIndex}}\left(n, \kappa\right) \to \mathbb{C}\right) \mathbin{\text{→ₗ⋆}_{\mathbb{C}}} \left(\mathord{\text{WeylIndex}}\left(n, \kappa\right) \to \mathbb{C}\right) \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathbb{C}$.

$$
\mathord{\text{gramForm}} = \mathord{\text{dotProductBilin}}\,\ldots.\mathord{\text{compl₂}}\left(\mathord{\text{weylGramOver.mulVecLin}}\right) \circ \mathord{\text{ₛₗ}}\left(\mathord{\text{starLinearEquiv}}\left(\mathbb{C}\right).1\right)
$$

**Lean declaration (line 47)**

```lean
def gramForm : (WeylIndex n κ → ℂ) →ₗ⋆[ℂ] (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ := (dotProductBilin ..).compl₂
  weylGramOver.mulVecLin ∘ₛₗ (starLinearEquiv ℂ).1
```

## `gramForm_apply`

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 50)**

```lean
lemma gramForm_apply (ξ η : WeylIndex n κ → ℂ) : gramForm ξ η = star ξ ⬝ᵥ weylGramOver *ᵥ η := rfl
```

## `nablaBasis_eq_one`

**Lemma**

For any parameter $j$, $\mathord{\text{nablaBasis}}\left(R, n, \kappa, j\right)$ equals $1$.

$$
\begin{gathered}
\forall\, j, \\
\mathord{\text{nablaBasis}}\left(R, n, \kappa, j\right) = 1
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
lemma nablaBasis_eq_one j :
  nablaBasis R n κ j = 1
```

## `schur_eq_one`

**Lemma**

$\mathord{\text{schur}}\left(\kappa, z\right)$ equals $1$.

$$
\mathord{\text{schur}}\left(\kappa, z\right) = 1
$$

**Lean declaration (line 57)**

```lean
lemma schur_eq_one : schur κ z = 1
```

## `Space.weightRep`

> The representation of the rational unitary group U(J)(E) on coordinate vectors of weight (κ,
> e), through its components at the infinite places and `conjWeylRep`.

**Definition**

Given parameter of type $\mathord{\text{Space}}\left(E, n, s\right)$ $V$, define $\mathord{\text{Space.weightRep}}\left(V\right)$ as $\mathord{\text{conjWeylRep}}\left(\kappa, e\right).\mathord{\text{comp}}\left(\mathord{\text{MonoidHom.fst}}\,\ldots.\mathord{\text{comp}}\left(\mathord{\text{V.ratEmbed}}\right)\right)$ with values of type $\mathord{\text{Representation}}\left(\mathbb{C}, U\left(\mathord{\text{V.J}}\right), \mathord{\text{WeylIndex}}\left(n, \kappa\right) \to \mathbb{C}\right)$.

$$
\mathord{\text{Space.weightRep}}\left(V\right) = \mathord{\text{conjWeylRep}}\left(\kappa, e\right).\mathord{\text{comp}}\left(\mathord{\text{MonoidHom.fst}}\,\ldots.\mathord{\text{comp}}\left(\mathord{\text{V.ratEmbed}}\right)\right)
$$

**Lean declaration (line 66)**

```lean
@[simps! -isSimp apply] def Space.weightRep (V : Space E n s) : Representation ℂ (U V.J) (WeylIndex
  n κ → ℂ) := (conjWeylRep κ e).comp ((MonoidHom.fst ..).comp V.ratEmbed)
```

## `AlgForm`

> Algebraic forms of weight (κ, e) on I_n: functions φ on the finite adelic unitary group with
> open right stabiliser and φ(γg) = ρ(γ)φ(g) for rational γ, ρ = `Space.weightRep`.

**Abbreviation**

define $\mathord{\text{AlgForm}}$ as $\mathord{\text{SmoothForm}}\left(\mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{embFin}}, \mathord{\text{weightRep}}\left(\kappa, e, \mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{AlgForm}} = \mathord{\text{SmoothForm}}\left(\mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{embFin}}, \mathord{\text{weightRep}}\left(\kappa, e, \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 72)**

```lean
abbrev AlgForm := SmoothForm (stdSpace E n).embFin (weightRep κ e _)
```

## `algFormRep`

> The representation of the finite adelic unitary group on the space of algebraic forms of
> weight (κ,e), by right translation.

**Abbreviation**

define $\mathord{\text{algFormRep}}$ as $\mathord{\text{smoothFormRep}}\left(\mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{embFin}}, \mathord{\text{weightRep}}\left(\kappa, e, \mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{algFormRep}} = \mathord{\text{smoothFormRep}}\left(\mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{embFin}}, \mathord{\text{weightRep}}\left(\kappa, e, \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 76)**

```lean
abbrev algFormRep := smoothFormRep (stdSpace E n).embFin (weightRep κ e _)
```

## `weylGauge`

> The gauge of ξ at g: the largest p-adic absolute value of a coordinate of g⁻¹·ι(ξ), where
> g⁻¹ acts in weight (κ, e), at τ through its component at the prime induced by x ↦
> ι(Φ_τ(x̄)).

**Definition**

Given parameter of type $\mathord{\text{Gf}}\left(E, n\right)$ $g$, parameter $\xi$, define $\mathord{\text{weylGauge}}\left(g, \xi\right)$ as $\left\lVert \mathord{\text{weylRep}}\left(\kappa, e, \tau \mapsto \mathord{\text{.map}}\left(\mathord{\text{adeleExtension}}\left(\mathord{\text{weightEmbedding}}\left(\mathord{\text{ιₚ}}, \tau\right)\right), g^{-1}.1\right)\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{ιₚ}}\right) \circ \xi \right\rVert$.

$$
\mathord{\text{weylGauge}}\left(g, \xi\right) = \left\lVert \mathord{\text{weylRep}}\left(\kappa, e, \tau \mapsto \mathord{\text{.map}}\left(\mathord{\text{adeleExtension}}\left(\mathord{\text{weightEmbedding}}\left(\mathord{\text{ιₚ}}, \tau\right)\right), g^{-1}.1\right)\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{ιₚ}}\right) \circ \xi \right\rVert
$$

**Lean declaration (line 81)**

```lean
def weylGauge (g : Gf E n) ξ := ‖weylRep κ e (fun τ ↦
  .map (adeleExtension (weightEmbedding ιₚ τ)) g⁻¹.1) *ᵥ ιₚ ∘ ξ‖
```

## `integralAbove`

> The subgroup of finite adelic unitary points whose components at all primes above p are
> integral invertible matrices.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 88)**

```lean
abbrev integralAbove {E : Type} (n : Type) [Field E] [NumberField E] [IsCMField E] [Fintype n]
    (p : ℕ) := localLevel n {w : FinPlace E | ↑p ∈ w.1}
```

## `weylRep_map`

**Lemma**

For any parameter of type $R \mathbin{\text{→+*}} S$ $f$, parameter of type $T \to \mathord{\text{GL}}\left(n, R\right)$ $g$, $\mathord{\text{weylRep}}\left(\kappa, e, \left(\mathord{\text{.map}}\left(f\right) \mathbin{<\!|} g\left(\mathord{\cdot}\right)\right)\right)$ equals $\mathord{\text{weylRep}}\left(\kappa, e, g\right).\mathord{\text{map}}\left(f\right)$.

$$
\begin{gathered}
\forall\, f : R \mathbin{\text{→+*}} S,\; g : T \to \mathord{\text{GL}}\left(n, R\right), \\
\mathord{\text{weylRep}}\left(\kappa, e, \left(\mathord{\text{.map}}\left(f\right) \mathbin{<\!|} g\left(\mathord{\cdot}\right)\right)\right) = \mathord{\text{weylRep}}\left(\kappa, e, g\right).\mathord{\text{map}}\left(f\right)
\end{gathered}
$$

**Lean declaration (line 95)**

```lean
lemma weylRep_map (f : R →+* S) (g : T → GL n R) : weylRep κ e (.map f <| g ·) =
  (weylRep κ e g).map f
```

## `weylRep_entry_mem`

**Lemma**

For any parameter $A$, parameter of type $T \to \mathord{\text{GL}}\left(n, R\right)$ $g$, parameter $i$, $j$, assuming For any parameter $\tau$, $g\left(\tau\right)$ belongs to $\mathord{\text{intGL}}\left(n, A\right)$ (denoted by $h$), $\mathord{\text{weylRep}}\left(\kappa, e, g, i, j\right)$ belongs to $A$.

$$
\begin{gathered}
\forall\, A,\; g : T \to \mathord{\text{GL}}\left(n, R\right),\; h : \forall\, \tau,\quad g\left(\tau\right) \in \mathord{\text{intGL}}\left(n, A\right),\; i, j, \\
\mathord{\text{weylRep}}\left(\kappa, e, g, i, j\right) \in A
\end{gathered}
$$

**Lean declaration (line 99)**

```lean
lemma weylRep_entry_mem A {g : T → GL n R} (h : ∀ τ, g τ ∈ intGL n A) i j :
    weylRep κ e g i j ∈ A
```

## `stdSpace_ratEmbed_apply`

**Lemma**

For any parameter $w$, $\mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{ratEmbed}}\left(\gamma\right).1\left(w\right).1.1$ equals $\mathord{\text{PlaceEmbedding.Φ}}\left(w\right).\mathord{\text{mapMatrix}}\left(\gamma\right)$.

$$
\begin{gathered}
\forall\, w, \\
\mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{ratEmbed}}\left(\gamma\right).1\left(w\right).1.1 = \mathord{\text{PlaceEmbedding.Φ}}\left(w\right).\mathord{\text{mapMatrix}}\left(\gamma\right)
\end{gathered}
$$

**Lean declaration (line 102)**

```lean
lemma stdSpace_ratEmbed_apply w : (((stdSpace E n).ratEmbed γ).1 w).1.1 =
  (PlaceEmbedding.Φ w).mapMatrix γ
```

## `stdSpace_weightRep_apply`

**Lemma**

$\mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{weightRep}}\left(\kappa, e, \gamma, v\right)$ equals $\mathord{\text{weylRep}}\left(\kappa, e, \tau \mapsto \mathord{\text{.map}}\left(\mathord{\text{PlaceEmbedding.Φ}}\left(\tau\right).\mathord{\text{comp}}\left(\mathord{\text{conj}}\right), \gamma\right)\right) \cdot \mathord{\text{ᵥ}}\left(v\right)$.

$$
\mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{weightRep}}\left(\kappa, e, \gamma, v\right) = \mathord{\text{weylRep}}\left(\kappa, e, \tau \mapsto \mathord{\text{.map}}\left(\mathord{\text{PlaceEmbedding.Φ}}\left(\tau\right).\mathord{\text{comp}}\left(\mathord{\text{conj}}\right), \gamma\right)\right) \cdot \mathord{\text{ᵥ}}\left(v\right)
$$

**Lean declaration (line 105)**

```lean
lemma stdSpace_weightRep_apply : (stdSpace E n).weightRep κ e γ v =
  weylRep κ e (fun τ ↦ .map ((PlaceEmbedding.Φ τ).comp conj) γ) *ᵥ v
```

## `gramForm_conjWeylRep`

> The Gram pairing on coordinate vectors of weight κ is invariant under the product of the
> compact groups U(n), acting in weight (κ, e).

**Lemma**

For any parameter of type $T \to \mathord{\text{USign}}\left(1\right)$ $x$, parameter $\xi$, $\eta$, $\mathord{\text{gramForm}}\left(\left(n := n\right), \mathord{\text{conjWeylRep}}\left(\kappa, e, x, \xi\right), \mathord{\text{conjWeylRep}}\left(\kappa, e, x, \eta\right)\right)$ equals $\mathord{\text{gramForm}}\left(\xi, \eta\right)$.

$$
\begin{gathered}
\forall\, x : T \to \mathord{\text{USign}}\left(1\right),\; \xi, \eta, \\
\mathord{\text{gramForm}}\left(\left(n := n\right), \mathord{\text{conjWeylRep}}\left(\kappa, e, x, \xi\right), \mathord{\text{conjWeylRep}}\left(\kappa, e, x, \eta\right)\right) = \mathord{\text{gramForm}}\left(\xi, \eta\right)
\end{gathered}
$$

**Lean declaration (line 111)**

```lean
lemma gramForm_conjWeylRep (x : T → USign 1) ξ η :
  gramForm (n := n) (conjWeylRep κ e x ξ) (conjWeylRep κ e x η) = gramForm
  ξ η
```

## `map_weightRep`

**Lemma**

For any parameter of type $\mathbb{C} \mathbin{\text{→+*}} R$ $\sigma$, parameter $\gamma$, $v$, $\sigma \circ \mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{weightRep}}\left(\kappa, e, \gamma, v\right)$ equals $\mathord{\text{weylRep}}\left(\kappa, e, \tau \mapsto \mathord{\text{.map}}\left(\mathord{\text{σ.comp}}\left(\mathord{\text{PlaceEmbedding.Φ}}\left(\tau\right)\right).\mathord{\text{comp}}\left(\mathord{\text{conj}}\right), \gamma\right)\right) \cdot \mathord{\text{ᵥ}}\left(\sigma\right) \circ v$.

$$
\begin{gathered}
\forall\, \sigma : \mathbb{C} \mathbin{\text{→+*}} R,\; \gamma, v, \\
\sigma \circ \mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{weightRep}}\left(\kappa, e, \gamma, v\right) = \mathord{\text{weylRep}}\left(\kappa, e, \tau \mapsto \mathord{\text{.map}}\left(\mathord{\text{σ.comp}}\left(\mathord{\text{PlaceEmbedding.Φ}}\left(\tau\right)\right).\mathord{\text{comp}}\left(\mathord{\text{conj}}\right), \gamma\right)\right) \cdot \mathord{\text{ᵥ}}\left(\sigma\right) \circ v
\end{gathered}
$$

**Lean declaration (line 117)**

```lean
lemma map_weightRep (σ : ℂ →+* R) γ v : σ ∘ (stdSpace E n).weightRep κ e γ v =
  weylRep κ e (fun τ ↦ .map ((σ.comp (PlaceEmbedding.Φ τ)).comp conj) γ) *ᵥ σ ∘
  v
```

## `gramForm_map_weightRep`

**Lemma**

$\mathord{\text{gramForm}}\left(\sigma \circ \mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{weightRep}}\left(\kappa, e, \gamma, u\right), \sigma \circ \mathord{\text{stdSpace}}\,\ldots.\mathord{\text{weightRep}}\left(\kappa, e, \gamma, v\right)\right)$ equals $\mathord{\text{gramForm}}\left(\sigma \circ u, \sigma \circ v\right)$.

$$
\mathord{\text{gramForm}}\left(\sigma \circ \mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{weightRep}}\left(\kappa, e, \gamma, u\right), \sigma \circ \mathord{\text{stdSpace}}\,\ldots.\mathord{\text{weightRep}}\left(\kappa, e, \gamma, v\right)\right) = \mathord{\text{gramForm}}\left(\sigma \circ u, \sigma \circ v\right)
$$

**Lean declaration (line 121)**

```lean
lemma gramForm_map_weightRep : gramForm (σ ∘ (stdSpace E n).weightRep κ e γ u)
  (σ ∘ (stdSpace ..).weightRep κ e γ v) = gramForm (σ ∘ u)
  (σ ∘ v)
```

## Lean context

```lean
noncomputable section

open Matrix Finset Fintype NumberField Space ComplexConjugate Units

variable {Φ n : Type} [Fintype Φ] [Fintype n] {R : Type} [CommRing R] (κ : Φ → ℕ → ℕ) (e : Φ → ℤ)
  (l : Φ → n → ℤ) {s : n → ℤˣ}

variable {κ} (hκ : ∀ τ, ∀ k ≠ card n, κ τ k = 0) (z : Φ → Matrix n n R)

include hκ

omit hκ

variable {E n : Type} [Field E] [CMType E] [Fintype n]
  (κ : InfinitePlace E → _) (e : NumberField.InfinitePlace E → ℤ) {s : n → _} {p : ℕ} [Fact p.Prime]
  [ι : PadicPlace p]

variable (n) in

variable (n p)

variable {E n : Type} [Field E] [CMType E] [Fintype n] {T R S : Type} [CommRing R] [CommRing S]
  [Fintype T] {κ e : _} (σ : ℂ →+* ℂ) (γ : ↥(U (stdSpace E n).J)) (u : WeylIndex n κ → ℂ)
  (v : WeylIndex n κ → ℂ)
```
