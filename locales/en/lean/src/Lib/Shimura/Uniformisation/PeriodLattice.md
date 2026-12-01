# Mathematical notes on `PeriodLattice.lean`

Source file `src/Lib/Shimura/Uniformisation/PeriodLattice.lean`

Declarations identified: 12.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
> (known result; see Lib.Shimura.Uniformisation.AppellHumbert).
> 
> This file: Adelic frames give full lattices in (E⊗R)^n; density and compatibility lemmas.

## `ker_frameTorsionClass_one`

**Lemma**

$\mathord{\text{frameTorsionClass}}\left(\left(1 : \mathord{\text{GL}}\left(n, \mathord{\text{𝔸f}}\left(E\right)\right)\right)\right).\mathord{\text{ker}}$ equals $\mathord{\text{.pi}}\left(\top, 1\right)$.

$$
\mathord{\text{frameTorsionClass}}\left(\left(1 : \mathord{\text{GL}}\left(n, \mathord{\text{𝔸f}}\left(E\right)\right)\right)\right).\mathord{\text{ker}} = \mathord{\text{.pi}}\left(\top, 1\right)
$$

**Lean declaration (line 20)**

```lean
lemma ker_frameTorsionClass_one : (frameTorsionClass (1 : GL n (𝔸f E))).ker =
  .pi ⊤ 1
```

## `denseRange_frameCoords`

**Lemma**

$\mathord{\text{DenseRange}}\left(\mathord{\text{frameCoords}}\left(g\right)\right)$ holds.

$$
\mathord{\text{DenseRange}}\left(\mathord{\text{frameCoords}}\left(g\right)\right)
$$

**Lean declaration (line 23)**

```lean
lemma denseRange_frameCoords : DenseRange (frameCoords g)
```

## `frameTorsionClass_surjective`

**Lemma**

$\mathord{\text{Surjective}}\left(\mathord{\text{frameTorsionClass}}\left(g\right)\right)$ holds.

$$
\mathord{\text{Surjective}}\left(\mathord{\text{frameTorsionClass}}\left(g\right)\right)
$$

**Lean declaration (line 26)**

```lean
lemma frameTorsionClass_surjective : Surjective (frameTorsionClass g)
```

## `toRealVectors_injective`

**Lemma**

$\mathord{\text{Injective}}\left(\mathord{@}\mathord{\text{toRealVectors}}\left(E, n, \mathord{\text{\_}}, \mathord{\text{\_}}\right)\right)$ holds.

$$
\mathord{\text{Injective}}\left(\mathord{@}\mathord{\text{toRealVectors}}\left(E, n, \mathord{\text{\_}}, \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 38)**

```lean
lemma toRealVectors_injective : Injective (@toRealVectors E n _ _)
```

## `toRealVectors_smul`

**Lemma**

For any parameter of type $\mathord{\text{𝓞}}\left(E\right)$ $c$, $\mathord{\text{toRealVectors}}\left(c \cdot y\right)$ equals $\mathord{\text{cmEmbedding}}\left(\mathord{\text{c.val}}\right) \cdot \mathord{\text{toRealVectors}}\left(y\right)$.

$$
\begin{gathered}
\forall\, c : \mathord{\text{𝓞}}\left(E\right), \\
\mathord{\text{toRealVectors}}\left(c \cdot y\right) = \mathord{\text{cmEmbedding}}\left(\mathord{\text{c.val}}\right) \cdot \mathord{\text{toRealVectors}}\left(y\right)
\end{gathered}
$$

**Lean declaration (line 42)**

```lean
@[simp] lemma toRealVectors_smul (c : 𝓞 E) : toRealVectors (c • y) =
  cmEmbedding c.val • toRealVectors y
```

## `mem_classLattice`

**Lemma**

For any parameter $x$, $x$ belongs to $\mathord{\text{classLattice}}\left(g, S, Q\right)$ if and only if (There exists parameter $y$ such that $\mathord{\text{frameTorsionClass}}\left(g, y\right)$ belongs to $S$ and $Q\left(\mathord{\text{toRealVectors}}\left(y\right)\right)$ equals $x$).

$$
\begin{gathered}
\forall\, x, \\
x \in \mathord{\text{classLattice}}\left(g, S, Q\right) \iff \left(\exists\, y,\quad \mathord{\text{frameTorsionClass}}\left(g, y\right) \in S \land Q\left(\mathord{\text{toRealVectors}}\left(y\right)\right) = x\right)
\end{gathered}
$$

**Lean declaration (line 45)**

```lean
lemma mem_classLattice {x} : x ∈ classLattice g S Q ↔ ∃ y, frameTorsionClass g y ∈ S ∧
  Q (toRealVectors y) = x
```

## `realVecAction_toRealVectors`

**Lemma**

$\mathord{\text{realVecAction}}\left(A, \mathord{\text{toRealVectors}}\left(y\right)\right)$ equals $\mathord{\text{toRealVectors}}\left(A \cdot \mathord{\text{ᵥ}}\left(y\right)\right)$.

$$
\mathord{\text{realVecAction}}\left(A, \mathord{\text{toRealVectors}}\left(y\right)\right) = \mathord{\text{toRealVectors}}\left(A \cdot \mathord{\text{ᵥ}}\left(y\right)\right)
$$

**Lean declaration (line 48)**

```lean
@[simp↓] lemma realVecAction_toRealVectors : realVecAction A (toRealVectors y) =
  toRealVectors (A *ᵥ y)
```

## `realVecAction_mem_frameLattice`

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 51)**

```lean
lemma realVecAction_mem_frameLattice {P} (h : ∀ i j, (g'⁻¹.1 * A.map (algebraMap ..) * g.1 :) i j ∈ Ô E) : P ∈ frameLattice g →
    realVecAction A P ∈ frameLattice g' | ⟨_, k, e⟩ => e ▸ ⟨_, by simpa using torsionClass_mulVec_eq_zero h k, realVecAction_toRealVectors.symm⟩
```

## `realVecAction_apply`

**Lemma**

For any parameter $w$, $i$, $v$, $\left(\mathord{\text{A.map}}\left(\mathord{\text{cmEmbedding}}\right) \cdot \mathord{\text{ᵥ}}\left(w\right)\right)\left(i, v\right)$ equals $\left(\mathord{\text{A.map}}\left(\Phi\left(v\right)\right) \cdot \mathord{\text{ᵥ}}\left(\left(w\left(\mathord{\cdot}, v\right)\right)\right)\right)\left(i\right)$.

$$
\begin{gathered}
\forall\, w, i, v, \\
\left(\mathord{\text{A.map}}\left(\mathord{\text{cmEmbedding}}\right) \cdot \mathord{\text{ᵥ}}\left(w\right)\right)\left(i, v\right) = \left(\mathord{\text{A.map}}\left(\Phi\left(v\right)\right) \cdot \mathord{\text{ᵥ}}\left(\left(w\left(\mathord{\cdot}, v\right)\right)\right)\right)\left(i\right)
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
@[simp] lemma realVecAction_apply w i v : (A.map cmEmbedding *ᵥ w) i v =
  (A.map (Φ v) *ᵥ (w · v)) i
```

## `denseRange_toRealVectors`

**Lemma**

$\mathord{\text{DenseRange}}\left(\mathord{@}\mathord{\text{toRealVectors}}\left(E, n, \mathord{\text{\_}}, \mathord{\text{\_}}\right)\right)$ holds.

$$
\mathord{\text{DenseRange}}\left(\mathord{@}\mathord{\text{toRealVectors}}\left(E, n, \mathord{\text{\_}}, \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 58)**

```lean
lemma denseRange_toRealVectors : DenseRange (@toRealVectors E n _ _)
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{DiscreteTopology}}\left(\mathord{\text{classLattice}}\left(g, \bot, Q\right)\right)$.

$$
\mathord{\text{DiscreteTopology}}\left(\mathord{\text{classLattice}}\left(g, \bot, Q\right)\right)
$$

**Lean declaration (line 61)**

```lean
instance : DiscreteTopology (classLattice g ⊥ Q)
```

## `Instance 2`

**Typeclass instance**

Given an instance of $\mathord{\text{DiscreteTopology}}\left(\mathord{\text{classLattice}}\left(g, S, Q\right)\right)$ is available, provide an instance of $\mathord{\text{IsZLattice}}\left(\mathbb{R}, \mathord{\text{classLattice}}\left(g, S, Q\right)\right)$.

$$
\mathord{\text{IsZLattice}}\left(\mathbb{R}, \mathord{\text{classLattice}}\left(g, S, Q\right)\right)
$$

**Lean declaration (line 68)**

```lean
instance [DiscreteTopology (classLattice g S Q)] : IsZLattice ℝ (classLattice g S Q)
```

## Lean context

```lean
open NumberField Matrix Function Submodule Set

section

variable {E n : Type} [Field E] [NumberField E] [Fintype n] {g g' : GL n (𝔸f E)} {V : Type}
  {S : AddSubgroup (AdelicTorsion E n)} {A : Matrix n n E} {y : n → E} [FinComplexSpace V]
  {Q : RealVectors E n ≃L[ℝ] V}

attribute [local simp] frameTorsionClass frameCoords LinearMap.compLeft comp_def RingHom.map_mulVec

end

attribute [local simp] frameTorsionClass frameCoords LinearMap.compLeft comp_def RingHom.map_mulVec

variable {E n : Type} [Field E] [CMType E] [Fintype n] {g g' : GL n (𝔸f E)} {V : Type}
  {S : AddSubgroup (AdelicTorsion E n)} {A : Matrix n n E} {y : n → E} [FinComplexSpace V]
  {Q : RealVectors E n ≃L[ℝ] V}

omit [Fintype n] in

omit [Fintype n] in

omit [Fintype n] in
```
