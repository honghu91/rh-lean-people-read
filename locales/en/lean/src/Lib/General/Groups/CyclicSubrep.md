# Mathematical notes on `CyclicSubrep.lean`

Source file `src/Lib/General/Groups/CyclicSubrep.lean`

Declarations identified: 6.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of group theory (textbook or folklore).
> 
> This file: Cyclic subrepresentation of a vector; subrepresentation of smooth vectors.

## `cyclicSpan`

> The subspace V_y spanned by the translates ρ(g)y of the vector y.

**Abbreviation**

Given parameter $y$, define $\mathord{\text{cyclicSpan}}\left(y\right)$ as $\mathord{\text{Submodule.span}}\left(\mathbb{C}, \left(\mathord{\text{.range}}\left(\left(\rho\left(\mathord{\cdot}, y\right)\right)\right)\right)\right)$.

$$
\mathord{\text{cyclicSpan}}\left(y\right) = \mathord{\text{Submodule.span}}\left(\mathbb{C}, \left(\mathord{\text{.range}}\left(\left(\rho\left(\mathord{\cdot}, y\right)\right)\right)\right)\right)
$$

**Lean declaration (line 10)**

```lean
abbrev cyclicSpan y := Submodule.span ℂ (.range (ρ · y))
```

## `self_mem_cyclicSpan`

**Lemma**

For any parameter of type $\mathord{\text{Representation}}\left(\mathbb{C}, G, V\right)$ $\rho$, parameter $y$, $y$ belongs to $\mathord{\text{cyclicSpan}}\left(\rho, y\right)$.

$$
\begin{gathered}
\forall\, \rho : \mathord{\text{Representation}}\left(\mathbb{C}, G, V\right),\; y, \\
y \in \mathord{\text{cyclicSpan}}\left(\rho, y\right)
\end{gathered}
$$

**Lean declaration (line 12)**

```lean
lemma self_mem_cyclicSpan {ρ : Representation ℂ G V} {y} : y ∈ cyclicSpan ρ y
```

## `apply_mem_cyclicSpan`

**Lemma**

For any parameter of type $\mathord{\text{Representation}}\left(\mathbb{C}, G, V\right)$ $\rho$, parameter $y$, parameter $g$, For any parameter $x$, if $x$ belongs to $\mathord{\text{cyclicSpan}}\left(\rho, y\right)$, then $\rho\left(g, x\right)$ belongs to $\mathord{\text{cyclicSpan}}\left(\rho, y\right)$.

$$
\begin{gathered}
\forall\, \rho : \mathord{\text{Representation}}\left(\mathbb{C}, G, V\right),\; y,\; g, \\
\forall\, x, \\
x \in \mathord{\text{cyclicSpan}}\left(\rho, y\right)\;\Longrightarrow \\
\rho\left(g, x\right) \in \mathord{\text{cyclicSpan}}\left(\rho, y\right)
\end{gathered}
$$

**Lean declaration (line 15)**

```lean
lemma apply_mem_cyclicSpan {ρ : Representation ℂ G V} {y} g : ∀ x ∈ cyclicSpan ρ y,
  ρ g x ∈ cyclicSpan ρ y
```

## `compactMean_mem_cyclicSpan`

**Lemma**

For any parameter of type $\mathord{\text{Representation}}\left(\mathbb{C}, G, V\right)$ $\rho$, parameter $y$, parameter of type $\mathord{\text{Subgroup}}\left(G\right)$ $K$, parameter $g$, parameter $x$, assuming an instance of $\mathord{\text{TopologicalSpace}}\left(G\right)$ is available and an instance of $\mathord{\text{IsTopologicalGroup}}\left(G\right)$ is available and an instance of $\mathord{\text{IsSmoothRep}}\left(\rho\right)$ is available and an instance of $\mathord{\text{CompactSpace}}\left(K\right)$ is available and $x$ belongs to $\mathord{\text{cyclicSpan}}\left(\rho, y\right)$ (denoted by $h$), $\mathord{\text{compactMean}}\left(\rho, K, \rho\left(g, x\right)\right)$ belongs to $\mathord{\text{cyclicSpan}}\left(\rho, y\right)$.

$$
\begin{gathered}
\forall\, \rho : \mathord{\text{Representation}}\left(\mathbb{C}, G, V\right),\; y,\; K : \mathord{\text{Subgroup}}\left(G\right),\; \left[\mathord{\text{TopologicalSpace}}\left(G\right)\right],\; \left[\mathord{\text{IsTopologicalGroup}}\left(G\right)\right],\; \left[\mathord{\text{IsSmoothRep}}\left(\rho\right)\right],\; \left[\mathord{\text{CompactSpace}}\left(K\right)\right],\; g,\; x,\; h : x \in \mathord{\text{cyclicSpan}}\left(\rho, y\right), \\
\mathord{\text{compactMean}}\left(\rho, K, \rho\left(g, x\right)\right) \in \mathord{\text{cyclicSpan}}\left(\rho, y\right)
\end{gathered}
$$

**Lean declaration (line 18)**

```lean
lemma compactMean_mem_cyclicSpan {ρ : Representation ℂ G V} {y} {K : Subgroup G} [TopologicalSpace
  G] [IsTopologicalGroup G] [IsSmoothRep ρ] [CompactSpace K] g {x} (h : x ∈ cyclicSpan ρ y) :
  compactMean ρ K (ρ g x) ∈ cyclicSpan ρ y
```

## `smoothVectorRep`

> The subrepresentation of ρ on its smooth vectors, those fixed by all g in some neighbourhood
> of 1.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 25)**

```lean
def smoothVectorRep [TopologicalSpace G] [IsTopologicalGroup G] := ρ.subrepresentation ⟨⟨⟨{x | ∀ᶠ
  g in _, ρ g x = x}, (·.mp <| ·.mono (by grind))⟩, by simp⟩, fun _ _ ↦ (·.mono (by simp_all))⟩
  fun a _ _ ↦ .mono ((continuous_const_mul a⁻¹).mul_const a |>.tendsto 1 (by simpa)) (by simp)
```

## `Instance 1`

**Typeclass instance**

Given an instance of $\mathord{\text{TopologicalSpace}}\left(G\right)$ is available, an instance of $\mathord{\text{IsTopologicalGroup}}\left(G\right)$ is available, provide an instance of $\mathord{\text{IsSmoothRep}}\left(\mathord{\text{smoothVectorRep}}\left(\rho\right)\right)$.

$$
\mathord{\text{IsSmoothRep}}\left(\mathord{\text{smoothVectorRep}}\left(\rho\right)\right)
$$

**Lean declaration (line 29)**

```lean
instance [TopologicalSpace G] [IsTopologicalGroup G] : IsSmoothRep (smoothVectorRep ρ)
```

## Lean context

```lean
variable {G V} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
```
