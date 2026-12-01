# Mathematical notes on `FloorGroups.lean`

Source file `src/Lib/DiscreteSeries/Bruhat/FloorGroups.lean`

Declarations identified: 57.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> Part of: Isotropic flags in unitary groups: Heisenberg radicals, big Bruhat cell, Haar measure
> (known result; see Lib.DiscreteSeries.Bruhat.ComplexPlace).
> 
> This file: Flag stabilisers, unipotent radicals, Levi factors and Weyl-torus elements of a unitary
> group.

## `floorOf`

> The floor of a basis index: a for e_{a+1} and e*_{a+1}, ϱ for z, and ϱ+1 for the basis
> vectors of X₀.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 17)**

```lean
def floorOf : 𝔰.BesselIndex → ℕ | inl a | eStar a => a | inr (inl (inl _)) => 𝔰.n | _ => 𝔰.ϱ
```

## `oppositeIndex`

> The involution of the basis indices that exchanges e_a and e*_a and fixes the indices of the
> middle block.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 21)**

```lean
def oppositeIndex : 𝔰.BesselIndex → 𝔰.BesselIndex | inl a => eStar a | eStar a => inl a | i => i
```

## `orbitPoint`

> For b ≤ ϱ and an isometry g, the vector g⁻¹f_{b+1}, where f = (e₁, …, e_ϱ, z) is the frame.

**Definition**

Given parameter $b$, parameter of type $\mathord{\text{T.G}}$ $g$, define $\mathord{\text{orbitPoint}}\left(b, g\right)$ as $g^{-1}.1.1 \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{Pi.single}}, \mathord{\text{𝔰.besselFrame}}\left(b\right), 1\right)$.

$$
\mathord{\text{orbitPoint}}\left(b, g\right) = g^{-1}.1.1 \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{Pi.single}}, \mathord{\text{𝔰.besselFrame}}\left(b\right), 1\right)
$$

**Lean declaration (line 27)**

```lean
def orbitPoint b (g : T.G) := g⁻¹.1.1 *ᵥ Pi.single (𝔰.besselFrame b) 1
```

## `floorOf_level_cases`

**Lemma**

For any parameter of type $\mathord{\text{𝔰.BesselIndex}}$ $i$, (($\mathord{\text{floorOf}}\left(i\right)$ equals $\mathord{\text{level}}\left(i\right)$ or $\mathord{\text{level}}\left(i\right) + \mathord{\text{floorOf}}\left(i\right)$ equals $2 \cdot \mathord{\text{𝔰.ϱ}}$) and $\mathord{\text{floorOf}}\left(i\right)$ is less than $\mathord{\text{𝔰.ϱ}}$) or ($\mathord{\text{level}}\left(i\right)$ equals $\mathord{\text{𝔰.ϱ}}$ and ($\mathord{\text{𝔰.ϱ}}$ is less than or equal to $\mathord{\text{floorOf}}\left(i\right)$ and $\mathord{\text{floorOf}}\left(i\right)$ is less than or equal to $\mathord{\text{𝔰.n}}$)).

$$
\begin{gathered}
\forall\, i : \mathord{\text{𝔰.BesselIndex}}, \\
\left(\mathord{\text{floorOf}}\left(i\right) = \mathord{\text{level}}\left(i\right) \lor \mathord{\text{level}}\left(i\right) + \mathord{\text{floorOf}}\left(i\right) = 2 \cdot \mathord{\text{𝔰.ϱ}}\right) \land \mathord{\text{floorOf}}\left(i\right) < \mathord{\text{𝔰.ϱ}} \lor \mathord{\text{level}}\left(i\right) = \mathord{\text{𝔰.ϱ}} \land \mathord{\text{𝔰.ϱ}} \le \mathord{\text{floorOf}}\left(i\right) \land \mathord{\text{floorOf}}\left(i\right) \le \mathord{\text{𝔰.n}}
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
@[grind .] lemma floorOf_level_cases : ∀ i : 𝔰.BesselIndex, (floorOf i = level i ∨
  level i + floorOf i = 2 * 𝔰.ϱ) ∧ floorOf i < 𝔰.ϱ ∨
  level i = 𝔰.ϱ ∧ 𝔰.ϱ ≤ floorOf i ∧ floorOf i ≤ 𝔰.n
```

## `oppositeIndex_spec`

**Lemma**

For any parameter of type $\mathord{\text{𝔰.BesselIndex}}$ $i$, $\mathord{\text{oppositeIndex}}\left(\mathord{\text{oppositeIndex}}\left(i\right)\right)$ equals $i$ and ($\mathord{\text{floorOf}}\left(\mathord{\text{oppositeIndex}}\left(i\right)\right)$ equals $\mathord{\text{floorOf}}\left(i\right)$ and $\mathord{\text{level}}\left(\mathord{\text{oppositeIndex}}\left(i\right)\right) + \mathord{\text{level}}\left(i\right)$ equals $2 \cdot \mathord{\text{𝔰.ϱ}}$).

$$
\begin{gathered}
\forall\, i : \mathord{\text{𝔰.BesselIndex}}, \\
\mathord{\text{oppositeIndex}}\left(\mathord{\text{oppositeIndex}}\left(i\right)\right) = i \land \mathord{\text{floorOf}}\left(\mathord{\text{oppositeIndex}}\left(i\right)\right) = \mathord{\text{floorOf}}\left(i\right) \land \mathord{\text{level}}\left(\mathord{\text{oppositeIndex}}\left(i\right)\right) + \mathord{\text{level}}\left(i\right) = 2 \cdot \mathord{\text{𝔰.ϱ}}
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma oppositeIndex_spec : ∀ i : 𝔰.BesselIndex, oppositeIndex (oppositeIndex i) = i ∧
  floorOf (oppositeIndex i) = floorOf i ∧ level (oppositeIndex i) + level i = 2 * 𝔰.ϱ
```

## `splitGram_eq_ite_oppositeIndex`

**Lemma**

For any parameter $i$, $j$, if ($\mathord{\text{floorOf}}\left(i\right)$ is less than $\mathord{\text{𝔰.ϱ}}$ or $\mathord{\text{floorOf}}\left(j\right)$ is less than $\mathord{\text{𝔰.ϱ}}$), then $\mathord{\text{T.splitGram}}\left(i, j\right)$ equals $\mathord{\text{ite}}\left(\mathord{\text{oppositeIndex}}\left(i\right) = j, 1, 0\right)$.

$$
\begin{gathered}
\forall\, i, j, \\
\mathord{\text{floorOf}}\left(i\right) < \mathord{\text{𝔰.ϱ}} \lor \mathord{\text{floorOf}}\left(j\right) < \mathord{\text{𝔰.ϱ}}\;\Longrightarrow \\
\mathord{\text{T.splitGram}}\left(i, j\right) = \mathord{\text{ite}}\left(\mathord{\text{oppositeIndex}}\left(i\right) = j, 1, 0\right)
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
@[simp] lemma splitGram_eq_ite_oppositeIndex : ∀ i j, floorOf i < 𝔰.ϱ ∨ floorOf j < 𝔰.ϱ →
  T.splitGram i j = ite (oppositeIndex i = j) 1 0
```

## `weylOn`

> The isometry e ↦ ce*, e* ↦ e/c̄, c = p(a), on the hyperbolic pair of each floor a < ϱ
> satisfying P with p(a) a unit; it fixes the other basis vectors.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 45)**

```lean
def weylOn (P : ℕ → Prop) (p : ℕ → A) :
  T.G := let M (p : ℕ → A) := of fun i j ↦ let s := P (floorOf j) ∧ floorOf j < 𝔰.ϱ ∧ IsUnit (p
      (floorOf j)); ite (i = ite s (oppositeIndex j) j) (ite s (ite (level j <
      𝔰.ϱ) (p (floorOf j)) (star (p (floorOf j)))⁻¹ʳ) 1) 0; by use ⟨M p,
    M (star p), ?_, ?_⟩ <;> ext <;> simp [M, mul_apply, apply_ite star,
    inverse_star] <;> grind [splitGram_eq_ite_oppositeIndex, oppositeIndex_spec, inverse_mul_cancel]
```

## `weylElem`

> The Weyl element w_p of length l: e_a ↦ p_a e*_a and e*_a ↦ e_a/p̄_a on the first l
> hyperbolic pairs, fixing the other basis vectors.

**Definition**

Given parameter of type $\mathbb{N} \to \mathord{\text{Aˣ}}$ $p$, define $\mathord{\text{weylElem}}\left(p\right)$ as $\mathord{\text{weylOn}}\left(\left(\mathord{\cdot} < l\right), \left(p\left(\mathord{\cdot}\right)\right)\right)$ with values of type $\mathord{\text{T.G}}$.

$$
\mathord{\text{weylElem}}\left(p\right) = \mathord{\text{weylOn}}\left(\left(\mathord{\cdot} < l\right), \left(p\left(\mathord{\cdot}\right)\right)\right)
$$

**Lean declaration (line 54)**

```lean
def weylElem (p : ℕ → Aˣ) : T.G := weylOn (· < l) (p ·)
```

## `floorWeyl`

> The Weyl element w_l(c): e_{l+1} ↦ ce*_{l+1}, e*_{l+1} ↦ e_{l+1}/c̄, fixing the other basis
> vectors; it is 1 if l ≥ ϱ or c is not a unit.

**Definition**

Given parameter $c$, define $\mathord{\text{floorWeyl}}\left(c\right)$ as $\left(\left(\mathord{\text{weylOn}}\left(\left(\mathord{\cdot} = l\right), \mathord{\text{\_}} \mapsto c\right) : \mathord{\text{T.G}}\right)\right)$.

$$
\mathord{\text{floorWeyl}}\left(c\right) = \left(\left(\mathord{\text{weylOn}}\left(\left(\mathord{\cdot} = l\right), \mathord{\text{\_}} \mapsto c\right) : \mathord{\text{T.G}}\right)\right)
$$

**Lean declaration (line 58)**

```lean
def floorWeyl c := (weylOn (· = l) fun _ ↦ c : T.G)
```

## `inverse_star_unit`

**Lemma**

For any parameter of type $\mathord{\text{Aˣ}}$ $u$, $\mathord{\text{star}}\left(\uparrow u\right)^{-1}\left(\mathord{\text{ʳ}}\right)$ equals $\mathord{\text{star}}\left(u^{-1}.1\right)$.

$$
\begin{gathered}
\forall\, u : \mathord{\text{Aˣ}}, \\
\mathord{\text{star}}\left(\uparrow u\right)^{-1}\left(\mathord{\text{ʳ}}\right) = \mathord{\text{star}}\left(u^{-1}.1\right)
\end{gathered}
$$

**Lean declaration (line 60)**

```lean
@[simp ↓] lemma inverse_star_unit (u : Aˣ) : (star ↑u)⁻¹ʳ = star u⁻¹.1
```

## `Shape.Form.GT`

> The subgroup H_l of the unitary group fixing e_a and e*_a for a ≤ l; also z if l > ϱ, and
> every basis vector if l > ϱ + 1.

**Definition**

define $\mathord{\text{Shape.Form.GT}}$ as $\mathord{\text{agreeWithOneOn}}\left(\mathord{\text{\_}}, j \mapsto \mathord{\text{floorOf}}\left(j\right) < l, A\right).\mathord{\text{subgroupOf}}\left(\mathord{\text{T.G}}\right)$.

$$
\mathord{\text{Shape.Form.GT}} = \mathord{\text{agreeWithOneOn}}\left(\mathord{\text{\_}}, j \mapsto \mathord{\text{floorOf}}\left(j\right) < l, A\right).\mathord{\text{subgroupOf}}\left(\mathord{\text{T.G}}\right)
$$

**Lean declaration (line 66)**

```lean
def Shape.Form.GT := (agreeWithOneOn (fun _ j ↦ floorOf j < l) A).subgroupOf T.G
```

## `Shape.Form.unipotentBelow`

> The subgroup 𝒩_{<l} of the unitary group: block upper triangular with identity diagonal
> blocks for e₁, …, e_l, V_l, e*_l, …, e*₁; for l ≥ ϱ it is 𝖴.

**Definition**

define $\mathord{\text{Shape.Form.unipotentBelow}}$ as $\mathord{\text{unitriangular}}\left(i \mapsto \mathord{\text{ite}}\left(\mathord{\text{floorOf}}\left(i\right) < l, \mathord{\text{level}}\left(i\right), \mathord{\text{𝔰.ϱ}}\right), A\right).\mathord{\text{subgroupOf}}\left(\mathord{\text{T.G}}\right)$.

$$
\mathord{\text{Shape.Form.unipotentBelow}} = \mathord{\text{unitriangular}}\left(i \mapsto \mathord{\text{ite}}\left(\mathord{\text{floorOf}}\left(i\right) < l, \mathord{\text{level}}\left(i\right), \mathord{\text{𝔰.ϱ}}\right), A\right).\mathord{\text{subgroupOf}}\left(\mathord{\text{T.G}}\right)
$$

**Lean declaration (line 70)**

```lean
def Shape.Form.unipotentBelow :=
  (unitriangular (fun i ↦ ite (floorOf i < l) (level i) 𝔰.ϱ) A).subgroupOf T.G
```

## `floorUnipotent`

> The group 𝒩_l = H_l ∩ 𝒩_{<l+1}, where H_l = U(V_l).

**Definition**

define $\mathord{\text{floorUnipotent}}$ as $\mathord{\text{T.GT}}\left(l\right) \sqcap \mathord{\text{T.unipotentBelow}}\left(l + 1\right)$.

$$
\mathord{\text{floorUnipotent}} = \mathord{\text{T.GT}}\left(l\right) \sqcap \mathord{\text{T.unipotentBelow}}\left(l + 1\right)
$$

**Lean declaration (line 74)**

```lean
def floorUnipotent := T.GT l ⊓ T.unipotentBelow (l + 1)
```

## `Shape.Form.unitriGroup`

> The subgroup Q_l of the unitary group: for l ≤ ϱ + 1, elements unitriangular on the first l
> vectors of the frame (e₁, …, e_ϱ, z); otherwise 𝖴.

**Definition**

define $\mathord{\text{Shape.Form.unitriGroup}}$ as $\mathord{\text{agreeWithOneOn}}\left(i, j \mapsto \mathord{\text{level}}\left(j\right) \le \mathord{\text{level}}\left(i\right) \land \left(\mathord{\text{floorOf}}\left(j\right) \sqcup \mathord{\text{level}}\left(j\right) < l \lor \mathord{\text{𝔰.n}} < l\right), A\right).\mathord{\text{subgroupOf}}\left(\mathord{\text{T.G}}\right)$.

$$
\mathord{\text{Shape.Form.unitriGroup}} = \mathord{\text{agreeWithOneOn}}\left(i, j \mapsto \mathord{\text{level}}\left(j\right) \le \mathord{\text{level}}\left(i\right) \land \left(\mathord{\text{floorOf}}\left(j\right) \sqcup \mathord{\text{level}}\left(j\right) < l \lor \mathord{\text{𝔰.n}} < l\right), A\right).\mathord{\text{subgroupOf}}\left(\mathord{\text{T.G}}\right)
$$

**Lean declaration (line 78)**

```lean
def Shape.Form.unitriGroup := (agreeWithOneOn (fun i j ↦ level j ≤ level i ∧
  (floorOf j ⊔ level j < l ∨ 𝔰.n < l)) A).subgroupOf T.G
```

## `mem_floorGroup`

**Lemma**

$g$ belongs to $\mathord{\text{GT}}\left(l\right)$ if and only if (For any parameter $i$, $j$, if $\mathord{\text{floorOf}}\left(j\right)$ is less than $l$, then $\mathord{\text{g.1}}\left(i, j\right)$ equals $\left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(i, j\right)$).

$$
g \in \mathord{\text{GT}}\left(l\right) \iff \left(\forall\, i, j,\quad \mathord{\text{floorOf}}\left(j\right) < l \Longrightarrow \mathord{\text{g.1}}\left(i, j\right) = \left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(i, j\right)\right)
$$

**Lean declaration (line 86)**

```lean
lemma mem_floorGroup : g ∈ GT l ↔ ∀ i j, floorOf j < l → g.1 i j = (1 : Matrix ..) i j
```

## `floorGroup_apply`

**Lemma**

For any parameter $i$, $j$, assuming $g$ belongs to $\mathord{\text{GT}}\left(l\right)$ (denoted by $h$) and ($\mathord{\text{floorOf}}\left(i\right)$ is less than $l$ and $\mathord{\text{floorOf}}\left(i\right)$ is less than $\mathord{\text{𝔰.ϱ}}$) or $\mathord{\text{floorOf}}\left(j\right)$ is less than $l$ (denoted by $e$), $\mathord{\text{g.1}}\left(i, j\right)$ equals $\left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(i, j\right)$.

$$
\begin{gathered}
\forall\, h : g \in \mathord{\text{GT}}\left(l\right),\; i, j,\; e : \mathord{\text{floorOf}}\left(i\right) < l \land \mathord{\text{floorOf}}\left(i\right) < \mathord{\text{𝔰.ϱ}} \lor \mathord{\text{floorOf}}\left(j\right) < l, \\
\mathord{\text{g.1}}\left(i, j\right) = \left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(i, j\right)
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
lemma floorGroup_apply (h : g ∈ GT l) i j (e : floorOf i < l ∧ floorOf i < 𝔰.ϱ ∨ floorOf j < l) :
  g.1 i j = (1 : Matrix ..)
  i j
```

## `mem_unipotentBelow`

**Lemma**

$g$ belongs to $\mathord{\text{unipotentBelow}}\left(l\right)$ if and only if (For any parameter $i$, $j$, if $\mathord{\text{ite}}\left(\mathord{\text{floorOf}}\left(j\right) < l, \mathord{\text{level}}\left(j\right), \mathord{\text{𝔰.ϱ}}\right)$ is less than or equal to $\mathord{\text{ite}}\left(\mathord{\text{floorOf}}\left(i\right) < l, \mathord{\text{level}}\left(i\right), \mathord{\text{𝔰.ϱ}}\right)$, then $\mathord{\text{g.1}}\left(i, j\right)$ equals $\left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(i, j\right)$).

$$
g \in \mathord{\text{unipotentBelow}}\left(l\right) \iff \left(\forall\, i, j,\quad \mathord{\text{ite}}\left(\mathord{\text{floorOf}}\left(j\right) < l, \mathord{\text{level}}\left(j\right), \mathord{\text{𝔰.ϱ}}\right) \le \mathord{\text{ite}}\left(\mathord{\text{floorOf}}\left(i\right) < l, \mathord{\text{level}}\left(i\right), \mathord{\text{𝔰.ϱ}}\right) \Longrightarrow \mathord{\text{g.1}}\left(i, j\right) = \left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(i, j\right)\right)
$$

**Lean declaration (line 93)**

```lean
lemma mem_unipotentBelow : g ∈ unipotentBelow l ↔ ∀ i j, ite (floorOf j < l) (level j) 𝔰.ϱ ≤
  ite (floorOf i < l) (level i) 𝔰.ϱ → g.1 i j = (1 : Matrix ..) i j
```

## `mem_unitriGroup`

**Lemma**

$g$ belongs to $\mathord{\text{unitriGroup}}\left(l\right)$ if and only if (For any parameter $i$, $j$, if $\mathord{\text{level}}\left(j\right)$ is less than or equal to $\mathord{\text{level}}\left(i\right)$ and ($\mathord{\text{floorOf}}\left(j\right) \sqcup \mathord{\text{level}}\left(j\right)$ is less than $l$ or $\mathord{\text{𝔰.n}}$ is less than $l$), then $\mathord{\text{g.1}}\left(i, j\right)$ equals $\left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(i, j\right)$).

$$
g \in \mathord{\text{unitriGroup}}\left(l\right) \iff \left(\forall\, i, j,\quad \mathord{\text{level}}\left(j\right) \le \mathord{\text{level}}\left(i\right) \Longrightarrow \mathord{\text{floorOf}}\left(j\right) \sqcup \mathord{\text{level}}\left(j\right) < l \lor \mathord{\text{𝔰.n}} < l \Longrightarrow \mathord{\text{g.1}}\left(i, j\right) = \left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(i, j\right)\right)
$$

**Lean declaration (line 96)**

```lean
lemma mem_unitriGroup : g ∈ unitriGroup l ↔ ∀ i j, level j ≤ level i → floorOf j ⊔ level j < l ∨
  𝔰.n < l → g.1 i j = (1 : Matrix ..) i j
```

## `floorOf_besselFrame`

**Lemma**

$\mathord{\text{floorOf}}\left(\mathord{\text{𝔰.besselFrame}}\left(b\right)\right)$ equals $b$.

$$
\mathord{\text{floorOf}}\left(\mathord{\text{𝔰.besselFrame}}\left(b\right)\right) = b
$$

**Lean declaration (line 99)**

```lean
lemma floorOf_besselFrame : floorOf (𝔰.besselFrame b) = b
```

## `orbitPoint_eq_iff`

**Lemma**

$\mathord{\text{orbitPoint}}\left(b, g\right)$ equals $e$ if and only if $g \cdot \mathord{\text{ᵥ}}\left(e\right)$ equals $\mathord{\text{Pi.single}}\left(\mathord{\text{𝔰.besselFrame}}\left(b\right), 1\right)$.

$$
\mathord{\text{orbitPoint}}\left(b, g\right) = e \iff g \cdot \mathord{\text{ᵥ}}\left(e\right) = \mathord{\text{Pi.single}}\left(\mathord{\text{𝔰.besselFrame}}\left(b\right), 1\right)
$$

**Lean declaration (line 107)**

```lean
lemma orbitPoint_eq_iff : orbitPoint b g = e ↔ g *ᵥ e = Pi.single (𝔰.besselFrame b) 1
```

## `mem_unitriGroup_succ_iff`

**Lemma**

assuming $s$ belongs to $\mathord{\text{GT}}\left(b\right)$ (denoted by $h$), $s$ belongs to $\mathord{\text{unitriGroup}}\left(b + 1\right)$ if and only if $\mathord{\text{orbitPoint}}\left(b, s\right)$ equals $\mathord{\text{Pi.single}}\left(\mathord{\text{𝔰.besselFrame}}\left(b\right), 1\right)$.

$$
\begin{gathered}
\forall\, h : s \in \mathord{\text{GT}}\left(b\right), \\
s \in \mathord{\text{unitriGroup}}\left(b + 1\right) \iff \mathord{\text{orbitPoint}}\left(b, s\right) = \mathord{\text{Pi.single}}\left(\mathord{\text{𝔰.besselFrame}}\left(b\right), 1\right)
\end{gathered}
$$

**Lean declaration (line 110)**

```lean
lemma mem_unitriGroup_succ_iff (h : s ∈ GT b) : s ∈ unitriGroup (b + 1) ↔ orbitPoint b s = Pi.single
  (𝔰.besselFrame b) 1
```

## `inv_mul_mem_of_orbitPoint_eq`

**Lemma**

assuming $\sigma$ belongs to $\mathord{\text{GT}}\left(b\right)$ (denoted by $h$) and $\tau$ belongs to $\mathord{\text{GT}}\left(b\right)$ (denoted by $k$) and $\mathord{\text{orbitPoint}}\left(b, \sigma^{-1}\right)$ equals $\mathord{\text{orbitPoint}}\left(b, \tau^{-1}\right)$ (denoted by $e$), $\sigma^{-1} \cdot \tau$ belongs to $\mathord{\text{unitriGroup}}\left(b + 1\right) \sqcap \mathord{\text{GT}}\left(b\right)$.

$$
\begin{gathered}
\forall\, h : \sigma \in \mathord{\text{GT}}\left(b\right),\; k : \tau \in \mathord{\text{GT}}\left(b\right),\; e : \mathord{\text{orbitPoint}}\left(b, \sigma^{-1}\right) = \mathord{\text{orbitPoint}}\left(b, \tau^{-1}\right), \\
\sigma^{-1} \cdot \tau \in \mathord{\text{unitriGroup}}\left(b + 1\right) \sqcap \mathord{\text{GT}}\left(b\right)
\end{gathered}
$$

**Lean declaration (line 114)**

```lean
lemma inv_mul_mem_of_orbitPoint_eq (h : σ ∈ GT b) (k : τ ∈ GT b) (e : orbitPoint b σ⁻¹ =
  orbitPoint b τ⁻¹) : σ⁻¹ * τ ∈ unitriGroup (b + 1) ⊓ GT
  b
```

## `mem_unitriGroup_of_mem_besselU`

**Lemma**

if $g$ belongs to $\mathord{\text{besselU}}$, then $g$ belongs to $\mathord{\text{unitriGroup}}\left(l\right)$.

$$
\begin{gathered}
g \in \mathord{\text{besselU}}\;\Longrightarrow \\
g \in \mathord{\text{unitriGroup}}\left(l\right)
\end{gathered}
$$

**Lean declaration (line 118)**

```lean
@[simp] lemma mem_unitriGroup_of_mem_besselU : g ∈ besselU → g ∈ unitriGroup l
```

## `unipotentBelow_eq_besselU`

> For l ≥ ϱ, the block unitriangular group 𝒩_{<l} (`unipotentBelow`) equals the Bessel
> unipotent group 𝖴.

**Lemma**

assuming $\mathord{\text{𝔰.ϱ}}$ is less than or equal to $l$ (denoted by $h$), $\mathord{\text{unipotentBelow}}\left(l\right)$ equals $\mathord{\text{T.besselU}}$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{𝔰.ϱ}} \le l, \\
\mathord{\text{unipotentBelow}}\left(l\right) = \mathord{\text{T.besselU}}
\end{gathered}
$$

**Lean declaration (line 122)**

```lean
lemma unipotentBelow_eq_besselU (h : 𝔰.ϱ ≤ l) : unipotentBelow l = T.besselU
```

## `unipotentBelow_le_besselU`

**Lemma**

$\mathord{\text{unipotentBelow}}\left(l\right)$ is less than or equal to $\mathord{\text{T.besselU}}$.

$$
\mathord{\text{unipotentBelow}}\left(l\right) \le \mathord{\text{T.besselU}}
$$

**Lean declaration (line 124)**

```lean
lemma unipotentBelow_le_besselU : unipotentBelow l ≤ T.besselU
```

## `unipotentBelow_le_unitriGroup`

**Lemma**

$\mathord{\text{T.unipotentBelow}}\left(j\right)$ is less than or equal to $\mathord{\text{unitriGroup}}\left(l\right)$.

$$
\mathord{\text{T.unipotentBelow}}\left(j\right) \le \mathord{\text{unitriGroup}}\left(l\right)
$$

**Lean declaration (line 126)**

```lean
lemma unipotentBelow_le_unitriGroup : T.unipotentBelow j ≤ unitriGroup l
```

## `unitriGroup_anti`

**Lemma**

$\mathord{\text{Antitone}}\left(\mathord{\text{T.unitriGroup}}\right)$ holds.

$$
\mathord{\text{Antitone}}\left(\mathord{\text{T.unitriGroup}}\right)
$$

**Lean declaration (line 128)**

```lean
lemma unitriGroup_anti : Antitone T.unitriGroup
```

## `floorGroup_anti`

**Lemma**

$\mathord{\text{Antitone}}\left(\mathord{\text{T.GT}}\right)$ holds.

$$
\mathord{\text{Antitone}}\left(\mathord{\text{T.GT}}\right)
$$

**Lean declaration (line 130)**

```lean
lemma floorGroup_anti : Antitone T.GT
```

## `floorGroup_zero`

**Lemma**

$\mathord{\text{T.GT}}\left(0\right)$ equals $\top$.

$$
\mathord{\text{T.GT}}\left(0\right) = \top
$$

**Lean declaration (line 132)**

```lean
@[simp] lemma floorGroup_zero : T.GT 0 = ⊤
```

## `floorGroup_eq_bot`

**Lemma**

assuming $\mathord{\text{𝔰.ϱ}} + 2$ is less than or equal to $l$ (denoted by $h$), $\mathord{\text{T.GT}}\left(l\right)$ equals $\bot$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{𝔰.ϱ}} + 2 \le l, \\
\mathord{\text{T.GT}}\left(l\right) = \bot
\end{gathered}
$$

**Lean declaration (line 134)**

```lean
lemma floorGroup_eq_bot (h : 𝔰.ϱ + 2 ≤ l) : T.GT l = ⊥
```

## `unitriGroup_top_eq_besselU`

> The top group Q_{ϱ+2} equals the Bessel unipotent group 𝖴.

**Lemma**

$\mathord{\text{unitriGroup}}\left(\mathord{\text{𝔰.ϱ}} + 2\right)$ equals $\mathord{\text{T.besselU}}$.

$$
\mathord{\text{unitriGroup}}\left(\mathord{\text{𝔰.ϱ}} + 2\right) = \mathord{\text{T.besselU}}
$$

**Lean declaration (line 138)**

```lean
@[simp] lemma unitriGroup_top_eq_besselU : unitriGroup (𝔰.ϱ + 2) = T.besselU
```

## `unitriGroup_inf_floorGroup_last`

**Lemma**

$\mathord{\text{unitriGroup}}\left(\mathord{\text{𝔰.top}} + 1\right) \sqcap \mathord{\text{GT}}\left(\mathord{\text{𝔰.top}}\right)$ equals $\mathord{\text{T.GT}}\left(\mathord{\text{𝔰.n}}\right)$.

$$
\mathord{\text{unitriGroup}}\left(\mathord{\text{𝔰.top}} + 1\right) \sqcap \mathord{\text{GT}}\left(\mathord{\text{𝔰.top}}\right) = \mathord{\text{T.GT}}\left(\mathord{\text{𝔰.n}}\right)
$$

**Lean declaration (line 140)**

```lean
lemma unitriGroup_inf_floorGroup_last : unitriGroup (𝔰.top + 1) ⊓ GT 𝔰.top =
  T.GT 𝔰.n
```

## `mem_unitriGroup_of_mem_floorGroup`

**Lemma**

if $g$ belongs to $\mathord{\text{GT}}\left(l\right)$, then $g$ belongs to $\mathord{\text{unitriGroup}}\left(l\right)$.

$$
\begin{gathered}
g \in \mathord{\text{GT}}\left(l\right)\;\Longrightarrow \\
g \in \mathord{\text{unitriGroup}}\left(l\right)
\end{gathered}
$$

**Lean declaration (line 143)**

```lean
@[simp] lemma mem_unitriGroup_of_mem_floorGroup : g ∈ GT l → g ∈ unitriGroup l
```

## `eq_one_of_mem_floorGroup_inf`

**Lemma**

assuming $g$ belongs to $\mathord{\text{GT}}\left(l\right) \sqcap \mathord{\text{unipotentBelow}}\left(j\right)$ (denoted by $k$) and $j$ is less than or equal to $l$ or $\mathord{\text{𝔰.ϱ}}$ is less than or equal to $l$ (denoted by $h$), $g$ equals $1$.

$$
\begin{gathered}
\forall\, k : g \in \mathord{\text{GT}}\left(l\right) \sqcap \mathord{\text{unipotentBelow}}\left(j\right),\; h : j \le l \lor \mathord{\text{𝔰.ϱ}} \le l, \\
g = 1
\end{gathered}
$$

**Lean declaration (line 145)**

```lean
lemma eq_one_of_mem_floorGroup_inf (k : g ∈ GT l ⊓ unipotentBelow j) (h : j ≤ l ∨ 𝔰.ϱ ≤ l) :
  g = 1
```

## `floorUnipotent_superdiag_eq_zero`

**Lemma**

For any parameter of type $\mathord{\text{Fin}}\left(\mathord{\text{\_}}\right)$ $a$, if $s$ belongs to $\mathord{\text{floorUnipotent}}\left(l\right)$ and $l$ does not equal $a$, then $\mathord{\text{s.1}}\left(\mathord{\text{𝔰.besselFrame}}\left(\mathord{\text{a.castSucc}}\right), \mathord{\text{𝔰.besselFrame}}\left(\mathord{\text{a.succ}}\right)\right)$ equals $0$.

$$
\begin{gathered}
\forall\, a : \mathord{\text{Fin}}\left(\mathord{\text{\_}}\right), \\
s \in \mathord{\text{floorUnipotent}}\left(l\right)\;\Longrightarrow \\
l \ne a\;\Longrightarrow \\
\mathord{\text{s.1}}\left(\mathord{\text{𝔰.besselFrame}}\left(\mathord{\text{a.castSucc}}\right), \mathord{\text{𝔰.besselFrame}}\left(\mathord{\text{a.succ}}\right)\right) = 0
\end{gathered}
$$

**Lean declaration (line 148)**

```lean
lemma floorUnipotent_superdiag_eq_zero (a : Fin _) : s ∈ floorUnipotent l → l ≠ a →
  s.1 (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ) = 0
```

## `conj_mem_unipotentBelow`

**Lemma**

assuming $\sigma$ belongs to $\mathord{\text{GT}}\left(l\right)$ (denoted by $h$), if $g$ belongs to $\mathord{\text{unipotentBelow}}\left(l\right)$, then $\sigma \cdot g \cdot \sigma^{-1}$ belongs to $\mathord{\text{unipotentBelow}}\left(l\right)$.

$$
\begin{gathered}
\forall\, h : \sigma \in \mathord{\text{GT}}\left(l\right), \\
g \in \mathord{\text{unipotentBelow}}\left(l\right)\;\Longrightarrow \\
\sigma \cdot g \cdot \sigma^{-1} \in \mathord{\text{unipotentBelow}}\left(l\right)
\end{gathered}
$$

**Lean declaration (line 151)**

```lean
lemma conj_mem_unipotentBelow (h : σ ∈ GT l) : g ∈ unipotentBelow l →
  σ * g * σ⁻¹ ∈ unipotentBelow l
```

## `conj_mem_floorUnipotent`

**Lemma**

For any parameter $\sigma$, assuming $g$ belongs to $\mathord{\text{floorUnipotent}}\left(l\right)$ (denoted by $h$) and $\sigma$ belongs to $\mathord{\text{GT}}\left(l + 1\right)$ (denoted by $k$), $\sigma \cdot g \cdot \sigma^{-1}$ belongs to $\mathord{\text{floorUnipotent}}\left(l\right)$.

$$
\begin{gathered}
\forall\, h : g \in \mathord{\text{floorUnipotent}}\left(l\right),\; \sigma,\; k : \sigma \in \mathord{\text{GT}}\left(l + 1\right), \\
\sigma \cdot g \cdot \sigma^{-1} \in \mathord{\text{floorUnipotent}}\left(l\right)
\end{gathered}
$$

**Lean declaration (line 154)**

```lean
lemma conj_mem_floorUnipotent (h : g ∈ floorUnipotent l) σ (k : σ ∈ GT (l + 1)) :
  σ * g * σ⁻¹ ∈ floorUnipotent l
```

## `superdiag_conj_eq`

**Lemma**

assuming $g$ belongs to $\mathord{\text{unipotentBelow}}\left(l\right)$ (denoted by $\mathord{\text{hn}}$) and $s$ belongs to $\mathord{\text{GT}}\left(l + 1\right)$ (denoted by $\mathord{\text{hs}}$), $\left(s \cdot g \cdot s^{-1}\right).1\left(\mathord{\text{𝔰.besselFrame}}\left(\mathord{\text{a.castSucc}}\right), \mathord{\text{𝔰.besselFrame}}\left(\mathord{\text{a.succ}}\right)\right)$ equals $\mathord{\text{g.1}}\left(\mathord{\text{𝔰.besselFrame}}\left(\mathord{\text{a.castSucc}}\right), \mathord{\text{𝔰.besselFrame}}\left(\mathord{\text{a.succ}}\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hn}} : g \in \mathord{\text{unipotentBelow}}\left(l\right),\; \mathord{\text{hs}} : s \in \mathord{\text{GT}}\left(l + 1\right), \\
\left(s \cdot g \cdot s^{-1}\right).1\left(\mathord{\text{𝔰.besselFrame}}\left(\mathord{\text{a.castSucc}}\right), \mathord{\text{𝔰.besselFrame}}\left(\mathord{\text{a.succ}}\right)\right) = \mathord{\text{g.1}}\left(\mathord{\text{𝔰.besselFrame}}\left(\mathord{\text{a.castSucc}}\right), \mathord{\text{𝔰.besselFrame}}\left(\mathord{\text{a.succ}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 158)**

```lean
lemma superdiag_conj_eq (hn : g ∈ unipotentBelow l) (hs : s ∈ GT (l + 1)) :
    (s * g * s⁻¹).1 (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ) =
  g.1 (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ)
```

## `splitGram_col`

**Lemma**

For any parameter $i$, if $\mathord{\text{floorOf}}\left(i\right)$ is less than $\mathord{\text{𝔰.ϱ}}$, then $\mathord{\text{T.splitGram.col}}\left(i\right)$ equals $\mathord{\text{Pi.single}}\left(\mathord{\text{oppositeIndex}}\left(i\right), 1\right)$.

$$
\begin{gathered}
\forall\, i, \\
\mathord{\text{floorOf}}\left(i\right) < \mathord{\text{𝔰.ϱ}}\;\Longrightarrow \\
\mathord{\text{T.splitGram.col}}\left(i\right) = \mathord{\text{Pi.single}}\left(\mathord{\text{oppositeIndex}}\left(i\right), 1\right)
\end{gathered}
$$

**Lean declaration (line 168)**

```lean
@[simp] lemma splitGram_col : ∀ i, floorOf i < 𝔰.ϱ → T.splitGram.col i =
  Pi.single (oppositeIndex i) 1
```

## `splitGram_mulVec_pair`

**Lemma**

For any parameter $i$, if $\mathord{\text{floorOf}}\left(i\right)$ is less than $\mathord{\text{𝔰.ϱ}}$, then $\left(\mathord{\text{T.splitGram}} \cdot \mathord{\text{ᵥ}}\left(e\right)\right)\left(i\right)$ equals $e\left(\mathord{\text{oppositeIndex}}\left(i\right)\right)$ and $\left(e\left(\mathord{\text{ᵥ}}\right) \cdot \mathord{\text{T.splitGram}}\right)\left(i\right)$ equals $e\left(\mathord{\text{oppositeIndex}}\left(i\right)\right)$.

$$
\begin{gathered}
\forall\, i, \\
\mathord{\text{floorOf}}\left(i\right) < \mathord{\text{𝔰.ϱ}}\;\Longrightarrow \\
\left(\mathord{\text{T.splitGram}} \cdot \mathord{\text{ᵥ}}\left(e\right)\right)\left(i\right) = e\left(\mathord{\text{oppositeIndex}}\left(i\right)\right) \land \left(e\left(\mathord{\text{ᵥ}}\right) \cdot \mathord{\text{T.splitGram}}\right)\left(i\right) = e\left(\mathord{\text{oppositeIndex}}\left(i\right)\right)
\end{gathered}
$$

**Lean declaration (line 171)**

```lean
@[simp] lemma splitGram_mulVec_pair : ∀ i, floorOf i < 𝔰.ϱ → (T.splitGram *ᵥ e) i =
  e (oppositeIndex i) ∧ (e ᵥ* T.splitGram) i = e (oppositeIndex i)
```

## `inclMatrix_val_mulVec`

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 175)**

```lean
lemma inclMatrix_val_mulVec u (i : 𝔰.BesselIndex) : (inclMatrix A Subtype.val *ᵥ u) i = if h : l ≤
  floorOf i then u ⟨i, h⟩ else 0 :=
  by split <;> simp [inclMatrix, mulVec_eq_sum, Subtype.coe_eq_iff, *]
```

## `inclMatrix_mulVec_floor_block`

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 181)**

```lean
lemma inclMatrix_mulVec_floor_block (hl : l ≤ 𝔰.ϱ) (h : s ∈ GT l) u : inclMatrix A (↑) *ᵥ
  s.1.1.toSquareBlockProp (l ≤ floorOf ·) *ᵥ u = s.1.1 *ᵥ inclMatrix A (↑) *ᵥ u := by
  simp [mul_inclMatrix, -funext_iff]; rcongr; apply
    (inclMatrix_val_mulVec ..).trans; simp [toSquareBlockProp]; grind
```

## `floorGroup_apply_besselFrame`

> For 0 ≤ b ≤ ϱ, σ in H_b and s in Q_{b+1}, the vector σf_{b+1} has coordinate zero at e_a and
> e*_a for a ≤ b, and the coordinate of σs f_{b+1} at every other basis vector.

**Lemma**

For any parameter $i$, assuming $\sigma$ belongs to $\mathord{\text{GT}}\left(b\right)$ (denoted by $h$) and $s$ belongs to $\mathord{\text{unitriGroup}}\left(b + 1\right)$ (denoted by $k$), $\mathord{\text{σ.1}}\left(i, \mathord{\text{𝔰.besselFrame}}\left(b\right)\right)$ equals $\mathord{\text{ite}}\left(\mathord{\text{floorOf}}\left(i\right) < b, 0, \left(\sigma \cdot s\right).1\left(i, \mathord{\text{𝔰.besselFrame}}\left(b\right)\right)\right)$.

$$
\begin{gathered}
\forall\, h : \sigma \in \mathord{\text{GT}}\left(b\right),\; k : s \in \mathord{\text{unitriGroup}}\left(b + 1\right),\; i, \\
\mathord{\text{σ.1}}\left(i, \mathord{\text{𝔰.besselFrame}}\left(b\right)\right) = \mathord{\text{ite}}\left(\mathord{\text{floorOf}}\left(i\right) < b, 0, \left(\sigma \cdot s\right).1\left(i, \mathord{\text{𝔰.besselFrame}}\left(b\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 188)**

```lean
lemma floorGroup_apply_besselFrame (h : σ ∈ GT b) (k : s ∈ unitriGroup (b + 1)) i :
  σ.1 i (𝔰.besselFrame b) = ite (floorOf i < b) 0 ((σ * s).1 i (𝔰.besselFrame
  b))
```

## `floorWeyl_mem_floorGroup`

**Lemma**

For any parameter $c$, $\mathord{\text{floorWeyl}}\left(l, c\right)$ belongs to $\mathord{\text{T.GT}}\left(l\right)$.

$$
\begin{gathered}
\forall\, c, \\
\mathord{\text{floorWeyl}}\left(l, c\right) \in \mathord{\text{T.GT}}\left(l\right)
\end{gathered}
$$

**Lean declaration (line 193)**

```lean
@[simp] lemma floorWeyl_mem_floorGroup {c} : floorWeyl l c ∈ T.GT l
```

## `commute_weylOn`

**Lemma**

For any parameter $p$, assuming For any parameter $a$, if $P\left(a\right)$ holds, then $a$ is less than $l$ (denoted by $h$) and $s$ belongs to $\mathord{\text{GT}}\left(l\right)$ (denoted by $\mathord{\text{hs}}$), $\mathord{\text{Commute}}\left(\mathord{\text{weylOn}}\left(P, p\right), s\right)$ holds.

$$
\begin{gathered}
\forall\, p,\; h : \forall\, a,\quad P\left(a\right) \Longrightarrow a < l,\; \mathord{\text{hs}} : s \in \mathord{\text{GT}}\left(l\right), \\
\mathord{\text{Commute}}\left(\mathord{\text{weylOn}}\left(P, p\right), s\right)
\end{gathered}
$$

**Lean declaration (line 195)**

```lean
lemma commute_weylOn {p} (h : ∀ a, P a → a < l) (hs : s ∈ GT l) : Commute (weylOn P p) s
```

## `weylElem_zero`

**Lemma**

$\left(\mathord{\text{weylElem}}\left(0, p\right) : \mathord{\text{T.G}}\right)$ equals $1$.

$$
\left(\mathord{\text{weylElem}}\left(0, p\right) : \mathord{\text{T.G}}\right) = 1
$$

**Lean declaration (line 200)**

```lean
@[simp] lemma weylElem_zero : (weylElem 0 p : T.G) = 1
```

## `weylElem_succ`

**Lemma**

$\left(\mathord{\text{weylElem}}\left(l + 1, p\right) : \mathord{\text{T.G}}\right)$ equals $\mathord{\text{floorWeyl}}\left(l, p\left(l\right).1\right) \cdot \mathord{\text{weylElem}}\left(l, p\right)$.

$$
\left(\mathord{\text{weylElem}}\left(l + 1, p\right) : \mathord{\text{T.G}}\right) = \mathord{\text{floorWeyl}}\left(l, p\left(l\right).1\right) \cdot \mathord{\text{weylElem}}\left(l, p\right)
$$

**Lean declaration (line 202)**

```lean
lemma weylElem_succ : (weylElem (l + 1) p : T.G) =
  floorWeyl l (p l).1 * weylElem l p
```

## `weylElem_update`

**Lemma**

For any parameter $c$, $\left(\mathord{\text{weylElem}}\left(l, \mathord{\text{Function.update}}\left(p, l, c\right)\right) : \mathord{\text{T.G}}\right)$ equals $\mathord{\text{weylElem}}\left(l, p\right)$.

$$
\begin{gathered}
\forall\, c, \\
\left(\mathord{\text{weylElem}}\left(l, \mathord{\text{Function.update}}\left(p, l, c\right)\right) : \mathord{\text{T.G}}\right) = \mathord{\text{weylElem}}\left(l, p\right)
\end{gathered}
$$

**Lean declaration (line 205)**

```lean
@[simp] lemma weylElem_update c : (weylElem l (Function.update p l c) : T.G) =
  weylElem l p
```

## `commute_weylElem`

**Lemma**

if $s$ belongs to $\mathord{\text{GT}}\left(l\right)$, then $\mathord{\text{Commute}}\left(\mathord{\text{weylElem}}\left(l, p\right), s\right)$ holds.

$$
\begin{gathered}
s \in \mathord{\text{GT}}\left(l\right)\;\Longrightarrow \\
\mathord{\text{Commute}}\left(\mathord{\text{weylElem}}\left(l, p\right), s\right)
\end{gathered}
$$

**Lean declaration (line 208)**

```lean
lemma commute_weylElem : s ∈ GT l → Commute (weylElem l p) s
```

## `weylElem_star`

**Lemma**

$\left(\mathord{\text{weylElem}}\left(l, \mathord{\text{star}}\left(p\right)\right) : \mathord{\text{T.G}}\right)$ equals $\mathord{\text{weylElem}}\left(l, p\right)^{-1}$.

$$
\left(\mathord{\text{weylElem}}\left(l, \mathord{\text{star}}\left(p\right)\right) : \mathord{\text{T.G}}\right) = \mathord{\text{weylElem}}\left(l, p\right)^{-1}
$$

**Lean declaration (line 210)**

```lean
@[simp] lemma weylElem_star : (weylElem l (star p) : T.G) = (weylElem l p)⁻¹
```

## `weylElem_mul_left_comm`

**Lemma**

assuming $s$ belongs to $\mathord{\text{GT}}\left(l\right)$ (denoted by $h$), $\mathord{\text{weylElem}}\left(l, p\right) \cdot \left(s \cdot g\right)$ equals $s \cdot \left(\mathord{\text{weylElem}}\left(l, p\right) \cdot g\right)$ and $\mathord{\text{weylElem}}\left(l, p\right)^{-1} \cdot \left(s \cdot g\right)$ equals $s \cdot \left(\mathord{\text{weylElem}}\left(l, p\right)^{-1} \cdot g\right)$.

$$
\begin{gathered}
\forall\, h : s \in \mathord{\text{GT}}\left(l\right), \\
\mathord{\text{weylElem}}\left(l, p\right) \cdot \left(s \cdot g\right) = s \cdot \left(\mathord{\text{weylElem}}\left(l, p\right) \cdot g\right) \land \mathord{\text{weylElem}}\left(l, p\right)^{-1} \cdot \left(s \cdot g\right) = s \cdot \left(\mathord{\text{weylElem}}\left(l, p\right)^{-1} \cdot g\right)
\end{gathered}
$$

**Lean declaration (line 212)**

```lean
lemma weylElem_mul_left_comm (h : s ∈ GT l) : weylElem l p * (s * g) = s * (weylElem l p * g) ∧
  (weylElem l p)⁻¹ * (s * g) =
  s * ((weylElem l p)⁻¹ * g)
```

## `frameGram_eq_form_orbitPoint`

> Let the form h with Gram matrix `T.splitGram` be hermitian and invertible. For isometries σ, τ
> and 0 ≤ b ≤ ϱ, the diagonal entry of Z(στ⁻¹) at the frame vector f_{b+1} is h(σ⁻¹f_{b+1},
> τ⁻¹f_{b+1}).

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 219)**

```lean
lemma frameGram_eq_form_orbitPoint : T.frameGram (σ * τ⁻¹).1 b b =
  star (orbitPoint b σ) ⬝ᵥ T.splitGram *ᵥ orbitPoint b τ := by
  rw [← U.form_mulVec_mulVec, orbitPoint_eq_iff.1 rfl, orbitPoint]; simp [↓mulVec_mulVec, mul_assoc]
```

## `frameGram_floorWeyl`

**Lemma**

For any parameter of type $\mathord{\text{Aˣ}}$ $c$, $\mathord{\text{T.frameGram}}\left(\left(\mathord{\text{floorWeyl}}\left(a, c\right) : \mathord{\text{T.G}}\right).1, \mathord{\text{a.castSucc}}, \mathord{\text{a.castSucc}}\right)$ equals $c$.

$$
\begin{gathered}
\forall\, c : \mathord{\text{Aˣ}}, \\
\mathord{\text{T.frameGram}}\left(\left(\mathord{\text{floorWeyl}}\left(a, c\right) : \mathord{\text{T.G}}\right).1, \mathord{\text{a.castSucc}}, \mathord{\text{a.castSucc}}\right) = c
\end{gathered}
$$

**Lean declaration (line 223)**

```lean
lemma frameGram_floorWeyl (c : Aˣ) : T.frameGram (floorWeyl a c : T.G).1 a.castSucc a.castSucc =
  c
```

## `level_le_or_exists_dual`

**Lemma**

For any parameter of type $\mathord{\text{𝔰.BesselIndex}}$ $k$, $\mathord{\text{level}}\left(k\right)$ is less than or equal to $\mathord{\text{𝔰.ϱ}}$ or (There exists parameter $b$ such that $k$ equals $\mathord{\text{eStar}}\left(b\right)$ and $\mathord{\text{floorOf}}\left(k\right)$ equals $b$).

$$
\begin{gathered}
\forall\, k : \mathord{\text{𝔰.BesselIndex}}, \\
\mathord{\text{level}}\left(k\right) \le \mathord{\text{𝔰.ϱ}} \lor \left(\exists\, b,\quad k = \mathord{\text{eStar}}\left(b\right) \land \mathord{\text{floorOf}}\left(k\right) = b\right)
\end{gathered}
$$

**Lean declaration (line 226)**

```lean
lemma level_le_or_exists_dual (k : 𝔰.BesselIndex) : level k ≤ 𝔰.ϱ ∨ ∃ b, k = eStar b ∧ floorOf k =
  b
```

## `unipotentBelow_mulVec_apply`

**Lemma**

For any parameter $i$, assuming $g$ belongs to $\mathord{\text{unipotentBelow}}\left(j\right)$ (denoted by $\mathord{\text{hν}}$) and For any parameter of type $\mathord{\text{Fin}}\left(\mathord{\text{\_}}\right)$ $b$, if $b$ is less than $j$, then $v\left(\mathord{\text{eStar}}\left(b\right)\right)$ equals $0$ (denoted by $\mathord{\text{hv}}$) and $j$ is less than or equal to $\mathord{\text{floorOf}}\left(i\right)$ or $\mathord{\text{𝔰.ϱ}}$ is less than $\mathord{\text{level}}\left(i\right)$ (denoted by $\mathord{\text{hi}}$), $\left(g \cdot \mathord{\text{ᵥ}}\left(v\right)\right)\left(i\right)$ equals $v\left(i\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hν}} : g \in \mathord{\text{unipotentBelow}}\left(j\right),\; \mathord{\text{hv}} : \forall\, b : \mathord{\text{Fin}}\left(\mathord{\text{\_}}\right),\quad b < j \Longrightarrow v\left(\mathord{\text{eStar}}\left(b\right)\right) = 0,\; i,\; \mathord{\text{hi}} : j \le \mathord{\text{floorOf}}\left(i\right) \lor \mathord{\text{𝔰.ϱ}} < \mathord{\text{level}}\left(i\right), \\
\left(g \cdot \mathord{\text{ᵥ}}\left(v\right)\right)\left(i\right) = v\left(i\right)
\end{gathered}
$$

**Lean declaration (line 229)**

```lean
lemma unipotentBelow_mulVec_apply (hν : g ∈ unipotentBelow j) (hv : ∀ b : Fin _, b < j →
  v (eStar b) = 0) i (hi : j ≤ floorOf i ∨ 𝔰.ϱ < level i) : (g *ᵥ v) i =
  v i
```

## `unitriGroup_dual_row`

> For s in Q_j and a < j (hyperbolic pairs indexed from 0), the row of s at e*_a equals that
> of the identity matrix in every column other than those of the e*_b with b < a.

**Lemma**

For any parameter $k$, assuming $s$ belongs to $\mathord{\text{unitriGroup}}\left(j\right)$ (denoted by $\mathord{\text{hs}}$) and $a$ is less than $j$ (denoted by $\mathord{\text{ha}}$), if (For any parameter $b$, if $b$ is less than $a$, then $k$ does not equal $\mathord{\text{eStar}}\left(b\right)$), then $\mathord{\text{s.1}}\left(\mathord{\text{eStar}}\left(a\right), k\right)$ equals $\left(1 : \mathord{\text{Matrix}}\left(\mathord{\text{𝔰.BesselIndex}}\,\ldots\right)\right)\left(\mathord{\text{eStar}}\left(a\right), k\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hs}} : s \in \mathord{\text{unitriGroup}}\left(j\right),\; \mathord{\text{ha}} : a < j,\; k, \\
\left(\forall\, b,\quad b < a \Longrightarrow k \ne \mathord{\text{eStar}}\left(b\right)\right)\;\Longrightarrow \\
\mathord{\text{s.1}}\left(\mathord{\text{eStar}}\left(a\right), k\right) = \left(1 : \mathord{\text{Matrix}}\left(\mathord{\text{𝔰.BesselIndex}}\,\ldots\right)\right)\left(\mathord{\text{eStar}}\left(a\right), k\right)
\end{gathered}
$$

**Lean declaration (line 235)**

```lean
lemma unitriGroup_dual_row (hs : s ∈ unitriGroup j) (ha : a < j) k : (∀ b < a, k ≠ eStar b) →
    s.1 (eStar a) k = (1 : Matrix 𝔰.BesselIndex ..) (eStar a) k
```

## `unitriGroup_mulVec_dual`

**Lemma**

assuming $s$ belongs to $\mathord{\text{unitriGroup}}\left(j\right)$ (denoted by $\mathord{\text{hs}}$) and $a$ is less than $j$ (denoted by $\mathord{\text{ha}}$) and For any parameter $b$, if $b$ is less than $a$, then $v\left(\mathord{\text{eStar}}\left(b\right)\right)$ equals $0$ (denoted by $h$), $\left(\mathord{\text{s.1.1}} \cdot \mathord{\text{ᵥ}}\left(v\right)\right)\left(\mathord{\text{eStar}}\left(a\right)\right)$ equals $v\left(\mathord{\text{eStar}}\left(a\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hs}} : s \in \mathord{\text{unitriGroup}}\left(j\right),\; \mathord{\text{ha}} : a < j,\; h : \forall\, b,\quad b < a \Longrightarrow v\left(\mathord{\text{eStar}}\left(b\right)\right) = 0, \\
\left(\mathord{\text{s.1.1}} \cdot \mathord{\text{ᵥ}}\left(v\right)\right)\left(\mathord{\text{eStar}}\left(a\right)\right) = v\left(\mathord{\text{eStar}}\left(a\right)\right)
\end{gathered}
$$

**Lean declaration (line 240)**

```lean
lemma unitriGroup_mulVec_dual (hs : s ∈ unitriGroup j) (ha : a < j) (h : ∀ b < a, v (eStar b) = 0) :
  (s.1.1 *ᵥ v) (eStar a) =
  v (eStar a)
```

## Lean context

```lean
noncomputable section

open Matrix FI Sum Subgroup Ring Fintype

variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {T : 𝔰.Form A} (l : ℕ) {a : Fin 𝔰.ϱ}

attribute [simp] floorOf.eq_1 floorOf.eq_2 floorOf.eq_3 floorOf.eq_4 oppositeIndex.eq_1
  oppositeIndex.eq_2 oppositeIndex.eq_3

attribute [-simp] Fintype.sum_sum_type

omit [StarRing A] in

attribute [local simp] weylOn weylElem floorWeyl level frameGram Matrix.mul_apply funext_iff

variable {l} {g s σ τ : T.G} {b : Fin 𝔰.n} {e v : 𝔰.BesselIndex → A} {P : ℕ → Prop} {p : ℕ → Aˣ}
  {j : ℕ}

attribute [grind .] mem_floorGroup mem_unipotentBelow mem_unitriGroup floorOf_besselFrame
  level_besselFrame floorGroup_apply

attribute [local grind .] mem_besselU one_apply_ne mem_inf oppositeIndex_spec IsConcreteLE.le_iff
  floorUnipotent Antitone

section

omit [StarRing A]

end
```
