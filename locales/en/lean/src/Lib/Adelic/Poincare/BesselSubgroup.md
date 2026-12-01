# Mathematical notes on `BesselSubgroup.lean`

Source file `src/Lib/Adelic/Poincare/BesselSubgroup.lean`

Declarations identified: 13.

See the Lean context at the end for file-level parameters and notation.

> Known result: Poincaré series along a Bessel subgroup with unfolding, and unipotent strong
> approximation. Here the series is built from a Bessel function cut off by a weight for the
> arithmetic unipotent group. The sum of absolute values is uniformly bounded, and the pairing with a
> form unfolds to an integral over the group. Source: A. Borel, Introduction to automorphic forms,
> Proc. Sympos. Pure Math. 9 (1966) (Poincaré series); V. Platonov, A. Rapinchuk, Algebraic groups and
> number theory (1994) §7.1; for the set-up, W. T. Gan, B. Gross, D. Prasad, Astérisque 346 (2012).
> 
> This file: Bessel subgroup S=UH of a unitary group: normality, factorisation, additive simple-root
> character.

## `Shape.Form.besselH`

> The subgroup 𝖧 of the unitary group of the whole space fixing every e_j, every e*_j and z;
> it is U(X₀) when z is orthogonal to X₀.

**Abbreviation**

define $\mathord{\text{Shape.Form.besselH}}$ as $\mathord{\text{T.GT}}\left(\mathord{\text{𝔰.n}}\right)$.

$$
\mathord{\text{Shape.Form.besselH}} = \mathord{\text{T.GT}}\left(\mathord{\text{𝔰.n}}\right)
$$

**Lean declaration (line 18)**

```lean
noncomputable abbrev Shape.Form.besselH := T.GT 𝔰.n
```

## `Shape.Form.besselS`

> The Bessel subgroup 𝖲: the elements of the unitary group that are unitriangular on the frame
> (e₁, …, e_ϱ, z); it contains the unipotent group 𝖴 and the group 𝖧.

**Abbreviation**

define $\mathord{\text{Shape.Form.besselS}}$ as $\mathord{\text{T.unitriGroup}}\left(\mathord{\text{𝔰.n}}\right)$.

$$
\mathord{\text{Shape.Form.besselS}} = \mathord{\text{T.unitriGroup}}\left(\mathord{\text{𝔰.n}}\right)
$$

**Lean declaration (line 22)**

```lean
noncomputable abbrev Shape.Form.besselS := T.unitriGroup 𝔰.n
```

## `Instance 1`

**Typeclass instance**

Given an instance of $\mathord{\text{IsHermUnit}}\left(T\right)$ is available, provide an instance of $\mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)$.

$$
\mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)
$$

**Lean declaration (line 26)**

```lean
instance [h : IsHermUnit T] : IsHermUnit T.splitGram
```

## `frameImage_mul_of_mem_agreeWithOneOn`

**Lemma**

For any parameter $g$, parameter $x$, assuming $g$ belongs to $\mathord{\text{agreeWithOneOn}}\left(\mathord{\text{\_}}, j \mapsto \mathord{\text{floorOf}}\left(j\right) < \mathord{\text{𝔰.n}}, R\right)$ (denoted by $h$), $\mathord{\text{frameImage}}\left(x \cdot \mathord{\text{g.1}}\right)$ equals $\mathord{@}\mathord{\text{frameImage}}\left(\mathord{\text{\_}}, \mathord{\text{𝔰}}, x\right)$.

$$
\begin{gathered}
\forall\, g,\; h : g \in \mathord{\text{agreeWithOneOn}}\left(\mathord{\text{\_}}, j \mapsto \mathord{\text{floorOf}}\left(j\right) < \mathord{\text{𝔰.n}}, R\right),\; x, \\
\mathord{\text{frameImage}}\left(x \cdot \mathord{\text{g.1}}\right) = \mathord{@}\mathord{\text{frameImage}}\left(\mathord{\text{\_}}, \mathord{\text{𝔰}}, x\right)
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma frameImage_mul_of_mem_agreeWithOneOn {g} (h : g ∈ agreeWithOneOn (fun _ j ↦ floorOf j < 𝔰.n)
  R) x : frameImage (x * g.1) = @frameImage _ 𝔰 x
```

## `frameMatrix_mul_besselH`

**Lemma**

if $h$ belongs to $\mathord{\text{besselH}}$, then $\mathord{\text{frameMatrix}}\left(s \cdot h\right)$ equals $\mathord{\text{frameMatrix}}\left(s\right)$.

$$
\begin{gathered}
h \in \mathord{\text{besselH}}\;\Longrightarrow \\
\mathord{\text{frameMatrix}}\left(s \cdot h\right) = \mathord{\text{frameMatrix}}\left(s\right)
\end{gathered}
$$

**Lean declaration (line 37)**

```lean
lemma frameMatrix_mul_besselH : h ∈ besselH → frameMatrix (s * h) = frameMatrix s
```

## `besselU0_sup_besselH_le_besselS`

**Lemma**

$\mathord{\text{T.besselU0}} \sqcup \mathord{\text{besselH}}$ is less than or equal to $\mathord{\text{besselS}}$.

$$
\mathord{\text{T.besselU0}} \sqcup \mathord{\text{besselH}} \le \mathord{\text{besselS}}
$$

**Lean declaration (line 40)**

```lean
lemma besselU0_sup_besselH_le_besselS : T.besselU0 ⊔ besselH ≤ besselS
```

## `besselS_le_normalizer_besselU`

**Lemma**

$\mathord{\text{T.besselS}}$ is less than or equal to $\mathord{\text{.normalizer}}\left(\mathord{\text{T.besselU}}\right)$.

$$
\mathord{\text{T.besselS}} \le \mathord{\text{.normalizer}}\left(\mathord{\text{T.besselU}}\right)
$$

**Lean declaration (line 43)**

```lean
lemma besselS_le_normalizer_besselU : T.besselS ≤ .normalizer T.besselU
```

## `simpleRootSum`

> For s in the unitary group, the sum σ(s) of the entries just above the diagonal of the block
> of s on the frame indices e₁,…,e_ϱ,z.

**Definition**

define $\mathord{\text{simpleRootSum}}$ as $\sum_{a} \mathord{\text{s.1}}\left(\mathord{\text{𝔰.besselFrame}}\left(\mathord{\text{.castSucc}}\left(a\right)\right), \mathord{\text{𝔰.besselFrame}}\left(\mathord{\text{a.succ}}\right)\right)$.

$$
\mathord{\text{simpleRootSum}} = \sum_{a} \mathord{\text{s.1}}\left(\mathord{\text{𝔰.besselFrame}}\left(\mathord{\text{.castSucc}}\left(a\right)\right), \mathord{\text{𝔰.besselFrame}}\left(\mathord{\text{a.succ}}\right)\right)
$$

**Lean declaration (line 50)**

```lean
def simpleRootSum := ∑ a, s.1 (𝔰.besselFrame (.castSucc a)) (𝔰.besselFrame a.succ)
```

## `simpleRootSum_mul`

**Lemma**

assuming $h$ belongs to $\mathord{\text{besselS}}$ (denoted by $a$) and $u$ belongs to $\mathord{\text{besselS}}$ (denoted by $b$), $\mathord{\text{simpleRootSum}}\left(h \cdot u\right)$ equals $\mathord{\text{simpleRootSum}}\left(h\right) + \mathord{\text{simpleRootSum}}\left(u\right)$.

$$
\begin{gathered}
\forall\, a : h \in \mathord{\text{besselS}},\; b : u \in \mathord{\text{besselS}}, \\
\mathord{\text{simpleRootSum}}\left(h \cdot u\right) = \mathord{\text{simpleRootSum}}\left(h\right) + \mathord{\text{simpleRootSum}}\left(u\right)
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma simpleRootSum_mul (a : h ∈ besselS) (b : u ∈ besselS) : simpleRootSum (h * u) =
  simpleRootSum h + simpleRootSum u
```

## `inv_mul_simpleRootSum_mem`

**Lemma**

assuming $u$ belongs to $\mathord{\text{unitaryLevel}}\left(Q, g, \mathord{\text{\_}}\right)$ (denoted by $k$), $g^{-1} \cdot \mathord{\text{simpleRootSum}}\left(u\right)$ belongs to $Q$.

$$
\begin{gathered}
\forall\, k : u \in \mathord{\text{unitaryLevel}}\left(Q, g, \mathord{\text{\_}}\right), \\
g^{-1} \cdot \mathord{\text{simpleRootSum}}\left(u\right) \in Q
\end{gathered}
$$

**Lean declaration (line 57)**

```lean
lemma inv_mul_simpleRootSum_mem (k : u ∈ unitaryLevel Q g _) : g⁻¹ * simpleRootSum u ∈ Q
```

## `simpleRootSum_eq_zero_of_mem_besselH`

**Lemma**

assuming $h$ belongs to $\mathord{\text{besselH}}$ (denoted by $\mathord{\text{hh}}$), $\mathord{\text{simpleRootSum}}\left(h\right)$ equals $0$.

$$
\begin{gathered}
\forall\, \mathord{\text{hh}} : h \in \mathord{\text{besselH}}, \\
\mathord{\text{simpleRootSum}}\left(h\right) = 0
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
lemma simpleRootSum_eq_zero_of_mem_besselH (hh : h ∈ besselH) : simpleRootSum h = 0
```

## `besselH_apply_eq_or`

**Lemma**

assuming $u$ belongs to $\mathord{\text{besselU}}$ (denoted by $\mathord{\text{hu}}$) and $h$ belongs to $\mathord{\text{besselH}}$ (denoted by $\mathord{\text{hh}}$), For any parameter $i$, $j$, $\mathord{\text{h.1}}\left(i, j\right)$ equals $\left(u \cdot h\right).1\left(i, j\right)$ or $\mathord{\text{h.1}}\left(i, j\right)$ equals $\left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(i, j\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hu}} : u \in \mathord{\text{besselU}},\; \mathord{\text{hh}} : h \in \mathord{\text{besselH}}, \\
\forall\, i, j, \\
\mathord{\text{h.1}}\left(i, j\right) = \left(u \cdot h\right).1\left(i, j\right) \lor \mathord{\text{h.1}}\left(i, j\right) = \left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(i, j\right)
\end{gathered}
$$

**Lean declaration (line 65)**

```lean
lemma besselH_apply_eq_or (hu : u ∈ besselU) (hh : h ∈ besselH) : ∀ i j, h.1 i j = (u * h).1 i j ∨
  h.1 i j = (1 : Matrix ..) i j
```

## `mem_unitaryLevel_of_besselU_mul`

**Lemma**

assuming $u$ belongs to $\mathord{\text{besselU}}$ (denoted by $\mathord{\text{hu}}$) and $h$ belongs to $\mathord{\text{besselH}}$ (denoted by $\mathord{\text{hh}}$), if $u \cdot h$ belongs to $\mathord{\text{unitaryLevel}}\left(Q, g, \mathord{\text{\_}}\right)$, then $h$ belongs to $\mathord{\text{unitaryLevel}}\left(Q, g, \mathord{\text{\_}}\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hu}} : u \in \mathord{\text{besselU}},\; \mathord{\text{hh}} : h \in \mathord{\text{besselH}}, \\
u \cdot h \in \mathord{\text{unitaryLevel}}\left(Q, g, \mathord{\text{\_}}\right)\;\Longrightarrow \\
h \in \mathord{\text{unitaryLevel}}\left(Q, g, \mathord{\text{\_}}\right)
\end{gathered}
$$

**Lean declaration (line 68)**

```lean
lemma mem_unitaryLevel_of_besselU_mul (hu : u ∈ besselU) (hh : h ∈ besselH) :
  u * h ∈ unitaryLevel Q g _ → h ∈ unitaryLevel Q g _
```

## Lean context

```lean
variable {R : Type} [CommRing R] [StarRing R] {𝔰 : Shape} {T : 𝔰.Form R} {h u : T.G}

attribute [local simp] FI.level entrywise

omit [StarRing R] in

variable (s : T.G) {Q g}
```
