# Mathematical notes on `CrudeBoundDefs.lean`

Source file `src/New/Filling/CrudeBoundDefs.lean`

Declarations identified: 20.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).
> 
> Part of: Agreeing characters force shared vectors up the flag (see New.Filling.BoxPartition).
> 
> This file: Chinese remainder lift at level primes; fixers of frame vectors modulo them. Levels,
> normal forms, cells, near and congruent terms, boxes and size parameters.

## `Filling.reduction_apply_congr`

**Lemma**

For any parameter $k$, parameter $l$, $i$, $w$, parameter $a$, $b$, assuming $\mathord{\text{k.1.1}}\left(a, b\right)$ equals $\mathord{\text{l.1.1}}\left(a, b\right)$ (denoted by $h$), $\mathord{\text{S.reduction}}\left(k, i, w, a, b\right)$ equals $\mathord{\text{S.reduction}}\left(l, i, w, a, b\right)$.

$$
\begin{gathered}
\forall\, k,\; l, i, w,\; a, b,\; h : \mathord{\text{k.1.1}}\left(a, b\right) = \mathord{\text{l.1.1}}\left(a, b\right), \\
\mathord{\text{S.reduction}}\left(k, i, w, a, b\right) = \mathord{\text{S.reduction}}\left(l, i, w, a, b\right)
\end{gathered}
$$

**Lean declaration (line 16)**

```lean
lemma Filling.reduction_apply_congr {k} l i w {a b} (h : k.1.1 a b = l.1.1 a b) :
    S.reduction k i w a b = S.reduction l i w a b
```

## `Filling.exists_reduceAboveG_eq`

**Lemma**

For any parameter of type $\forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}}$ $t$, There exists parameter $y$ such that For any parameter $x$, $\mathord{\text{S.reduceAboveG}}\left(x, y\right)$ equals $t\left(x\right)$.

$$
\begin{gathered}
\forall\, t : \forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}}, \\
\exists\, y,\quad \forall\, x,\quad \mathord{\text{S.reduceAboveG}}\left(x, y\right) = t\left(x\right)
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
lemma Filling.exists_reduceAboveG_eq (t : ∀ _, _) : ∃ y, ∀ x, S.reduceAboveG x y = t x
```

## `Filling.vectorFixer`

> At the chosen place w, the component s_w (its inverse adjoint if d.1 is true, that is,
> modulo w̄) fixes the nonzero vector of the span of the frame with coordinates d.2.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 27)**

```lean
def Filling.vectorFixer {i} (w : S.chosenPlaces i) (d : _ × {v : _ → ResField w.1 // v ≠ 0}) :=
  (MulAction.stabilizer _ (inclMatrix _ 𝔰.besselFrame *ᵥ d.2.1)).comap (.mk' (fun s : S.GRes ↦
  S.idOrInvAdjoint d.1 (s i w)) (by simp))
```

## `Filling.FixesNormAtLeast`

> For some finite set of primes w or w̄ above g with product of norms at least x, s fixes
> modulo each a nonzero vector of the span of the frame.

**Definition of the proposition**

For any parameter $s$, $x$, There exists parameter of type $\mathord{\text{Finset}}\left(\left(\Sigma\left(i\right), \mathord{\text{S.chosenPlaces}}\left(i\right)\right) \times \mathord{\text{\_}}\right)$ $A$ such that $x$ is less than or equal to $\prod_{p \in A} \mathord{\text{S.levelPrime}}\left(\mathord{\text{p.1.1}}\right)$ and (For any parameter $p$, if $p$ belongs to $A$, then There exists parameter $v$ such that $s$ belongs to $\mathord{\text{S.vectorFixer}}\left(\mathord{\text{p.1.2}}, \left(\mathord{\text{p.2}}, v\right)\right)$).

$$
\begin{gathered}
\forall\, s, x, \\
\exists\, A : \mathord{\text{Finset}}\left(\left(\Sigma\left(i\right), \mathord{\text{S.chosenPlaces}}\left(i\right)\right) \times \mathord{\text{\_}}\right),\quad x \le \prod_{p \in A} \mathord{\text{S.levelPrime}}\left(\mathord{\text{p.1.1}}\right) \land \left(\forall\, p,\quad p \in A \Longrightarrow \left(\exists\, v,\quad s \in \mathord{\text{S.vectorFixer}}\left(\mathord{\text{p.1.2}}, \left(\mathord{\text{p.2}}, v\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 33)**

```lean
def Filling.FixesNormAtLeast s x := ∃ A : Finset ((Σ i, S.chosenPlaces i) × _), x ≤ ∏ p ∈ A,
  S.levelPrime p.1.1 ∧ ∀ p ∈ A, ∃ v, s ∈ S.vectorFixer p.1.2 (p.2, v)
```

## `Filling.fixingSet`

> The s fixing the given vector d_w at each w in Σ and, unless Σ holds all chosen places above
> q₀, having all leading minors of Z(s_w) nonzero at some chosen w above q₀.

**Definition**

Given parameter $\mathord{\text{Sg}}$, parameter of type $\forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}}$ $d$, define $\mathord{\text{Filling.fixingSet}}\left(\mathord{\text{Sg}}, d\right)$ as $\left\{ s \;\middle|\; \left(\forall\, w,\quad w \in \mathord{\text{Sg}} \Longrightarrow s \in \mathord{\text{S.vectorFixer}}\left(\left(i := 0\right), w, d\left(w\right)\right)\right) \land \left(\mathord{\text{Sg}} = \mathord{\text{Finset.univ}} \lor \left(\exists\, w,\quad \forall\, l,\quad \mathord{\text{leadingMinor}}\left(\mathord{\text{S.latMiddle}}\left(\mathord{\text{\_}}\right).\mathord{\text{frameGram}}\left(s\left(0, w\right).1\right), l\right) \ne 0\right)\right) \right\}$.

$$
\mathord{\text{Filling.fixingSet}}\left(\mathord{\text{Sg}}, d\right) = \left\{ s \;\middle|\; \left(\forall\, w,\quad w \in \mathord{\text{Sg}} \Longrightarrow s \in \mathord{\text{S.vectorFixer}}\left(\left(i := 0\right), w, d\left(w\right)\right)\right) \land \left(\mathord{\text{Sg}} = \mathord{\text{Finset.univ}} \lor \left(\exists\, w,\quad \forall\, l,\quad \mathord{\text{leadingMinor}}\left(\mathord{\text{S.latMiddle}}\left(\mathord{\text{\_}}\right).\mathord{\text{frameGram}}\left(s\left(0, w\right).1\right), l\right) \ne 0\right)\right) \right\}
$$

**Lean declaration (line 38)**

```lean
def Filling.fixingSet Sg (d : ∀ _, _) := {s | (∀ w ∈ Sg, s ∈ S.vectorFixer (i := 0) w (d w)) ∧
    (Sg = Finset.univ ∨ ∃ w, ∀ l, leadingMinor ((S.latMiddle _).frameGram (s 0 w).1) l ≠ 0)}
```

## `Filling.zFormPair`

> For a square matrix T on the middle coordinates, the two-row block diagonal matrix with two
> copies of the row of T indexed by z.

**Abbreviation**

define $\mathord{\text{Filling.zFormPair}}$ as $\mathord{\text{T.toRows₂.fromBlocks}}\left(0, 0, \mathord{\text{T.toRows₂}}\right)$.

$$
\mathord{\text{Filling.zFormPair}} = \mathord{\text{T.toRows₂.fromBlocks}}\left(0, 0, \mathord{\text{T.toRows₂}}\right)
$$

**Lean declaration (line 45)**

```lean
abbrev Filling.zFormPair := T.toRows₂.fromBlocks 0 0 T.toRows₂
```

## `commonLink`

> The space T° of x for which some pair (x, x'), both components orthogonal to z, lies in the
> links of both γ and γ'.

**Definition**

define $\mathord{\text{commonLink}}$ as $\left(\mathord{\text{link}}\left(\gamma\right) \sqcap \mathord{\text{link}}\left(\mathord{\text{γ'}}\right) \sqcap \mathord{\text{Filling.zFormPair}}\left(T\right).\mathord{\text{mulVecLin.ker}}\right).\mathord{\text{map}}\left(\mathord{\text{.funLeft}}\left(R, R, \mathord{\text{.inl}} \circ \mathord{\text{.inl}}\right)\right)$.

$$
\mathord{\text{commonLink}} = \left(\mathord{\text{link}}\left(\gamma\right) \sqcap \mathord{\text{link}}\left(\mathord{\text{γ'}}\right) \sqcap \mathord{\text{Filling.zFormPair}}\left(T\right).\mathord{\text{mulVecLin.ker}}\right).\mathord{\text{map}}\left(\mathord{\text{.funLeft}}\left(R, R, \mathord{\text{.inl}} \circ \mathord{\text{.inl}}\right)\right)
$$

**Lean declaration (line 51)**

```lean
def commonLink :=
  (link γ ⊓ link γ' ⊓ (Filling.zFormPair T).mulVecLin.ker).map (.funLeft R R (.inl ∘ .inl))
```

## `HasCommonFlagVector`

> The frames f and γf satisfy fx = γfy for some coefficient vectors x, y that vanish at
> indices above a and have x_a = c, y_a = c'.

**Definition of the proposition**

For any parameter $a$, There exists parameter $x$, $y$ such that $\mathord{\text{frameImage}}\left(1\right) \cdot \mathord{\text{ᵥ}}\left(x\right)$ equals $\mathord{\text{frameImage}}\left(\mathord{\text{γ.1.1}}\right) \cdot \mathord{\text{ᵥ}}\left(y\right)$ and ($x\left(a\right)$ equals $c$ and ($y\left(a\right)$ equals $c'$ and (For any parameter $b$, if $b$ is greater than $a$, then $x\left(b\right)$ equals $0$ and $y\left(b\right)$ equals $0$))).

$$
\begin{gathered}
\forall\, a, \\
\exists\, x, y,\quad \mathord{\text{frameImage}}\left(1\right) \cdot \mathord{\text{ᵥ}}\left(x\right) = \mathord{\text{frameImage}}\left(\mathord{\text{γ.1.1}}\right) \cdot \mathord{\text{ᵥ}}\left(y\right) \land x\left(a\right) = c \land y\left(a\right) = c' \land \left(\forall\, b,\quad b > a \Longrightarrow x\left(b\right) = 0 \land y\left(b\right) = 0\right)
\end{gathered}
$$

**Lean declaration (line 56)**

```lean
def HasCommonFlagVector a := ∃ x y, frameImage 1 *ᵥ x = frameImage γ.1.1 *ᵥ y ∧ x a = c ∧ y a = c' ∧
  ∀ b > a, x b = 0 ∧ y b = 0
```

## `IsNormalForm`

> For one c with c c̄ = 1 and every index a ≥ j (counted from 0), the flags of f and γf share
> a vector with leading coefficients c and 1 at a.

**Definition of the proposition**

For any natural number $j$, parameter of type $\mathord{\text{T.G}}$ $\gamma$, There exists parameter $c$ such that $c \cdot \mathord{\text{star}}\left(c\right)$ equals $1$ and (For any parameter $a$, if $j$ is less than or equal to $\mathord{\text{a.1}}$, then $\mathord{\text{HasCommonFlagVector}}\left(\gamma, c, 1, a\right)$ holds).

$$
\begin{gathered}
\forall\, j\in \mathbb{N},\; \gamma : \mathord{\text{T.G}}, \\
\exists\, c,\quad c \cdot \mathord{\text{star}}\left(c\right) = 1 \land \left(\forall\, a,\quad j \le \mathord{\text{a.1}} \Longrightarrow \mathord{\text{HasCommonFlagVector}}\left(\gamma, c, 1, a\right)\right)
\end{gathered}
$$

**Lean declaration (line 61)**

```lean
def IsNormalForm (j : ℕ) (γ : T.G) := ∃ c, c * star c = 1 ∧ ∀ a, j ≤ a.1 →
  HasCommonFlagVector γ c 1 a
```

## `Filling.ratGram`

> The Gram matrix over E of the form h on V: two dual isotropic blocks of rank ϱ around the
> Gram matrix T of X₀⊕Ez.

**Abbreviation**

define $\mathord{\text{Filling.ratGram}}$ as $\mathord{\text{S.ratMiddle}}\left(E\right).\mathord{\text{splitGram}}$.

$$
\mathord{\text{Filling.ratGram}} = \mathord{\text{S.ratMiddle}}\left(E\right).\mathord{\text{splitGram}}
$$

**Lean declaration (line 68)**

```lean
abbrev Filling.ratGram := (S.ratMiddle E).splitGram
```

## `Filling.linkForm`

> The block diagonal matrix diag(T, −T) over E, Gram matrix of the form h⊕−h on two copies of
> X₀⊕Ez.

**Abbreviation**

define $\mathord{\text{Filling.linkForm}}$ as $\mathord{\text{S.ratMiddle}}\left(E\right).\mathord{\text{fromBlocks}}\left(0, 0, -\mathord{\text{S.ratMiddle}}\left(E\right)\right)$.

$$
\mathord{\text{Filling.linkForm}} = \mathord{\text{S.ratMiddle}}\left(E\right).\mathord{\text{fromBlocks}}\left(0, 0, -\mathord{\text{S.ratMiddle}}\left(E\right)\right)
$$

**Lean declaration (line 72)**

```lean
abbrev Filling.linkForm := (S.ratMiddle E).fromBlocks 0 0 (-S.ratMiddle E)
```

## `Filling.classCoord`

> For a class c, the inverse of the matrix `Filling.classBasis` c; it takes rational coordinates
> to coordinates in the basis of the lattice h_cΛ₀.

**Definition**

define $\mathord{\text{Filling.classCoord}}$ as $\mathord{\text{S.classBasis}}\left(c\right)^{-1}.1$.

$$
\mathord{\text{Filling.classCoord}} = \mathord{\text{S.classBasis}}\left(c\right)^{-1}.1
$$

**Lean declaration (line 76)**

```lean
def Filling.classCoord := (S.classBasis c)⁻¹.1
```

## `Filling.classCoordX₀`

> The matrix whose columns are the standard basis vectors of X₀, written in the basis of the
> middle part of the lattice of the class c.

**Definition**

Given parameter of type $\mathord{\text{S.Classes}}$ $c$, define $\mathord{\text{Filling.classCoordX₀}}\left(c\right)$ as $\mathord{\text{middleBaseChange}}\left(\mathord{\text{𝔰}}, \mathord{\text{S.piBar}}\right) \cdot \mathord{\text{c.out}}^{-1}.1.1$.

$$
\mathord{\text{Filling.classCoordX₀}}\left(c\right) = \mathord{\text{middleBaseChange}}\left(\mathord{\text{𝔰}}, \mathord{\text{S.piBar}}\right) \cdot \mathord{\text{c.out}}^{-1}.1.1
$$

**Lean declaration (line 80)**

```lean
def Filling.classCoordX₀ (c : S.Classes) := middleBaseChange 𝔰 S.piBar * c.out⁻¹.1.1
```

## `Filling.countWeight`

> The real number |S̄|·#{c}·N^{−kf}·(2τ²)^i, with #{c} the number of classes, k = |κ| and f
> the number of infinite places; S̄ is the reduction of the Bessel subgroup
> (`Filling.reducedImage`), τ = `Filling.tailScale`.

**Abbreviation**

Given parameter $i$, define $\mathord{\text{Filling.countWeight}}\left(i\right)$ as $\frac{\mathord{\text{Nat.card}}\left(\mathord{\text{S.reducedImage}}\left(\mathord{\text{besselS}}\right)\right) \cdot \mathord{\text{card}}\left(\mathord{\text{S.Classes}}\right)}{\mathord{\text{S.N}}^{\mathord{\text{𝔰.k}} \cdot \mathord{\text{numInfPlaces}}\left(E\right)}} \cdot \left(2 \cdot \mathord{\text{S.tailScale}}^{2}\right)^{i}$.

$$
\mathord{\text{Filling.countWeight}}\left(i\right) = \frac{\mathord{\text{Nat.card}}\left(\mathord{\text{S.reducedImage}}\left(\mathord{\text{besselS}}\right)\right) \cdot \mathord{\text{card}}\left(\mathord{\text{S.Classes}}\right)}{\mathord{\text{S.N}}^{\mathord{\text{𝔰.k}} \cdot \mathord{\text{numInfPlaces}}\left(E\right)}} \cdot \left(2 \cdot \mathord{\text{S.tailScale}}^{2}\right)^{i}
$$

**Lean declaration (line 85)**

```lean
abbrev Filling.countWeight i := Nat.card (S.reducedImage besselS) * card S.Classes / S.N ^
  (𝔰.k * numInfPlaces E) * (2 * S.tailScale ^ 2) ^ i
```

## `Filling.HasLevel`

> γ has level j ≤ ϱ+1: `IsNormalForm` j holds, the leading minor D_j of Z(γ) is nonzero, and 𝗀(γ)
> ≠ 0 exactly when j = ϱ+1.

**Definition of the proposition**

$\mathord{\text{IsNormalForm}}\left(\mathord{\text{j.1}}, \gamma\right)$ holds and ($\mathord{\text{leadingMinor}}\left(\mathord{\text{S.frameProducts}}\left(\gamma\right), j\right)$ does not equal $0$ and ($\mathord{\text{𝔰.ϱ}}$ is less than $j$ if and only if $\mathord{\text{S.termDisc}}\left(\gamma\right)$ does not equal $0$)).

$$
\mathord{\text{IsNormalForm}}\left(\mathord{\text{j.1}}, \gamma\right) \land \mathord{\text{leadingMinor}}\left(\mathord{\text{S.frameProducts}}\left(\gamma\right), j\right) \ne 0 \land \left(\mathord{\text{𝔰.ϱ}} < j \iff \mathord{\text{S.termDisc}}\left(\gamma\right) \ne 0\right)
$$

**Lean declaration (line 92)**

```lean
def Filling.HasLevel := IsNormalForm j.1 γ ∧ leadingMinor (S.frameProducts γ) j ≠ 0 ∧
  (𝔰.ϱ < j ↔ S.termDisc γ ≠ 0)
```

## `Filling.CongruentTerms`

> γ and γ' are congruent terms: both lie over (c, s, c') for one and the same s in the finite
> group 𝖦.

**Definition of the proposition**

For any parameter of type $\mathord{\text{S.Classes}}$ $c'$, parameter of type $\mathord{\text{S.G}}\left(E\right)$ $\gamma$, $\mathord{\text{γ'}}$, There exists parameter $s$ such that $\gamma$ belongs to $\mathord{\text{S.termsOver}}\left(c, s, c'\right)$ and $\mathord{\text{γ'}}$ belongs to $\mathord{\text{S.termsOver}}\left(c, s, c'\right)$.

$$
\begin{gathered}
\forall\, c' : \mathord{\text{S.Classes}},\; \gamma, \mathord{\text{γ'}} : \mathord{\text{S.G}}\left(E\right), \\
\exists\, s,\quad \gamma \in \mathord{\text{S.termsOver}}\left(c, s, c'\right) \land \mathord{\text{γ'}} \in \mathord{\text{S.termsOver}}\left(c, s, c'\right)
\end{gathered}
$$

**Lean declaration (line 97)**

```lean
def Filling.CongruentTerms (c' : S.Classes) (γ γ' : S.G E) := ∃ s, γ ∈ S.termsOver c s c' ∧
  γ' ∈ S.termsOver c s c'
```

## `Filling.termDiscNorm`

> The product over the infinite places v of E of the absolute values |𝗀(γ)|_v, where 𝗀(γ) =
> |D_{ϱ+1}|² − N²|D_ϱ|².

**Definition**

define $\mathord{\text{Filling.termDiscNorm}}$ as $\prod_{v} \left\lVert \Phi\left(v, \mathord{\text{S.termDisc}}\left(\gamma\right)\right) \right\rVert$.

$$
\mathord{\text{Filling.termDiscNorm}} = \prod_{v} \left\lVert \Phi\left(v, \mathord{\text{S.termDisc}}\left(\gamma\right)\right) \right\rVert
$$

**Lean declaration (line 102)**

```lean
def Filling.termDiscNorm := ∏ v, ‖Φ v (S.termDisc γ)‖
```

## `Filling.boxedPoints`

> The set of archimedean points y such that at every infinite place y_v lies in `frameBox` of size
> `Filling.boxSize` and `besselSize` y_v ≤ b^{6(ϱ+1)+2}.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 106)**

```lean
def Filling.boxedPoints :=
  {y : NumberField.InfinitePlace E → 𝔰.G₁ | ∀ v, y v ∈ frameBox S.boxSize ∧ InCut (y v) S.b}
```

## `Filling.IsNear`

> The rational element γ is near: there is an archimedean point y such that both y and γ⁻¹y
> lie in the set `Filling.boxedPoints` of boxed points.

**Definition of the proposition**

There exists parameter $y$ such that $y$ belongs to $\mathord{\text{S.boxedPoints}}$ and $\mathord{\text{S.ratToInf}}\left(\gamma\right)^{-1} \cdot y$ belongs to $\mathord{\text{S.boxedPoints}}$.

$$
\exists\, y,\quad y \in \mathord{\text{S.boxedPoints}} \land \mathord{\text{S.ratToInf}}\left(\gamma\right)^{-1} \cdot y \in \mathord{\text{S.boxedPoints}}
$$

**Lean declaration (line 111)**

```lean
def Filling.IsNear := ∃ y ∈ S.boxedPoints, (S.ratToInf γ)⁻¹ * y ∈ S.boxedPoints
```

## `Filling.CharsAgree`

> The finite character `Filling.unipotentChar` takes the same value at u and at γ⁻¹uγ for every
> rational u in 𝖴 ∩ γ𝖴γ⁻¹.

**Definition of the proposition**

For any parameter $u$, if $u$ belongs to $\mathord{\text{besselU}}$, then For any parameter $u'$, if $u'$ belongs to $\mathord{\text{besselU}}$ and $u \cdot \gamma$ equals $\gamma \cdot u'$, then $\mathord{\text{S.unipotentChar}}\left(\mathord{\text{S.ratToFin}}\left(u\right)\right)$ equals $\mathord{\text{S.unipotentChar}}\left(\mathord{\text{S.ratToFin}}\left(u'\right)\right)$.

$$
\begin{gathered}
\forall\, u, \\
u \in \mathord{\text{besselU}}\;\Longrightarrow \\
\forall\, u', \\
u' \in \mathord{\text{besselU}}\;\Longrightarrow \\
u \cdot \gamma = \gamma \cdot u'\;\Longrightarrow \\
\mathord{\text{S.unipotentChar}}\left(\mathord{\text{S.ratToFin}}\left(u\right)\right) = \mathord{\text{S.unipotentChar}}\left(\mathord{\text{S.ratToFin}}\left(u'\right)\right)
\end{gathered}
$$

**Lean declaration (line 115)**

```lean
def Filling.CharsAgree := ∀ u ∈ besselU, ∀ u' ∈ besselU, u * γ = γ * u' →
  S.unipotentChar (S.ratToFin u) = S.unipotentChar (S.ratToFin u')
```

## Lean context

```lean
noncomputable section

open Fintype Function Matrix

variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰}

variable {R} [CommRing R] {𝔰 : Shape} (T : 𝔰.Form R)

variable [StarRing R] {T : 𝔰.Form R} (γ γ' : T.G) (c c')

variable (S : Filling E 𝔰) (c : _)

variable (j) (γ : S.G E)
```
