# Mathematical notes on `VirtualCharacters.lean`

Source file `src/Lib/General/Groups/VirtualCharacters.lean`

Declarations identified: 15.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of group theory (textbook or folklore).
> 
> This file: Basic properties of characters and virtual characters of finite groups.

## `IsChar.mul`

**Lemma**

if $\mathord{\text{IsChar}}\left(\chi\right)$ holds and $\mathord{\text{IsChar}}\left(\psi\right)$ holds, then $\mathord{\text{IsChar}}\left(\chi \cdot \psi\right)$ holds.

$$
\begin{gathered}
\mathord{\text{IsChar}}\left(\chi\right)\;\Longrightarrow \\
\mathord{\text{IsChar}}\left(\psi\right)\;\Longrightarrow \\
\mathord{\text{IsChar}}\left(\chi \cdot \psi\right)
\end{gathered}
$$

**Lean declaration (line 11)**

```lean
lemma IsChar.mul : IsChar χ → IsChar ψ → IsChar (χ * ψ)
```

## `isChar_monoidHom`

**Lemma**

For any parameter of type $G \mathbin{\text{→*}} \mathbb{C}$ $l$, $\mathord{\text{IsChar}}\left(l\right)$ holds.

$$
\begin{gathered}
\forall\, l : G \mathbin{\text{→*}} \mathbb{C}, \\
\mathord{\text{IsChar}}\left(l\right)
\end{gathered}
$$

**Lean declaration (line 13)**

```lean
lemma isChar_monoidHom (l : G →* ℂ) : IsChar l
```

## `virtualChars`

> For a group G and a commutative semiring S acting on ℂ, the S-subalgebra of functions G → ℂ
> spanned over S by the characters of G.

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 19)**

```lean
def virtualChars := (span S {f | @IsChar G _ f}).toSubalgebra (subset_span (isChar_monoidHom 1))
  (BilinMap.apply_apply_mem_of_mem_span _ _ _ (.mul ..) fun _ a _ b ↦ subset_span (a.mul b))
```

## `isChar_of_mem_virtualChars`

> A function on a group G in the ℕ-span of the characters of G is itself a character.

**Lemma**

assuming $f$ belongs to $\mathord{\text{virtualChars}}\left(\mathbb{N}, G\right)$ (denoted by $h$), $\mathord{\text{IsChar}}\left(f\right)$ holds.

$$
\begin{gathered}
\forall\, h : f \in \mathord{\text{virtualChars}}\left(\mathbb{N}, G\right), \\
\mathord{\text{IsChar}}\left(f\right)
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma isChar_of_mem_virtualChars (h : f ∈ virtualChars ℕ G) : IsChar f
```

## `IsChar.comp`

**Lemma**

For any parameter of type $H \mathbin{\text{→*}} G$ $p$, $\mathord{\text{IsChar}}\left(\chi \circ p\right)$ holds.

$$
\begin{gathered}
\forall\, p : H \mathbin{\text{→*}} G, \\
\mathord{\text{IsChar}}\left(\chi \circ p\right)
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma IsChar.comp (p : H →* G) : IsChar (χ ∘ p)
```

## `IsChar.mem_virtualChars`

> Every character of a group G lies in the S-span `virtualChars S G` of the characters of G.

**Lemma**

$\chi$ belongs to $\mathord{\text{\_root\_.virtualChars}}\left(S, G\right)$.

$$
\chi \in \mathord{\text{\_root\_.virtualChars}}\left(S, G\right)
$$

**Lean declaration (line 37)**

```lean
lemma IsChar.mem_virtualChars : χ ∈ _root_.virtualChars S G
```

## `IsChar.isClassFunction`

**Lemma**

$\mathord{\text{IsClassFunction}}\left(\chi\right)$ holds.

$$
\mathord{\text{IsClassFunction}}\left(\chi\right)
$$

**Lean declaration (line 39)**

```lean
lemma IsChar.isClassFunction : IsClassFunction χ
```

## `IsChar.exists_finMean_eq_natCast`

**Lemma**

There exists natural number $m$ such that $\mathord{\text{finMean}}\left(\chi\right)$ equals $m$.

$$
\exists\, m\in \mathbb{N},\quad \mathord{\text{finMean}}\left(\chi\right) = m
$$

**Lean declaration (line 43)**

```lean
lemma IsChar.exists_finMean_eq_natCast : ∃ m : ℕ, finMean χ = m
```

## `IsChar.exists_sum_addChar_zpowers`

**Lemma**

For any parameter of type $G$ $g$, There exists parameter of type $\mathord{\text{AddChar}}\left(\mathord{\text{Additive}}\left(\mathord{\text{zpowers}}\left(g\right)\right), \mathbb{C}\right) \to \mathbb{N}$ $m$ such that For any parameter $u$, $h$, $\sum_{l} m\left(l\right) \cdot l\left(\mathord{\text{.ofMul}}\left(\left\langle u, h \right\rangle\right)\right)$ equals $\chi\left(u\right)$.

$$
\begin{gathered}
\forall\, g : G, \\
\exists\, m : \mathord{\text{AddChar}}\left(\mathord{\text{Additive}}\left(\mathord{\text{zpowers}}\left(g\right)\right), \mathbb{C}\right) \to \mathbb{N},\quad \forall\, u, h,\quad \sum_{l} m\left(l\right) \cdot l\left(\mathord{\text{.ofMul}}\left(\left\langle u, h \right\rangle\right)\right) = \chi\left(u\right)
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma IsChar.exists_sum_addChar_zpowers (g : G) : ∃ m : AddChar (Additive (zpowers g)) ℂ → ℕ, ∀ u h,
  ∑ l, m l • l (.ofMul ⟨u, h⟩) = χ u
```

## `IsChar.apply_inv`

**Lemma**

For any parameter $g$, $\chi\left(g^{-1}\right)$ equals $\mathord{\text{conj}}\left(\chi\left(g\right)\right)$.

$$
\begin{gathered}
\forall\, g, \\
\chi\left(g^{-1}\right) = \mathord{\text{conj}}\left(\chi\left(g\right)\right)
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma IsChar.apply_inv g : χ g⁻¹ = conj (χ g)
```

## `IsChar.isIntegral`

**Lemma**

For any parameter $g$, $\mathord{\text{IsIntegral}}\left(\mathbb{Z}, \chi\left(g\right)\right)$ holds.

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{IsIntegral}}\left(\mathbb{Z}, \chi\left(g\right)\right)
\end{gathered}
$$

**Lean declaration (line 55)**

```lean
lemma IsChar.isIntegral g : IsIntegral ℤ (χ g)
```

## `IsChar.star`

**Lemma**

$\mathord{\text{IsChar}}\left(\left(\mathord{\text{conj}} \mathbin{<\!|} \chi\left(\mathord{\cdot}\right)\right)\right)$ holds.

$$
\mathord{\text{IsChar}}\left(\left(\mathord{\text{conj}} \mathbin{<\!|} \chi\left(\mathord{\cdot}\right)\right)\right)
$$

**Lean declaration (line 59)**

```lean
lemma IsChar.star : IsChar (conj <| χ ·)
```

## `IsChar.exists_classInner_eq`

**Lemma**

There exists parameter $m$ such that $\mathord{\text{classInner}}\left(\chi, f\right)$ equals $\mathord{\text{algebraMap}}\left(S, \mathbb{C}, m\right)$.

$$
\exists\, m,\quad \mathord{\text{classInner}}\left(\chi, f\right) = \mathord{\text{algebraMap}}\left(S, \mathbb{C}, m\right)
$$

**Lean declaration (line 64)**

```lean
lemma IsChar.exists_classInner_eq : ∃ m, classInner χ f =
  algebraMap S ℂ m
```

## `comp_mem_virtualChars`

**Lemma**

For any parameter of type $H \mathbin{\text{→*}} G$ $p$, assuming an instance of $\mathord{\text{Finite}}\left(H\right)$ is available, $f \circ p$ belongs to $\mathord{\text{virtualChars}}\left(S, H\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Finite}}\left(H\right)\right],\; p : H \mathbin{\text{→*}} G, \\
f \circ p \in \mathord{\text{virtualChars}}\left(S, H\right)
\end{gathered}
$$

**Lean declaration (line 73)**

```lean
lemma comp_mem_virtualChars [Finite H] (p : H →* G) : f ∘ p ∈ virtualChars S H
```

## `isClassFunction_of_mem_virtualChars`

**Lemma**

$\mathord{\text{IsClassFunction}}\left(f\right)$ holds.

$$
\mathord{\text{IsClassFunction}}\left(f\right)
$$

**Lean declaration (line 77)**

```lean
lemma isClassFunction_of_mem_virtualChars : IsClassFunction f
```

## Lean context

```lean
open ComplexConjugate Submodule AddChar LinearMap IsMulCommutative Classical Finset Fint Subgroup

variable {S} [CommSemiring S] [Algebra S ℂ] {G} [Group G] {χ ψ f : G → ℂ}

variable (S G) in

variable [Finite G] (h : IsChar χ) (v : f ∈ _root_.virtualChars S G) {H} [Group H]

include h

section

omit [Finite G]

end

include v

omit h

omit [Finite G] in

omit [Finite G] in
```
