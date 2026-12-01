# Mathematical notes on `SplitPlaceCount.lean`

Source file `src/Lib/GaloisRep/Main/SplitPlaceCount.lean`

Declarations identified: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Galois representations attached to forms on definite unitary groups (known result; see
> Lib.GaloisRep.Main.AvatarCompatibility).
> 
> This file: Enough places above a split quadratic place, using roots of unity.

## `IsSplitPrimeToDisc.star_ne`

**Lemma**

For any parameter of type $\mathord{\text{IsSplitPrimeToDisc}}\left(\mathord{\text{w.below}}\left(\mathord{\text{QuadField}}\left(d\right)\right)\right)$ $h$, $\mathord{\text{w.IsSplit}}$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsSplitPrimeToDisc}}\left(\mathord{\text{w.below}}\left(\mathord{\text{QuadField}}\left(d\right)\right)\right), \\
\mathord{\text{w.IsSplit}}
\end{gathered}
$$

**Lean declaration (line 13)**

```lean
lemma IsSplitPrimeToDisc.star_ne (h : IsSplitPrimeToDisc (w.below (QuadField d))) :
  w.IsSplit
```

## `eventually_notMem_star_notMem`

**Lemma**

For any nonzero natural number $\mathord{\text{ℓ}}$, parameter of type $\mathord{\text{Finset}}\left(\mathord{\text{FinPlace}}\left(E\right)\right)$ $S$, For any parameter $\mathord{\text{ᶠ}}$, $w$, $\mathord{\text{in}}$, $\mathord{\text{cofinite}}$, $w$ does not belong to $S$ and ($\mathord{\text{star}}\left(w\right)$ does not belong to $S$ and $\uparrow \mathord{\text{ℓ}}$ does not belong to $\mathord{\text{w.1}}$).

$$
\begin{gathered}
\forall\, \mathord{\text{ℓ}}\in \mathbb{N}\setminus\{0\},\; S : \mathord{\text{Finset}}\left(\mathord{\text{FinPlace}}\left(E\right)\right), \\
\forall\, \mathord{\text{ᶠ}}, w, \mathord{\text{in}}, \mathord{\text{cofinite}}, \\
w \notin S \land \mathord{\text{star}}\left(w\right) \notin S \land \uparrow \mathord{\text{ℓ}} \notin \mathord{\text{w.1}}
\end{gathered}
$$

**Lean declaration (line 16)**

```lean
lemma eventually_notMem_star_notMem (ℓ : ℕ) [NeZero ℓ] (S : Finset (FinPlace E)) : ∀ᶠ w in cofinite,
  w ∉ S ∧ star w ∉ S ∧
  ↑ℓ ∉ w.1
```

## `IsSplitPrimeToDisc.exists_place_above_ne`

> For E stably unramified containing K = ℚ(√−d), u a split place of K prime to d
> (`IsSplitPrimeToDisc`) and any places a, b of E, some place of E above u differs from a and b.

**Lemma**

For any parameter $u$, parameter of type $\mathord{\text{IsSplitPrimeToDisc}}\left(u\right)$ $h$, parameter of type $\mathord{\text{FinPlace}}\left(E\right)$ $a$, $b$, assuming an instance of $\mathord{\text{StablyUnram}}\left(E\right)$ is available, There exists parameter $v$ such that $\mathord{\text{.below}}\left(\mathord{\text{QuadField}}\left(d\right), v\right)$ equals $u$ and ($v$ does not equal $a$ and ($\mathord{\text{star}}\left(v\right)$ does not equal $a$ and ($v$ does not equal $b$ and $\mathord{\text{star}}\left(v\right)$ does not equal $b$))).

$$
\begin{gathered}
\forall\, \left[U : \mathord{\text{StablyUnram}}\left(E\right)\right],\; u,\; h : \mathord{\text{IsSplitPrimeToDisc}}\left(u\right),\; a, b : \mathord{\text{FinPlace}}\left(E\right), \\
\exists\, v,\quad \mathord{\text{.below}}\left(\mathord{\text{QuadField}}\left(d\right), v\right) = u \land v \ne a \land \mathord{\text{star}}\left(v\right) \ne a \land v \ne b \land \mathord{\text{star}}\left(v\right) \ne b
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
lemma IsSplitPrimeToDisc.exists_place_above_ne [U : StablyUnram E] {u} (h :
  IsSplitPrimeToDisc u) (a b : FinPlace E) : ∃ v, .below (QuadField d) v = u ∧
  v ≠ a ∧ star v ≠ a ∧ v ≠ b ∧ star v ≠ b
```

## Lean context

```lean
open NumberField Filter Ideal IsCyclotomicExtension.Rat Set Finset

variable {E} [Field E] [NumberField E] [IsCMField E] {d} [HasQuadSubfield d E] {w : FinPlace E}
```
