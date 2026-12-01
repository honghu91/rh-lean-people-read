# Mathematical notes on `ReciprocityLaw.lean`

Source file `src/New/Selmer/ReciprocityLaw.lean`

Declarations identified: 6.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Triangular Taylor–Wiles primes controlling the even classes (see
> New.Selmer.TrianglePrimes).
> 
> This file: A value of an even class vanishes if all its cyclic images vanish. Odd Kummer-type maps
> with reciprocity law against even classes, primitive, with prescribed zeros.

## `eq_zero_of_mem_evenClasses`

> Let c lie in `evenClasses` for the twist −e modulo ℓ^r. If b is killed by every additive
> map u to ℤ/ℓ^r for which u∘c is a continuous cocycle for cyc^{−e}, then b = 0.

**Lemma**

For any parameter $\mathord{\text{ℓ}}$, parameter $E$, parameter $O$, $S$, $r$, $e$, $b$, $c$, assuming an instance of $\mathord{\text{ThePrime}}\left(\mathord{\text{ℓ}}\right)$ is available and $E$ is a field and an instance of $\mathord{\text{UnramCMField}}\left(E\right)$ is available and $c$ belongs to $\mathord{\text{evenClasses}}\left(\left(E := E\right), O, S, r, e\right)$ (denoted by $k$) and For any parameter of type $\mathord{\text{\_}} \mathbin{\text{→+}} \mathord{\text{ZMod}}\left(\mathord{\text{ℓ}}^{r}\right)$ $u$, if $\left(u \mathbin{<\!|} c\left(\mathord{\cdot}\right)\right)$ belongs to $\mathord{\text{Z1}}\left(\mathord{\text{charRep}}\left(\mathord{\text{\_}}, \left(\mathord{\text{cycCharMod}}\left(\Omega, \mathord{\text{ℓ}}^{r}\right)^{e}\right)^{-1}\right)\right)$, then $u\left(b\right)$ equals $0$ (denoted by $h$), $b$ equals $0$.

$$
\begin{gathered}
\forall\, \mathord{\text{ℓ}},\; \left[\mathord{\text{ThePrime}}\left(\mathord{\text{ℓ}}\right)\right],\; E,\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{UnramCMField}}\left(E\right)\right],\; O, S, r, e, b, c,\; k : c \in \mathord{\text{evenClasses}}\left(\left(E := E\right), O, S, r, e\right),\; h : \forall\, u : \mathord{\text{\_}} \mathbin{\text{→+}} \mathord{\text{ZMod}}\left(\mathord{\text{ℓ}}^{r}\right),\quad \left(u \mathbin{<\!|} c\left(\mathord{\cdot}\right)\right) \in \mathord{\text{Z1}}\left(\mathord{\text{charRep}}\left(\mathord{\text{\_}}, \left(\mathord{\text{cycCharMod}}\left(\Omega, \mathord{\text{ℓ}}^{r}\right)^{e}\right)^{-1}\right)\right) \Longrightarrow u\left(b\right) = 0, \\
b = 0
\end{gathered}
$$

**Lean declaration (line 12)**

```lean
lemma eq_zero_of_mem_evenClasses {ℓ} [ThePrime ℓ] {E} [Field E] [UnramCMField E] {O S r e b c} (k :
  c ∈ evenClasses (E := E) O S r e) (h : ∀ u : _ →+ ZMod (ℓ ^ r),
  (u <| c ·) ∈ Z1 (charRep _ (cycCharMod Ω (ℓ ^ r) ^ e)⁻¹) → u b = 0) : b = 0
```

## `IsSplitPlace`

> A triple (w, A, σ): w a place of prime norm not above ℓ, A a place of Ω over w, σ a
> geometric Frobenius at A fixing μ_{ℓ^r}.

**Definition of the proposition**

For any parameter of type $\mathord{\text{FrobeniusDatum}}\left(E\right)$ $x$, $\uparrow \mathord{\text{ℓ}}$ does not belong to $\mathord{\text{x.w.1}}$ and $\mathord{\text{cycCharMod}}\left(\Omega, \mathord{\text{ℓ}}^{r}, \mathord{\text{x.frob}}\right)$ equals $1$.

$$
\begin{gathered}
\forall\, x : \mathord{\text{FrobeniusDatum}}\left(E\right), \\
\uparrow \mathord{\text{ℓ}} \notin \mathord{\text{x.w.1}} \land \mathord{\text{cycCharMod}}\left(\Omega, \mathord{\text{ℓ}}^{r}, \mathord{\text{x.frob}}\right) = 1
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
def IsSplitPlace (x : FrobeniusDatum E) := ↑ℓ ∉ x.w.1 ∧ cycCharMod Ω (ℓ ^ r) x.frob = 1
```

## `primeBelowPlus`

> The prime of the maximal real subfield E⁺ below w.

**Abbreviation**

define $\mathord{\text{primeBelowPlus}}$ as $\mathord{\text{w.below}}\left(\mathord{\text{maximalRealSubfield}}\left(E\right)\right)$.

$$
\mathord{\text{primeBelowPlus}} = \mathord{\text{w.below}}\left(\mathord{\text{maximalRealSubfield}}\left(E\right)\right)
$$

**Lean declaration (line 27)**

```lean
noncomputable abbrev primeBelowPlus := w.below (maximalRealSubfield E)
```

## `IsLaw`

> A locally constant z with values in ℤ/ℓ^r, on the kernel of cyc mod ℓ^r an odd homomorphism
> of twist e + 1, with a reciprocity law off the finite set T bounding the ramification of
> even cocycles of twist −e that vanish on Φ.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 32)**

```lean
structure IsLaw e (Φ : Set _) (T : Finset _) (z : Gal(Ω/E) → ZMod (ℓ ^ r)) where
  isLocallyConstant : IsLocallyConstant z
  map_conj_mul g a b : cycCharMod Ω (ℓ ^ r) a = 1 → cycCharMod Ω (ℓ ^ r) b = 1 →
    z (g * a * g⁻¹ * b) = cycCharMod Ω (ℓ ^ r) g ^ (e + 1) * z a + z b
  odd b : cycCharMod Ω (ℓ ^ r) b = 1 → z (conjGal b) = -z b
  reciprocity {J : Type} [Fintype J] (x : J → _) : Injective (primeBelowPlus <| x · |>.w) → (∀ j,
    IsSplitPlace r (x j) ∧ primeBelowPlus (x j).w ∉ T) → ∀ j, (∀ i ≠ j, z (x i).frob = 0) → ∀ O,
    ∀ c ∈ evenClasses O (.range (x · |>.w)) r e,
    (∀ g ∈ Φ, c g = 0) → ∀ n : ℕ, 2 * z (x j).frob ∣ n → n • c (x j).isPlaceOver.tameGenerator = 0
```

## `primeBelowPlus_star`

**Lemma**

$\mathord{\text{primeBelowPlus}}\left(\mathord{\text{star}}\left(w\right)\right)$ equals $\mathord{\text{primeBelowPlus}}\left(w\right)$.

$$
\mathord{\text{primeBelowPlus}}\left(\mathord{\text{star}}\left(w\right)\right) = \mathord{\text{primeBelowPlus}}\left(w\right)
$$

**Lean declaration (line 42)**

```lean
lemma primeBelowPlus_star : primeBelowPlus (star w) = primeBelowPlus w
```

## `exists_isLaw`

> Let E be stably unramified with ≥ 4 infinite places, r ≥ 1. Given Frobenii x_i fixing μ_{ℓ^r},
> at degree-one places off ℓ over distinct primes of E⁺, and at most as many y_i, some function z with
> `IsLaw` kills all y_i and takes a unit value on an element fixing μ_{ℓ^r}.

**Lemma**

For any parameter $r$, parameter $e$, parameter $I$, $k$, parameter of type $I \to \mathord{\text{FrobeniusDatum}}\left(E\right)$ $x$, parameter of type $\forall\, i,\quad \mathord{\text{IsSplitPlace}}\left(r, x\left(i\right)\right)$ $\mathord{\text{hx}}$, parameter of type $\mathord{\text{Injective}}\left(\left(\mathord{\text{primeBelowPlus}} \mathbin{<\!|} x\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.w}}\right)\right)$ $i$, parameter of type $\mathord{\text{Fin}}\left(k\right) \to \mathord{\text{\_}}$ $y$, assuming $0$ is less than $r$ (denoted by $\mathord{\text{hr}}$) and $4$ is less than or equal to $\mathord{\text{Fintype.card}}\left(\mathord{\text{InfinitePlace}}\left(E\right)\right)$ (denoted by $\mathord{\text{hf}}$) and $I$ is a finite type and $k$ is less than or equal to $\mathord{\text{Fintype.card}}\left(I\right)$ (denoted by $\mathord{\text{hI}}$), There exists parameter $z$, $T$ such that $\mathord{\text{IsLaw}}\left(r, e, \left(\mathord{\text{.range}}\left(\left(x\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.frob}}\right)\right)\right), T, z\right)$ holds and ((For any parameter $i$, $z\left(y\left(i\right)\right)$ equals $0$) and (There exists parameter $g$ such that $\mathord{\text{IsUnit}}\left(z\left(g\right)\right)$ holds and $\mathord{\text{cycCharMod}}\left(\Omega, \mathord{\text{ℓ}}^{r}, g\right)$ equals $1$)).

$$
\begin{gathered}
\forall\, r,\; e,\; \mathord{\text{hr}} : 0 < r,\; \mathord{\text{hf}} : 4 \le \mathord{\text{Fintype.card}}\left(\mathord{\text{InfinitePlace}}\left(E\right)\right),\; I, k,\; \left[\mathord{\text{Fintype}}\left(I\right)\right],\; \mathord{\text{hI}} : k \le \mathord{\text{Fintype.card}}\left(I\right),\; x : I \to \mathord{\text{FrobeniusDatum}}\left(E\right),\; \mathord{\text{hx}} : \forall\, i,\quad \mathord{\text{IsSplitPlace}}\left(r, x\left(i\right)\right),\; i : \mathord{\text{Injective}}\left(\left(\mathord{\text{primeBelowPlus}} \mathbin{<\!|} x\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.w}}\right)\right),\; y : \mathord{\text{Fin}}\left(k\right) \to \mathord{\text{\_}}, \\
\exists\, z, T,\quad \mathord{\text{IsLaw}}\left(r, e, \left(\mathord{\text{.range}}\left(\left(x\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.frob}}\right)\right)\right), T, z\right) \land \left(\forall\, i,\quad z\left(y\left(i\right)\right) = 0\right) \land \left(\exists\, g,\quad \mathord{\text{IsUnit}}\left(z\left(g\right)\right) \land \mathord{\text{cycCharMod}}\left(\Omega, \mathord{\text{ℓ}}^{r}, g\right) = 1\right)
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
lemma exists_isLaw {r} e (hr : 0 < r) (hf : 4 ≤ Fintype.card (InfinitePlace E)) {I k}
  [Fintype I] (hI : k ≤ Fintype.card I) {x : I → FrobeniusDatum E} (hx : ∀ i, IsSplitPlace r (x i))
    (i : Injective (primeBelowPlus <| x · |>.w)) (y : Fin k → _) : ∃ z T, IsLaw r e (.range
  (x · |>.frob)) T z ∧ (∀ i, z (y i) = 0) ∧ ∃ g, IsUnit (z g) ∧ cycCharMod Ω (ℓ ^ r) g = 1
```

## Lean context

```lean
open Classical Finset Function NumberField selmerZ1 Subgroup IsCMField

variable {ℓ} [ThePrime ℓ] {E : Type} [Field E] [UnramCMField E] (r : ℕ) (w : FinPlace E)
```
