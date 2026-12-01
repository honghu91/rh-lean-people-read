# Mathematical notes on `SplittingCharExists.lean`

Source file `src/Lib/ClassField/HeckeCharacter/SplittingCharExists.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> Known result: Algebraic Hecke characters (type A₀) and the extension of the quadratic character
> of a CM field. The result is stated here for tamely ramified characters of the norm-one torus of a
> CM field. The extension of the quadratic character is everywhere unramified of weight one, which
> holds for the fields used here and not in general. Source: A. Weil, On a certain type of characters
> of the idèle-class group of an algebraic number-field, Tokyo–Nikko symposium 1955 (1956); exposition
> A. Raghuram, Notes on the arithmetic of Hecke L-functions, arXiv:2207.03399, §4.
> 
> This file: Existence of an unramified splitting Hecke character of a CM field.

## `nonempty_splittingChar`

> Let the CM field E be stably unramified (`StablyUnram`), and let every root of unity of E be
> δ/δ̄ for some unit δ with ∏_w Φ_w(δ) = 1. Then E has a splitting character (`SplittingChar`).
> 
> Known result: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM
> field.

**Lemma**

For any type $E$, assuming $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available and an instance of $\mathord{\text{StablyUnram}}\left(E\right)$ is available and For any parameter $y$, if $\mathord{\text{IsOfFinOrder}}\left(y\right)$ holds, then There exists parameter of type $\mathord{\text{𝓞}}\left(E, \mathord{\text{ˣ}}\right)$ $\delta$ such that $\prod_{w} \Phi\left(w, \left(\delta : E\right)\right)$ equals $1$ and $y \cdot \mathord{\text{star}}\left(\left(\delta : E\right)\right)$ equals $\delta$ (denoted by $\mathord{\text{hE}}$), $\mathord{\text{Nonempty}}\left(\mathord{\text{SplittingChar}}\left(E\right)\right)$ holds.

$$
\begin{gathered}
\forall\, E : \mathord{\text{Type}},\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; \left[\mathord{\text{StablyUnram}}\left(E\right)\right],\; \mathord{\text{hE}} : \forall\, y,\quad \mathord{\text{IsOfFinOrder}}\left(y\right) \Longrightarrow \left(\exists\, \delta : \mathord{\text{𝓞}}\left(E, \mathord{\text{ˣ}}\right),\quad \prod_{w} \Phi\left(w, \left(\delta : E\right)\right) = 1 \land y \cdot \mathord{\text{star}}\left(\left(\delta : E\right)\right) = \delta\right), \\
\mathord{\text{Nonempty}}\left(\mathord{\text{SplittingChar}}\left(E\right)\right)
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
lemma nonempty_splittingChar {E : Type} [Field E] [CMType E] [StablyUnram E] (hE : ∀ y, IsOfFinOrder
  y → ∃ δ : (𝓞 E)ˣ, ∏ w, Φ w (δ : E) = 1 ∧ y * star (δ : E) = δ) : Nonempty (SplittingChar E)
```

## Lean context

```lean
open NumberField Units Finset Complex ComplexOrder Embeddings Circle Function Submonoid
```
