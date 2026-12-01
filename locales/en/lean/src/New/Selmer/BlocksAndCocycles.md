# Mathematical notes on `BlocksAndCocycles.lean`

Source file `src/New/Selmer/BlocksAndCocycles.lean`

Declarations identified: 5.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Crystalline losses above ℓ are affordable (see New.Selmer.RibetElement).
> 
> This file: Cocycles obeying relations among u(g)-1, extension by Artin-Rees; blocks of a lift.

## `obeyingCocycles`

> The cocycles c: G → (O/a)^d for ρ, continuous or not, with Σθ(g)c(g) = 0 for every finitely
> supported θ: G → O such that Σθ(g)(u_x(g) − 1) = 0 for all x.

This declaration is shown in the original Lean. Unsupported term ⨅.

**Lean declaration (line 16)**

```lean
def obeyingCocycles (a : O) := obeying (cocycleRels ρ) (QuotSpan a) ⊓
  ⨅ θ ∈ (linearCombination O fun g ↦ (u · g - 1)).ker, ((bilinearCombination O O).flip θ).ker
```

## `obeyingCocycles.exists_graph_subrepresentation`

> By Artin–Rees: a cocycle c mod a that obeys the relations among the u_x(g) − 1 is, for some k,
> the value at (u(g) − 1) + a^k v (any v) of an equivariant map defined on a subrepresentation; Y is
> its graph.

**Lemma**

For any parameter $a$, $c$, assuming $c$ belongs to $\mathord{\text{obeyingCocycles}}\left(u, \rho, a\right)$ (denoted by $h$), There exists parameter $k$ such that There exists parameter of type $\mathord{\text{Subrepresentation}}\left(\mathord{\text{.prod}}\left(\mathord{\text{actionRep}}\left(O, \mathord{\text{\_}}, \mathord{\text{.pi}}\left(u\right)\right), \mathord{\text{actionRep}}\left(O, \mathord{\text{\_}}, \rho\right)\right)\right)$ $Y$ such that $\left(\left(\mathord{\cdot}.1.1 : \mathord{\text{Y.1}} \to \mathord{\text{\_}}\right)\right).\mathord{\text{Injective}}$ holds and (For any parameter $g$, $v$, $\left(\left(u\left(\mathord{\cdot}, g\right) - 1\right) + a^{k} \cdot v, c\left(g\right)\right)$ belongs to $Y$).

$$
\begin{gathered}
\forall\, a, c,\; h : c \in \mathord{\text{obeyingCocycles}}\left(u, \rho, a\right), \\
\exists\, k,\quad \exists\, Y : \mathord{\text{Subrepresentation}}\left(\mathord{\text{.prod}}\left(\mathord{\text{actionRep}}\left(O, \mathord{\text{\_}}, \mathord{\text{.pi}}\left(u\right)\right), \mathord{\text{actionRep}}\left(O, \mathord{\text{\_}}, \rho\right)\right)\right),\quad \left(\left(\mathord{\cdot}.1.1 : \mathord{\text{Y.1}} \to \mathord{\text{\_}}\right)\right).\mathord{\text{Injective}} \land \left(\forall\, g, v,\quad \left(\left(u\left(\mathord{\cdot}, g\right) - 1\right) + a^{k} \cdot v, c\left(g\right)\right) \in Y\right)
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
lemma obeyingCocycles.exists_graph_subrepresentation {a c} (h : c ∈ obeyingCocycles u ρ a) : ∃ k,
  ∃ Y : Subrepresentation (.prod (actionRep O _ (.pi u)) (actionRep O _ ρ)),
  (·.1.1 : Y.1 → _).Injective ∧ ∀ g v, ((u · g - 1) + a ^ k • v, c g) ∈ Y
```

## `RowBlockIndex`

> The index sets of the blocks of a row plus string: r for the row, one point for each of the
> t characters.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 41)**

```lean
def RowBlockIndex (r : Type) {t} : Option (Fin t) → Type | none => r | _ => Unit
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{Fintype}}\left(\mathord{@}\mathord{\text{RowBlockIndex}}\left(d, t, i\right)\right)$.

$$
\mathord{\text{Fintype}}\left(\mathord{@}\mathord{\text{RowBlockIndex}}\left(d, t, i\right)\right)
$$

**Lean declaration (line 46)**

```lean
instance : Fintype (@RowBlockIndex d t i)
```

## `blockRep`

> Family of block representations of Gal(Ω/E) over O: T for the distinguished block and the
> character cyc^{-e} for the block e<t.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 50)**

```lean
def blockRep : ∀ i, Gal(Ω/E) →* Matrix (@RowBlockIndex d t i) (RowBlockIndex d i) O
  | none => T | .some e => tateTwist ℓ E _ e
```

## Lean context

```lean
noncomputable section

open Matrix LinearMap Module Submodule Finsupp Ideal

variable {O X G σ d} [CommRing O] [Group G] [Fintype σ] [Fintype d] (u : X → G →* Matrix σ σ O)
  (ρ : G →* Matrix d d O) [Finite X] [IsNoetherianRing O]

variable {t ℓ} [ThePrime ℓ] {E} [Field E] [EmbeddedNumberField E] {O :
  CoeffRing ℓ} (T : Gal(Ω/E) →* Matrix d d O) (i)
```
