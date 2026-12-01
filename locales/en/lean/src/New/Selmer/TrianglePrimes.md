# Mathematical notes on `TrianglePrimes.lean`

Source file `src/New/Selmer/TrianglePrimes.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> Triangular Taylor–Wiles primes controlling the even classes. A count over the real subfield
> gives reciprocity laws for even classes in Tate twists, and Taylor–Wiles primes, equally many at
> every ℓ-power level, are chosen so that each new Frobenius kills the earlier laws but not the new
> one, which lets the even classes be removed without any bound for them. Tame ramification governed
> by Frobenius in the Kummer field of units and the inductive choice of primes at every level are
> known. Related work: Gras–Munnier, Extensions cycliques T-totalement ramifiées, 1998;
> Hajir–Maire–Ramakrishna, Tame Z/pZ-extensions with prescribed ramification, 2022; Taylor–Wiles,
> Ring-theoretic properties of certain Hecke algebras, 1995; Darmon–Diamond–Taylor, Fermat's Last
> Theorem (2.19), 1995; Dotto–Thorne, Residually reducible representations of rank 2, 2026.
> 
> This file: Taylor-Wiles primes in triangular form controlling the even classes.

## `exists_isPrimeTriangle`

> Let E ⊂ ℚ(ζ_N) have ≥ 4 infinite places, N + t < y, cyc(γ)^a − 1 ∣ ℓ^h for 0 < a < t, ℓ ≤ y² or
> h = 0, and W contain, for all ν and g, most Frobenii near δ^(ℓ^ν)·g for some δ with cyc(δ) = 1. Then
> some finite ordered J with types ty carries, for each ν ≥ 1, Taylor–Wiles places of norm ≡ 1 mod
> ℓ^ν, with Frobenii in W, satisfying `IsPrimeTriangle` for γ⁻¹, yh, y²²h.
> 
> Triangular Taylor–Wiles primes controlling the even classes.

**Lemma**

For any parameter $\mathord{\text{ℓ}}$, $E$, parameter $t$, parameter $N$, $y$, $h$, $\gamma$, parameter $W$, assuming an instance of $\mathord{\text{ThePrime}}\left(\mathord{\text{ℓ}}\right)$ is available and $E$ is a field and an instance of $\mathord{\text{UnramCMField}}\left(E\right)$ is available and $N$ is nonzero and For any parameter $x$, $\mathord{\text{algebraMap}}\left(E, \Omega, x\right)$ belongs to $\mathord{\text{cycloField}}\left(N\right)$ (denoted by $\mathord{\text{hE}}$) and $N + t$ is less than $y$ (denoted by $\mathord{\text{hN}}$) and For any parameter $a$, if $a$ belongs to $\mathord{\text{Set.Ioo}}\left(0, t\right)$, then $\left(\mathord{\text{cycChar}}\left(\Omega, \mathord{\text{ℓ}}, \gamma\right)^{a}\right).1 - 1$ divides $\mathord{\text{ℓ}}^{h}$ (denoted by $\mathord{\text{hh}}$) and $\mathord{\text{ℓ}}$ is less than or equal to $y^{2}$ or $h$ equals $0$ (denoted by $\mathord{\text{hy}}$) and $4$ is less than or equal to $\mathord{\text{numInfPlaces}}\left(E\right)$ (denoted by $\mathord{\text{hf}}$) and For any parameter $\nu$, $g$, There exists parameter $\delta$ such that $\mathord{\text{cycChar}}\left(\Omega, \mathord{\text{ℓ}}, \delta\right)$ equals $1$ and $W$ belongs to $\mathord{\text{mostFrobeniiAt}}\left(E, \delta^{\mathord{\text{ℓ}}^{\nu}} \cdot g\right)$ (denoted by $\mathord{\text{hW}}$), There exists parameter $J$ such that There exists parameter of type $\mathord{\text{Fintype}}\left(J\right)$ $\mathord{\text{\_}}$, parameter of type $\mathord{\text{LinearOrder}}\left(J\right)$ $\mathord{\text{\_}}$ such that There exists parameter $\mathord{\text{ty}}$ such that For any parameter $\nu$, if $\nu$ is greater than $0$, then There exists parameter of type $\mathord{\text{TaylorWilesPlaces}}\left(E, J, \mathord{\text{ℓ}}^{\nu}\right)$ $Q$ such that $\mathord{\text{IsPrimeTriangle}}\left(\nu, \mathord{\text{Q.w}}, \left(\mathord{\text{Q.frobData}}\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.isPlaceOver.tameGenerator}}\right), \left(\mathord{\text{Q.frobData}}\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.frob}}\right), \gamma^{-1}, t, \mathord{\text{ty}}, y \cdot h, y^{22} \cdot h\right)$ holds and (For any parameter $j$, $\mathord{\text{Q.frobData}}\left(j\right)$ belongs to $W$).

$$
\begin{gathered}
\forall\, \mathord{\text{ℓ}}, E,\; \left[\mathord{\text{ThePrime}}\left(\mathord{\text{ℓ}}\right)\right],\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{UnramCMField}}\left(E\right)\right],\; t,\; N, y, h, \gamma,\; \left[N\ne 0\right],\; \mathord{\text{hE}} : \forall\, x,\quad \mathord{\text{algebraMap}}\left(E, \Omega, x\right) \in \mathord{\text{cycloField}}\left(N\right),\; \mathord{\text{hN}} : N + t < y,\; \mathord{\text{hh}} : \forall\, a,\quad a \in \mathord{\text{Set.Ioo}}\left(0, t\right) \Longrightarrow \left(\mathord{\text{cycChar}}\left(\Omega, \mathord{\text{ℓ}}, \gamma\right)^{a}\right).1 - 1 \mid \mathord{\text{ℓ}}^{h},\; \mathord{\text{hy}} : \mathord{\text{ℓ}} \le y^{2} \lor h = 0,\; \mathord{\text{hf}} : 4 \le \mathord{\text{numInfPlaces}}\left(E\right),\; W,\; \mathord{\text{hW}} : \forall\, \nu, g,\quad \exists\, \delta,\quad \mathord{\text{cycChar}}\left(\Omega, \mathord{\text{ℓ}}, \delta\right) = 1 \land W \in \mathord{\text{mostFrobeniiAt}}\left(E, \delta^{\mathord{\text{ℓ}}^{\nu}} \cdot g\right), \\
\exists\, J,\quad \exists\, \mathord{\text{\_}} : \mathord{\text{Fintype}}\left(J\right),\;\mathord{\text{\_}} : \mathord{\text{LinearOrder}}\left(J\right),\quad \exists\, \mathord{\text{ty}},\quad \forall\, \nu,\quad \nu > 0 \Longrightarrow \left(\exists\, Q : \mathord{\text{TaylorWilesPlaces}}\left(E, J, \mathord{\text{ℓ}}^{\nu}\right),\quad \mathord{\text{IsPrimeTriangle}}\left(\nu, \mathord{\text{Q.w}}, \left(\mathord{\text{Q.frobData}}\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.isPlaceOver.tameGenerator}}\right), \left(\mathord{\text{Q.frobData}}\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.frob}}\right), \gamma^{-1}, t, \mathord{\text{ty}}, y \cdot h, y^{22} \cdot h\right) \land \left(\forall\, j,\quad \mathord{\text{Q.frobData}}\left(j\right) \in W\right)\right)
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
lemma exists_isPrimeTriangle {ℓ E} [ThePrime ℓ] [Field E] [UnramCMField E] t {N y h γ} [NeZero N]
  (hE : ∀ x, algebraMap E Ω x ∈ cycloField N) (hN : N + t < y) (hh : ∀ a ∈ Set.Ioo 0 t,
  (cycChar Ω ℓ γ ^ a).1 - 1 ∣ ℓ ^ h) (hy : ℓ ≤ y ^ 2 ∨ h = 0) (hf : 4 ≤ numInfPlaces E) {W} (hW :
  ∀ ν g, ∃ δ, cycChar Ω ℓ δ = 1 ∧ W ∈ mostFrobeniiAt E (δ ^ ℓ ^ ν * g)) : ∃ J,
  ∃ (_ : Fintype J) (_ : LinearOrder J), ∃ ty, ∀ ν > 0, ∃ Q : TaylorWilesPlaces E J (ℓ ^
  ν), IsPrimeTriangle ν Q.w (Q.frobData · |>.isPlaceOver.tameGenerator) (Q.frobData · |>.frob) γ⁻¹ t
  ty (y * h) (y ^ 22 * h) ∧ ∀ j, Q.frobData j ∈ W
```

## Lean context

```lean
open Function Finset Fintype Filter PadicInt WellFoundedLT Classical
```
