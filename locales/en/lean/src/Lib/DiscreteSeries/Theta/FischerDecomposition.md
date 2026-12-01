# Mathematical notes on `FischerDecomposition.lean`

Source file `src/Lib/DiscreteSeries/Theta/FischerDecomposition.lean`

Declarations identified: 14.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Theta correspondence of discrete series for real unitary dual pairs; joint harmonics
> (known result; see Lib.DiscreteSeries.Theta.LocalThetaCorrespondence).
> 
> This file: Swap symmetry, vacuum weight, Laplacians and Fischer inner product for Howe's
> argument.

## `IsMatch.swap`

> If l, l' match for the data (σ, ε, ε', γ, γ'), then l', l match for the swapped data (−σ, ε', ε,
> γ', γ).

**Lemma**

if $\mathord{\text{IsMatch}}\left(T, l, l'\right)$ holds, then $\mathord{\text{IsMatch}}\left(\mathord{\text{T.swap}}, l', l\right)$ holds.

$$
\begin{gathered}
\mathord{\text{IsMatch}}\left(T, l, l'\right)\;\Longrightarrow \\
\mathord{\text{IsMatch}}\left(\mathord{\text{T.swap}}, l', l\right)
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma IsMatch.swap : IsMatch T l l' → IsMatch T.swap l' l
```

## `IsJointHarmonic.swap`

> A joint harmonic P for (σ, ε, ε', γ, γ', l, l') is, with rows and columns exchanged, a joint
> harmonic for (−σ, ε', ε, γ', γ, l', l).

**Lemma**

For any parameter of type $\mathord{\text{IsJointHarmonic}}\left(T, l, l', P\right)$ $h$, $\mathord{\text{IsJointHarmonic}}\left(\mathord{\text{T.swap}}, l', l, P\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsJointHarmonic}}\left(T, l, l', P\right), \\
\mathord{\text{IsJointHarmonic}}\left(\mathord{\text{T.swap}}, l', l, P\right)
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
lemma IsJointHarmonic.swap (h : IsJointHarmonic T l l' P) : IsJointHarmonic T.swap l' l P
```

## `oscRows_E_eq_polarisation_sub`

> For ε_a = ε_b, the row operator E_ab sends P to Σ X_ac ∂_bc P over the columns c of sign +1,
> minus Σ X_bc ∂_ac P over those of sign −1, plus δ_ab times the vacuum weight times P.

**Lemma**

assuming $\varepsilon\left(a\right)$ equals $\varepsilon\left(b\right)$ (denoted by $q$), $\mathord{\text{T.oscRows.E}}\left(a, b, P\right)$ equals $\mathord{\text{T.polarisation}}\left(P, a, b, 1\right) - \mathord{\text{T.polarisation}}\left(P, b, a, -1\right) + \mathord{\text{ite}}\left(a = b, \left(\mathord{\text{T.vacuumWeight}}\left(\varepsilon\left(a\right)\right) : \mathbb{C}\right), 0\right) \cdot P$.

$$
\begin{gathered}
\forall\, q : \varepsilon\left(a\right) = \varepsilon\left(b\right), \\
\mathord{\text{T.oscRows.E}}\left(a, b, P\right) = \mathord{\text{T.polarisation}}\left(P, a, b, 1\right) - \mathord{\text{T.polarisation}}\left(P, b, a, -1\right) + \mathord{\text{ite}}\left(a = b, \left(\mathord{\text{T.vacuumWeight}}\left(\varepsilon\left(a\right)\right) : \mathbb{C}\right), 0\right) \cdot P
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
lemma oscRows_E_eq_polarisation_sub (q : ε a = ε b) : T.oscRows.E a b P =
  T.polarisation P a b 1 - T.polarisation P b a (-1) + ite (a =
  b) (T.vacuumWeight (ε a) : ℂ) 0 • P
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{NormedAddCommGroup}}\left(\mathord{\text{MvPolynomial}}\left(\iota, \mathbb{C}\right)\right)$.

$$
\mathord{\text{NormedAddCommGroup}}\left(\mathord{\text{MvPolynomial}}\left(\iota, \mathbb{C}\right)\right)
$$

**Lean declaration (line 44)**

```lean
scoped instance : NormedAddCommGroup (MvPolynomial ι ℂ)
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{InnerProductSpace}}\left(\mathbb{C}, \mathord{\text{MvPolynomial}}\left(\iota, \mathbb{C}\right)\right)$.

$$
\mathord{\text{InnerProductSpace}}\left(\mathbb{C}, \mathord{\text{MvPolynomial}}\left(\iota, \mathbb{C}\right)\right)
$$

**Lean declaration (line 49)**

```lean
scoped instance : InnerProductSpace ℂ (MvPolynomial ι ℂ)
```

## `inner_X_mul`

This declaration is shown in the original Lean. Unsupported term ⟪.

**Lean declaration (line 51)**

```lean
@[scoped simp] lemma inner_X_mul : ⟪X b * P, Q⟫_ℂ = ⟪P, pderiv b Q⟫_ℂ ∧ ⟪P,
  X b * Q⟫_ℂ = ⟪pderiv b P,
  Q⟫_ℂ := by simp [inner, fockPairing_mul_X, mul_comm (X b), fockPairing_comm (map _ _), pderiv_map]
```

## `polyDegreeLE`

> For an integer j, the space of complex polynomials of total degree at most j in variables
> indexed by ι.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 57)**

```lean
def polyDegreeLE (j : ℤ) := @restrictSupport ι ℂ _ {d | d.degree ≤ j}
```

## `Instance 3`

**Typeclass instance**

Given $\iota$ is a finite type, provide an instance of $\mathord{\text{Module.Finite}}\left(\mathbb{C}, \mathord{@}\mathord{\text{polyDegreeLE}}\left(\iota, j\right)\right)$.

$$
\mathord{\text{Module.Finite}}\left(\mathbb{C}, \mathord{@}\mathord{\text{polyDegreeLE}}\left(\iota, j\right)\right)
$$

**Lean declaration (line 59)**

```lean
instance [Fintype ι] : Module.Finite ℂ (@polyDegreeLE ι j)
```

## `glOp_mem_polyDegreeLE`

**Lemma**

if $P$ belongs to $\mathord{\text{polyDegreeLE}}\left(j\right)$ and $j + \eta\left(a\right)$ is less than or equal to $i + \eta\left(b\right)$, then $\mathord{\text{glOp}}\left(\eta, a, b, P\right)$ belongs to $\mathord{\text{polyDegreeLE}}\left(i\right)$.

$$
\begin{gathered}
P \in \mathord{\text{polyDegreeLE}}\left(j\right)\;\Longrightarrow \\
j + \eta\left(a\right) \le i + \eta\left(b\right)\;\Longrightarrow \\
\mathord{\text{glOp}}\left(\eta, a, b, P\right) \in \mathord{\text{polyDegreeLE}}\left(i\right)
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
lemma glOp_mem_polyDegreeLE : P ∈ polyDegreeLE j → j + η a ≤ i + η b →
  glOp η a b P ∈ polyDegreeLE i
```

## `perpInDegree`

> The polynomials of degree at most j that are orthogonal, for the Fischer inner product, to
> all elements of G of degree at most j.

**Abbreviation**

Given parameter $j$, $G$, define $\mathord{\text{perpInDegree}}\left(j, G\right)$ as $\left(\mathord{@}\mathord{\text{polyDegreeLE}}\left(\iota, j\right) \sqcap G\right)\left(\mathord{\text{ᗮ}}\right) \sqcap \mathord{\text{polyDegreeLE}}\left(j\right)$.

$$
\mathord{\text{perpInDegree}}\left(j, G\right) = \left(\mathord{@}\mathord{\text{polyDegreeLE}}\left(\iota, j\right) \sqcap G\right)\left(\mathord{\text{ᗮ}}\right) \sqcap \mathord{\text{polyDegreeLE}}\left(j\right)
$$

**Lean declaration (line 68)**

```lean
abbrev perpInDegree j G := (@polyDegreeLE ι j ⊓ G)ᗮ ⊓ polyDegreeLE j
```

## `eq_zero_of_mem_perpInDegree`

**Lemma**

assuming $P$ belongs to $\mathord{\text{perpInDegree}}\left(j, N\right)$ (denoted by $h$), if $P$ belongs to $N$, then $P$ equals $0$.

$$
\begin{gathered}
\forall\, h : P \in \mathord{\text{perpInDegree}}\left(j, N\right), \\
P \in N\;\Longrightarrow \\
P = 0
\end{gathered}
$$

**Lean declaration (line 70)**

```lean
lemma eq_zero_of_mem_perpInDegree (h : P ∈ perpInDegree j N) : P ∈ N → P = 0
```

## `fockLaplacian_eq_zero`

> Fischer decomposition: let G contain the polynomials of degree ≤ j−1 and the row-action images
> of those of degree ≤ j−2. If P of degree ≤ j is orthogonal to G in degree ≤ j, then the Laplacian
> `FockDualPair.fockLaplacian` a b of P vanishes whenever ε_a ≠ ε_b.

**Lemma**

assuming For any parameter $k$, if $k$ is less than $j$, then $\mathord{\text{polyDegreeLE}}\left(k\right)$ is less than or equal to $G$ (denoted by $\mathord{\text{ih}}$) and $P$ belongs to $\mathord{\text{perpInDegree}}\left(j, G\right)$ (denoted by $h$) and $\varepsilon\left(a\right)$ does not equal $\varepsilon\left(b\right)$ (denoted by $o$) and $Q$ equals $\mathord{\text{T.fockLaplacian}}\left(a, b, P\right)$ (denoted by $s$) and if $Q$ belongs to $G$, then $\mathord{\text{T.oscRows.E}}\left(b, a, Q\right)$ belongs to $G$ (denoted by $g$), $Q$ equals $0$.

$$
\begin{gathered}
\forall\, \mathord{\text{ih}} : \forall\, k,\quad k < j \Longrightarrow \mathord{\text{polyDegreeLE}}\left(k\right) \le G,\; h : P \in \mathord{\text{perpInDegree}}\left(j, G\right),\; o : \varepsilon\left(a\right) \ne \varepsilon\left(b\right),\; s : Q = \mathord{\text{T.fockLaplacian}}\left(a, b, P\right),\; g : Q \in G \to \mathord{\text{T.oscRows.E}}\left(b, a, Q\right) \in G, \\
Q = 0
\end{gathered}
$$

**Lean declaration (line 76)**

```lean
lemma fockLaplacian_eq_zero (ih : ∀ k < j, polyDegreeLE k ≤ G) (h : P ∈ perpInDegree j G) (o :
  ε a ≠ ε b) (s : Q = T.fockLaplacian a b P) (g : Q ∈ G → T.oscRows.E b a Q ∈ G) : Q = 0
```

## `fockLaplacian_eq_zero_of_isKHighest`

> Let P be K-highest of weight ν for the oscillator action on rows, Q_ab = Σ ∂_{ac}∂_{bc}P
> over c with σε_aε'_c = +. If no nonzero Q_ab, ε_a ≠ ε_b, is K-highest of weight ν − e_a +
> e_b, all these Q_ab vanish.

**Lemma**

For any parameter of type $\mathord{\text{l.IsKHighest}}\left(\mathord{\text{T.oscRows}}, \nu, P\right)$ $W$, assuming For any parameter $a$, $b$, if $\varepsilon\left(a\right)$ does not equal $\varepsilon\left(b\right)$ and $\mathord{\text{l.IsKHighest}}\left(\mathord{\text{T.oscRows}}, \nu + \mathord{\text{single}}\left(a, 1\right) - \mathord{\text{single}}\left(b, 1\right), \mathord{\text{T.fockLaplacian}}\left(a, b, P\right)\right)$ holds, then $\mathord{\text{T.fockLaplacian}}\left(a, b, P\right)$ equals $0$ (denoted by $H$), $\mathord{\text{T.IsRowHarmonic}}\left(P\right)$ holds.

$$
\begin{gathered}
\forall\, W : \mathord{\text{l.IsKHighest}}\left(\mathord{\text{T.oscRows}}, \nu, P\right),\; H : \forall\, a, b,\quad \varepsilon\left(a\right) \ne \varepsilon\left(b\right) \Longrightarrow \mathord{\text{l.IsKHighest}}\left(\mathord{\text{T.oscRows}}, \nu + \mathord{\text{single}}\left(a, 1\right) - \mathord{\text{single}}\left(b, 1\right), \mathord{\text{T.fockLaplacian}}\left(a, b, P\right)\right) \Longrightarrow \mathord{\text{T.fockLaplacian}}\left(a, b, P\right) = 0, \\
\mathord{\text{T.IsRowHarmonic}}\left(P\right)
\end{gathered}
$$

**Lean declaration (line 90)**

```lean
lemma fockLaplacian_eq_zero_of_isKHighest (W : l.IsKHighest T.oscRows ν P) (H : ∀ a b, ε a ≠ ε b →
  l.IsKHighest T.oscRows (ν + single a 1 - single b 1) (T.fockLaplacian a b P) →
  T.fockLaplacian a b P = 0) : T.IsRowHarmonic P
```

## `mapsTo_perpInDegree`

**Lemma**

assuming $\varepsilon\left(a\right)$ equals $\varepsilon\left(b\right)$ (denoted by $h$) and $N$ is less than or equal to $\mathord{\text{G.comap}}\left(\mathord{\text{T.oscRows.E}}\left(b, a\right)\right)$ (denoted by $S$), $\mathord{\text{Set.MapsTo}}\left(\mathord{\text{T.oscRows.E}}\left(a, b\right), \mathord{\text{perpInDegree}}\left(j, G\right), \mathord{\text{perpInDegree}}\left(j, N\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \varepsilon\left(a\right) = \varepsilon\left(b\right),\; S : N \le \mathord{\text{G.comap}}\left(\mathord{\text{T.oscRows.E}}\left(b, a\right)\right), \\
\mathord{\text{Set.MapsTo}}\left(\mathord{\text{T.oscRows.E}}\left(a, b\right), \mathord{\text{perpInDegree}}\left(j, G\right), \mathord{\text{perpInDegree}}\left(j, N\right)\right)
\end{gathered}
$$

**Lean declaration (line 100)**

```lean
lemma mapsTo_perpInDegree (h : ε a = ε b) (S : N ≤ G.comap (T.oscRows.E b a)) :
  Set.MapsTo (T.oscRows.E a b) (perpInDegree j G) (perpInDegree j N)
```

## Lean context

```lean
noncomputable section

open MvPolynomial Finset InnerProductSpace Submodule Int Complex ComplexOrder Pi

section

variable {R C ι} [Fintype R] [Fintype C] {ε ε'} {T : @FockDualPair R C ε ε' ι}
  {l' a η i N G j ν b} {l : HCParam ε} {P Q : MvPolynomial ι ℂ}

namespace Fischer

attribute [scoped simp] raiseOp lowerOp GlModule.E units_ne_iff_eq_neg DFunLike.ite_apply
  HCParam.IsKHighest IsHarmonic
  mem_restrictSupport_iff Set.subset_def coeff_pderiv pairSign coeff_X_mul' ite_and fockLaplacian
```
