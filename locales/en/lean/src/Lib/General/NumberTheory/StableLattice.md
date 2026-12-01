# Mathematical notes on `StableLattice.lean`

Source file `src/Lib/General/NumberTheory/StableLattice.lean`

Declarations identified: 16.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic number theory (textbook or folklore).
> 
> Part of: Pseudocharacters, Brauer–Nesbitt, Clifford; compact subgroups of GL_n stabilise a lattice
> (known result; see Lib.GaloisRep.Pseudocharacter.FibreSum).
> 
> This file: Integer rings of finite Galois extensions of Q_ℓ: DVR, compact, directed; length versus
> cardinality. Compact groups in GL_n of l-adic closure stabilise a lattice; integral characteristic
> polynomials.

## `card_eq_pow_length`

**Lemma**

For any natural number $\mathord{\text{ℓ}}$, type $X$, parameter $h$, assuming an instance of $\mathord{\text{ThePrime}}\left(\mathord{\text{ℓ}}\right)$ is available and $R$ is a commutative ring and an instance of $\mathord{\text{PadicIntegerRing}}\left(R, \mathord{\text{ℓ}}\right)$ is available and an instance of $\mathord{\text{AddCommGroup}}\left(X\right)$ is available and an instance of $\mathord{\text{Module}}\left(R, X\right)$ is available, $\mathord{\text{Nat.card}}\left(X\right)$ equals $\mathord{\text{.card}}\left(\mathord{\text{ResidueField}}\left(R\right)\right)^{\mathord{\text{length}}\left(R, X\right).\mathord{\text{lift}}\left(h\right)}$.

$$
\begin{gathered}
\forall\, \mathord{\text{ℓ}}\in \mathbb{N},\; \left[\mathord{\text{ThePrime}}\left(\mathord{\text{ℓ}}\right)\right],\; X : \mathord{\text{Type}},\; \left[\mathord{\text{CommRing}}\left(R\right)\right],\; \left[f : \mathord{\text{PadicIntegerRing}}\left(R, \mathord{\text{ℓ}}\right)\right],\; \left[\mathord{\text{AddCommGroup}}\left(X\right)\right],\; \left[\mathord{\text{Module}}\left(R, X\right)\right],\; h, \\
\mathord{\text{Nat.card}}\left(X\right) = \mathord{\text{.card}}\left(\mathord{\text{ResidueField}}\left(R\right)\right)^{\mathord{\text{length}}\left(R, X\right).\mathord{\text{lift}}\left(h\right)}
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
lemma card_eq_pow_length (ℓ : ℕ) [ThePrime ℓ] {X : Type} [CommRing R] [f : PadicIntegerRing R ℓ]
  [AddCommGroup X] [Module R X] h : Nat.card X = .card (ResidueField R) ^ (length R X).lift h
```

## `length_le_of_card_dvd_or_le`

**Lemma**

assuming $R$ is a commutative ring and an instance of $\mathord{\text{PadicIntegerRing}}\left(R, \mathord{\text{ℓ}}\right)$ is available and an instance of $\mathord{\text{AddCommGroup}}\left(X\right)$ is available and an instance of $\mathord{\text{Module}}\left(R, X\right)$ is available and an instance of $\mathord{\text{AddCommGroup}}\left(Y\right)$ is available and an instance of $\mathord{\text{Module}}\left(R, Y\right)$ is available and $\mathord{\text{Nat.card}}\left(X\right)$ divides $\mathord{\text{.card}}\left(Y\right)$ or ($\mathord{\text{Nat.card}}\left(X\right)$ is less than or equal to $\mathord{\text{.card}}\left(Y\right)$ and $\mathord{\text{Finite}}\left(X\right)$ holds) (denoted by $d$), $\mathord{\text{length}}\left(R, X\right)$ is less than or equal to $\mathord{\text{length}}\left(R, Y\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{CommRing}}\left(R\right)\right],\; \left[f : \mathord{\text{PadicIntegerRing}}\left(R, \mathord{\text{ℓ}}\right)\right],\; \left[\mathord{\text{AddCommGroup}}\left(X\right)\right],\; \left[\mathord{\text{Module}}\left(R, X\right)\right],\; \left[\mathord{\text{AddCommGroup}}\left(Y\right)\right],\; \left[\mathord{\text{Module}}\left(R, Y\right)\right],\; d : \mathord{\text{Nat.card}}\left(X\right) \mid \mathord{\text{.card}}\left(Y\right) \lor \mathord{\text{Nat.card}}\left(X\right) \le \mathord{\text{.card}}\left(Y\right) \land \mathord{\text{Finite}}\left(X\right), \\
\mathord{\text{length}}\left(R, X\right) \le \mathord{\text{length}}\left(R, Y\right)
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma length_le_of_card_dvd_or_le [CommRing R] [f : PadicIntegerRing R ℓ] [AddCommGroup X] [Module R
  X] [AddCommGroup Y] [Module R Y] (d : Nat.card X ∣ .card Y ∨ Nat.card X ≤ .card Y ∧ Finite X) :
  length R X ≤ length R Y
```

## `CoeffRing`

> Rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`.

**Abbreviation**

define $\mathord{\text{CoeffRing}}$ as $\mathord{\text{range}}\left(K : \mathord{\text{FiniteGaloisIntermediateField}}\left(\mathord{\text{ℚ\_}}\left[\mathord{\text{ℓ}}\right], \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)\right) \mapsto \left\langle \mathord{\text{NormedField.valuation.integer.1}}, \left(\mathord{\text{norm\_algebraMap'}}\,\ldots.\mathord{\text{trans\_le}}\left(\mathord{\cdot}.2\right)\right) \right\rangle \sqcap \mathord{\text{K.toSubalgebra.restrictScalars}}\left(\mathord{\text{ℤ\_}}\left[\mathord{\text{ℓ}}\right]\right)\right)$ with values of type $\mathord{\text{Type}}$.

$$
\mathord{\text{CoeffRing}} = \mathord{\text{range}}\left(K : \mathord{\text{FiniteGaloisIntermediateField}}\left(\mathord{\text{ℚ\_}}\left[\mathord{\text{ℓ}}\right], \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)\right) \mapsto \left\langle \mathord{\text{NormedField.valuation.integer.1}}, \left(\mathord{\text{norm\_algebraMap'}}\,\ldots.\mathord{\text{trans\_le}}\left(\mathord{\cdot}.2\right)\right) \right\rangle \sqcap \mathord{\text{K.toSubalgebra.restrictScalars}}\left(\mathord{\text{ℤ\_}}\left[\mathord{\text{ℓ}}\right]\right)\right)
$$

**Lean declaration (line 38)**

```lean
abbrev CoeffRing : Type := range fun K : FiniteGaloisIntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) ↦
    ⟨NormedField.valuation.integer.1, ((norm_algebraMap' ..).trans_le ·.2)⟩ ⊓
    K.toSubalgebra.restrictScalars ℤ_[ℓ]
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{FaithfulSMul}}\left(\mathord{\text{ℤ\_}}\left[\mathord{\text{ℓ}}\right], \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)\right)$.

$$
\mathord{\text{FaithfulSMul}}\left(\mathord{\text{ℤ\_}}\left[\mathord{\text{ℓ}}\right], \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)\right)
$$

**Lean declaration (line 44)**

```lean
instance : FaithfulSMul ℤ_[ℓ] (PadicAlgCl ℓ)
```

## `CoeffRing.norm_le_one`

**Lemma**

$\left\lVert \mathord{\text{x.1}} \right\rVert$ is less than or equal to $1$.

$$
\left\lVert \mathord{\text{x.1}} \right\rVert \le 1
$$

**Lean declaration (line 46)**

```lean
@[simp] lemma CoeffRing.norm_le_one : ‖x.1‖ ≤ 1
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{Module.Finite}}\left(\mathord{\text{ℤ\_}}\left[\mathord{\text{ℓ}}\right], O\right)$.

$$
\mathord{\text{Module.Finite}}\left(\mathord{\text{ℤ\_}}\left[\mathord{\text{ℓ}}\right], O\right)
$$

**Lean declaration (line 48)**

```lean
instance : Module.Finite ℤ_[ℓ] O
```

## `CoeffRing.dvd_iff_norm_le`

**Lemma**

For any parameter of type $\uparrow O$ $y$, $x$ divides $y$ if and only if $\left\lVert \mathord{\text{y.1}} \right\rVert$ is less than or equal to $\left\lVert \mathord{\text{x.1}} \right\rVert$.

$$
\begin{gathered}
\forall\, y : \uparrow O, \\
x \mid y \iff \left\lVert \mathord{\text{y.1}} \right\rVert \le \left\lVert \mathord{\text{x.1}} \right\rVert
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
lemma CoeffRing.dvd_iff_norm_le (y : ↑O) : x ∣ y ↔ ‖y.1‖ ≤ ‖x.1‖
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{DVR}}\left(O\right)$.

$$
\mathord{\text{DVR}}\left(O\right)
$$

**Lean declaration (line 58)**

```lean
instance : DVR O
```

## `CoeffRing.exists_mem_of_mem_adjoin`

**Lemma**

For any parameter of type $\mathord{\text{Finset}}\left(\mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)\right)$ $s$, There exists parameter of type $\mathord{\text{CoeffRing}}\left(\mathord{\text{ℓ}}\right)$ $O$ such that For any parameter $x$, if $x$ belongs to $\mathord{\text{adjoin}}\left(\mathord{\text{ℚ\_}}\left[\mathord{\text{ℓ}}\right], s\right)$ and $\left\lVert x \right\rVert$ is less than or equal to $1$, then $x$ belongs to $\mathord{\text{O.1}}$.

$$
\begin{gathered}
\forall\, s : \mathord{\text{Finset}}\left(\mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)\right), \\
\exists\, O : \mathord{\text{CoeffRing}}\left(\mathord{\text{ℓ}}\right),\quad \forall\, x,\quad x \in \mathord{\text{adjoin}}\left(\mathord{\text{ℚ\_}}\left[\mathord{\text{ℓ}}\right], s\right) \Longrightarrow \left\lVert x \right\rVert \le 1 \Longrightarrow x \in \mathord{\text{O.1}}
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
lemma CoeffRing.exists_mem_of_mem_adjoin (s : Finset (PadicAlgCl ℓ)) : ∃ O : CoeffRing ℓ, ∀ x ∈
  adjoin ℚ_[ℓ] s, ‖x‖ ≤ 1 → x ∈ O.1
```

## `Instance 4`

**Typeclass instance**

provide an instance of $\mathord{\text{ContinuousSMul}}\left(\mathord{\text{ℤ\_}}\left[\mathord{\text{ℓ}}\right], \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)\right)$.

$$
\mathord{\text{ContinuousSMul}}\left(\mathord{\text{ℤ\_}}\left[\mathord{\text{ℓ}}\right], \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)\right)
$$

**Lean declaration (line 65)**

```lean
instance : ContinuousSMul ℤ_[ℓ] (PadicAlgCl ℓ)
```

## `Instance 5`

**Typeclass instance**

provide an instance of $\mathord{\text{CompactSpace}}\left(O\right)$.

$$
\mathord{\text{CompactSpace}}\left(O\right)
$$

**Lean declaration (line 67)**

```lean
instance : CompactSpace O
```

## `Instance 6`

**Typeclass instance**

provide an instance of $\mathord{\text{IsDirectedOrder}}\left(\mathord{\text{CoeffRing}}\left(\mathord{\text{ℓ}}\right)\right)$.

$$
\mathord{\text{IsDirectedOrder}}\left(\mathord{\text{CoeffRing}}\left(\mathord{\text{ℓ}}\right)\right)
$$

**Lean declaration (line 69)**

```lean
instance : IsDirectedOrder (CoeffRing ℓ)
```

## `CoeffRing.eventually_mem`

This declaration is shown in the original Lean. Unsupported symbol in.

**Lean declaration (line 72)**

```lean
lemma CoeffRing.eventually_mem {x} (a : ‖x‖ ≤ 1) : ∀ᶠ O : CoeffRing ℓ in .atTop, x ∈ O.1 :=
  eventually_atTop.2 ((exists_mem_of_mem_adjoin {x}).imp (by bound))
```

## `IsLatticeIn`

> The O-valued u is an integral form of r: there is P in GL_n(ℚ̄_ℓ) with u(g) = P⁻¹r(g)P for
> all g in G.

**Definition of the proposition**

For any parameter of type $G \mathbin{\text{→*}} \mathord{\text{Matrix}}\left(n, n, O\right)$ $u$, There exists parameter $P$ such that For any parameter $g$, $\uparrow \left(P^{-1} \cdot r\left(g\right) \cdot P\right)$ equals $u\left(g\right).\mathord{\text{map}}\left(\mathord{\text{O.1.val}}\right)$.

$$
\begin{gathered}
\forall\, u : G \mathbin{\text{→*}} \mathord{\text{Matrix}}\left(n, n, O\right), \\
\exists\, P,\quad \forall\, g,\quad \uparrow \left(P^{-1} \cdot r\left(g\right) \cdot P\right) = u\left(g\right).\mathord{\text{map}}\left(\mathord{\text{O.1.val}}\right)
\end{gathered}
$$

**Lean declaration (line 80)**

```lean
def IsLatticeIn (u : G →* Matrix n n O) := ∃ P, ∀ g, ↑(P⁻¹ * r g * P) = (u g).map O.1.val
```

## `IsLatticeIn.charpoly_eq_map`

**Lemma**

For any parameter of type $G \mathbin{\text{→*}} \mathord{\text{GL}}\left(n, \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)\right)$ $r$, parameter of type $G \mathbin{\text{→*}} \mathord{\text{Matrix}}\left(n, n, O\right)$ $u$, parameter of type $\mathord{\text{IsLatticeIn}}\left(r, u\right)$ $h$, parameter $g$, $r\left(g\right).1.\mathord{\text{charpoly}}$ equals $u\left(g\right).\mathord{\text{charpoly.map}}\left(\mathord{\text{O.1.val}}\right)$.

$$
\begin{gathered}
\forall\, r : G \mathbin{\text{→*}} \mathord{\text{GL}}\left(n, \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)\right),\; u : G \mathbin{\text{→*}} \mathord{\text{Matrix}}\left(n, n, O\right),\; h : \mathord{\text{IsLatticeIn}}\left(r, u\right),\; g, \\
r\left(g\right).1.\mathord{\text{charpoly}} = u\left(g\right).\mathord{\text{charpoly.map}}\left(\mathord{\text{O.1.val}}\right)
\end{gathered}
$$

**Lean declaration (line 82)**

```lean
lemma IsLatticeIn.charpoly_eq_map {r : G →* GL n (PadicAlgCl ℓ)} {u : G →* Matrix n n O} (h :
  IsLatticeIn r u) g :
  (r g).1.charpoly = (u g).charpoly.map O.1.val
```

## `eventually_exists_isLatticeIn`

> A continuous representation of a compact group G on ℚ̄_ℓ^n is conjugate to one with entries
> in O, for every large enough ring of integers O of a finite extension of ℚ_ℓ.

**Lemma**

For any parameter of type $G \mathbin{\text{→*}} \mathord{\text{GL}}\left(n, \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)\right)$ $r$, parameter of type $\mathord{\text{Continuous}}\left(r\right)$ $\mathord{\text{hr}}$, assuming an instance of $\mathord{\text{TopologicalSpace}}\left(G\right)$ is available and an instance of $\mathord{\text{IsTopologicalGroup}}\left(G\right)$ is available and an instance of $\mathord{\text{CompactSpace}}\left(G\right)$ is available, For any parameter $\mathord{\text{ᶠ}}$, $O$, $\mathord{\text{in}}$, $\mathord{\text{atTop}}$, There exists parameter $u$ such that $\mathord{\text{IsLatticeIn}}\left(\left(O := O\right), r, u\right)$ holds.

$$
\begin{gathered}
\forall\, r : G \mathbin{\text{→*}} \mathord{\text{GL}}\left(n, \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)\right),\; \left[\mathord{\text{TopologicalSpace}}\left(G\right)\right],\; \left[\mathord{\text{IsTopologicalGroup}}\left(G\right)\right],\; \left[\mathord{\text{CompactSpace}}\left(G\right)\right],\; \mathord{\text{hr}} : \mathord{\text{Continuous}}\left(r\right), \\
\forall\, \mathord{\text{ᶠ}}, O, \mathord{\text{in}}, \mathord{\text{atTop}}, \\
\exists\, u,\quad \mathord{\text{IsLatticeIn}}\left(\left(O := O\right), r, u\right)
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
lemma eventually_exists_isLatticeIn {r :
  G →* GL n (PadicAlgCl ℓ)} [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] (hr : Continuous r) : ∀ᶠ O in atTop, ∃ u, IsLatticeIn (O := O) r u
```

## Lean context

```lean
open IsLocalRing Module Nat Filter InfiniteGalois IntermediateField IsDiscreteValuationRing Matrix
  PadicInt Prod Set Subalgebra Units minpoly

attribute [instance 10] Subalgebra.instSMulSubtypeMem Subalgebra.instMulActionSubtypeMem moduleLeft
  Subalgebra.instDistribMulActionSubtypeMem Subalgebra.instSMulWithZeroSubtypeMem
  Subalgebra.instMulActionWithZeroSubtypeMem

variable {R : Type*} (ℓ : ℕ) [ThePrime ℓ] {X Y : Type}

variable {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ} (x : ↑O)

variable {n : Type} [Fintype n] {G : Type} [Group G] {O : CoeffRing ℓ} (r :
  G →* GL n (PadicAlgCl ℓ))
```
