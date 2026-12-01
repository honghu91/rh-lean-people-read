# Mathematical notes on `AdeleTopology.lean`

Source file `src/Lib/Adelic/Adeles/AdeleTopology.lean`

Declarations identified: 39.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus
> (known result; see Lib.Adelic.Adeles.IdeleHilbert90).
> 
> This file: Topology of completions and finite adeles: local compactness, density of field,
> conjugation.

## `residue_eq_iff_valuation_sub_lt_one`

> Two elements a, b of the valuation ring of a valuation v on a field have the same image in
> the residue field if and only if v(a − b) < 1.

**Lemma**

For any parameter $F$, $\Gamma$, parameter of type $\mathord{\text{Valuation}}\left(F, \Gamma\right)$ $v$, parameter of type $\mathord{\text{v.valuationSubring}}$ $a$, $b$, assuming $F$ is a field and an instance of $\mathord{\text{LinearOrderedCommGroupWithZero}}\left(\Gamma\right)$ is available, $\mathord{\text{residue}}\left(\mathord{\text{\_}}, a\right)$ equals $\mathord{\text{residue}}\left(\mathord{\text{\_}}, b\right)$ if and only if $v\left(a - b\right)$ is less than $1$.

$$
\begin{gathered}
\forall\, F, \Gamma,\; \left[\mathord{\text{Field}}\left(F\right)\right],\; \left[\mathord{\text{LinearOrderedCommGroupWithZero}}\left(\Gamma\right)\right],\; v : \mathord{\text{Valuation}}\left(F, \Gamma\right),\; a, b : \mathord{\text{v.valuationSubring}}, \\
\mathord{\text{residue}}\left(\mathord{\text{\_}}, a\right) = \mathord{\text{residue}}\left(\mathord{\text{\_}}, b\right) \iff v\left(a - b\right) < 1
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
lemma residue_eq_iff_valuation_sub_lt_one {F Γ} [Field F] [LinearOrderedCommGroupWithZero Γ] {v :
  Valuation F Γ} {a b : v.valuationSubring} :
  residue _ a = residue _ b ↔ v (a - b) < 1
```

## `algebraMap_ResField_eq_zero`

**Lemma**

For any parameter $w$, $x$, $\mathord{\text{algebraMap}}\left(\mathord{\text{𝓞}}\left(E\right), \mathord{\text{ResField}}\left(w\right), x\right)$ equals $0$ if and only if $x$ belongs to $\mathord{\text{w.1}}$.

$$
\begin{gathered}
\forall\, w, x, \\
\mathord{\text{algebraMap}}\left(\mathord{\text{𝓞}}\left(E\right), \mathord{\text{ResField}}\left(w\right), x\right) = 0 \iff x \in \mathord{\text{w.1}}
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
@[simp] lemma algebraMap_ResField_eq_zero {w x} : algebraMap (𝓞 E) (ResField w) x = 0 ↔ x ∈ w.1
```

## `isOpen_v_lt`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 26)**

```lean
lemma isOpen_v_lt γ : IsOpen {x : LocField w | v x < γ} := isOpen_lt continuous_v (by fun_prop)
```

## `exists_int_approx`

**Lemma**

For any parameter of type $\mathord{\text{LocInt}}\left(w\right)$ $x$, parameter $n$, There exists parameter of type $\mathord{\text{𝓞}}\left(E\right)$ $a$ such that $v\left(\mathord{\text{algebraMap}}\left(E, \mathord{\text{\_}}, a\right) - \mathord{\text{x.1}}\right)$ is less than $\mathord{\text{exp}}\left(n\right)$.

$$
\begin{gathered}
\forall\, x : \mathord{\text{LocInt}}\left(w\right),\; n, \\
\exists\, a : \mathord{\text{𝓞}}\left(E\right),\quad v\left(\mathord{\text{algebraMap}}\left(E, \mathord{\text{\_}}, a\right) - \mathord{\text{x.1}}\right) < \mathord{\text{exp}}\left(n\right)
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
lemma exists_int_approx (x : LocInt w) n : ∃ a : 𝓞 E, v (algebraMap E _ a - x.1) < exp n
```

## `algebraMap_ResField_surjective`

**Lemma**

$\Uparrow \mathord{\text{algebraMap}}\left(\mathord{\text{𝓞}}\left(E\right), \mathord{\text{ResField}}\left(w\right)\right).\mathord{\text{Surjective}}$ holds.

$$
\Uparrow \mathord{\text{algebraMap}}\left(\mathord{\text{𝓞}}\left(E\right), \mathord{\text{ResField}}\left(w\right)\right).\mathord{\text{Surjective}}
$$

**Lean declaration (line 34)**

```lean
lemma algebraMap_ResField_surjective : (⇑(algebraMap (𝓞 E) (ResField w))).Surjective
```

## `card_ResField`

**Lemma**

$\mathord{\text{.card}}\left(\mathord{\text{ResField}}\left(w\right)\right)$ equals $\mathord{\text{w.q}}$.

$$
\mathord{\text{.card}}\left(\mathord{\text{ResField}}\left(w\right)\right) = \mathord{\text{w.q}}
$$

**Lean declaration (line 37)**

```lean
lemma card_ResField : .card (ResField w) = w.q
```

## `instFiniteResField`

**Typeclass instance**

provide an instance of $\mathord{\text{Finite}}\left(\mathord{\text{ResField}}\left(w\right)\right)$.

$$
\mathord{\text{Finite}}\left(\mathord{\text{ResField}}\left(w\right)\right)
$$

**Lean declaration (line 40)**

```lean
instance instFiniteResField : Finite (ResField w)
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{ProperSpace}}\left(\mathord{\text{LocField}}\left(w\right)\right)$.

$$
\mathord{\text{ProperSpace}}\left(\mathord{\text{LocField}}\left(w\right)\right)
$$

**Lean declaration (line 43)**

```lean
instance : ProperSpace (LocField w)
```

## `compactSpace_LocInt`

**Typeclass instance**

provide an instance of $\mathord{\text{CompactSpace}}\left(\mathord{\text{LocInt}}\left(w\right)\right)$.

$$
\mathord{\text{CompactSpace}}\left(\mathord{\text{LocInt}}\left(w\right)\right)
$$

**Lean declaration (line 47)**

```lean
instance compactSpace_LocInt : CompactSpace (LocInt w)
```

## `isCompact_LocInt`

**Lemma**

$\mathord{\text{IsCompact}}\left(\left(\mathord{\text{LocInt}}\left(w\right) : \mathord{\text{Set}}\left(\mathord{\text{LocField}}\left(w\right)\right)\right)\right)$ holds.

$$
\mathord{\text{IsCompact}}\left(\left(\mathord{\text{LocInt}}\left(w\right) : \mathord{\text{Set}}\left(\mathord{\text{LocField}}\left(w\right)\right)\right)\right)
$$

**Lean declaration (line 50)**

```lean
lemma isCompact_LocInt : IsCompact (LocInt w : Set (LocField w))
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{CharZero}}\left(\mathord{\text{LocField}}\left(w\right)\right)$.

$$
\mathord{\text{CharZero}}\left(\mathord{\text{LocField}}\left(w\right)\right)
$$

**Lean declaration (line 53)**

```lean
instance : CharZero (LocField w)
```

## `Instance 3`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 57)**

```lean
instance (priority := low) : Countable E := (integralBasis E).1.injective.countable
```

## `Instance 4`

**Typeclass instance**

provide an instance of $\mathord{\text{Countable}}\left(\mathord{\text{FinPlace}}\left(E\right)\right)$.

$$
\mathord{\text{Countable}}\left(\mathord{\text{FinPlace}}\left(E\right)\right)
$$

**Lean declaration (line 59)**

```lean
instance : Countable (FinPlace E)
```

## `Instance 5`

**Typeclass instance**

provide an instance of $\mathord{\text{Fact}}\left(\forall\, w : \mathord{\text{FinPlace}}\left(E\right),\quad \mathord{\text{IsOpen}}\left(\mathord{\text{LocInt}}\left(w\right).\mathord{\text{carrier}}\right)\right)$.

$$
\mathord{\text{Fact}}\left(\forall\, w : \mathord{\text{FinPlace}}\left(E\right),\quad \mathord{\text{IsOpen}}\left(\mathord{\text{LocInt}}\left(w\right).\mathord{\text{carrier}}\right)\right)
$$

**Lean declaration (line 62)**

```lean
instance : Fact (∀ w : FinPlace E, IsOpen (LocInt w).carrier)
```

## `isCompact_Ô`

**Lemma**

$\mathord{\text{IsCompact}}\left(\left(\mathord{\text{Ô}}\left(E\right) : \mathord{\text{Set}}\left(\mathord{\text{𝔸f}}\left(E\right)\right)\right)\right)$ holds.

$$
\mathord{\text{IsCompact}}\left(\left(\mathord{\text{Ô}}\left(E\right) : \mathord{\text{Set}}\left(\mathord{\text{𝔸f}}\left(E\right)\right)\right)\right)
$$

**Lean declaration (line 66)**

```lean
lemma isCompact_Ô :
    IsCompact (Ô E : Set (𝔸f E))
```

## `isOpen_Ô`

**Lemma**

$\mathord{\text{IsOpen}}\left(\left(\mathord{\text{Ô}}\left(E\right) : \mathord{\text{Set}}\left(\mathord{\text{𝔸f}}\left(E\right)\right)\right)\right)$ holds.

$$
\mathord{\text{IsOpen}}\left(\left(\mathord{\text{Ô}}\left(E\right) : \mathord{\text{Set}}\left(\mathord{\text{𝔸f}}\left(E\right)\right)\right)\right)
$$

**Lean declaration (line 70)**

```lean
lemma isOpen_Ô : IsOpen (Ô E : Set (𝔸f E))
```

## `continuous_evalAt`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{evalAt}}\left(w\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{evalAt}}\left(w\right)\right)
$$

**Lean declaration (line 72)**

```lean
@[fun_prop] lemma continuous_evalAt : Continuous (evalAt w)
```

## `continuous_singleAdele`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{singleAdele}}\left(w\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{singleAdele}}\left(w\right)\right)
$$

**Lean declaration (line 74)**

```lean
@[fun_prop] lemma continuous_singleAdele : Continuous (singleAdele w)
```

## `algebraMap_mem_Ô`

**Lemma**

For any parameter of type $E$ $x$, $\uparrow x$ belongs to $\mathord{\text{Ô}}\left(E\right)$ if and only if $\mathord{\text{IsIntegral}}\left(\mathbb{Z}, x\right)$ holds.

$$
\begin{gathered}
\forall\, x : E, \\
\uparrow x \in \mathord{\text{Ô}}\left(E\right) \iff \mathord{\text{IsIntegral}}\left(\mathbb{Z}, x\right)
\end{gathered}
$$

**Lean declaration (line 78)**

```lean
@[simp] lemma algebraMap_mem_Ô {x : E} : ↑x ∈ Ô E ↔ IsIntegral ℤ x
```

## `coe_mem_Ô`

**Lemma**

For any parameter of type $\mathord{\text{𝓞}}\left(E\right)$ $a$, $\uparrow a$ belongs to $\mathord{\text{Ô}}\left(E\right)$.

$$
\begin{gathered}
\forall\, a : \mathord{\text{𝓞}}\left(E\right), \\
\uparrow a \in \mathord{\text{Ô}}\left(E\right)
\end{gathered}
$$

**Lean declaration (line 81)**

```lean
lemma coe_mem_Ô (a : 𝓞 E) : ↑a ∈ Ô E
```

## `isUnit_natCast_finAdele`

**Lemma**

For any natural number $d$, assuming $d$ does not equal $0$ (denoted by $\mathord{\text{hd}}$), $\mathord{\text{IsUnit}}\left(\left(d : \mathord{\text{𝔸f}}\left(E\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, d\in \mathbb{N},\; \mathord{\text{hd}} : d \ne 0, \\
\mathord{\text{IsUnit}}\left(\left(d : \mathord{\text{𝔸f}}\left(E\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 83)**

```lean
lemma isUnit_natCast_finAdele {d : ℕ} (hd : d ≠ 0) :
    IsUnit (d : 𝔸f E)
```

## `exists_natCast_smul_mem_of_isCompact`

> Let M be a module over the finite adeles of E with a topology making scalar multiplication
> continuous. For K compact and U a neighbourhood of 0 in M, some nonzero natural number N has
> Nx in U for all x in K.

**Lemma**

For any parameter $E$, parameter $M$, parameter $K$, $U$, parameter of type $\mathord{@}\mathord{\text{IsCompact}}\left(M, \mathord{\text{\_}}, K\right)$ $\mathord{\text{hK}}$, assuming $E$ is a field and an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available and $M$ is an additive commutative monoid and an instance of $\mathord{\text{Module}}\left(\mathord{\text{𝔸f}}\left(E\right), M\right)$ is available and an instance of $\mathord{\text{TopologicalSpace}}\left(M\right)$ is available and an instance of $\mathord{\text{ContinuousSMul}}\left(\mathord{\text{𝔸f}}\left(E\right), M\right)$ is available and $U$ belongs to $\mathord{\text{nhds}}\left(0\right)$ (denoted by $\mathord{\text{hU}}$), There exists parameter $N$ such that $N$ does not equal $0$ and (For any parameter $x$, if $x$ belongs to $K$, then $\left(\mathord{\text{N.cast}} : \mathord{\text{𝔸f}}\left(E\right)\right) \cdot x$ belongs to $U$).

$$
\begin{gathered}
\forall\, E,\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{NumberField}}\left(E\right)\right],\; M,\; \left[\mathord{\text{AddCommMonoid}}\left(M\right)\right],\; \left[\mathord{\text{Module}}\left(\mathord{\text{𝔸f}}\left(E\right), M\right)\right],\; \left[\mathord{\text{TopologicalSpace}}\left(M\right)\right],\; \left[\mathord{\text{ContinuousSMul}}\left(\mathord{\text{𝔸f}}\left(E\right), M\right)\right],\; K, U,\; \mathord{\text{hK}} : \mathord{@}\mathord{\text{IsCompact}}\left(M, \mathord{\text{\_}}, K\right),\; \mathord{\text{hU}} : U \in \mathord{\text{nhds}}\left(0\right), \\
\exists\, N,\quad N \ne 0 \land \left(\forall\, x,\quad x \in K \Longrightarrow \left(\mathord{\text{N.cast}} : \mathord{\text{𝔸f}}\left(E\right)\right) \cdot x \in U\right)
\end{gathered}
$$

**Lean declaration (line 89)**

```lean
lemma exists_natCast_smul_mem_of_isCompact E [Field E] [NumberField E] {M} [AddCommMonoid M] [Module
  (𝔸f E) M] [TopologicalSpace M] [ContinuousSMul (𝔸f E) M] {K U} (hK : @IsCompact M _ K) (hU :
  U ∈ nhds 0) : ∃ N ≠ 0, ∀ x ∈ K, (N.cast : 𝔸f E) • x ∈ U
```

## `mem_nhds_zero_finAdele_iff`

**Lemma**

For any parameter $U$, $U$ belongs to $\mathord{\text{nhds}}\left(0\right)$ if and only if (There exists parameter $N$ such that $N$ does not equal $0$ and (For any parameter $x$, if $x$ belongs to $\mathord{\text{Ô}}\left(E\right)$, then $\mathord{\text{N.cast}} \cdot x$ belongs to $U$)).

$$
\begin{gathered}
\forall\, U, \\
U \in \mathord{\text{nhds}}\left(0\right) \iff \left(\exists\, N,\quad N \ne 0 \land \left(\forall\, x,\quad x \in \mathord{\text{Ô}}\left(E\right) \Longrightarrow \mathord{\text{N.cast}} \cdot x \in U\right)\right)
\end{gathered}
$$

**Lean declaration (line 95)**

```lean
lemma mem_nhds_zero_finAdele_iff {U} : U ∈ nhds 0 ↔ ∃ N ≠ 0, ∀ x ∈ Ô E, N.cast * x ∈ U
```

## `exists_forall_mul_mem_Ô`

**Lemma**

For any parameter $\iota$, parameter of type $\iota \to \mathord{\text{\_}}$ $x$, assuming an instance of $\mathord{\text{Finite}}\left(\iota\right)$ is available, There exists parameter $N$ such that $N$ does not equal $0$ and (For any parameter $i$, $\mathord{\text{N.cast}} \cdot x\left(i\right)$ belongs to $\mathord{\text{Ô}}\left(E\right)$).

$$
\begin{gathered}
\forall\, \iota,\; \left[\mathord{\text{Finite}}\left(\iota\right)\right],\; x : \iota \to \mathord{\text{\_}}, \\
\exists\, N,\quad N \ne 0 \land \left(\forall\, i,\quad \mathord{\text{N.cast}} \cdot x\left(i\right) \in \mathord{\text{Ô}}\left(E\right)\right)
\end{gathered}
$$

**Lean declaration (line 99)**

```lean
lemma exists_forall_mul_mem_Ô {ι} [Finite ι] (x : ι → _) : ∃ N ≠ 0, ∀ i, N.cast * x i ∈ Ô E
```

## `finAdele_mul_apply`

**Lemma**

For any parameter $y$, $w$, $\left(x \cdot y\right)\left(w\right)$ equals $x\left(w\right) \cdot y\left(w\right)$.

$$
\begin{gathered}
\forall\, y, w, \\
\left(x \cdot y\right)\left(w\right) = x\left(w\right) \cdot y\left(w\right)
\end{gathered}
$$

**Lean declaration (line 103)**

```lean
@[simp] lemma finAdele_mul_apply y w : (x * y) w = x w * y w
```

## `exists_eq_mul_iff_v_le`

> A finite adele x equals c y for some integral finite adele y if and only if |x_w| ≤ |c_w| at
> every finite place w.

**Lemma**

For any parameter $x$, $c$, (There exists parameter $y$ such that $y$ belongs to $\mathord{\text{Ô}}\left(E\right)$ and $x$ equals $c \cdot y$) if and only if (For any parameter $w$, $v\left(x\left(w\right)\right)$ is less than or equal to $v\left(c\left(w\right)\right)$).

$$
\begin{gathered}
\forall\, x, c, \\
\left(\exists\, y,\quad y \in \mathord{\text{Ô}}\left(E\right) \land x = c \cdot y\right) \iff \left(\forall\, w,\quad v\left(x\left(w\right)\right) \le v\left(c\left(w\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 107)**

```lean
lemma exists_eq_mul_iff_v_le {x c} : (∃ y ∈ Ô E, x = c * y) ↔ ∀ w, v (x w) ≤ v (c w)
```

## `Instance 6`

**Typeclass instance**

provide an instance of $\mathord{\text{Algebra}}\left(\mathord{\text{𝓞}}\left(E\right), \mathord{\text{Ô}}\left(E\right)\right)$.

$$
\mathord{\text{Algebra}}\left(\mathord{\text{𝓞}}\left(E\right), \mathord{\text{Ô}}\left(E\right)\right)
$$

**Lean declaration (line 112)**

```lean
noncomputable instance : Algebra (𝓞 E) (Ô E)
```

## `coe_algebraMap_Ô`

**Lemma**

For any parameter $x$, $\mathord{\text{algebraMap}}\left(\mathord{\text{𝓞}}\left(E\right), \mathord{\text{Ô}}\left(E\right), x\right).1$ equals $x$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{algebraMap}}\left(\mathord{\text{𝓞}}\left(E\right), \mathord{\text{Ô}}\left(E\right), x\right).1 = x
\end{gathered}
$$

**Lean declaration (line 114)**

```lean
@[simp] lemma coe_algebraMap_Ô x : (algebraMap (𝓞 E) (Ô E) x).1 = x
```

## `exists_dvd_sub_algebraMap`

> For a nonzero a in O_E, every integral finite adele x in Ô is congruent modulo aÔ to an
> element of O_E (Chinese remainder theorem).

**Lemma**

For any parameter $x$, assuming $a$ does not equal $0$ (denoted by $h$), There exists parameter $b$ such that $\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{Ô}}\left(E\right), a\right)$ divides $\mathord{\text{algebraMap}}\left(\mathord{\text{𝓞}}\left(E\right), \mathord{\text{\_}}, b\right) - x$.

$$
\begin{gathered}
\forall\, h : a \ne 0,\; x, \\
\exists\, b,\quad \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{Ô}}\left(E\right), a\right) \mid \mathord{\text{algebraMap}}\left(\mathord{\text{𝓞}}\left(E\right), \mathord{\text{\_}}, b\right) - x
\end{gathered}
$$

**Lean declaration (line 118)**

```lean
lemma exists_dvd_sub_algebraMap (h : a ≠ 0) x : ∃ b,
  algebraMap _ (Ô E) a ∣ algebraMap (𝓞 E) _ b - x
```

## `dense_Ô`

**Lemma**

$\mathord{\text{DenseRange}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{𝓞}}\left(E\right), \mathord{\text{Ô}}\left(E\right)\right)\right)$ holds.

$$
\mathord{\text{DenseRange}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{𝓞}}\left(E\right), \mathord{\text{Ô}}\left(E\right)\right)\right)
$$

**Lean declaration (line 129)**

```lean
lemma dense_Ô : DenseRange (algebraMap (𝓞 E) (Ô E))
```

## `denseRange_algebraMap_finAdele`

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 134)**

```lean
lemma denseRange_algebraMap_finAdele : DenseRange ((↑) : E → 𝔸f E) := (exists_forall_mul_mem_Ô ![·]
  |>.rec fun N n ↦ ((Algebra.linearMap ..).range.closure.smul_mem_iff (S := E) (cast_ne_zero.2
  n.1)).1 (closure_mono (by simp) (Subtype.dense_iff.1 dense_Ô (mod_cast by aesop))))
```

## `exists_sub_mem_Ô`

**Lemma**

There exists parameter of type $E$ $a$ such that $x - a$ belongs to $\mathord{\text{Ô}}\left(E\right)$.

$$
\exists\, a : E,\quad x - a \in \mathord{\text{Ô}}\left(E\right)
$$

**Lean declaration (line 138)**

```lean
lemma exists_sub_mem_Ô : ∃ a : E, x - a ∈ Ô E
```

## `Instance 7`

**Typeclass instance**

provide an instance of $\mathord{\text{PolishSpace}}\left(\mathord{\text{𝔸f}}\left(E\right)\right)$.

$$
\mathord{\text{PolishSpace}}\left(\mathord{\text{𝔸f}}\left(E\right)\right)
$$

**Lean declaration (line 146)**

```lean
instance : PolishSpace (𝔸f E)
```

## `Instance 8`

**Typeclass instance**

provide an instance of $\mathord{\text{StarRing}}\left(\mathord{\text{𝔸f}}\left(E\right)\right)$.

$$
\mathord{\text{StarRing}}\left(\mathord{\text{𝔸f}}\left(E\right)\right)
$$

**Lean declaration (line 150)**

```lean
noncomputable instance : StarRing (𝔸f E)
```

## `finAdele_star_apply`

**Lemma**

For any parameter of type $\mathord{\text{𝔸f}}\left(E\right)$ $x$, $\mathord{\text{star}}\left(x, w\right)$ equals $\mathord{\text{conjLoc}}\left(\mathord{\text{star\_star}}\left(w\right), x\left(\mathord{\text{star}}\left(w\right)\right)\right)$.

$$
\begin{gathered}
\forall\, x : \mathord{\text{𝔸f}}\left(E\right), \\
\mathord{\text{star}}\left(x, w\right) = \mathord{\text{conjLoc}}\left(\mathord{\text{star\_star}}\left(w\right), x\left(\mathord{\text{star}}\left(w\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 153)**

```lean
@[simp] lemma finAdele_star_apply (x : 𝔸f E) : star x w = conjLoc (star_star w) (x (star w))
```

## `Instance 9`

**Typeclass instance**

provide an instance of $\mathord{\text{ContinuousStar}}\left(\mathord{\text{𝔸f}}\left(E\right)\right)$.

$$
\mathord{\text{ContinuousStar}}\left(\mathord{\text{𝔸f}}\left(E\right)\right)
$$

**Lean declaration (line 155)**

```lean
instance : ContinuousStar (𝔸f E)
```

## `star_algebraMap_finAdele`

**Lemma**

$\mathord{\text{star}}\left(\left(x : \mathord{\text{𝔸f}}\left(E\right)\right)\right)$ equals $\mathord{\text{star}}\left(x\right)$.

$$
\mathord{\text{star}}\left(\left(x : \mathord{\text{𝔸f}}\left(E\right)\right)\right) = \mathord{\text{star}}\left(x\right)
$$

**Lean declaration (line 157)**

```lean
@[simp] lemma star_algebraMap_finAdele : star (x : 𝔸f E) = star x
```

## `star_toAdele`

**Lemma**

assuming an instance of $\mathord{\text{PlaceEmbedding}}\left(E\right)$ is available, $\mathord{\text{star}}\left(\mathord{\text{toAdele}}\left(x\right)\right)$ equals $\mathord{\text{star}}\left(x\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{PlaceEmbedding}}\left(E\right)\right], \\
\mathord{\text{star}}\left(\mathord{\text{toAdele}}\left(x\right)\right) = \mathord{\text{star}}\left(x\right)
\end{gathered}
$$

**Lean declaration (line 159)**

```lean
@[simp] lemma star_toAdele [PlaceEmbedding E] : star (toAdele x) = star x
```

## `star_mem_Ô`

**Lemma**

For any parameter $x$, assuming $x$ belongs to $\mathord{\text{Ô}}\left(E\right)$ (denoted by $h$), $\mathord{\text{star}}\left(x\right)$ belongs to $\mathord{\text{Ô}}\left(E\right)$.

$$
\begin{gathered}
\forall\, x,\; h : x \in \mathord{\text{Ô}}\left(E\right), \\
\mathord{\text{star}}\left(x\right) \in \mathord{\text{Ô}}\left(E\right)
\end{gathered}
$$

**Lean declaration (line 161)**

```lean
lemma star_mem_Ô {x} (h : x ∈ Ô E) : star x ∈ Ô E
```

## Lean context

```lean
open Nat Set Fact IsIntegralClosure IsLocalRing NumberField RestrictedProduct Valued WithZero
  WithZeroTopology IsDedekindDomain.HeightOneSpectrum integer

attribute [-simp] multiplicity_eq_one_of_not_finiteMultiplicity

variable {E : Type*} [Field E] [NumberField E] (w : FinPlace E) (x : 𝔸f E) {a : 𝓞 E}

attribute [local instance] IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace
  IsTopologicalAddGroup.rightUniformSpace isUniformAddGroup_of_addCommGroup

variable [IsCMField E] (x : E)
```
