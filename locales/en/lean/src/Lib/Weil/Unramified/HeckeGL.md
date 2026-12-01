# Mathematical notes on `HeckeGL.lean`

Source file `src/Lib/Weil/Unramified/HeckeGL.lean`

Declarations identified: 30.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> Part of: Commutativity of the spherical Hecke algebra of GL_n; Eichler commutation relation
> (known result; see Lib.General.LinearAlgebra.ColumnLattices).
> 
> This file: Cosets of minuscule Hecke operators of GL_n indexed by residue subspaces; local
> congruence groups.

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{CompactSpace}}\left(\mathord{\text{𝒪}}\left[\mathord{\text{LocField}}\left(w\right)\right]\right)$.

$$
\mathord{\text{CompactSpace}}\left(\mathord{\text{𝒪}}\left[\mathord{\text{LocField}}\left(w\right)\right]\right)
$$

**Lean declaration (line 19)**

```lean
instance : CompactSpace 𝒪[LocField w]
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{CompactSpace}}\left(\mathord{\text{Kw}}\left(n, w\right)\right)$.

$$
\mathord{\text{CompactSpace}}\left(\mathord{\text{Kw}}\left(n, w\right)\right)
$$

**Lean declaration (line 21)**

```lean
instance : CompactSpace (Kw n w)
```

## `localCongruence`

> The subgroup of GL_n(O_w) of matrices congruent to 1 modulo 𝔭^(m+1), 𝔭 the maximal ideal of
> O_w.

**Definition**

Given natural number $m$, define $\mathord{\text{localCongruence}}\left(m\right)$ as $\mathord{\text{congruenceGL}}\left(\mathord{\text{v.leSubmodule}}\left(\mathord{\text{exp}}\left(-\mathord{\text{m.succ}}\right)\right), \mathord{\text{id}}\right)$ with values of type $\mathord{\text{Subgroup}}\left(\mathord{\text{GL}}\left(n, \mathord{\text{LocField}}\left(w\right)\right)\right)$.

$$
\mathord{\text{localCongruence}}\left(m\right) = \mathord{\text{congruenceGL}}\left(\mathord{\text{v.leSubmodule}}\left(\mathord{\text{exp}}\left(-\mathord{\text{m.succ}}\right)\right), \mathord{\text{id}}\right)
$$

**Lean declaration (line 28)**

```lean
def localCongruence (m : ℕ) : Subgroup (GL n (LocField w)) :=
  congruenceGL (v.leSubmodule (exp (-m.succ))) id
```

## `isOpen_localCongruence`

**Lemma**

For any parameter $m$, $\mathord{\text{localCongruence}}\left(n, w, m\right).\mathord{\text{IsOpen}}$ holds.

$$
\begin{gathered}
\forall\, m, \\
\mathord{\text{localCongruence}}\left(n, w, m\right).\mathord{\text{IsOpen}}
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma isOpen_localCongruence {m} : (localCongruence n w m).IsOpen
```

## `mem_localCongruence_zero`

**Lemma**

$g$ belongs to $\mathord{\text{localCongruence}}\left(n, w, 0\right)$ if and only if (There exists parameter $h$ such that $\mathord{\text{reduceGL}}\left(\left\langle g, h \right\rangle\right)$ equals $1$).

$$
g \in \mathord{\text{localCongruence}}\left(n, w, 0\right) \iff \left(\exists\, h,\quad \mathord{\text{reduceGL}}\left(\left\langle g, h \right\rangle\right) = 1\right)
$$

**Lean declaration (line 37)**

```lean
lemma mem_localCongruence_zero : g ∈ localCongruence n w 0 ↔ ∃ h, reduceGL ⟨g, h⟩ = 1
```

## `eventually_localCongruence_subset`

> Every neighbourhood s of 1 contains, for all sufficiently large m, the group `localCongruence`
> of matrices congruent to 1 modulo 𝔭^(m+1), 𝔭 the prime at w.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 44)**

```lean
lemma eventually_localCongruence_subset {s} : s ∈ nhds 1 → ∀ᶠ m in .atTop,
  SetLike.coe (localCongruence n w m) ⊆ s :=
  eventually_congruenceGL_subset ((hasBasis_nhds_zero ..).smallSets.tendsto_right_iff.2 fun _ _ ↦
  Filter.mem_atTop_sets.2 ((exists_exp_neg_natCast_lt (by simp)).imp fun _ hm _ _ _ x ↦
  v.restrict_lt_iff_lt_embedding.2 ((x.trans (by grind [exp_le_exp])).trans_lt hm)))
```

## `pow_pow_mem_localCongruence`

> Lifting the exponent in GL_n(E_w): if the natural number q lies in the prime 𝔭 of w and g ≡
> 1 mod 𝔭, then g^(q^k) ≡ 1 mod 𝔭^(k+1).

**Lemma**

For any natural number $q$, parameter $k$, assuming $\uparrow q$ belongs to $\mathord{\text{w.1}}$ (denoted by $\mathord{\text{hq}}$) and $g$ belongs to $\mathord{\text{localCongruence}}\left(n, w, 0\right)$ (denoted by $h$), $g^{q^{k}}$ belongs to $\mathord{\text{localCongruence}}\left(n, w, k\right)$.

$$
\begin{gathered}
\forall\, q\in \mathbb{N},\; \mathord{\text{hq}} : \uparrow q \in \mathord{\text{w.1}},\; h : g \in \mathord{\text{localCongruence}}\left(n, w, 0\right),\; k, \\
g^{q^{k}} \in \mathord{\text{localCongruence}}\left(n, w, k\right)
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma pow_pow_mem_localCongruence {q : ℕ} (hq : ↑q ∈ w.1) (h : g ∈ localCongruence n w 0) k :
    g ^ q ^ k ∈ localCongruence n w k
```

## `residueOrZero`

> The map from E_w to the residue field at w that reduces integral elements and sends all
> others to 0.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 62)**

```lean
def residueOrZero (x : LocField w) : ResField w := if h : v x ≤ 1 then residue _ ⟨x, h⟩ else 0
```

## `residueKer`

> The kernel, in column vectors over the residue field at w, of the entrywise reduction
> `residueOrZero` of the matrix z.

**Abbreviation**

Given parameter of type $\mathord{\text{Matrix}}\left(m, n, \mathord{\text{LocField}}\left(w\right)\right)$ $z$, define $\mathord{\text{residueKer}}\left(z\right)$ as $\mathord{\text{z.map}}\left(\mathord{\text{residueOrZero}}\right).\mathord{\text{mulVecLin.ker}}$.

$$
\mathord{\text{residueKer}}\left(z\right) = \mathord{\text{z.map}}\left(\mathord{\text{residueOrZero}}\right).\mathord{\text{mulVecLin.ker}}
$$

**Lean declaration (line 66)**

```lean
abbrev residueKer (z : Matrix m n (LocField w)) := (z.map residueOrZero).mulVecLin.ker
```

## `residueOrZero_coe`

**Lemma**

For any parameter $y$, $\mathord{\text{residueOrZero}}\left(\mathord{\text{y.1}}\right)$ equals $\mathord{\text{residue}}\left(\mathord{\text{LocInt}}\left(w\right), y\right)$.

$$
\begin{gathered}
\forall\, y, \\
\mathord{\text{residueOrZero}}\left(\mathord{\text{y.1}}\right) = \mathord{\text{residue}}\left(\mathord{\text{LocInt}}\left(w\right), y\right)
\end{gathered}
$$

**Lean declaration (line 68)**

```lean
lemma residueOrZero_coe y : residueOrZero y.1 = residue (LocInt w) y
```

## `residueOrZero_eq_zero`

**Lemma**

For any parameter of type $\mathord{\text{LocField}}\left(w\right)$ $x$, $\mathord{\text{residueOrZero}}\left(x\right)$ equals $0$ if and only if $v\left(x\right)$ does not equal $1$.

$$
\begin{gathered}
\forall\, x : \mathord{\text{LocField}}\left(w\right), \\
\mathord{\text{residueOrZero}}\left(x\right) = 0 \iff v\left(x\right) \ne 1
\end{gathered}
$$

**Lean declaration (line 70)**

```lean
@[simp] lemma residueOrZero_eq_zero {x : LocField w} : residueOrZero x = 0 ↔ v x ≠ 1
```

## `map_residueOrZero_mul`

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(n, n, \mathord{\text{LocField}}\left(w\right)\right)$ $y$, assuming For any parameter $i$, $j$, $v\left(z\left(i, j\right)\right)$ is less than or equal to $1$ (denoted by $\mathord{\text{hz}}$) and For any parameter $i$, $j$, $v\left(y\left(i, j\right)\right)$ is less than or equal to $1$ (denoted by $\mathord{\text{hy}}$), $\left(z \cdot y\right).\mathord{\text{map}}\left(\mathord{\text{residueOrZero}}\right)$ equals $\mathord{\text{z.map}}\left(\mathord{\text{residueOrZero}}\right) \cdot \mathord{\text{y.map}}\left(\mathord{\text{residueOrZero}}\right)$.

$$
\begin{gathered}
\forall\, y : \mathord{\text{Matrix}}\left(n, n, \mathord{\text{LocField}}\left(w\right)\right),\; \mathord{\text{hz}} : \forall\, i, j,\quad v\left(z\left(i, j\right)\right) \le 1,\; \mathord{\text{hy}} : \forall\, i, j,\quad v\left(y\left(i, j\right)\right) \le 1, \\
\left(z \cdot y\right).\mathord{\text{map}}\left(\mathord{\text{residueOrZero}}\right) = \mathord{\text{z.map}}\left(\mathord{\text{residueOrZero}}\right) \cdot \mathord{\text{y.map}}\left(\mathord{\text{residueOrZero}}\right)
\end{gathered}
$$

**Lean declaration (line 74)**

```lean
lemma map_residueOrZero_mul {y : Matrix n n (LocField w)} (hz : ∀ i j, v (z i j) ≤ 1) (hy : ∀ i j,
  v (y i j) ≤ 1) : (z * y).map residueOrZero = z.map residueOrZero * y.map residueOrZero
```

## `card_sub_rank`

**Lemma**

For any parameter $k$, parameter of type $\mathord{\text{Matrix}}\left(m, n, k\right)$ $x$, assuming $k$ is a field, $\mathord{\text{Fintype.card}}\left(n\right) - \mathord{\text{x.rank}}$ equals $\mathord{\text{finrank}}\left(k, \mathord{\text{x.mulVecLin.ker}}\right)$.

$$
\begin{gathered}
\forall\, k,\; \left[\mathord{\text{Field}}\left(k\right)\right],\; x : \mathord{\text{Matrix}}\left(m, n, k\right), \\
\mathord{\text{Fintype.card}}\left(n\right) - \mathord{\text{x.rank}} = \mathord{\text{finrank}}\left(k, \mathord{\text{x.mulVecLin.ker}}\right)
\end{gathered}
$$

**Lean declaration (line 79)**

```lean
lemma card_sub_rank {k} [Field k] (x : Matrix m n k) : Fintype.card n - x.rank = finrank k
  x.mulVecLin.ker
```

## `index_stabilizer_line`

> Over a field with q elements, the subgroup H of GL_n of matrices whose i-th column vanishes
> off the diagonal (the stabiliser of a line) satisfies qⁿ = [GL_n : H](q − 1) + 1.

**Lemma**

For any parameter $F$, parameter $i$, parameter of type $\mathord{\text{Subgroup}}\left(\mathord{\text{GL}}\left(n, F\right)\right)$ $H$, assuming $F$ is a field and an instance of $\mathord{\text{Finite}}\left(F\right)$ is available and For any parameter $g$, $g$ belongs to $H$ if and only if (For any parameter $j$, if $j$ does not equal $i$, then $g\left(j, i\right)$ equals $0$) (denoted by $h$), $\mathord{\text{H.index}}$ equals $\sum_{j \in \mathord{\text{range}}\left(\mathord{\text{Fintype.card}}\left(n\right)\right)} \mathord{\text{.card}}\left(F\right)^{j}$.

$$
\begin{gathered}
\forall\, F,\; \left[\mathord{\text{Field}}\left(F\right)\right],\; \left[\mathord{\text{Finite}}\left(F\right)\right],\; i,\; H : \mathord{\text{Subgroup}}\left(\mathord{\text{GL}}\left(n, F\right)\right),\; h : \forall\, g,\quad g \in H \iff \left(\forall\, j,\quad j \ne i \Longrightarrow g\left(j, i\right) = 0\right), \\
\mathord{\text{H.index}} = \sum_{j \in \mathord{\text{range}}\left(\mathord{\text{Fintype.card}}\left(n\right)\right)} \mathord{\text{.card}}\left(F\right)^{j}
\end{gathered}
$$

**Lean declaration (line 84)**

```lean
lemma index_stabilizer_line {F} [Field F] [Finite F] i {H : Subgroup (GL n F)} (h : ∀ g, g ∈ H ↔
    ∀ j ≠ i, g j i = 0) : H.index = ∑ j ∈ range (Fintype.card n), .card F ^ j
```

## `diagGL_mem_basicDoubleCoset`

> For a uniformiser ϖ of E_w and a set s of indices, the diagonal matrix with ϖ on s and 1
> elsewhere lies in the double coset `basicDoubleCoset` with j = #s, and the kernel of its reduction
> has dimension #s.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 93)**

```lean
lemma diagGL_mem_basicDoubleCoset (h : v ϖ.1 =
  exp (-1)) s : let d := diagGL (if · ∈ s then ϖ else 1)
  d ∈ basicDoubleCoset n w #s ∧ finrank (ResField w)
    (residueKer d.1) = #s := by simp +decide [basicDoubleCoset, -coe_units_inv, ← map_inv,
  diagonal_apply, apply_ite, ↓← card_sub_rank, *, ite_apply, rank_diagonal, ← card_compl]
```

## `mul_mul_mem_basicDoubleCoset`

**Lemma**

For any parameter $k$, $k'$, assuming $k$ belongs to $\mathord{\text{Kw}}\,\ldots$ (denoted by $\mathord{\text{hk}}$) and $k'$ belongs to $\mathord{\text{Kw}}\,\ldots$ (denoted by $\mathord{\text{hk'}}$), $k \cdot g \cdot k'$ belongs to $\mathord{\text{basicDoubleCoset}}\left(n, w, j\right)$.

$$
\begin{gathered}
\forall\, k, k',\; \mathord{\text{hk}} : k \in \mathord{\text{Kw}}\,\ldots,\; \mathord{\text{hk'}} : k' \in \mathord{\text{Kw}}\,\ldots, \\
k \cdot g \cdot k' \in \mathord{\text{basicDoubleCoset}}\left(n, w, j\right)
\end{gathered}
$$

**Lean declaration (line 101)**

```lean
lemma mul_mul_mem_basicDoubleCoset {k k'} (hk : k ∈ Kw ..) (hk' : k' ∈ Kw ..) : k * g * k' ∈
  basicDoubleCoset n w j
```

## `v_mul_inv_le_one_iff`

> For g in the double coset of diag(ϖ 1_j, 1) in GL_n(E_w) and a matrix z over E_w with n
> columns, z g⁻¹ is integral if and only if z is integral and the kernel of g mod w lies in
> that of z mod w.

**Lemma**

(For any parameter $i$, $j$, $v\left(\left(z \cdot g^{-1}.1\right)\left(i, j\right)\right)$ is less than or equal to $1$) if and only if ((For any parameter $i$, $j$, $v\left(z\left(i, j\right)\right)$ is less than or equal to $1$) and $\mathord{\text{residueKer}}\left(\mathord{\text{g.1}}\right)$ is less than or equal to $\mathord{\text{residueKer}}\left(z\right)$).

$$
\left(\forall\, i, j,\quad v\left(\left(z \cdot g^{-1}.1\right)\left(i, j\right)\right) \le 1\right) \iff \left(\forall\, i, j,\quad v\left(z\left(i, j\right)\right) \le 1\right) \land \mathord{\text{residueKer}}\left(\mathord{\text{g.1}}\right) \le \mathord{\text{residueKer}}\left(z\right)
$$

**Lean declaration (line 109)**

```lean
lemma v_mul_inv_le_one_iff : (∀ i j, v ((z * g⁻¹.1) i j) ≤ 1) ↔ (∀ i j, v (z i j) ≤ 1) ∧
  residueKer g.1 ≤ residueKer z
```

## `mul_inv_mem_Kw_iff`

**Lemma**

assuming $g'$ belongs to $\mathord{\text{basicDoubleCoset}}\left(n, w, i\right)$ (denoted by $\mathord{\text{hg'}}$), $g \cdot g'^{-1}$ belongs to $\mathord{\text{Kw}}\,\ldots$ if and only if $\mathord{\text{residueKer}}\left(\mathord{\text{g.1}}\right)$ equals $\mathord{\text{residueKer}}\left(\mathord{\text{g'.1}}\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hg'}} : g' \in \mathord{\text{basicDoubleCoset}}\left(n, w, i\right), \\
g \cdot g'^{-1} \in \mathord{\text{Kw}}\,\ldots \iff \mathord{\text{residueKer}}\left(\mathord{\text{g.1}}\right) = \mathord{\text{residueKer}}\left(\mathord{\text{g'.1}}\right)
\end{gathered}
$$

**Lean declaration (line 117)**

```lean
lemma mul_inv_mem_Kw_iff (hg' : g' ∈ basicDoubleCoset n w i) : g * g'⁻¹ ∈ Kw .. ↔ residueKer g.1 =
  residueKer g'.1
```

## `exists_residueKer_mul_eq`

**Lemma**

assuming $\mathord{\text{finrank}}\left(\mathord{\text{ResField}}\left(w\right), \mathord{\text{residueKer}}\left(\mathord{\text{g.1}}\right)\right)$ equals $\mathord{\text{finrank}}\left(\mathord{\text{ResField}}\left(w\right), U\right)$ (denoted by $h$), There exists parameter $k$ such that $k$ belongs to $\mathord{\text{basicDoubleCoset}}\left(n, w, j\right)$ and ($\mathord{\text{residueKer}}\left(\mathord{\text{k.1}}\right)$ equals $U$ and $k^{-1} \cdot g$ belongs to $\mathord{\text{Kw}}\,\ldots$).

$$
\begin{gathered}
\forall\, h : \mathord{\text{finrank}}\left(\mathord{\text{ResField}}\left(w\right), \mathord{\text{residueKer}}\left(\mathord{\text{g.1}}\right)\right) = \mathord{\text{finrank}}\left(\mathord{\text{ResField}}\left(w\right), U\right), \\
\exists\, k,\quad k \in \mathord{\text{basicDoubleCoset}}\left(n, w, j\right) \land \mathord{\text{residueKer}}\left(\mathord{\text{k.1}}\right) = U \land k^{-1} \cdot g \in \mathord{\text{Kw}}\,\ldots
\end{gathered}
$$

**Lean declaration (line 121)**

```lean
lemma exists_residueKer_mul_eq (h : finrank (ResField w) (residueKer g.1) =
  finrank (ResField w) U) : ∃ k ∈ basicDoubleCoset n w j, residueKer k.1 = U ∧
  k⁻¹ * g ∈ Kw ..
```

## `basicCosetRep`

> For a subspace U of k_w^n, a chosen element of the double coset of diag(ϖ 1_j, 1), j = dim
> U, whose reduction modulo w has kernel U.

This declaration is shown in the original Lean. Expected ), found ▸.

**Lean declaration (line 133)**

```lean
def basicCosetRep := (((exists_subset_card_eq (U.finrank_le.trans_eq (finrank_pi _))).choose_spec.2
  ▸ diagGL_mem_basicDoubleCoset (v_uniformizer w) _).elim (exists_residueKer_mul_eq U)).choose
```

## `finrank_residueKer`

**Lemma**

$\mathord{\text{finrank}}\left(\mathord{\text{ResField}}\left(w\right), \mathord{\text{residueKer}}\left(\mathord{\text{g.1}}\right)\right)$ equals $j$.

$$
\mathord{\text{finrank}}\left(\mathord{\text{ResField}}\left(w\right), \mathord{\text{residueKer}}\left(\mathord{\text{g.1}}\right)\right) = j
$$

**Lean declaration (line 139)**

```lean
lemma finrank_residueKer : finrank (ResField w) (residueKer g.1) = j
```

## `basicDoubleCoset_eq`

> For every g in the set `basicDoubleCoset` of index j, that set is the double coset GL_n(O_w) g
> GL_n(O_w).

**Lemma**

$\mathord{\text{basicDoubleCoset}}\left(n, w, j\right)$ equals $\mathord{\text{doubleCoset}}\left(g, \mathord{\text{Kw}}\left(n, w\right), \mathord{\text{Kw}}\left(n, w\right)\right)$.

$$
\mathord{\text{basicDoubleCoset}}\left(n, w, j\right) = \mathord{\text{doubleCoset}}\left(g, \mathord{\text{Kw}}\left(n, w\right), \mathord{\text{Kw}}\left(n, w\right)\right)
$$

**Lean declaration (line 145)**

```lean
lemma basicDoubleCoset_eq : basicDoubleCoset n w j = doubleCoset g (Kw n w) (Kw n w)
```

## `le_card_of_mem_basicDoubleCoset`

**Lemma**

$j$ is less than or equal to $\mathord{\text{Fintype.card}}\left(n\right)$.

$$
j \le \mathord{\text{Fintype.card}}\left(n\right)
$$

**Lean declaration (line 150)**

```lean
lemma le_card_of_mem_basicDoubleCoset : j ≤
  Fintype.card n
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{Fintype}}\left(\mathord{\text{Submodule}}\left(\mathord{\text{ResField}}\left(w\right), n \to \mathord{\text{ResField}}\left(w\right)\right)\right)$.

$$
\mathord{\text{Fintype}}\left(\mathord{\text{Submodule}}\left(\mathord{\text{ResField}}\left(w\right), n \to \mathord{\text{ResField}}\left(w\right)\right)\right)
$$

**Lean declaration (line 155)**

```lean
instance : Fintype (Submodule (ResField w) (n → ResField w))
```

## `transposeGL_mem_basicDoubleCoset`

**Lemma**

$\mathord{\text{transposeGL}}\left(g\right)$ belongs to $\mathord{\text{basicDoubleCoset}}\left(n, w, j\right)$ if and only if $g$ belongs to $\mathord{\text{basicDoubleCoset}}\left(n, w, j\right)$.

$$
\mathord{\text{transposeGL}}\left(g\right) \in \mathord{\text{basicDoubleCoset}}\left(n, w, j\right) \iff g \in \mathord{\text{basicDoubleCoset}}\left(n, w, j\right)
$$

**Lean declaration (line 157)**

```lean
lemma transposeGL_mem_basicDoubleCoset : transposeGL g ∈ basicDoubleCoset n w j ↔
  g ∈ basicDoubleCoset n w j
```

## `isBiInvariant_basicDoubleCoset`

**Lemma**

For any parameter $j$, $\mathord{\text{IsBiInvariant}}\left(\left(A := A\right), \mathord{\text{Kw}}\,\ldots, \mathord{\text{basicDoubleCoset}}\left(n, w, j\right).\mathord{\text{indicator}}\left(1\right)\right)$ holds.

$$
\begin{gathered}
\forall\, j, \\
\mathord{\text{IsBiInvariant}}\left(\left(A := A\right), \mathord{\text{Kw}}\,\ldots, \mathord{\text{basicDoubleCoset}}\left(n, w, j\right).\mathord{\text{indicator}}\left(1\right)\right)
\end{gathered}
$$

**Lean declaration (line 162)**

```lean
@[simp] lemma isBiInvariant_basicDoubleCoset j : IsBiInvariant (A :=
  A) (Kw ..) ((basicDoubleCoset n w j).indicator 1)
```

## `heckeFun_basicDoubleCoset_inv`

> For v fixed by K = GL_n(O_w), the function g ↦ 1_D(g⁻¹), D = `basicDoubleCoset` j, sends v to
> ∑_U π(γ_U⁻¹)v, over the j-dimensional subspaces U of k_w^n, with k_w the residue field and γ_U =
> `basicCosetRep` U.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 172)**

```lean
lemma heckeFun_basicDoubleCoset_inv : heckeFun π (Kw ..) ((basicDoubleCoset n w j).indicator 1 ·⁻¹)
  v = ∑ U with finrank (ResField w) (SubmoduleElem U) = j, π (basicCosetRep U)⁻¹
  v := by rw [(heckeFun_eq_sum (by simp) hv _ (r := basicCosetRep⁻¹) (inv_surjective.forall.2 fun g
  _ ↦ ⟨residueKer g.1, _⟩)).2, sum_congr rfl] <;> simp [QuotientGroup.eq,
  indicator, InjOn] <;> grind [finrank_residueKer, basicCosetRep, mul_inv_mem_Kw_iff]
```

## `heckeGL_eq_sum`

> For v fixed by GL_n(O_w) in a representation π of GL_n(E_w), the j-th Hecke operator sends v
> to ∑_U π(γ_Uᵀ)v, over the j-dimensional subspaces U of k_w^n, with k_w the residue field and
> γ_U = `basicCosetRep` U.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 181)**

```lean
lemma heckeGL_eq_sum : heckeGL π j v = ∑ U with finrank (ResField w) (SubmoduleElem U) = j,
  π (transposeGL (basicCosetRep U)) v := by refine' (heckeFun_basicDoubleCoset_inv (π :=
  π.comp invTransposeGL.toMonoidHom) _).subst (heckeFun_comp invTransposeGL.toMonoidHom
  _ _ _ invTransposeGL.surjective _ (by tauto) fun _ ↦
  if_congr transposeGL_mem_basicDoubleCoset.symm _ _) <;> simp_all
```

## `heckeGL_dual`

> Let ϖ be a uniformiser of E_w, n = i + j, and v fixed by GL_n(O_w). Acting on v by the
> indicator of the inverse of the double coset of T_i and then by the scalar matrix ϖ gives
> T_j v.

**Lemma**

assuming $\mathord{\text{Valued.v}}\left(\mathord{\text{ϖ.1}}\right)$ equals $\mathord{\text{exp}}\left(-1\right)$ (denoted by $h$) and $\mathord{\text{Fintype.card}}\left(n\right)$ equals $i + j$ (denoted by $e$), $\pi\left(\mathord{\text{.scalar}}\left(n, \mathord{\text{ϖ}}\right), \left(\mathord{\text{heckeFun}}\left(\pi, \mathord{\text{Kw}}\,\ldots, \left(\mathord{\text{basicDoubleCoset}}\left(n, w, i\right).\mathord{\text{indicator}}\left(1, \mathord{\cdot}^{-1}\right)\right), v\right)\right)\right)$ equals $\mathord{\text{heckeGL}}\left(\pi, j, v\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{Valued.v}}\left(\mathord{\text{ϖ.1}}\right) = \mathord{\text{exp}}\left(-1\right),\; e : \mathord{\text{Fintype.card}}\left(n\right) = i + j, \\
\pi\left(\mathord{\text{.scalar}}\left(n, \mathord{\text{ϖ}}\right), \left(\mathord{\text{heckeFun}}\left(\pi, \mathord{\text{Kw}}\,\ldots, \left(\mathord{\text{basicDoubleCoset}}\left(n, w, i\right).\mathord{\text{indicator}}\left(1, \mathord{\cdot}^{-1}\right)\right), v\right)\right)\right) = \mathord{\text{heckeGL}}\left(\pi, j, v\right)
\end{gathered}
$$

**Lean declaration (line 190)**

```lean
lemma heckeGL_dual (h : Valued.v ϖ.1 = exp (-1)) (e : Fintype.card n = i + j) : π (.scalar n ϖ)
    (heckeFun π (Kw ..) ((basicDoubleCoset n w i).indicator 1 ·⁻¹) v) = heckeGL π j v
```

## `heckeGL_zero`

**Lemma**

$\mathord{\text{heckeGL}}\left(\pi, 0, v\right)$ equals $v$.

$$
\mathord{\text{heckeGL}}\left(\pi, 0, v\right) = v
$$

**Lean declaration (line 195)**

```lean
lemma heckeGL_zero : heckeGL π 0 v = v
```

## Lean context

```lean
noncomputable section

open Matrix IsLocalRing Module Valued DoubleCoset Set Finset WithZero Projectivization

variable (n : Type*) {A W E : Type*} [Fintype n] [Field E] [NumberField E] (w :
  FinPlace E) [CommRing A] [AddCommGroup W] [Module A W]

attribute [-simp] WithZero.inv_exp

attribute [local simp] WithZero.exp_neg

variable {n w π j g i g' m} {ϖ : (LocField w)ˣ} {z : Matrix m n (LocField w)}
  (U : Submodule (ResField w) (n → ResField w)) (hg : g ∈ basicDoubleCoset n w j)

set_option synthInstance.maxHeartbeats 200000 in

include hg

omit hg in lemma basicCosetRep_spec : basicCosetRep U ∈ basicDoubleCoset n w
  (finrank (ResField w) U) ∧ residueKer (basicCosetRep U).1 = U := by grind [basicCosetRep]

omit hg

variable {v : W} (hv : v ∈ levelSpace (A := A) π (Kw n w))

include hv
```
