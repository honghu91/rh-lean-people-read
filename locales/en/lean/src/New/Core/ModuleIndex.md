# Mathematical notes on `ModuleIndex.lean`

Source file `src/New/Core/ModuleIndex.lean`

Declarations identified: 10.

See the Lean context at the end for file-level parameters and notation.

> General lemmas on `IndexDvd` and `HasType`: bookkeeping for the index of a submodule.
> 
> Part of: A Frobenius-twisted Hecke operator has small elementary divisors (see
> New.Columns.TwistedHeckeType).
> 
> This file: Index of a submodule bounded via determinants; multiplicativity; operators onto up to
> small index.

## `IndexDvd`

> The property that every finite family (Φ_k) in M admits a square matrix m over O with det m
> dividing z and all combinations ∑_k m_{ik} Φ_k in N.

**Definition of the proposition**

For any parameter $n$, parameter of type $\mathord{\text{Fin}}\left(n\right) \to V$ $\Phi$, if (For any parameter $k$, $\Phi\left(k\right)$ belongs to $M$), then There exists parameter $m$ such that $\mathord{\text{det}}\left(m\right)$ divides $z$ and (For any parameter $i$, $\sum_{k} m\left(i, k\right) \cdot \Phi\left(k\right)$ belongs to $N$).

$$
\begin{gathered}
\forall\, n,\; \Phi : \mathord{\text{Fin}}\left(n\right) \to V, \\
\left(\forall\, k,\quad \Phi\left(k\right) \in M\right)\;\Longrightarrow \\
\exists\, m,\quad \mathord{\text{det}}\left(m\right) \mid z \land \left(\forall\, i,\quad \sum_{k} m\left(i, k\right) \cdot \Phi\left(k\right) \in N\right)
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
def IndexDvd := ∀ n (Φ : Fin n → V), (∀ k, Φ k ∈ M) → ∃ m, det m ∣ z ∧ ∀ i, ∑ k, m i k • Φ k ∈ N
```

## `IndexDvd.comap`

> `IndexDvd` pulls back along a linear map f: U → V: if it holds for (M, N, z), f(M') ⊆ M and
> every x in M' with f(x) in N lies in N', then it holds for (M', N', z).

**Lemma**

For any parameter of type $\mathord{\text{IndexDvd}}\left(M, N, z\right)$ $h$, parameter of type $U \mathbin{\text{→ₗ}_{O}} V$ $f$, if $M'$ is less than or equal to $\mathord{\text{M.comap}}\left(f\right)$ and (For any parameter $x$, if $x$ belongs to $M'$ and $f\left(x\right)$ belongs to $N$, then $x$ belongs to $N'$), then $\mathord{\text{IndexDvd}}\left(M', N', z\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IndexDvd}}\left(M, N, z\right),\; f : U \mathbin{\text{→ₗ}_{O}} V, \\
M' \le \mathord{\text{M.comap}}\left(f\right)\;\Longrightarrow \\
\left(\forall\, x,\quad x \in M' \Longrightarrow f\left(x\right) \in N \Longrightarrow x \in N'\right)\;\Longrightarrow \\
\mathord{\text{IndexDvd}}\left(M', N', z\right)
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
lemma IndexDvd.comap (h : IndexDvd M N z) (f : U →ₗ[O] V) : M' ≤ M.comap f → (∀ x ∈ M', f x ∈ N →
  x ∈ N') → IndexDvd M' N' z
```

## `IndexDvd.of_le`

> If M ⊆ N, then `IndexDvd` holds for M, N and every scalar z.

**Lemma**

if $M$ is less than or equal to $N$, then $\mathord{\text{IndexDvd}}\left(M, N, z\right)$ holds.

$$
\begin{gathered}
M \le N\;\Longrightarrow \\
\mathord{\text{IndexDvd}}\left(M, N, z\right)
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
@[simp] lemma IndexDvd.of_le : M ≤ N → IndexDvd M N z
```

## `IndexDvd.trans`

> If `IndexDvd` holds for (M, N, z) and for (N, P, a), then it holds for (M, P, za).

**Lemma**

For any parameter of type $\mathord{\text{IndexDvd}}\left(M, N, z\right)$ $h$, parameter of type $\mathord{\text{IndexDvd}}\left(N, P, a\right)$ $g$, $\mathord{\text{IndexDvd}}\left(M, P, z \cdot a\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IndexDvd}}\left(M, N, z\right),\; g : \mathord{\text{IndexDvd}}\left(N, P, a\right), \\
\mathord{\text{IndexDvd}}\left(M, P, z \cdot a\right)
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
lemma IndexDvd.trans (h : IndexDvd M N z) (g : IndexDvd N P a) : IndexDvd M P (z * a)
```

## `IndexDvd.map`

> `IndexDvd` pushes forward along a linear map f: if it holds for (M, N, z), M' ⊆ f(M) + N'
> and f(N) ⊆ N', then it holds for (M', N', z).

**Lemma**

For any parameter of type $\mathord{\text{IndexDvd}}\left(M, N, z\right)$ $h$, parameter of type $V \mathbin{\text{→ₗ}_{O}} U$ $f$, if $M'$ is less than or equal to $\mathord{\text{M.map}}\left(f\right) \sqcup N'$ and $\mathord{\text{N.map}}\left(f\right)$ is less than or equal to $N'$, then $\mathord{\text{IndexDvd}}\left(M', N', z\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IndexDvd}}\left(M, N, z\right),\; f : V \mathbin{\text{→ₗ}_{O}} U, \\
M' \le \mathord{\text{M.map}}\left(f\right) \sqcup N'\;\Longrightarrow \\
\mathord{\text{N.map}}\left(f\right) \le N'\;\Longrightarrow \\
\mathord{\text{IndexDvd}}\left(M', N', z\right)
\end{gathered}
$$

**Lean declaration (line 37)**

```lean
lemma IndexDvd.map (h : IndexDvd M N z) (f : V →ₗ[O] U) : M' ≤ M.map f ⊔ N' → N.map f ≤ N' →
  IndexDvd M' N' z
```

## `IndexDvd.sup`

> Let f_i : V → U be O-linear, M ⊂ V, N' ⊂ U submodules, with `IndexDvd` holding for (M,
> f_i⁻¹(N'), z) for each i. For finite s it then holds for (Q, N', z^|s|), Q the span of N' and the
> f_i(M), i ∈ s.

**Lemma**

For any parameter of type $\iota \to V \mathbin{\text{→ₗ}_{O}} U$ $f$, parameter of type $\forall\, i,\quad \mathord{\text{IndexDvd}}\left(M, \mathord{\text{.comap}}\left(f\left(i\right), N'\right), z\right)$ $h$, parameter of type $\mathord{\text{Finset}}\left(\iota\right)$ $s$, $\mathord{\text{IndexDvd}}\left(\left(\mathord{\text{span}}\left(O, \left(\mathord{\text{.image2}}\left(\left(f\left(\mathord{\cdot}\right)\right), s, M\right) \cup N'\right)\right)\right), N', z^{\#s}\right)$ holds.

$$
\begin{gathered}
\forall\, f : \iota \to V \mathbin{\text{→ₗ}_{O}} U,\; h : \forall\, i,\quad \mathord{\text{IndexDvd}}\left(M, \mathord{\text{.comap}}\left(f\left(i\right), N'\right), z\right),\; s : \mathord{\text{Finset}}\left(\iota\right), \\
\mathord{\text{IndexDvd}}\left(\left(\mathord{\text{span}}\left(O, \left(\mathord{\text{.image2}}\left(\left(f\left(\mathord{\cdot}\right)\right), s, M\right) \cup N'\right)\right)\right), N', z^{\#s}\right)
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma IndexDvd.sup {f : ι → V →ₗ[O] U} (h : ∀ i, IndexDvd M (.comap (f i) N') z) (s : Finset ι) :
    IndexDvd (span O (.image2 (f ·) s M ∪ N')) N' (z ^ #s)
```

## `IndexDvd.comp`

**Lemma**

assuming $\mathord{\text{M.map}}\left(f\right)$ is less than or equal to $M$ (denoted by $e$), if $\mathord{\text{IndexDvd}}\left(M, \mathord{\text{M.map}}\left(f\right) \sqcup a \cdot M, z\right)$ holds and $\mathord{\text{IndexDvd}}\left(M, N \sqcup a \cdot M, z'\right)$ holds, then $\mathord{\text{IndexDvd}}\left(M, \mathord{\text{N.map}}\left(f\right) \sqcup a \cdot M, z \cdot z'\right)$ holds.

$$
\begin{gathered}
\forall\, e : \mathord{\text{M.map}}\left(f\right) \le M, \\
\mathord{\text{IndexDvd}}\left(M, \mathord{\text{M.map}}\left(f\right) \sqcup a \cdot M, z\right)\;\Longrightarrow \\
\mathord{\text{IndexDvd}}\left(M, N \sqcup a \cdot M, z'\right)\;\Longrightarrow \\
\mathord{\text{IndexDvd}}\left(M, \mathord{\text{N.map}}\left(f\right) \sqcup a \cdot M, z \cdot z'\right)
\end{gathered}
$$

**Lean declaration (line 50)**

```lean
lemma IndexDvd.comp (e : M.map f ≤ M) : IndexDvd M (M.map f ⊔ a • M) z → IndexDvd M (N ⊔ a • M) z' →
  IndexDvd M (N.map f ⊔ a • M) (z * z')
```

## `HasType`

> The endomorphism y preserves the submodule M, and the index of yM + p^nM in M divides p^l,
> in the sense of `IndexDvd`, for some natural l ≤ c.

**Definition of the proposition**

For any parameter $p$, $M$, $n$, parameter of type $\mathord{\text{End}}\left(O, V\right)$ $y$, real number $c$, $\mathord{\text{M.map}}\left(y\right)$ is less than or equal to $M$ and (There exists natural number $l$ such that $l$ is less than or equal to $c$ and $\mathord{\text{IndexDvd}}\left(M, \mathord{\text{M.map}}\left(y\right) \sqcup p^{n} \cdot M, p^{l}\right)$ holds).

$$
\begin{gathered}
\forall\, p, M, n,\; y : \mathord{\text{End}}\left(O, V\right),\; c\in \mathbb{R}, \\
\mathord{\text{M.map}}\left(y\right) \le M \land \left(\exists\, l\in \mathbb{N},\quad l \le c \land \mathord{\text{IndexDvd}}\left(M, \mathord{\text{M.map}}\left(y\right) \sqcup p^{n} \cdot M, p^{l}\right)\right)
\end{gathered}
$$

**Lean declaration (line 55)**

```lean
def HasType p M n (y : End O V) (c : ℝ) :=
  M.map y ≤ M ∧ ∃ l : ℕ, l ≤ c ∧ IndexDvd M (M.map y ⊔ p ^ n • M) (p ^ l)
```

## `HasType.prod`

> Exponents add under products: if each operator T(l), l in a list L, has type (`HasType`) with
> exponent t(l) for fixed z, M, s, then the product of the T(l) has type with exponent ∑ t(l).

**Lemma**

For any parameter $s$, $T$, $t$, parameter of type $\mathord{\text{List}}\left(\iota\right)$ $L$, if (For any parameter $l$, if $l$ belongs to $L$, then $\mathord{\text{HasType}}\left(z, M, s, T\left(l\right), t\left(l\right)\right)$ holds), then $\mathord{\text{HasType}}\left(z, M, s, \mathord{\text{L.map}}\left(T\right).\mathord{\text{prod}}, \mathord{\text{L.map}}\left(t\right).\mathord{\text{sum}}\right)$ holds.

$$
\begin{gathered}
\forall\, s, T, t,\; L : \mathord{\text{List}}\left(\iota\right), \\
\left(\forall\, l,\quad l \in L \Longrightarrow \mathord{\text{HasType}}\left(z, M, s, T\left(l\right), t\left(l\right)\right)\right)\;\Longrightarrow \\
\mathord{\text{HasType}}\left(z, M, s, \mathord{\text{L.map}}\left(T\right).\mathord{\text{prod}}, \mathord{\text{L.map}}\left(t\right).\mathord{\text{sum}}\right)
\end{gathered}
$$

**Lean declaration (line 60)**

```lean
lemma HasType.prod {s T t} (L : List ι) : (∀ l ∈ L, HasType z M s (T l) (t l)) →
    HasType z M s (L.map T).prod (L.map t).sum
```

## `IndexDvd.of_det_dvd`

> Let O be a valuation domain and A a square matrix over O indexed by ι whose determinant
> divides z. If N contains the image of A in O^ι, then `IndexDvd` holds for (O^ι, N, z).

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(\iota, \iota, O\right)$ $A$, parameter $N$, assuming an instance of $\mathord{\text{IsDomain}}\left(O\right)$ is available and an instance of $\mathord{\text{ValuationRing}}\left(O\right)$ is available and $\iota$ is a finite type and $\mathord{\text{A.det}}$ divides $z$ (denoted by $h$) and $\mathord{\text{.map}}\left(\mathord{\text{A.mulVecLin}}, \top\right)$ is less than or equal to $N$ (denoted by $e$), $\mathord{\text{IndexDvd}}\left(\top, N, z\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsDomain}}\left(O\right)\right],\; \left[\mathord{\text{ValuationRing}}\left(O\right)\right],\; \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; A : \mathord{\text{Matrix}}\left(\iota, \iota, O\right),\; N,\; h : \mathord{\text{A.det}} \mid z,\; e : \mathord{\text{.map}}\left(\mathord{\text{A.mulVecLin}}, \top\right) \le N, \\
\mathord{\text{IndexDvd}}\left(\top, N, z\right)
\end{gathered}
$$

**Lean declaration (line 68)**

```lean
lemma IndexDvd.of_det_dvd [IsDomain O] [ValuationRing O] [Fintype ι] {A : Matrix ι ι O} {N}
    (h : A.det ∣ z) (e : .map A.mulVecLin ⊤ ≤ N) : IndexDvd ⊤ N z
```

## Lean context

```lean
open Matrix Submodule Finset Pointwise Module

variable {O U V ι} [CommRing O] [AddCommGroup U] [Module O U] [AddCommGroup V] [Module O V]
  {M N P : Submodule O V} {M' N' : Submodule O U} {z z' a : O} {f : V →ₗ[O] V}

attribute [local simp] sum_smul_mem

variable (M N z) in
```
