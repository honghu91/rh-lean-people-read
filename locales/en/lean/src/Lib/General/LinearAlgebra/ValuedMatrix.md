# Mathematical notes on `ValuedMatrix.lean`

Source file `src/Lib/General/LinearAlgebra/ValuedMatrix.lean`

Declarations identified: 13.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of linear algebra and matrices (textbook or folklore).
> 
> This file: Polynomials in matrices: adjoints, base change, invertibility, characteristic polynomial
> divisibility. Diagonalisation with simple roots; Sylvester's law of inertia. Valuation bounds for
> matrix products; GL_n(O) as integral entries with unit determinant.

## `star_aeval`

**Lemma**

For any parameter $A$, parameter of type $A$ $x$, parameter $q$, assuming an instance of $\mathord{\text{StarRing}}\left(R\right)$ is available and $A$ is a ring and an instance of $\mathord{\text{StarRing}}\left(A\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(R, A\right)$ is available and an instance of $\mathord{\text{StarModule}}\left(R, A\right)$ is available, $\mathord{\text{star}}\left(\mathord{\text{aeval}}\left(x, q\right)\right)$ equals $\mathord{\text{aeval}}\left(\mathord{\text{star}}\left(x\right), \mathord{\text{q.map}}\left(\mathord{\text{starRingEnd}}\left(R\right)\right)\right)$.

$$
\begin{gathered}
\forall\, A,\; \left[\mathord{\text{StarRing}}\left(R\right)\right],\; \left[\mathord{\text{Ring}}\left(A\right)\right],\; \left[\mathord{\text{StarRing}}\left(A\right)\right],\; \left[\mathord{\text{Algebra}}\left(R, A\right)\right],\; \left[\mathord{\text{StarModule}}\left(R, A\right)\right],\; x : A,\; q, \\
\mathord{\text{star}}\left(\mathord{\text{aeval}}\left(x, q\right)\right) = \mathord{\text{aeval}}\left(\mathord{\text{star}}\left(x\right), \mathord{\text{q.map}}\left(\mathord{\text{starRingEnd}}\left(R\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 14)**

```lean
lemma star_aeval {A} [StarRing R] [Ring A] [StarRing A] [Algebra R A] [StarModule R A] (x : A) q :
    star (aeval x q) = aeval (star x) (q.map (starRingEnd R))
```

## `map_aeval_matrix`

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(n, n, R\right)$ $Y$, parameter $z$, $\mathord{\text{aeval}}\left(Y, z\right).\mathord{\text{map}}\left(\psi\right)$ equals $\mathord{\text{aeval}}\left(\mathord{\text{Y.map}}\left(\psi\right), \mathord{\text{z.map}}\left(\psi\right)\right)$.

$$
\begin{gathered}
\forall\, Y : \mathord{\text{Matrix}}\left(n, n, R\right),\; z, \\
\mathord{\text{aeval}}\left(Y, z\right).\mathord{\text{map}}\left(\psi\right) = \mathord{\text{aeval}}\left(\mathord{\text{Y.map}}\left(\psi\right), \mathord{\text{z.map}}\left(\psi\right)\right)
\end{gathered}
$$

**Lean declaration (line 18)**

```lean
lemma map_aeval_matrix (Y : Matrix n n R) z : (aeval Y z).map ψ = aeval (Y.map ψ) (z.map ψ)
```

## `twistedNorm_map_eq_prod`

**Lemma**

For any parameter $p$, For any parameter of type $S\left[X\right]$ $z$, $\mathord{\text{twistedNorm}}\left(\mathord{\text{.map}}\left(\sigma\right), p, z\right)$ equals $\prod_{i \in \mathord{\text{range}}\left(p\right)} \mathord{\text{z.map}}\left(\sigma^{i}\right)$.

$$
\begin{gathered}
\forall\, p, \\
\forall\, z : S\left[X\right], \\
\mathord{\text{twistedNorm}}\left(\mathord{\text{.map}}\left(\sigma\right), p, z\right) = \prod_{i \in \mathord{\text{range}}\left(p\right)} \mathord{\text{z.map}}\left(\sigma^{i}\right)
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma twistedNorm_map_eq_prod p : ∀ z : S[X], twistedNorm (.map σ) p z = ∏ i ∈ range p, z.map (σ ^
  i)
```

## `aeval_semiconj`

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(m, m, R\right)$ $y$, parameter of type $R\left[X\right]$ $q$, assuming $c \cdot x$ equals $y \cdot c$ (denoted by $h$), $c \cdot \mathord{\text{aeval}}\left(x, q\right)$ equals $\mathord{\text{aeval}}\left(y, q\right) \cdot c$.

$$
\begin{gathered}
\forall\, y : \mathord{\text{Matrix}}\left(m, m, R\right),\; h : c \cdot x = y \cdot c,\; q : R\left[X\right], \\
c \cdot \mathord{\text{aeval}}\left(x, q\right) = \mathord{\text{aeval}}\left(y, q\right) \cdot c
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
lemma aeval_semiconj {y : Matrix m m R} (h : c * x = y * c) (q : R[X]) : c * aeval x q = aeval y q *
    c
```

## `commute_conjTranspose_aeval`

**Lemma**

For any parameter of type $\mathord{\text{type\_of}} \bmod x$ $x$, parameter of type $R\left[X\right]$ $w$, $z$, assuming an instance of $\mathord{\text{StarRing}}\left(R\right)$ is available and an instance of $\mathord{\text{IsStarNormal}}\left(x\right)$ is available, $\mathord{\text{Commute}}\left(\mathord{\text{aeval}}\left(x, w\right), \mathord{\text{ᴴ}}, \mathord{\text{aeval}}\left(x, z\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{StarRing}}\left(R\right)\right],\; x : \mathord{\text{type\_of}} \bmod x,\; \left[\mathord{\text{IsStarNormal}}\left(x\right)\right],\; w, z : R\left[X\right], \\
\mathord{\text{Commute}}\left(\mathord{\text{aeval}}\left(x, w\right), \mathord{\text{ᴴ}}, \mathord{\text{aeval}}\left(x, z\right)\right)
\end{gathered}
$$

**Lean declaration (line 27)**

```lean
lemma commute_conjTranspose_aeval [StarRing R] (x : type_of% x) [IsStarNormal x] {w z : R[X]} :
  Commute (aeval x w)ᴴ
  (aeval x z)
```

## `charpoly_dvd_charpoly_aeval_comp`

**Lemma**

For any parameter $q$, $\mathord{\text{Y.charpoly}}$ divides $\mathord{\text{aeval}}\left(Y, q\right).\mathord{\text{charpoly.comp}}\left(q\right)$.

$$
\begin{gathered}
\forall\, q, \\
\mathord{\text{Y.charpoly}} \mid \mathord{\text{aeval}}\left(Y, q\right).\mathord{\text{charpoly.comp}}\left(q\right)
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
lemma charpoly_dvd_charpoly_aeval_comp q : Y.charpoly ∣ (aeval Y q).charpoly.comp q
```

## `isUnit_aeval_iff_isCoprime`

> For a square matrix Y over a commutative ring and a polynomial z, the matrix z(Y) is
> invertible if and only if z is coprime to the characteristic polynomial of Y.

**Lemma**

For any parameter $z$, $\mathord{\text{IsUnit}}\left(\mathord{\text{aeval}}\left(Y, z\right)\right)$ holds if and only if $\mathord{\text{IsCoprime}}\left(\mathord{\text{Y.charpoly}}, z\right)$ holds.

$$
\begin{gathered}
\forall\, z, \\
\mathord{\text{IsUnit}}\left(\mathord{\text{aeval}}\left(Y, z\right)\right) \iff \mathord{\text{IsCoprime}}\left(\mathord{\text{Y.charpoly}}, z\right)
\end{gathered}
$$

**Lean declaration (line 37)**

```lean
lemma isUnit_aeval_iff_isCoprime {z} : IsUnit (aeval Y z) ↔ IsCoprime Y.charpoly z
```

## `exists_gl_map_eq_of_fixed`

> Let ψ: R → S be an injective ring homomorphism and σ a ring endomorphism of S whose fixed
> points lie in the image of ψ. Then every g in GL_n(S) fixed entrywise by σ is the image
> under ψ of an element of GL_n(R).

**Lemma**

For any parameter of type $R \mathbin{\text{→+*}} S$ $\psi$, parameter of type $\Uparrow \psi.\mathord{\text{Injective}}$ $\mathord{\text{inj}}$, parameter of type $\mathord{\text{GL}}\left(n, S\right)$ $g$, assuming For any parameter $x$, if $\sigma\left(x\right)$ equals $x$, then $x$ belongs to $\mathord{\text{ψ.range}}$ (denoted by $\mathord{\text{fix}}$) and $\mathord{\text{g.map}}\left(\sigma\right)$ equals $g$ (denoted by $h$), There exists parameter $k$ such that $\mathord{\text{.map}}\left(\psi, k\right)$ equals $g$.

$$
\begin{gathered}
\forall\, \psi : R \mathbin{\text{→+*}} S,\; \mathord{\text{inj}} : \Uparrow \psi.\mathord{\text{Injective}},\; \mathord{\text{fix}} : \forall\, x,\quad \sigma\left(x\right) = x \Longrightarrow x \in \mathord{\text{ψ.range}},\; g : \mathord{\text{GL}}\left(n, S\right),\; h : \mathord{\text{g.map}}\left(\sigma\right) = g, \\
\exists\, k,\quad \mathord{\text{.map}}\left(\psi, k\right) = g
\end{gathered}
$$

**Lean declaration (line 45)**

```lean
lemma exists_gl_map_eq_of_fixed {ψ : R →+* S} (inj : (⇑ψ).Injective) (fix : ∀ x, σ x = x →
  x ∈ ψ.range) {g : GL n S} (h : g.map σ = g) : ∃ k, .map ψ k = g
```

## `twistedNorm_diagGL`

**Lemma**

For any parameter of type $n \to \mathord{\text{Sˣ}}$ $d$, parameter $p$, $\mathord{\text{twistedNorm}}\left(\mathord{\text{.map}}\left(\sigma\right), p, \mathord{\text{diagGL}}\left(d\right)\right)$ equals $\mathord{\text{diagonal}}\left(i \mapsto \prod_{l \in \mathord{\text{range}}\left(p\right)} \left(\sigma^{l}\right)\left(d\left(i\right)\right)\right)$.

$$
\begin{gathered}
\forall\, d : n \to \mathord{\text{Sˣ}},\; p, \\
\mathord{\text{twistedNorm}}\left(\mathord{\text{.map}}\left(\sigma\right), p, \mathord{\text{diagGL}}\left(d\right)\right) = \mathord{\text{diagonal}}\left(i \mapsto \prod_{l \in \mathord{\text{range}}\left(p\right)} \left(\sigma^{l}\right)\left(d\left(i\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 51)**

```lean
@[simp] lemma twistedNorm_diagGL (d : n → Sˣ) p : twistedNorm (.map σ) p (diagGL d) =
  diagonal fun i ↦ ∏ l ∈ range p, (σ ^ l) (d i)
```

## `isConj_diagonal_of_isRoot_charpoly`

> If the characteristic polynomial of a complex square matrix g vanishes at pairwise distinct
> numbers x_i, one for each row index i, then g is conjugate by an invertible matrix to the
> diagonal matrix with entries x_i.

This declaration is shown in the original Lean. Unsupported symbol ↪.

**Lean declaration (line 58)**

```lean
lemma isConj_diagonal_of_isRoot_charpoly {x : n ↪ ℂ} (hg : ∀ i, g.charpoly.IsRoot (x i)) :
  IsConj (diagonal x) g := by
  choose v hv using (g.charpoly_toLin' ▸ hg · |> (hasEigenvalue_iff_isRoot_charpoly ..).2
    |>.exists_hasEigenvector)
  use (linearIndependent_col_iff_isUnit.1 (eigenvectors_linearIndependent' _ _ x.2 v hv)).unit
  ext; simpa [mul_comm] using! congrFun (hv _).apply_eq_smul.symm _
```

## `sylvester_law_of_inertia`

> Sylvester's law of inertia: if hᴴ diag(s) h = diag(t) for signs s, t and a complex matrix h,
> then some permutation τ has s_{τ(j)} = t_j for all j.

**Lemma**

For any parameter $s$, $t$, assuming $\mathord{\text{hᴴ}} \cdot \mathord{\text{signMatrix}}\left(s\right) \cdot h$ equals $\mathord{\text{signMatrix}}\left(t\right)$ (denoted by $e$), There exists parameter of type $\mathord{\text{Perm}}\left(n\right)$ $\tau$ such that For any parameter $j$, $s\left(\tau\left(j\right)\right)$ equals $t\left(j\right)$.

$$
\begin{gathered}
\forall\, s, t,\; e : \mathord{\text{hᴴ}} \cdot \mathord{\text{signMatrix}}\left(s\right) \cdot h = \mathord{\text{signMatrix}}\left(t\right), \\
\exists\, \tau : \mathord{\text{Perm}}\left(n\right),\quad \forall\, j,\quad s\left(\tau\left(j\right)\right) = t\left(j\right)
\end{gathered}
$$

**Lean declaration (line 67)**

```lean
lemma sylvester_law_of_inertia {s t} (e : hᴴ * signMatrix s * h = signMatrix t) : ∃ τ : Perm n, ∀ j,
  s (τ j) = t j
```

## `v_matrix_mul_le`

**Lemma**

For any parameter $m$, $l$, parameter of type $\mathord{\text{Matrix}}\left(m, n, F\right)$ $A$, parameter of type $\mathord{\text{Matrix}}\left(n, l, F\right)$ $B$, parameter $c$, $d$, parameter $a$, $b$, assuming For any parameter $a$, $b$, $v\left(A\left(a, b\right)\right)$ is less than or equal to $c$ (denoted by $\mathord{\text{hA}}$) and For any parameter $a$, $b$, $v\left(B\left(a, b\right)\right)$ is less than or equal to $d$ (denoted by $\mathord{\text{hB}}$), $v\left(\left(A \cdot B\right)\left(a, b\right)\right)$ is less than or equal to $c \cdot d$.

$$
\begin{gathered}
\forall\, m, l,\; A : \mathord{\text{Matrix}}\left(m, n, F\right),\; B : \mathord{\text{Matrix}}\left(n, l, F\right),\; c, d,\; \mathord{\text{hA}} : \forall\, a, b,\quad v\left(A\left(a, b\right)\right) \le c,\; \mathord{\text{hB}} : \forall\, a, b,\quad v\left(B\left(a, b\right)\right) \le d,\; a, b, \\
v\left(\left(A \cdot B\right)\left(a, b\right)\right) \le c \cdot d
\end{gathered}
$$

**Lean declaration (line 77)**

```lean
lemma v_matrix_mul_le {m l} {A : Matrix m n F} {B : Matrix n l F} {c d} (hA : ∀ a b, v (A a b) ≤ c)
  (hB : ∀ a b, v (B a b) ≤ d) a b : v ((A * B) a b) ≤ c * d
```

## `mem_intGL_iff_det`

> Over a field F with a valuation v into the value group ℤᵐ⁰, an invertible matrix g lies in
> GL_n(𝒪_F) if and only if all its entries have valuation at most 1 and v(det g) = 1.

**Lemma**

For any parameter $g$, $g$ belongs to $\mathord{\text{intGL}}\left(n, \mathord{\text{𝒪}}\left[F\right]\right)$ if and only if ((For any parameter $a$, $b$, $v\left(g\left(a, b\right)\right)$ is less than or equal to $1$) and $v\left(\mathord{\text{g.1.det}}\right)$ equals $1$).

$$
\begin{gathered}
\forall\, g, \\
g \in \mathord{\text{intGL}}\left(n, \mathord{\text{𝒪}}\left[F\right]\right) \iff \left(\forall\, a, b,\quad v\left(g\left(a, b\right)\right) \le 1\right) \land v\left(\mathord{\text{g.1.det}}\right) = 1
\end{gathered}
$$

**Lean declaration (line 82)**

```lean
lemma mem_intGL_iff_det {g} : g ∈ intGL n 𝒪[F] ↔ (∀ a b, v (g a b) ≤ 1) ∧
    v g.1.det = 1
```

## Lean context

```lean
open Finset Algebra ComplexOrder Equiv MatMul Matrix Polynomial Sgn Valued WithZero Module.End

variable {R S n m} [CommRing R] [CommRing S] [Fintype n] {σ : _} [Fintype m] (ψ : R →+* S)
  {c : Matrix m n R} {x Y : Matrix n n R} {σ : _} {g h : Matrix n n ℂ}

variable {n : Type*} {F} [Field F] [Valued F ℤᵐ⁰] [Fintype n]
```
