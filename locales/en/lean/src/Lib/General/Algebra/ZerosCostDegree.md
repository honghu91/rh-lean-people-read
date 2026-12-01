# Mathematical notes on `ZerosCostDegree.lean`

Source file `src/Lib/General/Algebra/ZerosCostDegree.lean`

Declarations identified: 58.
Declarations shown in the original Lean: 9.

See the Lean context at the end for file-level parameters and notation.

> Known result: Combinatorial Nullstellensatz with multiplicity. Over any field, the grid is
> replaced by a set of at least ∏κ(u) points at which each u^κ(u) agrees with a polynomial of lower
> weighted degree, where u has weight 1/κ(u). A nonzero polynomial vanishing to order d at all the
> points then has a monomial of weighted degree at least d. Source: Alon, Combinatorial
> Nullstellensatz (1999); Ball–Serra, Punctured combinatorial Nullstellensätze (2009).
> 
> Part of: Standard basis theorem for Schur (dual Weyl) modules over any ring, with character (known
> result; see Lib.GLn.SchurModule.MinorBasis).
> 
> This file: Schur modules, Weyl lattices, Fischer product, kernel, Gram form, symmetric powers:
> definitions. High-order vanishing at all points of a complete intersection forces large weighted
> degree.

## `borelMul`

> For row colouring c, arrays b and y, the array yb with (a,j) entry Σ_{i≤j} y(a,i)
> b(c(a),i,j), using the upper triangular part of b for a's colour.

**Definition**

Given parameter of type $\mathord{\text{\_}} \to R$ $b$, $y$, parameter of type $m \times \mathbb{N}$ $x$, define $\mathord{\text{borelMul}}\left(b, y, x\right)$ as $\sum_{i \in \mathord{\text{range}}\left(\mathord{\text{x.2}} + 1\right)} y\left(\left(\mathord{\text{x.1}}, i\right)\right) \cdot b\left(\left(c\left(\mathord{\text{x.1}}\right), i, \mathord{\text{x.2}}\right)\right)$.

$$
\mathord{\text{borelMul}}\left(b, y, x\right) = \sum_{i \in \mathord{\text{range}}\left(\mathord{\text{x.2}} + 1\right)} y\left(\left(\mathord{\text{x.1}}, i\right)\right) \cdot b\left(\left(c\left(\mathord{\text{x.1}}\right), i, \mathord{\text{x.2}}\right)\right)
$$

**Lean declaration (line 24)**

```lean
def borelMul (b y : _ → R) (x : m × ℕ) := ∑ i ∈ range (x.2 + 1), y (x.1, i) * b (c x.1, i, x.2)
```

## `diagramWeight`

> For bounds N and column multiplicities κ, the finitely supported weight whose value at
> (τ,i), columns numbered from 0, is the sum of κ_τ(h) over i<h<N_τ.

**Definition**

define $\mathord{\text{diagramWeight}}$ as $\sum_{\tau} \sum_{h \in \mathord{\text{range}}\left(N\left(\tau\right)\right)} \kappa\left(\tau, h\right) \cdot \left(\sum_{i \in \mathord{\text{range}}\left(h\right)} \mathord{\text{single}}\left(\left(\tau, i\right), 1\right)\right)$.

$$
\mathord{\text{diagramWeight}} = \sum_{\tau} \sum_{h \in \mathord{\text{range}}\left(N\left(\tau\right)\right)} \kappa\left(\tau, h\right) \cdot \left(\sum_{i \in \mathord{\text{range}}\left(h\right)} \mathord{\text{single}}\left(\left(\tau, i\right), 1\right)\right)
$$

**Lean declaration (line 28)**

```lean
def diagramWeight := ∑ τ, ∑ h ∈ range (N τ), κ τ h • ∑ i ∈ range h, single (τ, i) 1
```

## `MatrixPoly`

> The polynomial ring over R in variables y_{a,i} indexed by a row a in m and a column i in ℕ.

**Abbreviation**

define $\mathord{\text{MatrixPoly}}$ as $\mathord{\text{MvPolynomial}}\left(m \times \mathbb{N}, R\right)$.

$$
\mathord{\text{MatrixPoly}} = \mathord{\text{MvPolynomial}}\left(m \times \mathbb{N}, R\right)
$$

**Lean declaration (line 33)**

```lean
abbrev MatrixPoly := MvPolynomial (m × ℕ) R
```

## `Tableau`

> The type of fillings assigning, for each height h<N, to each of k(h) columns an h-tuple of
> elements of m, with no ordering condition.

**Abbreviation**

Given parameter $N$, parameter of type $\mathbb{N} \to \mathbb{N}$ $k$, define $\mathord{\text{Tableau}}\left(N, k\right)$ as $\forall\, h : \mathord{\text{Fin}}\left(N\right),\quad \mathord{\text{Fin}}\left(k\left(h\right)\right) \to \mathord{\text{Fin}}\left(h\right) \to m$.

$$
\mathord{\text{Tableau}}\left(N, k\right) = \forall\, h : \mathord{\text{Fin}}\left(N\right),\quad \mathord{\text{Fin}}\left(k\left(h\right)\right) \to \mathord{\text{Fin}}\left(h\right) \to m
$$

**Lean declaration (line 37)**

```lean
abbrev Tableau N (k : ℕ → ℕ) := ∀ h : Fin N, Fin (k h) → Fin h → m
```

## `jet`

> The bilinear pairing of a polynomial P with a formal power series F giving P(∂)F(0), the sum
> over exponents d of d! times both d-th coefficients.

**Definition**

define $\mathord{\text{jet}}$ as $\mathord{\text{basisMonomials}}\,\ldots.\mathord{\text{constr}}\left(\mathbb{N}, d \mapsto \left(\mathord{\text{d.prod}}\left(\mathord{\text{\_}} \mapsto \left(\mathord{\cdot}!\right)\right)\right) \cdot \mathord{\text{MvPowerSeries.coeff}}\left(d\right)\right)$ with values of type $\mathord{\text{MvPolynomial}}\left(\sigma, R\right) \mathbin{\text{→ₗ}_{R}} \mathord{\text{MvPowerSeries}}\left(\sigma, R\right) \mathbin{\text{→ₗ}_{R}} R$.

$$
\mathord{\text{jet}} = \mathord{\text{basisMonomials}}\,\ldots.\mathord{\text{constr}}\left(\mathbb{N}, d \mapsto \left(\mathord{\text{d.prod}}\left(\mathord{\text{\_}} \mapsto \left(\mathord{\cdot}!\right)\right)\right) \cdot \mathord{\text{MvPowerSeries.coeff}}\left(d\right)\right)
$$

**Lean declaration (line 43)**

```lean
def jet : MvPolynomial σ R →ₗ[R] MvPowerSeries σ R →ₗ[R] R :=
  (basisMonomials ..).constr ℕ fun d ↦ (d.prod fun _ ↦ (·!)) • MvPowerSeries.coeff d
```

## `fockPairing`

> The bilinear form on polynomials ⟨P,Q⟩ = P(∂)Q(0), for which monomials are orthogonal and
> ⟨x^d,x^d⟩ = d!.

**Definition**

define $\mathord{\text{fockPairing}}$ as $\mathord{\text{jet}}\left(R\right).\mathord{\text{compl₂}}\left(\mathord{\text{coeToMvPowerSeries.algHom}}\left(R\right).\mathord{\text{toLinearMap}}\right)$ with values of type $\mathord{\text{LinearMap.BilinForm}}\left(R, \mathord{\text{MvPolynomial}}\left(\sigma, R\right)\right)$.

$$
\mathord{\text{fockPairing}} = \mathord{\text{jet}}\left(R\right).\mathord{\text{compl₂}}\left(\mathord{\text{coeToMvPowerSeries.algHom}}\left(R\right).\mathord{\text{toLinearMap}}\right)
$$

**Lean declaration (line 48)**

```lean
@[local simp] def fockPairing : LinearMap.BilinForm R (MvPolynomial σ R) :=
  (jet R).compl₂ (coeToMvPowerSeries.algHom R).toLinearMap
```

## `minor`

> For an h-tuple I of rows, the polynomial determinant of the h×h matrix of variables in rows
> I and the first h columns.

**Definition**

Given parameter of type $\mathord{\text{Fin}}\left(h\right) \to m$ $I$, define $\mathord{\text{minor}}\left(I\right)$ as $\mathord{\text{det}}\left(\left(\mathord{\text{of}}\left(\left(X\left(\left\langle I\left(\mathord{\cdot}\right), \mathord{\cdot} \right\rangle\right)\right)\right)\right)\right)$ with values of type $\mathord{\text{MatrixPoly}}\left(m, R\right)$.

$$
\mathord{\text{minor}}\left(I\right) = \mathord{\text{det}}\left(\left(\mathord{\text{of}}\left(\left(X\left(\left\langle I\left(\mathord{\cdot}\right), \mathord{\cdot} \right\rangle\right)\right)\right)\right)\right)
$$

**Lean declaration (line 53)**

```lean
def minor (I : Fin h → m) : MatrixPoly m R := det (of (X ⟨I ·, ·⟩))
```

## `nabla`

> For a row colouring c and weight l, the module of Borel semi-invariants: polynomials f with
> f(yβ) = ∏β_{τ,ii}^{l(τ,i)} f(y) for generic upper triangular matrices β_τ, one per colour.

This declaration is shown in the original Lean. Unsupported term ₀.

**Lean declaration (line 57)**

```lean
def nabla (l : Φ × ℕ →₀ ℕ) : Submodule R (MatrixPoly m R) := (aeval (borelMul c (C ∘ @X R _ _)
  X)).toLinearMap.eqLocus ((l.prod fun p ↦ (@X R _ _ (p.1, p.2, p.2) ^ ·)) • (aeval X).toLinearMap)
```

## `tableauPoly`

> For a filling T and a row map e, the product over columns of T of the minors `minor`
> whose rows are the e-images of the column's entries.

**Definition**

Given parameter $e$, parameter of type $\mathord{\text{Tableau}}\left(\sigma, N, k\right)$ $T$, define $\mathord{\text{tableauPoly}}\left(e, T\right)$ as $\prod_{h} \prod_{j} \mathord{@}\mathord{\text{minor}}\left(m, R, \mathord{\text{\_}}, \mathord{\text{\_}}, e \circ T\left(h, j\right)\right)$.

$$
\mathord{\text{tableauPoly}}\left(e, T\right) = \prod_{h} \prod_{j} \mathord{@}\mathord{\text{minor}}\left(m, R, \mathord{\text{\_}}, \mathord{\text{\_}}, e \circ T\left(h, j\right)\right)
$$

**Lean declaration (line 62)**

```lean
def tableauPoly e (T : Tableau σ N k) := ∏ h, ∏ j, @minor m R _ _ (e ∘ T h j)
```

## `PolyRep.alternant`

> For x in ℂ^N and l : ℕ → ℕ, the alternant det(x_i^{l(N−1−j)+j}), 0 ≤ i, j < N, if l(N) = 0,
> and zero otherwise.

**Definition**

Given parameter of type $\mathord{\text{Fin}}\left(N\right) \to \mathbb{C}$ $x$, parameter of type $\mathbb{N} \to \mathbb{N}$ $l$, define $\mathord{\text{PolyRep.alternant}}\left(x, l\right)$ as $\mathord{\text{ite}}\left(l\left(N\right) = 0, \mathord{\text{det}}\left(\mathord{\text{of}}\left(i, j \mapsto x\left(i\right)^{l\left(\mathord{\text{j.rev}}\right) + j}\right)\right), 0\right)$.

$$
\mathord{\text{PolyRep.alternant}}\left(x, l\right) = \mathord{\text{ite}}\left(l\left(N\right) = 0, \mathord{\text{det}}\left(\mathord{\text{of}}\left(i, j \mapsto x\left(i\right)^{l\left(\mathord{\text{j.rev}}\right) + j}\right)\right), 0\right)
$$

**Lean declaration (line 66)**

```lean
def PolyRep.alternant (x : Fin N → ℂ) (l : ℕ → ℕ) :=
  ite (l N = 0) (det (of fun i j ↦ x i ^ (l j.rev + j))) 0
```

## `IsStdTableauSet`

> The minor products of s form a basis of the span of all minor products over every commutative
> ring, and Σ_{T∈s} x^T times a_0(x) equals a_l(x), l(j) = Σ_{j<h<N} k(h), a the alternant
> `PolyRep.alternant`.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 72)**

```lean
def IsStdTableauSet (s : Finset (Tableau m N k)) :=
  (∀ R [CommRing R], let v (T : Tableau m N k) := tableauPoly R id T
  LinearIndepOn R v s ∧ ∀ T, v T ∈ Submodule.span R (v '' s)) ∧ ∀ M (e : Fin M ≃ m) x, (∑ T ∈ s,
  ∏ h, ∏ j, ∏ a, x (T h j a)) * PolyRep.alternant (x ∘ e) 0 =
  PolyRep.alternant (x ∘ e) (∑ h ∈ Ioo · N, k h)
```

## `StdTableau`

> The finite type of fillings belonging to the chosen standard set for rows m and column data
> N,k.

This declaration is shown in the original Lean. Unsupported term /.

**Lean declaration (line 80)**

```lean
def StdTableau m N k := {T // T ∈ epsilon (@IsStdTableauSet m N k)} deriving Fintype
```

## `Instance 1`

> A type is read as the constant family of types.

**Typeclass instance**

provide an instance of $\mathord{\text{Coe}}\left(\mathord{\text{Type}}, \Phi \to \mathord{\text{Type}}\right)$.

$$
\mathord{\text{Coe}}\left(\mathord{\text{Type}}, \Phi \to \mathord{\text{Type}}\right)
$$

**Lean declaration (line 83)**

```lean
instance : Coe Type (Φ → Type)
```

## `rankAt`

> The number of elements of the finite row type n_τ at the place τ.

**Abbreviation**

define $\mathord{\text{rankAt}}$ as $\mathord{\text{card}}\left(n\left(\tau\right)\right)$.

$$
\mathord{\text{rankAt}} = \mathord{\text{card}}\left(n\left(\tau\right)\right)
$$

**Lean declaration (line 86)**

```lean
abbrev rankAt := card (n τ)
```

## `PolyRep.rowPos`

> The fixed numbering of the rows at the place τ: a chosen bijection from n_τ to {0, …, |n_τ|
> − 1}.

**Abbreviation**

define $\mathord{\text{PolyRep.rowPos}}$ as $\mathord{\text{equivFin}}\left(n\left(\tau\right)\right)$.

$$
\mathord{\text{PolyRep.rowPos}} = \mathord{\text{equivFin}}\left(n\left(\tau\right)\right)
$$

**Lean declaration (line 90)**

```lean
abbrev PolyRep.rowPos := equivFin (n τ)
```

## `WeylIndexFam`

> The type of families choosing, for each place τ, a filling in the chosen standard set with
> rows n_τ, heights below |n_τ| and multiplicities κ_τ.

**Abbreviation**

define $\mathord{\text{WeylIndexFam}}$ as $\forall\, \tau,\quad \mathord{\text{StdTableau}}\left(n\left(\tau\right), \mathord{\text{rankAt}}\left(n, \tau\right), \kappa\left(\tau\right)\right)$.

$$
\mathord{\text{WeylIndexFam}} = \forall\, \tau,\quad \mathord{\text{StdTableau}}\left(n\left(\tau\right), \mathord{\text{rankAt}}\left(n, \tau\right), \kappa\left(\tau\right)\right)
$$

**Lean declaration (line 94)**

```lean
abbrev WeylIndexFam := ∀ τ, StdTableau (n τ) (rankAt n τ) (κ τ)
```

## `WeylIndex`

> The type of families of chosen standard fillings over the places, in the case where the row
> type is the same finite type n at every place.

**Abbreviation**

Given parameter $n$, $n$ is a finite type, parameter $\kappa$, define $\mathord{\text{WeylIndex}}\left(n, \kappa\right)$ as $\mathord{@}\mathord{\text{WeylIndexFam}}\left(\Phi, n, \mathord{\text{\_}}, \kappa\right)$.

$$
\mathord{\text{WeylIndex}}\left(n, \kappa\right) = \mathord{@}\mathord{\text{WeylIndexFam}}\left(\Phi, n, \mathord{\text{\_}}, \kappa\right)
$$

**Lean declaration (line 98)**

```lean
abbrev WeylIndex n [Fintype n] κ := @WeylIndexFam Φ n _ κ
```

## `nablaFam`

> The module of Borel semi-invariant polynomials in rows (τ,a), coloured by τ, whose weight is
> the partition tuple built from κ using heights below |n_τ|.

**Abbreviation**

define $\mathord{\text{nablaFam}}$ as $\mathord{\text{nabla}}\left(R, \mathord{@}\mathord{\text{Sigma.fst}}\left(\mathord{\text{\_}}, n\right), \mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(n\right), \kappa\right)\right)$.

$$
\mathord{\text{nablaFam}} = \mathord{\text{nabla}}\left(R, \mathord{@}\mathord{\text{Sigma.fst}}\left(\mathord{\text{\_}}, n\right), \mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(n\right), \kappa\right)\right)
$$

**Lean declaration (line 102)**

```lean
abbrev nablaFam := nabla R (@Sigma.fst _ n) (diagramWeight (rankAt n) κ)
```

## `nablaBasis`

> For a family i of chosen standard fillings, the polynomial that is the product over places τ
> of the minor product of i_τ in the rows of block τ.

This declaration is shown in the original Lean. Expected ), found ,.

**Lean declaration (line 106)**

```lean
def nablaBasis (i : WeylIndexFam n κ) := ∏ τ, tableauPoly (m := Σ τ, n τ) R (Sigma.mk τ) (i τ).1
```

## `highestPoly`

> The polynomial product over places τ and h<N_τ of the leading principal h×h minor of the
> variables in block τ raised to κ_τ(h).

**Definition**

Given parameter of type $\Phi \to \mathbb{N}$ $N$, define $\mathord{\text{highestPoly}}\left(N\right)$ as $\prod_{\tau} \mathord{\text{tableauPoly}}\left(R, \mathord{\text{Sigma.mk}}\left(\tau\right), \left(h, \mathord{\text{\_}} \mapsto \mathord{\text{Fin.castLE}}\left(\mathord{\text{h.is\_le'}}\right) : \mathord{\text{Tableau}}\left(\mathord{\text{\_}}, N\left(\tau\right), \kappa\left(\tau\right)\right)\right)\right)$.

$$
\mathord{\text{highestPoly}}\left(N\right) = \prod_{\tau} \mathord{\text{tableauPoly}}\left(R, \mathord{\text{Sigma.mk}}\left(\tau\right), \left(h, \mathord{\text{\_}} \mapsto \mathord{\text{Fin.castLE}}\left(\mathord{\text{h.is\_le'}}\right) : \mathord{\text{Tableau}}\left(\mathord{\text{\_}}, N\left(\tau\right), \kappa\left(\tau\right)\right)\right)\right)
$$

**Lean declaration (line 110)**

```lean
def highestPoly (N : Φ → ℕ) := ∏ τ,
  tableauPoly R (Sigma.mk τ) (fun h _ ↦ Fin.castLE h.is_le' : Tableau _ (N τ) (κ τ))
```

## `detPow`

> The product over places τ of the determinant of the variables in all rows of block τ (fixed
> enumeration) and first |n_τ| columns, raised to e_τ.

This declaration is shown in the original Lean. Expected ), found ,.

**Lean declaration (line 115)**

```lean
def detPow := ∏ τ, minor (m := Σ τ, n τ) R (⟨τ, (equivFin (n τ)).symm ·⟩) ^ e τ
```

## `PolyRep.genericMatrixAt`

> The generic n_τ × n_τ matrix at the place τ: its (a, b) entry is the variable X_{τ,a,b} of
> the polynomial ring over R in the entries at all places.

**Definition**

define $\mathord{\text{PolyRep.genericMatrixAt}}$ as $\mathord{\text{of}}\left(\left(\mathord{@}X\left(R, \left(\Sigma\left(\tau\right), n\left(\tau\right) \times n\left(\tau\right)\right), \mathord{\text{\_}}, \left\langle \tau, \mathord{\cdot}, \mathord{\cdot} \right\rangle\right)\right)\right)$.

$$
\mathord{\text{PolyRep.genericMatrixAt}} = \mathord{\text{of}}\left(\left(\mathord{@}X\left(R, \left(\Sigma\left(\tau\right), n\left(\tau\right) \times n\left(\tau\right)\right), \mathord{\text{\_}}, \left\langle \tau, \mathord{\cdot}, \mathord{\cdot} \right\rangle\right)\right)\right)
$$

**Lean declaration (line 119)**

```lean
def PolyRep.genericMatrixAt := of (@X R (Σ τ, n τ × n τ) _ ⟨τ, ·, ·⟩)
```

## `hookNumber`

> The hook number: the integer ⟨f,f⟩ = f(∂)f(0), where f is the product of the leading
> principal h×h minors raised to κ_τ(h), h<N_τ.

**Definition**

Given parameter $N$, define $\mathord{\text{hookNumber}}\left(N\right)$ as $\mathord{\text{fockPairing}}\left(\mathbb{Z}, \mathord{\text{highestPoly}}\left(\mathbb{Z}, \kappa, N\right), \mathord{\text{highestPoly}}\left(\mathbb{Z}, \kappa, N\right)\right)$.

$$
\mathord{\text{hookNumber}}\left(N\right) = \mathord{\text{fockPairing}}\left(\mathbb{Z}, \mathord{\text{highestPoly}}\left(\mathbb{Z}, \kappa, N\right), \mathord{\text{highestPoly}}\left(\mathbb{Z}, \kappa, N\right)\right)
$$

**Lean declaration (line 123)**

```lean
def hookNumber N := fockPairing ℤ (highestPoly ℤ κ N) (highestPoly ℤ κ N)
```

## `schurDetExp`

> The natural number κ_τ(|n_τ|) if |n_τ| < |n'_τ|, and 0 otherwise, as a function of the place
> τ.

**Definition**

define $\mathord{\text{schurDetExp}}$ as $\mathord{\text{ite}}\left(\mathord{\text{rankAt}}\left(n, \tau\right) < \mathord{\text{rankAt}}\left(n', \tau\right), \kappa\left(\tau, \mathord{\text{rankAt}}\left(n, \tau\right)\right), 0\right)$.

$$
\mathord{\text{schurDetExp}} = \mathord{\text{ite}}\left(\mathord{\text{rankAt}}\left(n, \tau\right) < \mathord{\text{rankAt}}\left(n', \tau\right), \kappa\left(\tau, \mathord{\text{rankAt}}\left(n, \tau\right)\right), 0\right)
$$

**Lean declaration (line 127)**

```lean
def schurDetExp := ite (rankAt n τ < rankAt n' τ) (κ τ (rankAt n τ)) 0
```

## `FitsRanks`

> The condition, at every place τ, that |n_τ| ≤ |n'_τ| and κ_τ(h) = 0 for |n_τ| < h < |n'_τ|.

**Definition of the proposition**

For any parameter $\tau$, $\mathord{\text{rankAt}}\left(n, \tau\right)$ is less than or equal to $\mathord{\text{rankAt}}\left(n', \tau\right)$ and (For any parameter $h$, if $h$ belongs to $\mathord{\text{Ioo}}\left(\mathord{\text{rankAt}}\left(n, \tau\right), \mathord{\text{rankAt}}\left(n', \tau\right)\right)$, then $\kappa\left(\tau, h\right)$ equals $0$).

$$
\begin{gathered}
\forall\, \tau, \\
\mathord{\text{rankAt}}\left(n, \tau\right) \le \mathord{\text{rankAt}}\left(n', \tau\right) \land \left(\forall\, h,\quad h \in \mathord{\text{Ioo}}\left(\mathord{\text{rankAt}}\left(n, \tau\right), \mathord{\text{rankAt}}\left(n', \tau\right)\right) \Longrightarrow \kappa\left(\tau, h\right) = 0\right)
\end{gathered}
$$

**Lean declaration (line 130)**

```lean
@[grind] def FitsRanks := ∀ τ, rankAt n τ ≤ rankAt n' τ ∧ ∀ h ∈ Ioo (rankAt n τ) (rankAt n' τ),
  κ τ h = 0
```

## `rowSubst`

> For matrices z_τ of size n'_τ×n_τ, the algebra homomorphism f ↦ f(zy) sending variable
> y_{(τ,b),i} to Σ_a z_τ(b,a) y_{(τ,a),i}.

**Definition**

define $\mathord{\text{rowSubst}}$ as $\mathord{\text{aeval}}\left(x \mapsto \sum_{a} z\left(\mathord{\text{\_}}, \mathord{\text{x.1.2}}, a\right) \cdot X\left(\left(\left\langle \mathord{\text{\_}}, a \right\rangle, \mathord{\text{x.2}}\right)\right)\right)$ with values of type $\mathord{\text{MatrixPoly}}\left(\left(\Sigma\left(\tau\right), n'\left(\tau\right)\right), R\right) \mathbin{\text{→ₐ}_{R}} \mathord{\text{MatrixPoly}}\left(\left(\Sigma\left(\tau\right), n\left(\tau\right)\right), R\right)$.

$$
\mathord{\text{rowSubst}} = \mathord{\text{aeval}}\left(x \mapsto \sum_{a} z\left(\mathord{\text{\_}}, \mathord{\text{x.1.2}}, a\right) \cdot X\left(\left(\left\langle \mathord{\text{\_}}, a \right\rangle, \mathord{\text{x.2}}\right)\right)\right)
$$

**Lean declaration (line 137)**

```lean
def rowSubst : MatrixPoly (Σ τ, n' τ) R →ₐ[R] MatrixPoly (Σ τ, n τ) R := aeval fun x ↦ ∑ a,
  z _ x.1.2 a • X (⟨_, a⟩, x.2)
```

## `permArray`

> For maps e_τ from rows to natural numbers, the array over R whose entry at row (τ,a), column
> i is 1 if e_τ(a)=i and 0 otherwise.

**Definition**

Given parameter of type $\forall\, \tau,\quad n\left(\tau\right) \Longrightarrow \mathbb{N}$ $e$, parameter of type $\left(\Sigma\left(\tau\right), n\left(\tau\right)\right) \times \mathbb{N}$ $x$, define $\mathord{\text{permArray}}\left(e, x\right)$ as $\mathord{@}\mathord{\text{ite}}\left(R, e\left(\mathord{\text{\_}}, \mathord{\text{x.1.2}}\right) = \mathord{\text{x.2}}, \mathord{\text{\_}}, 1, 0\right)$.

$$
\mathord{\text{permArray}}\left(e, x\right) = \mathord{@}\mathord{\text{ite}}\left(R, e\left(\mathord{\text{\_}}, \mathord{\text{x.1.2}}\right) = \mathord{\text{x.2}}, \mathord{\text{\_}}, 1, 0\right)
$$

**Lean declaration (line 142)**

```lean
def permArray (e : ∀ τ, n τ → ℕ) (x : (Σ τ, n τ) × ℕ) := @ite R (e _ x.1.2 = x.2) _ 1 0
```

## `Instance 2`

> A numbering of the rows is read as a map to `ℕ`.

**Typeclass instance**

provide an instance of $\mathord{\text{CoeOut}}\left(\forall\, \tau,\quad n\left(\tau\right) \simeq \mathord{\text{Fin}}\left(\mathord{\text{rankAt}}\left(n, \tau\right)\right), \forall\, \tau,\quad n\left(\tau\right) \Longrightarrow \mathbb{N}\right)$.

$$
\mathord{\text{CoeOut}}\left(\forall\, \tau,\quad n\left(\tau\right) \simeq \mathord{\text{Fin}}\left(\mathord{\text{rankAt}}\left(n, \tau\right)\right), \forall\, \tau,\quad n\left(\tau\right) \Longrightarrow \mathbb{N}\right)
$$

**Lean declaration (line 145)**

```lean
instance : CoeOut (∀ τ, n τ ≃ Fin (rankAt n τ)) (∀ τ, n τ → ℕ)
```

## `PolyRep.nablaCombination`

> The R-linear map sending a coordinate vector ξ to the polynomial Σ_i ξ_i b_i, where the b_i
> are the basis products of minors `nablaBasis`.

**Abbreviation**

define $\mathord{\text{PolyRep.nablaCombination}}$ as $\mathord{\text{Fintype.linearCombination}}\left(R, \mathord{\text{nablaBasis}}\left(R, n, \kappa\right)\right)$.

$$
\mathord{\text{PolyRep.nablaCombination}} = \mathord{\text{Fintype.linearCombination}}\left(R, \mathord{\text{nablaBasis}}\left(R, n, \kappa\right)\right)
$$

**Lean declaration (line 149)**

```lean
abbrev PolyRep.nablaCombination := Fintype.linearCombination R (nablaBasis R n κ)
```

## `PolyRep.evalMat`

> The ring homomorphism from polynomials in variables (τ,a,b) to R evaluating each variable at the
> matrix entry z_τ(a,b).

This declaration is shown in the original Lean. Unsupported symbol ,.

**Lean declaration (line 153)**

```lean
abbrev PolyRep.evalMat := eval (R := R) fun x : Σ τ, n τ × n τ ↦ z _ x.2.1 x.2.2
```

## `PolyRep.genericMatrixAt_map_evalMat`

**Lemma**

For any parameter $\tau$, $\mathord{\text{genericMatrixAt}}\left(R, n, \tau\right).\mathord{\text{map}}\left(\mathord{\text{evalMat}}\left(z\right)\right)$ equals $z\left(\tau\right)$.

$$
\begin{gathered}
\forall\, \tau, \\
\mathord{\text{genericMatrixAt}}\left(R, n, \tau\right).\mathord{\text{map}}\left(\mathord{\text{evalMat}}\left(z\right)\right) = z\left(\tau\right)
\end{gathered}
$$

**Lean declaration (line 156)**

```lean
@[simp] lemma PolyRep.genericMatrixAt_map_evalMat τ : (genericMatrixAt R n τ).map (evalMat z) =
  z τ
```

## `jet_eq_sum`

**Lemma**

$\mathord{\text{jet}}\left(R, f, F\right)$ equals $\sum_{m \in \mathord{\text{f.support}}} \mathord{\text{f.coeff}}\left(m\right) \cdot \left(\mathord{\text{m.prod}}\left(\mathord{\text{\_}} \mapsto \left(\uparrow \mathord{\cdot}!\right)\right)\right) \cdot \mathord{\text{F.coeff}}\left(m\right)$.

$$
\mathord{\text{jet}}\left(R, f, F\right) = \sum_{m \in \mathord{\text{f.support}}} \mathord{\text{f.coeff}}\left(m\right) \cdot \left(\mathord{\text{m.prod}}\left(\mathord{\text{\_}} \mapsto \left(\uparrow \mathord{\cdot}!\right)\right)\right) \cdot \mathord{\text{F.coeff}}\left(m\right)
$$

**Lean declaration (line 159)**

```lean
@[local simp↓ low] lemma jet_eq_sum : jet R f F = ∑ m ∈ f.support, f.coeff m * (m.prod
    fun _ ↦ (↑·!)) * F.coeff m
```

## `jet_monomial`

**Lemma**

$\mathord{\text{jet}}\left(R, \mathord{\text{monomial}}\left(\alpha, a\right), F\right)$ equals $a \cdot \left(\mathord{\text{α.prod}}\left(\mathord{\text{\_}} : \sigma \mapsto \left(\uparrow \mathord{\cdot}!\right)\right)\right) \cdot \mathord{\text{F.coeff}}\left(\alpha\right)$.

$$
\mathord{\text{jet}}\left(R, \mathord{\text{monomial}}\left(\alpha, a\right), F\right) = a \cdot \left(\mathord{\text{α.prod}}\left(\mathord{\text{\_}} : \sigma \mapsto \left(\uparrow \mathord{\cdot}!\right)\right)\right) \cdot \mathord{\text{F.coeff}}\left(\alpha\right)
$$

**Lean declaration (line 162)**

```lean
lemma jet_monomial : jet R (monomial α a) F = a * (α.prod fun _ : σ ↦ (↑·!)) * F.coeff α
```

## `jet_mul_X`

**Lemma**

$\mathord{\text{jet}}\left(R, f \cdot X\left(i\right), F\right)$ equals $\mathord{\text{jet}}\left(R, f, \mathord{\text{F.pderiv}}\left(i\right)\right)$.

$$
\mathord{\text{jet}}\left(R, f \cdot X\left(i\right), F\right) = \mathord{\text{jet}}\left(R, f, \mathord{\text{F.pderiv}}\left(i\right)\right)
$$

**Lean declaration (line 164)**

```lean
@[local simp↓] lemma jet_mul_X : jet R (f * X i) F = jet R f (F.pderiv i)
```

## `fockPairing_monomial`

> The Fock pairing of the monomial a·y^α with a polynomial g over R equals α! · a ·
> (coefficient of y^α in g), where α! is the product of the factorials of the exponents.

**Lemma**

$\mathord{\text{fockPairing}}\left(R, \mathord{\text{monomial}}\left(\alpha, a\right), g\right)$ equals $\mathord{\text{α.prod}}\left(\left(\mathord{\text{\_}} \mapsto \left(\mathord{\cdot}!\right)\right)\right) \cdot \left(a \cdot \mathord{\text{g.coeff}}\left(\alpha\right)\right)$.

$$
\mathord{\text{fockPairing}}\left(R, \mathord{\text{monomial}}\left(\alpha, a\right), g\right) = \mathord{\text{α.prod}}\left(\left(\mathord{\text{\_}} \mapsto \left(\mathord{\cdot}!\right)\right)\right) \cdot \left(a \cdot \mathord{\text{g.coeff}}\left(\alpha\right)\right)
$$

**Lean declaration (line 169)**

```lean
lemma fockPairing_monomial : fockPairing R (monomial α a) g =
  α.prod (fun _ ↦ (·!)) * (a * g.coeff α)
```

## `fockPairing_C`

**Lemma**

$\mathord{\text{fockPairing}}\left(R, C\left(a\right), g\right)$ equals $a \cdot \mathord{\text{constantCoeff}}\left(g\right)$.

$$
\mathord{\text{fockPairing}}\left(R, C\left(a\right), g\right) = a \cdot \mathord{\text{constantCoeff}}\left(g\right)
$$

**Lean declaration (line 172)**

```lean
lemma fockPairing_C : fockPairing R (C a) g = a * constantCoeff g
```

## `fockPairing_mul_X`

**Lemma**

$\mathord{\text{fockPairing}}\left(R, f \cdot X\left(i\right), g\right)$ equals $\mathord{\text{fockPairing}}\left(R, f, \mathord{\text{pderiv}}\left(i, g\right)\right)$.

$$
\mathord{\text{fockPairing}}\left(R, f \cdot X\left(i\right), g\right) = \mathord{\text{fockPairing}}\left(R, f, \mathord{\text{pderiv}}\left(i, g\right)\right)
$$

**Lean declaration (line 174)**

```lean
lemma fockPairing_mul_X : fockPairing R (f * X i) g =
  fockPairing R f (pderiv i g)
```

## `schur`

> The Schur matrix S_κ(z) of matrices z_τ of size n'_τ×n_τ: row i holds chosen coordinates of
> b'_i(zy) in the family b_j(y)·∏_τ det(y_τ)^{d_τ}, d given by `schurDetExp`.

**Definition**

define $\mathord{\text{schur}}$ as $\mathord{\text{of}}\left(\left(\mathord{\text{invFun}}\left(\left(\mathord{\text{Fintype.linearCombination}}\left(R, \left(\mathord{\text{nablaBasis}}\left(R, n, \kappa, \mathord{\cdot}\right) \cdot \mathord{\text{detPow}}\left(R, n, \mathord{\text{schurDetExp}}\left(n, n', \kappa\right)\right)\right)\right)\right)\right) \circ \mathord{\text{rowSubst}}\left(z\right) \circ \mathord{\text{nablaBasis}}\left(R, n', \kappa\right)\right)\right)$.

$$
\mathord{\text{schur}} = \mathord{\text{of}}\left(\left(\mathord{\text{invFun}}\left(\left(\mathord{\text{Fintype.linearCombination}}\left(R, \left(\mathord{\text{nablaBasis}}\left(R, n, \kappa, \mathord{\cdot}\right) \cdot \mathord{\text{detPow}}\left(R, n, \mathord{\text{schurDetExp}}\left(n, n', \kappa\right)\right)\right)\right)\right)\right) \circ \mathord{\text{rowSubst}}\left(z\right) \circ \mathord{\text{nablaBasis}}\left(R, n', \kappa\right)\right)\right)
$$

**Lean declaration (line 179)**

```lean
def schur := of (invFun (Fintype.linearCombination R
  (nablaBasis R n κ · * detPow R n (schurDetExp n n' κ))) ∘ rowSubst z ∘ nablaBasis R n' κ)
```

## `tableauWeight`

> For a family i of fillings, a place τ and a row a, the number of entries of the filling i_τ
> equal to a.

**Definition**

Given parameter $\kappa$, parameter of type $\mathord{\text{WeylIndexFam}}\left(n, \kappa\right)$ $i$, parameter $\tau$, $a$, define $\mathord{\text{tableauWeight}}\left(\kappa, i, \tau, a\right)$ as $\sum_{h} \sum_{j} \#\left\{ s \;\middle|\; i\left(\tau\right).1\left(h, j, s\right) = a \right\}$.

$$
\mathord{\text{tableauWeight}}\left(\kappa, i, \tau, a\right) = \sum_{h} \sum_{j} \#\left\{ s \;\middle|\; i\left(\tau\right).1\left(h, j, s\right) = a \right\}
$$

**Lean declaration (line 184)**

```lean
def tableauWeight {κ} (i : WeylIndexFam n κ) τ a := ∑ h, ∑ j, #{s | (i τ).1 h j s = a}
```

## `weylKernel`

> For an array y over R, the polynomial x ↦ f(yᵀx), taken blockwise with the first |n_τ|
> columns of y, f the product of leading minors `highestPoly`.

**Definition**

define $\mathord{\text{weylKernel}}$ as $\mathord{\text{rowSubst}}\left(\left(\tau \mapsto \mathord{\text{of}}\left(i \mapsto \left(y\left(\left\langle \left\langle \tau, \mathord{\cdot} \right\rangle, \mathord{\text{i.1}} \right\rangle\right)\right)\right)\right), \mathord{\text{highestPoly}}\left(R, \kappa, \mathord{\text{rankAt}}\left(n\right)\right)\right)$.

$$
\mathord{\text{weylKernel}} = \mathord{\text{rowSubst}}\left(\left(\tau \mapsto \mathord{\text{of}}\left(i \mapsto \left(y\left(\left\langle \left\langle \tau, \mathord{\cdot} \right\rangle, \mathord{\text{i.1}} \right\rangle\right)\right)\right)\right), \mathord{\text{highestPoly}}\left(R, \kappa, \mathord{\text{rankAt}}\left(n\right)\right)\right)
$$

**Lean declaration (line 190)**

```lean
def weylKernel := rowSubst (fun τ ↦ of fun i ↦ (y ⟨⟨τ, ·⟩, i.1⟩)) (highestPoly R κ (rankAt n))
```

## `weylGram`

> The Gram matrix: the integer matrix G of coefficients of the kernel f(yᵀx) in the
> minor-product basis, so that the kernel is Σ G_ij b_i(x) b_j(y).

**Definition**

define $\mathord{\text{weylGram}}$ as $\mathord{\text{of}}\left(\mathord{\text{invFun}}\left(\mathord{\text{PolyRep.nablaCombination}}\left(\left(R := \mathbb{Z}\right), \kappa\right)\right) \circ \mathord{\text{invFun}}\left(\mathord{\text{PolyRep.nablaCombination}}\left(\kappa\right), \mathord{\text{weylKernel}}\left(n, \kappa, X\right)\right)\right)$.

$$
\mathord{\text{weylGram}} = \mathord{\text{of}}\left(\mathord{\text{invFun}}\left(\mathord{\text{PolyRep.nablaCombination}}\left(\left(R := \mathbb{Z}\right), \kappa\right)\right) \circ \mathord{\text{invFun}}\left(\mathord{\text{PolyRep.nablaCombination}}\left(\kappa\right), \mathord{\text{weylKernel}}\left(n, \kappa, X\right)\right)\right)
$$

**Lean declaration (line 194)**

```lean
def weylGram := of (invFun (PolyRep.nablaCombination (R := ℤ) κ) ∘ invFun
  (PolyRep.nablaCombination κ) (weylKernel n κ X))
```

## `toPoly`

> The linear map from coordinate vectors ξ to polynomials sending ξ to Σ_i (Gξ)_i b_i, with G
> the Gram matrix and b_i the basis minor products.

**Definition**

define $\mathord{\text{toPoly}}$ as $\mathord{\text{PolyRep.nablaCombination}}\left(\kappa\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{weylGram}}\left(n, \kappa\right).\mathord{\text{map}}\left(\mathord{@}\mathord{\text{Int.cast}}\left(R, \mathord{\text{\_}}\right)\right).\mathord{\text{mulVecLin}}\right)$.

$$
\mathord{\text{toPoly}} = \mathord{\text{PolyRep.nablaCombination}}\left(\kappa\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{weylGram}}\left(n, \kappa\right).\mathord{\text{map}}\left(\mathord{@}\mathord{\text{Int.cast}}\left(R, \mathord{\text{\_}}\right)\right).\mathord{\text{mulVecLin}}\right)
$$

**Lean declaration (line 199)**

```lean
def toPoly := PolyRep.nablaCombination κ ∘ₗ ((weylGram n κ).map (@Int.cast R _)).mulVecLin
```

## `weylEval`

> For an array y over R, the vector whose i-th entry is the value b_i(y) of the basis minor
> product at y.

**Definition**

define $\mathord{\text{weylEval}}$ as $\mathord{\text{nablaBasis}}\left(R, n, \kappa, i\right).\mathord{\text{eval}}\left(y\right)$.

$$
\mathord{\text{weylEval}} = \mathord{\text{nablaBasis}}\left(R, n, \kappa, i\right).\mathord{\text{eval}}\left(y\right)
$$

**Lean declaration (line 203)**

```lean
def weylEval := (nablaBasis R n κ i).eval y
```

## `linSubst`

> For an m×σ matrix z over R, the R-algebra map from polynomials in variables indexed by σ to
> those indexed by m sending X_b to ∑_t z_{tb} X_t.

**Definition**

define $\mathord{\text{linSubst}}$ as $\mathord{\text{aeval}}\left(\left(\sum_{t} z\left(t, \mathord{\cdot}\right) \cdot X\left(t\right)\right)\right)$ with values of type $\mathord{\text{MvPolynomial}}\left(\sigma, R\right) \mathbin{\text{→ₐ}_{R}} \mathord{\text{MvPolynomial}}\left(m, R\right)$.

$$
\mathord{\text{linSubst}} = \mathord{\text{aeval}}\left(\left(\sum_{t} z\left(t, \mathord{\cdot}\right) \cdot X\left(t\right)\right)\right)
$$

**Lean declaration (line 207)**

```lean
def linSubst : MvPolynomial σ R →ₐ[R] MvPolynomial m R := aeval (∑ t, z t · • X t)
```

## `fockPairing_linSubst`

**Lemma**

For any parameter $f$, For any parameter $g$, $\mathord{\text{fockPairing}}\left(R, f, \mathord{\text{linSubst}}\left(z, g\right)\right)$ equals $\mathord{\text{fockPairing}}\left(R, \mathord{\text{linSubst}}\left(\mathord{\text{zᵀ}}, f\right), g\right)$.

$$
\begin{gathered}
\forall\, f, \\
\forall\, g, \\
\mathord{\text{fockPairing}}\left(R, f, \mathord{\text{linSubst}}\left(z, g\right)\right) = \mathord{\text{fockPairing}}\left(R, \mathord{\text{linSubst}}\left(\mathord{\text{zᵀ}}, f\right), g\right)
\end{gathered}
$$

**Lean declaration (line 209)**

```lean
lemma fockPairing_linSubst f : ∀ g, fockPairing R f (linSubst z g) = fockPairing R (linSubst zᵀ f)
  g
```

## `weylGramOver`

> The integer Gram matrix `weylGram` of Weyl's lattice for the ranks n and column counts κ,
> with its entries mapped to the ring R.

**Abbreviation**

Given parameter $\kappa$, define $\mathord{\text{weylGramOver}}\left(\kappa\right)$ as $\mathord{\text{weylGram}}\left(n, \kappa\right).\mathord{\text{map}}\left(\mathord{@}\mathord{\text{Int.cast}}\left(R, \mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{weylGramOver}}\left(\kappa\right) = \mathord{\text{weylGram}}\left(n, \kappa\right).\mathord{\text{map}}\left(\mathord{@}\mathord{\text{Int.cast}}\left(R, \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 218)**

```lean
abbrev weylGramOver {κ} := (weylGram n κ).map (@Int.cast R _)
```

## `linSubst_eq_bind₁`

**Lemma**

$\mathord{\text{linSubst}}\left(A\right)$ equals $\mathord{\text{bind₁}}\left(\mathord{\text{Aᵀ.toMvPolynomial}}\right)$.

$$
\mathord{\text{linSubst}}\left(A\right) = \mathord{\text{bind₁}}\left(\mathord{\text{Aᵀ.toMvPolynomial}}\right)
$$

**Lean declaration (line 222)**

```lean
lemma linSubst_eq_bind₁ : linSubst A =
  bind₁ Aᵀ.toMvPolynomial
```

## `linSubst_one`

**Lemma**

$\mathord{\text{linSubst}}\left(1, f\right)$ equals $f$.

$$
\mathord{\text{linSubst}}\left(1, f\right) = f
$$

**Lean declaration (line 227)**

```lean
@[simp] lemma linSubst_one : linSubst 1 f = f
```

## `linSubst_mul`

**Lemma**

$\mathord{\text{linSubst}}\left(A \cdot B, f\right)$ equals $\mathord{\text{linSubst}}\left(A, \mathord{\text{linSubst}}\left(B, f\right)\right)$.

$$
\mathord{\text{linSubst}}\left(A \cdot B, f\right) = \mathord{\text{linSubst}}\left(A, \mathord{\text{linSubst}}\left(B, f\right)\right)
$$

**Lean declaration (line 229)**

```lean
lemma linSubst_mul : linSubst (A * B) f =
  linSubst A (linSubst B f)
```

## `map_linSubst`

**Lemma**

$\mathord{\text{MvPolynomial.map}}\left(\psi, \mathord{\text{linSubst}}\left(A, f\right)\right)$ equals $\mathord{\text{linSubst}}\left(\mathord{\text{A.map}}\left(\psi\right), \mathord{\text{MvPolynomial.map}}\left(\psi, f\right)\right)$.

$$
\mathord{\text{MvPolynomial.map}}\left(\psi, \mathord{\text{linSubst}}\left(A, f\right)\right) = \mathord{\text{linSubst}}\left(\mathord{\text{A.map}}\left(\psi\right), \mathord{\text{MvPolynomial.map}}\left(\psi, f\right)\right)
$$

**Lean declaration (line 232)**

```lean
lemma map_linSubst : MvPolynomial.map ψ (linSubst A f) =
  linSubst (A.map ψ) (MvPolynomial.map ψ f)
```

## `Monomials.degree_eq`

**Lemma**

$\mathord{\text{α.1.degree}}$ equals $a$.

$$
\mathord{\text{α.1.degree}} = a
$$

**Lean declaration (line 237)**

```lean
lemma Monomials.degree_eq : α.1.degree = a
```

## `Monomials.isHomogeneous_linSubst`

**Lemma**

$\mathord{\text{linSubst}}\left(A, \mathord{\text{monomial}}\left(\alpha, 1\right)\right).\mathord{\text{IsHomogeneous}}\left(a\right)$ holds.

$$
\mathord{\text{linSubst}}\left(A, \mathord{\text{monomial}}\left(\alpha, 1\right)\right).\mathord{\text{IsHomogeneous}}\left(a\right)
$$

**Lean declaration (line 239)**

```lean
lemma Monomials.isHomogeneous_linSubst : (linSubst A (monomial α 1)).IsHomogeneous a
```

## `sum_monomials_eq_of_isHomogeneous`

**Lemma**

For any parameter of type $\mathord{\text{f.IsHomogeneous}}\left(a\right)$ $\mathord{\text{hf}}$, $\sum_{\beta : \mathord{\text{Monomials}}\left(\sigma, a\right)} \mathord{\text{f.coeff}}\left(\beta\right) \cdot \mathord{\text{monomial}}\left(\beta, 1\right)$ equals $f$.

$$
\begin{gathered}
\forall\, \mathord{\text{hf}} : \mathord{\text{f.IsHomogeneous}}\left(a\right), \\
\sum_{\beta : \mathord{\text{Monomials}}\left(\sigma, a\right)} \mathord{\text{f.coeff}}\left(\beta\right) \cdot \mathord{\text{monomial}}\left(\beta, 1\right) = f
\end{gathered}
$$

**Lean declaration (line 243)**

```lean
lemma sum_monomials_eq_of_isHomogeneous (hf : f.IsHomogeneous a) : ∑ β : Monomials σ a,
  f.coeff β • monomial β 1 = f
```

## `symPowMatrix`

> The a-th symmetric power: the homomorphism sending a square matrix A to the matrix, in the
> monomial basis, of `linSubst` A on forms of degree a.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 249)**

```lean
def symPowMatrix a := MonoidHom.mk ⟨fun A ↦ @of _ _ R fun β α : Monomials σ a ↦
  (linSubst A (monomial α.1 1)).coeff β.1, by simp [eq_comm, one_apply]⟩ fun A
  B ↦ by ext; simpa [linSubst_mul, @mul_comm R, coeff_sum, Matrix.mul_apply] using congr((linSubst
  A $(sum_monomials_eq_of_isHomogeneous (Monomials.isHomogeneous_linSubst ..))).coeff _).symm
```

## `exponentOf`

> For a family β of degree-a exponent vectors indexed by s, the single exponent vector on
> variables (b,s) taking the value β_s(b).

This declaration is shown in the original Lean. Unsupported symbol ↪.

**Lean declaration (line 256)**

```lean
def exponentOf : (S → Monomials σ a) ↪ σ × S →₀ ℕ :=
  ⟨fun β ↦ equivFunOnFinite.symm fun x ↦ (β x.2).1 x.1, id fun _ _ h ↦ by ext; congrm $h (_, _)⟩
```

## `polyOfCoeffs`

> For a coefficient function F on families β of degree-a exponents, the polynomial ∑_β F(β)
> x^β in the variables (b,s).

**Definition**

define $\mathord{\text{polyOfCoeffs}}$ as $\sum_{\beta : S \to \mathord{\text{Monomials}}\left(\sigma, a\right)} \mathord{\text{monomial}}\left(\left(R := R\right), \mathord{\text{exponentOf}}\left(\beta\right)\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{.proj}}, \beta\right)$.

$$
\mathord{\text{polyOfCoeffs}} = \sum_{\beta : S \to \mathord{\text{Monomials}}\left(\sigma, a\right)} \mathord{\text{monomial}}\left(\left(R := R\right), \mathord{\text{exponentOf}}\left(\beta\right)\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{.proj}}, \beta\right)
$$

**Lean declaration (line 261)**

```lean
def polyOfCoeffs := ∑ β : S → Monomials σ a, monomial (R := R) (exponentOf β) ∘ₗ .proj β
```

## `symPowMatrix_map`

**Lemma**

$\mathord{\text{symPowMatrix}}\left(a, \mathord{\text{A.map}}\left(\psi\right)\right)$ equals $\mathord{\text{symPowMatrix}}\left(a, A\right).\mathord{\text{map}}\left(\psi\right)$.

$$
\mathord{\text{symPowMatrix}}\left(a, \mathord{\text{A.map}}\left(\psi\right)\right) = \mathord{\text{symPowMatrix}}\left(a, A\right).\mathord{\text{map}}\left(\psi\right)
$$

**Lean declaration (line 263)**

```lean
lemma symPowMatrix_map : symPowMatrix a (A.map ψ) = (symPowMatrix a A).map ψ
```

## `exists_le_cost_of_vanishing`

> Give the variable u the cost 1/κ_u. Take at least ∏κ_u distinct points at which each u^{κ_u}
> agrees with a polynomial whose monomials cost less than 1. Then every f ≠ 0 vanishing to
> order d at these points has a monomial of cost at least d.
> 
> Known result: Combinatorial Nullstellensatz with multiplicity.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 271)**

```lean
lemma exists_le_cost_of_vanishing {K ι S : Type} [Field K] [Fintype ι] [Fintype S] (κ : ι → ℕ)
    (κ0 : ∀ u, 0 < κ u) (z : S → _) (inj : z.Injective) (card : ∏ u, κ u ≤ Fintype.card S)
    (hz : ∀ u, ∃ g : MvPolynomial ι K, (∀ α ∈ g.support, weight (κ · : ι → ℝ)⁻¹ α < 1) ∧
      ∀ t, MvPolynomial.eval (z t) g = z t u ^ κ u) (d : ℕ) f (f0 : f ≠ 0) (hf : ∀ t,
    f ∈ vanishingIdeal K {z t} ^ d) : ∃ α ∈ f.support, d ≤ weight (κ · : ι → ℝ)⁻¹ α := by
  choose g hg h0 using hz
  have ⟨Γ, hΓ⟩ := (@finite_of_degree_lt ι _ d).exists_finset_coe
  -- the jets of order below `d` at the points
  let T (w : ι → K) := bind₁ (X + C ∘ w)
  let J := LinearMap.pi fun y : S × Γ ↦ lcoeff K y.2 ∘ₗ (T (z y.1)).toLinearMap
  have hJ {p} y h : J p y = 0 := (mem_pow_idealOfVars_iff' ..).1 (le_comap_pow (T _) d
    (pow_right_mono (fun p ↦ by simpa [T, degree_eq_zero_iff, hom_bind₁, ← constantCoeff_eq] using
    (mem_pow_idealOfVars_iff' 1 (T _ p)).2) (I := vanishingIdeal K {z y.1}) d h)) _ (hΓ.le y.2.2)
  -- the products `b α γ` = x^α ∏_u (x_u^κ_u − g_u)^γ_u
  let b α γ := monomial α 1 * bind₁ (fun u ↦ X u ^ κ u - g u) (monomial γ 1)
  let v (x : univ.finsupp (range ∘ κ) × Γ) := b x.1 x.2
  have lin {N p} h : p ∈ N := span_le.2 (Set.forall_mem_image.2 h)
    ((basisMonomials ι K).mem_span_image.2 (le_refl ↑p.support))
  -- those with `α < κ` span, triangularly for the cost; they vanish to order `|γ|`
  have div M : ∀ α γ, (d ≤ γ.degree + weight (κ · : ι → ℝ)⁻¹ α → J.ker ≤ M) → b α γ ∈ span K (.range
      v) ⊔ M := (wellQuasiOrdered_le.of_surjective (s := weight (κ · : ι → ℝ)⁻¹ ⁻¹'o LE.le) ⟨id, fun
      e ↦ by simp [weight_eq_sum]; grw [e _]⟩ (⟨·, rfl⟩)).wellFounded.fix fun α ih γ hγ ↦ by
    by_cases! e : ∀ u, α u < κ u
    exact (lt_or_ge _ d).elim (mem_sup_left <| subset_span ⟨⟨⟨_, by simpa [mem_finsupp_iff]⟩,
      γ, hΓ.ge ·⟩, rfl⟩) fun o ↦ mem_sup_right (hγ (by grw [o, weight_eq_sum]; simp; positivity)
      (funext (hJ · (mul_mem_left _ _ (le_comap_pow _ d (pow_right_mono (by simp [Ideal.span_le,
      h0]) d ((mem_pow_idealOfVars_iff ..).2 (by simpa))))))))
    obtain ⟨u, β, rfl⟩ := e.imp fun _ ↦ exists_add_of_le ∘ single_le_iff.2
    simp [weight, κ0, ne_of_gt] at *
    convert add_mem (ih β ?_ ?_ (Finsupp.single u 1 + γ) ?_)
      (@lin (.comap (.mulRight K (b β γ)) (_ ⊔ M))
      (g u) fun δ e ↦ by simp [b]; apply ih <;> grind) <;> simp [b, monomial_single_add] <;> grind
  -- those with `|γ| < d` are as many as the jets, so they are independent modulo the kernel
  refine f0.imp_symm fun H ↦ (range_ker_disjoint (v := v)
    (linearIndependent_of_top_le_span_of_card_le_finrank (fun y _ ↦ ?_) (by simp; bound))).le_bot
    ⟨lin fun α e ↦ by simpa [b, mt (⟨α, e, ·⟩) H] using div ⊥ α 0, funext (hJ · (hf _))⟩
  -- Chinese remainders: the jets at the points are arbitrary
  have ⟨p, h⟩ := exists_forall_sub_mem_ideal (I := (vanishingIdeal K {z ·} ^ d)) (fun t t' ↦
    .pow ∘ isCoprime_of_isMaximal ∘ mt fun h ↦ inj (by ext u; simpa using h.ge (by simp :
    X u - C (z t' u) ∈ _))) fun t ↦ T (-z t) (∑ γ, monomial γ.1 (y (t, γ)))
  rw [Set.range_comp, span_image, ← show J p = y by
    ext x; simpa [J, T, bind₁_bind₁, coeff_sum] using hJ x (h _)]
  exact (comap_map_eq ..).ge (lin fun α _ ↦ by simpa [b] using div J.ker α 0)
```

## Lean context

```lean
noncomputable section

open Classical MvPolynomial Module Finset Matrix Nat Sigma Finsupp Fintype Function Submodule Ideal

variable {σ Φ m R : Type} [CommRing R] [Fintype Φ] (n n' : Φ → Type) [∀ τ, Fintype
  (n τ)] [∀ τ, Fintype (n' τ)] (c : m → Φ) (N e : Φ → ℕ) (κ : Φ → ℕ → ℕ) (τ) (z : ∀ _, Matrix _ _ R)

variable (m R)

variable {m} {h N : ℕ} {k}

variable {R n n'} (y : (Σ τ, n τ) × ℕ → R) (α a) (f g : MvPolynomial σ R) (i F)

omit [Fintype Φ] [∀ τ, Fintype (n τ)] in

variable (n) [Fintype m] (z : Matrix m σ R) {R'} [CommRing R'] [Fintype σ]

variable {n} (a : ℕ) (ψ : R →+* R') (A B : Matrix σ σ R)

variable (σ) in abbrev Monomials := ↥((@univ σ _).finsuppAntidiag a)

attribute [local simp ←] ext_iff toMvPolynomial_mul C_mul' degree_eq_sum

variable {a f} {S} [Fintype S] (α : Monomials σ a)
```
