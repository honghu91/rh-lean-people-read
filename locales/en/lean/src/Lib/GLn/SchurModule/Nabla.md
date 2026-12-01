# Mathematical notes on `Nabla.lean`

Source file `src/Lib/GLn/SchurModule/Nabla.lean`

Declarations identified: 17.

See the Lean context at the end for file-level parameters and notation.

> Part of: Standard basis theorem for Schur (dual Weyl) modules over any ring, with character
> (known result; see Lib.GLn.SchurModule.MinorBasis).
> 
> This file: Basic API: Borel semi-invariant polynomials, substitution, Fischer product, base
> change.

## `mem_nabla`

> A polynomial f lies in the semi-invariant module of weight l if and only if f(yβ) = ∏
> b(τ,i,i)^{l(τ,i)} · f(y) for all arrays b, y over every commutative R-algebra, β being the
> upper triangular part of b in each colour.

**Lemma**

$f$ belongs to $\mathord{\text{nabla}}\left(R, c, l\right)$ if and only if (For any parameter $S$, parameter $b$, $y$, assuming $S$ is a commutative ring and an instance of $\mathord{\text{Algebra}}\left(R, S\right)$ is available, $\mathord{\text{aeval}}\left(\mathord{\text{borelMul}}\left(c, b, y\right), f\right)$ equals $\mathord{\text{l.prod}}\left(p, k \mapsto \left(b\left(\left(\mathord{\text{p.1}}, \mathord{\text{p.2}}, \mathord{\text{p.2}}\right)\right) : S\right)^{k}\right) \cdot \mathord{\text{aeval}}\left(y, f\right)$).

$$
f \in \mathord{\text{nabla}}\left(R, c, l\right) \iff \left(\forall\, S,\;\left[\mathord{\text{CommRing}}\left(S\right)\right],\;\left[\mathord{\text{Algebra}}\left(R, S\right)\right],\;b, y,\quad \mathord{\text{aeval}}\left(\mathord{\text{borelMul}}\left(c, b, y\right), f\right) = \mathord{\text{l.prod}}\left(p, k \mapsto \left(b\left(\left(\mathord{\text{p.1}}, \mathord{\text{p.2}}, \mathord{\text{p.2}}\right)\right) : S\right)^{k}\right) \cdot \mathord{\text{aeval}}\left(y, f\right)\right)
$$

**Lean declaration (line 22)**

```lean
lemma mem_nabla : f ∈ nabla R c l ↔ ∀ S [CommRing S] [Algebra R S] b y, aeval (borelMul c b y) f =
  (l.prod fun p k ↦ (b (p.1, p.2, p.2) : S) ^ k) * aeval y f
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{GradedMonoid}}\left(\mathord{\text{nabla}}\left(R, c\right)\right)$.

$$
\mathord{\text{GradedMonoid}}\left(\mathord{\text{nabla}}\left(R, c\right)\right)
$$

**Lean declaration (line 26)**

```lean
instance : GradedMonoid (nabla R c)
```

## `minor_mem_nabla`

> If all rows of the h-tuple I have colour τ, the minor on rows I and the first h columns is
> semi-invariant of the weight equal to 1 at (τ,i) for i < h and 0 elsewhere.

**Lemma**

For any parameter $h$, $\tau$, parameter of type $\mathord{\text{Fin}}\left(h\right) \to m$ $I$, assuming For any parameter $s$, $c\left(I\left(s\right)\right)$ equals $\tau$ (denoted by $\mathord{\text{hI}}$), $\mathord{\text{minor}}\left(R, I\right)$ belongs to $\mathord{\text{nabla}}\left(R, c, \sum_{i \in \mathord{\text{range}}\left(h\right)} \mathord{\text{.single}}\left(\left(\tau, i\right), 1\right)\right)$.

$$
\begin{gathered}
\forall\, h, \tau,\; I : \mathord{\text{Fin}}\left(h\right) \to m,\; \mathord{\text{hI}} : \forall\, s,\quad c\left(I\left(s\right)\right) = \tau, \\
\mathord{\text{minor}}\left(R, I\right) \in \mathord{\text{nabla}}\left(R, c, \sum_{i \in \mathord{\text{range}}\left(h\right)} \mathord{\text{.single}}\left(\left(\tau, i\right), 1\right)\right)
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
lemma minor_mem_nabla {h τ} {I : Fin h → m} (hI : ∀ s, c (I s) = τ) :
    minor R I ∈ nabla R c (∑ i ∈ range h, .single (τ, i) 1)
```

## `rowSubst_mem_nabla`

**Lemma**

For any parameter $f$, assuming $f$ belongs to $\mathord{\text{nabla}}\left(R, \mathord{\text{fst}}, l\right)$ (denoted by $h$), $\mathord{\text{rowSubst}}\left(z, f\right)$ belongs to $\mathord{\text{nabla}}\left(R, \mathord{\text{fst}}, l\right)$.

$$
\begin{gathered}
\forall\, f,\; h : f \in \mathord{\text{nabla}}\left(R, \mathord{\text{fst}}, l\right), \\
\mathord{\text{rowSubst}}\left(z, f\right) \in \mathord{\text{nabla}}\left(R, \mathord{\text{fst}}, l\right)
\end{gathered}
$$

**Lean declaration (line 38)**

```lean
lemma rowSubst_mem_nabla {f} (h : f ∈ nabla R fst l) : rowSubst z f ∈ nabla R fst l
```

## `rowSubst_rowSubst`

**Lemma**

For any parameter $z'$, $f$, $\mathord{\text{rowSubst}}\left(z, \mathord{\text{rowSubst}}\left(\left(n' := n''\right), z', f\right)\right)$ equals $\mathord{\text{rowSubst}}\left(\tau \mapsto z'\left(\tau\right) \cdot z\left(\tau\right), f\right)$.

$$
\begin{gathered}
\forall\, z', f, \\
\mathord{\text{rowSubst}}\left(z, \mathord{\text{rowSubst}}\left(\left(n' := n''\right), z', f\right)\right) = \mathord{\text{rowSubst}}\left(\tau \mapsto z'\left(\tau\right) \cdot z\left(\tau\right), f\right)
\end{gathered}
$$

**Lean declaration (line 41)**

```lean
lemma rowSubst_rowSubst z' f : rowSubst z (rowSubst (n' := n'') z' f) =
  rowSubst (fun τ ↦ z' τ * z τ) f
```

## `rowSubst_one`

**Lemma**

For any parameter of type $\mathord{\text{MatrixPoly}}\left(\mathord{\text{Sigma}}\left(n\right), R\right)$ $f$, $\mathord{\text{rowSubst}}\left(\mathord{\text{\_}} \mapsto 1, f\right)$ equals $f$.

$$
\begin{gathered}
\forall\, f : \mathord{\text{MatrixPoly}}\left(\mathord{\text{Sigma}}\left(n\right), R\right), \\
\mathord{\text{rowSubst}}\left(\mathord{\text{\_}} \mapsto 1, f\right) = f
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
@[simp] lemma rowSubst_one (f : MatrixPoly (Sigma n) R) : rowSubst (fun _ ↦ 1) f = f
```

## `fockPairing_comm`

**Lemma**

$\mathord{\text{fockPairing}}\left(R, p, q\right)$ equals $\mathord{\text{fockPairing}}\left(R, q, p\right)$.

$$
\mathord{\text{fockPairing}}\left(R, p, q\right) = \mathord{\text{fockPairing}}\left(R, q, p\right)
$$

**Lean declaration (line 46)**

```lean
lemma fockPairing_comm : fockPairing R p q = fockPairing R q p
```

## `map_jet`

**Lemma**

For any parameter $F$, $\varphi\left(\mathord{\text{jet}}\left(R, p, F\right)\right)$ equals $\mathord{\text{jet}}\left(S, \mathord{\text{map}}\left(\varphi, p\right), \mathord{\text{.map}}\left(\varphi, F\right)\right)$.

$$
\begin{gathered}
\forall\, F, \\
\varphi\left(\mathord{\text{jet}}\left(R, p, F\right)\right) = \mathord{\text{jet}}\left(S, \mathord{\text{map}}\left(\varphi, p\right), \mathord{\text{.map}}\left(\varphi, F\right)\right)
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma map_jet F : φ (jet R p F) = jet S (map φ p) (.map φ F)
```

## `map_fockPairing`

**Lemma**

$\varphi\left(\mathord{\text{fockPairing}}\left(R, p, q\right)\right)$ equals $\mathord{\text{fockPairing}}\left(S, \mathord{\text{map}}\left(\varphi, p\right), \mathord{\text{map}}\left(\varphi, q\right)\right)$.

$$
\varphi\left(\mathord{\text{fockPairing}}\left(R, p, q\right)\right) = \mathord{\text{fockPairing}}\left(S, \mathord{\text{map}}\left(\varphi, p\right), \mathord{\text{map}}\left(\varphi, q\right)\right)
$$

**Lean declaration (line 51)**

```lean
lemma map_fockPairing : φ (fockPairing R p q) = fockPairing S (map φ p) (map φ q)
```

## `fockPairing_rowSubst`

> For matrices z_τ over a commutative ring, one per place, the substitutions by z and by its
> placewise transpose are adjoint for the Fock form ⟨P,Q⟩ = P(∂)Q(0): ⟨p(zy), q⟩ = ⟨p, q(zᵀy)⟩
> for all polynomials p, q.

**Lemma**

For any parameter $p$, For any parameter $q$, $\mathord{\text{fockPairing}}\left(R, \mathord{\text{rowSubst}}\left(z, p\right), q\right)$ equals $\mathord{\text{fockPairing}}\left(R, p, \mathord{\text{rowSubst}}\left(\tau \mapsto z\left(\tau, \mathord{\text{ᵀ}}\right), q\right)\right)$.

$$
\begin{gathered}
\forall\, p, \\
\forall\, q, \\
\mathord{\text{fockPairing}}\left(R, \mathord{\text{rowSubst}}\left(z, p\right), q\right) = \mathord{\text{fockPairing}}\left(R, p, \mathord{\text{rowSubst}}\left(\tau \mapsto z\left(\tau, \mathord{\text{ᵀ}}\right), q\right)\right)
\end{gathered}
$$

**Lean declaration (line 56)**

```lean
lemma fockPairing_rowSubst p : ∀ q, fockPairing R (rowSubst z p) q =
  fockPairing R p (rowSubst (fun τ ↦ (z τ)ᵀ) q)
```

## `fockPairing_star_self_pos`

> Over a star-ordered integral domain R of characteristic zero, every nonzero polynomial p has
> ⟨p̄,p⟩ > 0 for the form ⟨P,Q⟩ = P(∂)Q(0), where p̄ is p with conjugated coefficients.

**Lemma**

assuming an instance of $\mathord{\text{PartialOrder}}\left(R\right)$ is available and an instance of $\mathord{\text{StarRing}}\left(R\right)$ is available and an instance of $\mathord{\text{StarOrderedRing}}\left(R\right)$ is available and an instance of $\mathord{\text{IsDomain}}\left(R\right)$ is available and $p$ does not equal $0$ (denoted by $\mathord{\text{hp}}$), $0$ is less than $\mathord{\text{fockPairing}}\left(R, \mathord{\text{map}}\left(\mathord{\text{starRingEnd}}\left(R\right), p\right), p\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{PartialOrder}}\left(R\right)\right],\; \left[\mathord{\text{StarRing}}\left(R\right)\right],\; \left[\mathord{\text{StarOrderedRing}}\left(R\right)\right],\; \left[\mathord{\text{IsDomain}}\left(R\right)\right],\; \mathord{\text{hp}} : p \ne 0, \\
0 < \mathord{\text{fockPairing}}\left(R, \mathord{\text{map}}\left(\mathord{\text{starRingEnd}}\left(R\right), p\right), p\right)
\end{gathered}
$$

**Lean declaration (line 67)**

```lean
lemma fockPairing_star_self_pos [PartialOrder R] [StarRing R] [StarOrderedRing R] [IsDomain R]
    (hp : p ≠ 0) : 0 < fockPairing R (map (starRingEnd R) p) p
```

## `diagramWeight_apply`

> The value at (τ, i) of the weight `diagramWeight` attached to N and κ is the sum of κ_τ(h) over
> i < h < N_τ.

**Lemma**

For any parameter $\tau$, $i$, $\mathord{\text{diagramWeight}}\left(N, \kappa, \left(\tau, i\right)\right)$ equals $\mathord{\text{Ioo}}\left(i, N\left(\tau\right)\right).\mathord{\text{sum}}\left(\kappa\left(\tau\right)\right)$.

$$
\begin{gathered}
\forall\, \tau, i, \\
\mathord{\text{diagramWeight}}\left(N, \kappa, \left(\tau, i\right)\right) = \mathord{\text{Ioo}}\left(i, N\left(\tau\right)\right).\mathord{\text{sum}}\left(\kappa\left(\tau\right)\right)
\end{gathered}
$$

**Lean declaration (line 75)**

```lean
lemma diagramWeight_apply τ i : diagramWeight N κ (τ, i) = (Ioo i (N τ)).sum (κ τ)
```

## `diagramWeight_add`

> For fixed bounds N, the weight `diagramWeight` is additive in the column multiplicities: the
> weight of κ + κ' is the sum of the weights of κ and κ'.

**Lemma**

$\mathord{\text{diagramWeight}}\left(N, \kappa + \mathord{\text{κ'}}\right)$ equals $\mathord{\text{diagramWeight}}\left(N, \kappa\right) + \mathord{\text{diagramWeight}}\left(N, \mathord{\text{κ'}}\right)$.

$$
\mathord{\text{diagramWeight}}\left(N, \kappa + \mathord{\text{κ'}}\right) = \mathord{\text{diagramWeight}}\left(N, \kappa\right) + \mathord{\text{diagramWeight}}\left(N, \mathord{\text{κ'}}\right)
$$

**Lean declaration (line 80)**

```lean
lemma diagramWeight_add : diagramWeight N (κ + κ') =
  diagramWeight N κ + diagramWeight N κ'
```

## `map_nablaBasis`

**Lemma**

For any parameter $i$, $\mathord{\text{map}}\left(\varphi, \mathord{\text{nablaBasis}}\left(R, n, \kappa, i\right)\right)$ equals $\mathord{\text{nablaBasis}}\left(S, n, \kappa, i\right)$.

$$
\begin{gathered}
\forall\, i, \\
\mathord{\text{map}}\left(\varphi, \mathord{\text{nablaBasis}}\left(R, n, \kappa, i\right)\right) = \mathord{\text{nablaBasis}}\left(S, n, \kappa, i\right)
\end{gathered}
$$

**Lean declaration (line 83)**

```lean
@[simp] lemma map_nablaBasis i : map φ (nablaBasis R n κ i) = nablaBasis S n κ i
```

## `map_highestPoly`

**Lemma**

$\mathord{\text{map}}\left(\varphi, \mathord{\text{highestPoly}}\left(R, \kappa, N\right)\right)$ equals $\mathord{\text{highestPoly}}\left(S, \kappa, N\right)$.

$$
\mathord{\text{map}}\left(\varphi, \mathord{\text{highestPoly}}\left(R, \kappa, N\right)\right) = \mathord{\text{highestPoly}}\left(S, \kappa, N\right)
$$

**Lean declaration (line 85)**

```lean
@[simp] lemma map_highestPoly : map φ (highestPoly R κ N) = highestPoly S κ N
```

## `map_detPow`

**Lemma**

For any parameter $e$, $\mathord{\text{map}}\left(\varphi, \mathord{\text{detPow}}\left(R, n, e\right)\right)$ equals $\mathord{\text{detPow}}\left(S, n, e\right)$.

$$
\begin{gathered}
\forall\, e, \\
\mathord{\text{map}}\left(\varphi, \mathord{\text{detPow}}\left(R, n, e\right)\right) = \mathord{\text{detPow}}\left(S, n, e\right)
\end{gathered}
$$

**Lean declaration (line 87)**

```lean
@[simp] lemma map_detPow e : map φ (detPow R n e) = detPow S n e
```

## `detPow_zero`

**Lemma**

$\mathord{\text{detPow}}\left(R, n, 0\right)$ equals $1$.

$$
\mathord{\text{detPow}}\left(R, n, 0\right) = 1
$$

**Lean declaration (line 89)**

```lean
@[simp] lemma detPow_zero : detPow R n 0 = 1
```

## Lean context

```lean
open Finset MvPolynomial Matrix Sigma SetLike

variable {σ Φ m R S : Type} {l : Φ × ℕ →₀ ℕ} [CommRing R] [CommRing S] {c : m → Φ} (φ : R →+* S)
  (p q : MvPolynomial σ R) {n n' n'' : Φ → _} [∀ τ, Fintype (n τ)] [∀ τ, Fintype (n' τ)]
  (z : ∀ τ, Matrix (n' τ) (n τ) R) {f}

attribute [local simp] rowSubst det_apply map_finsuppProd coeff_map aeval_bind₁ diagramWeight
  tableauPoly pow_add ite_and
  minor borelMul highestPoly smul_sum Matrix.mul_apply jet_monomial nablaBasis detPow

omit [∀ τ, Fintype (n' τ)] in

variable [Fintype Φ] {N : Φ → ℕ} {κ : Φ → ℕ → ℕ} {κ' : Φ → ℕ → ℕ} {p}
```
