# Mathematical notes on `FibreSum.lean`

Source file `src/Lib/GaloisRep/Pseudocharacter/FibreSum.lean`

Declarations identified: 17.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Known result: pseudocharacters, Brauer–Nesbitt, Clifford, and the fact that compact subgroups of
> GL_n stabilise a lattice. The hypothesis of `exists_rep_of_pseudo` asks for all polynomial
> identities among traces, not only the Frobenius
> identity, so no invariant theory is needed. Semisimple means a non-degenerate trace form on the span
> of the image, in characteristic 0, and limits of traces and continuity from the trace are added.
> Source: R. Taylor, Galois representations associated to Siegel modular forms of low weight, Duke
> Math. J. 63 (1991), Theorem 1; R. Rouquier, Caractérisation des caractères et pseudo-caractères, J.
> Algebra 180 (1996); K. Conrad, Compact subgroups of GL_n(Qbar_p) (note).
> 
> This file: Cancelling disjoint sets of characters from two semisimple representations with equal
> trace differences. Traces of powers determine eigenvalues and characteristic polynomials in
> characteristic zero. Functions obeying all trace identities are traces of semisimple
> representations. det(1 - cN) as product over eigenvalues. A vanishing finite sum descends along a
> map, weighted by fibre sizes.

## `twistByChar`

> For a character μ of G and a matrix representation R over k, the representation g ↦
> μ(g)R(g).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 24)**

```lean
noncomputable abbrev twistByChar := MonoidHom.mk' (fun g ↦ μ g • R g) (by aesop (add simp
        smul_mul_smul))
```

## `IsTraceNondeg.twist`

**Lemma**

For any parameter of type $G \mathbin{\text{→*}} \mathord{\text{GL}}\left(m, k\right)$ $R$, parameter of type $\mathord{\text{IsTraceNondeg}}\left(R\right)$ $h$, parameter $\mu$, $\mathord{\text{IsTraceNondeg}}\left(\mathord{\text{twistByChar}}\left(\mu, R\right)\right)$ holds.

$$
\begin{gathered}
\forall\, R : G \mathbin{\text{→*}} \mathord{\text{GL}}\left(m, k\right),\; h : \mathord{\text{IsTraceNondeg}}\left(R\right),\; \mu, \\
\mathord{\text{IsTraceNondeg}}\left(\mathord{\text{twistByChar}}\left(\mu, R\right)\right)
\end{gathered}
$$

**Lean declaration (line 27)**

```lean
lemma IsTraceNondeg.twist {R : G →* GL m k} (h : IsTraceNondeg R) μ :
  IsTraceNondeg (twistByChar μ R)
```

## `IsTraceNondeg.exists_cancel_chars`

> Over algebraically closed k of characteristic 0, let r₀, r₁ be semisimple of rank n+t with
> tr r₀ − Σψ₀ⱼ = tr r₁ − Σψ₁ⱼ, no character ψ₀ᵢ being a ψ₁ⱼ. Then some semisimple s of rank n
> has tr rᵢ = tr s + Σψᵢⱼ.

**Lemma**

For any type $n$, $t$, parameter of type $\mathord{\text{\_}} \to G \mathbin{\text{→*}} \mathord{\text{GL}}\left(m, k\right)$ $r$, parameter of type $\forall\, i,\quad \mathord{\text{IsTraceNondeg}}\left(r\left(i\right)\right)$ $h$, parameter of type $\mathord{\text{Fin}}\left(2\right) \to t \to G \mathbin{\text{→*}} \mathord{\text{kˣ}}$ $\psi$, parameter of type $G \to k$ $T$, assuming $n$ is a finite type and $t$ is a finite type and an instance of $\mathord{\text{CharZero}}\left(k\right)$ is available and an instance of $\mathord{\text{IsAlgClosed}}\left(k\right)$ is available and $\mathord{\text{Fintype.card}}\left(m\right)$ equals $\mathord{\text{Fintype.card}}\left(n\right) + \mathord{\text{Fintype.card}}\left(t\right)$ (denoted by $\mathord{\text{hN}}$) and For any parameter $i$, $j$, $\psi\left(0, i\right)$ does not equal $\psi\left(1, j\right)$ (denoted by $\mathord{\text{hne}}$) and For any parameter $i$, $g$, $r\left(i, g\right).1.\mathord{\text{trace}}$ equals $T\left(g\right) + \sum_{j} \psi\left(i, j, g\right).1$ (denoted by $\mathord{\text{ht}}$), There exists parameter of type $G \mathbin{\text{→*}} \mathord{\text{GL}}\left(n, k\right)$ $s$ such that $\mathord{\text{IsTraceNondeg}}\left(s\right)$ holds and (For any parameter $g$, $T\left(g\right)$ equals $s\left(g\right).1.\mathord{\text{trace}}$).

$$
\begin{gathered}
\forall\, n, t : \mathord{\text{Type}},\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; \left[\mathord{\text{Fintype}}\left(t\right)\right],\; \left[\mathord{\text{CharZero}}\left(k\right)\right],\; \left[\mathord{\text{IsAlgClosed}}\left(k\right)\right],\; \mathord{\text{hN}} : \mathord{\text{Fintype.card}}\left(m\right) = \mathord{\text{Fintype.card}}\left(n\right) + \mathord{\text{Fintype.card}}\left(t\right),\; r : \mathord{\text{\_}} \to G \mathbin{\text{→*}} \mathord{\text{GL}}\left(m, k\right),\; h : \forall\, i,\quad \mathord{\text{IsTraceNondeg}}\left(r\left(i\right)\right),\; \psi : \mathord{\text{Fin}}\left(2\right) \to t \to G \mathbin{\text{→*}} \mathord{\text{kˣ}},\; \mathord{\text{hne}} : \forall\, i, j,\quad \psi\left(0, i\right) \ne \psi\left(1, j\right),\; T : G \to k,\; \mathord{\text{ht}} : \forall\, i, g,\quad r\left(i, g\right).1.\mathord{\text{trace}} = T\left(g\right) + \sum_{j} \psi\left(i, j, g\right).1, \\
\exists\, s : G \mathbin{\text{→*}} \mathord{\text{GL}}\left(n, k\right),\quad \mathord{\text{IsTraceNondeg}}\left(s\right) \land \left(\forall\, g,\quad T\left(g\right) = s\left(g\right).1.\mathord{\text{trace}}\right)
\end{gathered}
$$

**Lean declaration (line 33)**

```lean
lemma IsTraceNondeg.exists_cancel_chars {n t : Type} [Fintype n] [Fintype t] [CharZero k]
  [IsAlgClosed k] (hN : Fintype.card m = Fintype.card n + Fintype.card t) {r : _ → G →* GL m k} (h :
  ∀ i, IsTraceNondeg (r i))
  {ψ : Fin 2 → t → G →* kˣ} (hne : ∀ i j, ψ 0 i ≠ ψ 1 j) {T : G → k} (ht : ∀ i g, (r i g).1.trace
  = T g + ∑ j, (ψ i j g).1) : ∃ s : G →* GL n k, IsTraceNondeg s ∧ ∀ g, T g = (s g).1.trace
```

## `det_aeval_neg_eq_prod_roots`

> For a square matrix A over an algebraically closed field and a polynomial q, det q(−A) is
> the product of q(−x) over the roots x of the characteristic polynomial of A, counted with
> multiplicity.

**Lemma**

For any parameter $q$, $\mathord{\text{aeval}}\left(-A, q\right).\mathord{\text{det}}$ equals $\left(\mathord{\text{A.charpoly.roots.map}}\left(\left(\mathord{\text{q.eval}} \mathbin{<\!|} -\mathord{\cdot}\right)\right)\right).\mathord{\text{prod}}$.

$$
\begin{gathered}
\forall\, q, \\
\mathord{\text{aeval}}\left(-A, q\right).\mathord{\text{det}} = \left(\mathord{\text{A.charpoly.roots.map}}\left(\left(\mathord{\text{q.eval}} \mathbin{<\!|} -\mathord{\cdot}\right)\right)\right).\mathord{\text{prod}}
\end{gathered}
$$

**Lean declaration (line 57)**

```lean
lemma det_aeval_neg_eq_prod_roots q : (aeval (-A) q).det = (A.charpoly.roots.map (q.eval <|
  -·)).prod
```

## `trace_pow_eq_sum_roots`

**Lemma**

For any parameter $m$, $\left(A^{m}\right).\mathord{\text{trace}}$ equals $\left(\mathord{\text{A.charpoly.roots.map}}\left(\left(\mathord{\cdot}^{m}\right)\right)\right).\mathord{\text{sum}}$.

$$
\begin{gathered}
\forall\, m, \\
\left(A^{m}\right).\mathord{\text{trace}} = \left(\mathord{\text{A.charpoly.roots.map}}\left(\left(\mathord{\cdot}^{m}\right)\right)\right).\mathord{\text{sum}}
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
lemma trace_pow_eq_sum_roots m : (A ^ m).trace = (A.charpoly.roots.map (· ^ m)).sum
```

## `charpoly_eq_mul_of_trace_pow_add`

> Over an algebraically closed field of characteristic 0, if tr A^m = tr B^m + ∑_{e∈S} α_e^m
> for all m ≥ 0, with S finite, then the characteristic polynomial of A is that of B times
> ∏_{e∈S} (X − α_e).

**Lemma**

For any parameter $r$, $\iota$, parameter of type $\mathord{\text{Matrix}}\left(r, r, k\right)$ $B$, parameter $S$, parameter of type $\iota \to k$ $\alpha$, assuming an instance of $\mathord{\text{CharZero}}\left(k\right)$ is available and $r$ is a finite type and For any parameter $m$, $\left(A^{m}\right).\mathord{\text{trace}}$ equals $\left(B^{m}\right).\mathord{\text{trace}} + \sum_{e \in S} \alpha\left(e\right)^{m}$ (denoted by $h$), $\mathord{\text{A.charpoly}}$ equals $\mathord{\text{B.charpoly}} \cdot \left(\prod_{e \in S} \left(X - C\left(\alpha\left(e\right)\right)\right)\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{CharZero}}\left(k\right)\right],\; r, \iota,\; \left[\mathord{\text{Fintype}}\left(r\right)\right],\; B : \mathord{\text{Matrix}}\left(r, r, k\right),\; S,\; \alpha : \iota \to k,\; h : \forall\, m,\quad \left(A^{m}\right).\mathord{\text{trace}} = \left(B^{m}\right).\mathord{\text{trace}} + \sum_{e \in S} \alpha\left(e\right)^{m}, \\
\mathord{\text{A.charpoly}} = \mathord{\text{B.charpoly}} \cdot \left(\prod_{e \in S} \left(X - C\left(\alpha\left(e\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 70)**

```lean
lemma charpoly_eq_mul_of_trace_pow_add [CharZero k] {r ι} [Fintype r] {B : Matrix r r k} S
  (α : ι → k) (h : ∀ m, (A ^ m).trace = (B ^ m).trace + ∑ e ∈ S, α e ^ m) : A.charpoly = B.charpoly
  * ∏ e ∈ S, (X - C (α e))
```

## `uniformClosure`

> For a set S of functions ι → K, K a normed field, the closure of the K-span of S in the topology
> of uniform convergence.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 86)**

```lean
def uniformClosure : Submodule K (ι → K) := (topologicalClosure (M := UniformFun ..) (span K S) :)
```

## `mem_uniformClosure`

**Lemma**

$f$ belongs to $\mathord{\text{uniformClosure}}\left(S\right)$ if and only if (For any parameter $\varepsilon$, if $\varepsilon$ is greater than $0$, then There exists parameter $g$ such that $g$ belongs to $\mathord{\text{span}}\left(K, S\right)$ and (For any parameter $x$, $\left\lVert f\left(x\right) - g\left(x\right) \right\rVert$ is less than or equal to $\varepsilon$)).

$$
f \in \mathord{\text{uniformClosure}}\left(S\right) \iff \left(\forall\, \varepsilon,\quad \varepsilon > 0 \Longrightarrow \left(\exists\, g,\quad g \in \mathord{\text{span}}\left(K, S\right) \land \left(\forall\, x,\quad \left\lVert f\left(x\right) - g\left(x\right) \right\rVert \le \varepsilon\right)\right)\right)
$$

**Lean declaration (line 90)**

```lean
lemma mem_uniformClosure : f ∈ uniformClosure S ↔ ∀ ε > 0, ∃ g ∈ span K S, ∀ x, ‖f x - g x‖ ≤
  ε
```

## `IsApproximatingMonoid`

> The submonoid N of pairs (t, (x_{η,i})) is closed, and Σ_i c_{η,i} x_{η,i} → t as η → 0⁺,
> uniformly over N.

**Definition of the proposition**

For any parameter of type $\mathord{\text{Set.Ioi}}\left(\left(0 : \mathbb{R}\right)\right) \to \mathbb{N}$ $s$, parameter of type $\forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}} \Longrightarrow K$ $c$, parameter of type $\mathord{\text{Submonoid}}\left(K \times \left(\left(\Sigma\left(\eta\right), \mathord{\text{Fin}}\left(s\left(\eta\right)\right)\right) \to K\right)\right)$ $N$, $\mathord{\text{IsClosed}}\left(\mathord{\text{N.carrier}}\right)$ holds and $\mathord{\text{TendstoUniformly}}\left(\eta,\;p : N \mapsto \sum_{i} c\left(\eta, i\right) \cdot \mathord{\text{p.1.2}}\left(\left\langle \eta, i \right\rangle\right), \left(\mathord{\cdot}.1.1\right), \mathord{\text{atBot}}\right)$ holds.

$$
\begin{gathered}
\forall\, s : \mathord{\text{Set.Ioi}}\left(\left(0 : \mathbb{R}\right)\right) \to \mathbb{N},\; c : \forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}} \Longrightarrow K,\; N : \mathord{\text{Submonoid}}\left(K \times \left(\left(\Sigma\left(\eta\right), \mathord{\text{Fin}}\left(s\left(\eta\right)\right)\right) \to K\right)\right), \\
\mathord{\text{IsClosed}}\left(\mathord{\text{N.carrier}}\right) \land \mathord{\text{TendstoUniformly}}\left(\eta,\;p : N \mapsto \sum_{i} c\left(\eta, i\right) \cdot \mathord{\text{p.1.2}}\left(\left\langle \eta, i \right\rangle\right), \left(\mathord{\cdot}.1.1\right), \mathord{\text{atBot}}\right)
\end{gathered}
$$

**Lean declaration (line 96)**

```lean
def IsApproximatingMonoid (s : Set.Ioi (0 : ℝ) → ℕ) (c : ∀ _, _ → K) (N :
  Submonoid (K × ((Σ η, Fin (s η)) → K))) :=
  IsClosed N.carrier ∧ TendstoUniformly (fun η (p : N) ↦ ∑ i, c η i * p.1.2 ⟨η, i⟩) (·.1.1) atBot
```

## `isApproximatingMonoid_of_mem_closure`

> Let f ≠ 0 be a uniform limit of combinations of functions in S. There are y_i in S,
> coefficients c and a monoid N with `IsApproximatingMonoid`, containing (λ, (λ_i)) whenever a linear
> T preserving sup-norm bounds has Tf = λf and Ty_i = λ_i y_i.

**Lemma**

assuming $f$ does not equal $0$ (denoted by $\mathord{\text{hf}}$) and $f$ belongs to $\mathord{\text{uniformClosure}}\left(S\right)$ (denoted by $h$), There exists parameter $s$, $c$, $N$ such that $\mathord{\text{IsApproximatingMonoid}}\left(s, c, N\right)$ holds and (There exists parameter of type $\mathord{\text{\_}} \to S$ $y$ such that For any parameter of type $K \times \left(\mathord{\text{\_}} \to K\right)$ $p$, if (There exists parameter of type $\mathord{\text{End}}\left(K, \iota \to K\right)$ $T$ such that (For any parameter $f$, $r$, if (For any parameter $x$, $\left\lVert f\left(x\right) \right\rVert$ is less than or equal to $r$), then For any parameter $x$, $\left\lVert T\left(f, x\right) \right\rVert$ is less than or equal to $r$) and ($T\left(f\right)$ equals $\mathord{\text{p.1}} \cdot f$ and (For any parameter $i$, $T\left(y\left(i\right)\right)$ equals $\mathord{\text{p.2}}\left(i\right) \cdot y\left(i\right)$))), then $p$ belongs to $N$).

$$
\begin{gathered}
\forall\, \mathord{\text{hf}} : f \ne 0,\; h : f \in \mathord{\text{uniformClosure}}\left(S\right), \\
\exists\, s, c, N,\quad \mathord{\text{IsApproximatingMonoid}}\left(s, c, N\right) \land \left(\exists\, y : \mathord{\text{\_}} \to S,\quad \forall\, p : K \times \left(\mathord{\text{\_}} \to K\right),\quad \left(\exists\, T : \mathord{\text{End}}\left(K, \iota \to K\right),\quad \left(\forall\, f, r,\quad \left(\forall\, x,\quad \left\lVert f\left(x\right) \right\rVert \le r\right) \Longrightarrow \left(\forall\, x,\quad \left\lVert T\left(f, x\right) \right\rVert \le r\right)\right) \land T\left(f\right) = \mathord{\text{p.1}} \cdot f \land \left(\forall\, i,\quad T\left(y\left(i\right)\right) = \mathord{\text{p.2}}\left(i\right) \cdot y\left(i\right)\right)\right) \Longrightarrow p \in N\right)
\end{gathered}
$$

**Lean declaration (line 103)**

```lean
lemma isApproximatingMonoid_of_mem_closure (hf : f ≠ 0) (h : f ∈ uniformClosure S) : ∃ s c N,
  IsApproximatingMonoid s c N ∧ ∃ y : _ → S, ∀ p : K ×
  (_ → K), (∃ T : End K (ι → K), (∀ f r, (∀ x, ‖f x‖ ≤ r) → ∀ x, ‖T f x‖ ≤ r) ∧ T f = p.1 • f ∧
  ∀ i, T (y i) = p.2 i • y i) → p ∈ N
```

## `IsApproximatingMonoid.tendstoUniformly_eval`

**Lemma**

For any parameter $P$, $s$, $c$, $N$, parameter of type $\mathord{\text{IsApproximatingMonoid}}\left(s, c, N\right)$ $h$, parameter of type $\mathord{\text{MvPolynomial}}\left(\iota, K\right)$ $B$, parameter of type $P \to \iota \to N$ $f$, $\mathord{\text{TendstoUniformly}}\left(\left(\eta, p \mapsto \sum_{i} c\left(\eta, i\right) \cdot \mathord{\text{B.eval}}\left(\left(f\left(p, \mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1.2}}\left(\left\langle \eta, i \right\rangle\right)\right)\right)\right), \left(p \mapsto \mathord{\text{B.eval}}\left(\left(f\left(p, \mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1.1}}\right)\right)\right), \mathord{\text{atBot}}\right)$ holds.

$$
\begin{gathered}
\forall\, P, s, c, N,\; h : \mathord{\text{IsApproximatingMonoid}}\left(s, c, N\right),\; B : \mathord{\text{MvPolynomial}}\left(\iota, K\right),\; f : P \to \iota \to N, \\
\mathord{\text{TendstoUniformly}}\left(\left(\eta, p \mapsto \sum_{i} c\left(\eta, i\right) \cdot \mathord{\text{B.eval}}\left(\left(f\left(p, \mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1.2}}\left(\left\langle \eta, i \right\rangle\right)\right)\right)\right), \left(p \mapsto \mathord{\text{B.eval}}\left(\left(f\left(p, \mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1.1}}\right)\right)\right), \mathord{\text{atBot}}\right)
\end{gathered}
$$

**Lean declaration (line 118)**

```lean
lemma IsApproximatingMonoid.tendstoUniformly_eval {P s c N} (h : IsApproximatingMonoid s c N) (B :
  MvPolynomial ι K) (f : P → ι → N) : TendstoUniformly (fun η p ↦ ∑ i, c η i * B.eval
  (f p · |>.1.2 ⟨η, i⟩)) (fun p ↦ B.eval (f p · |>.1.1)) atBot
```

## `newtonPoly`

> Polynomials N(j,m) over k in X_0, X_1, … with N(0,m) = 1, N(j+1,m) = X_m N(j,1) − j
> N(j,m+1); N(j,1) expresses j!·e_j in power sums.

**Definition**

define $\mathord{\text{newtonPoly}}$ as $\mathord{\text{Nat.rec}}\left(1, j, b, m \mapsto X\left(m\right) \cdot b\left(1\right) - j \cdot b\left(m + 1\right)\right)$ with values of type $\mathbb{N} \to \mathbb{N} \to \mathord{\text{MvPolynomial}}\left(\mathbb{N}, k\right)$.

$$
\mathord{\text{newtonPoly}} = \mathord{\text{Nat.rec}}\left(1, j, b, m \mapsto X\left(m\right) \cdot b\left(1\right) - j \cdot b\left(m + 1\right)\right)
$$

**Lean declaration (line 126)**

```lean
noncomputable def newtonPoly : ℕ → ℕ → MvPolynomial ℕ k := Nat.rec 1 fun j b m ↦
  X m * b 1 - j • b (m + 1)
```

## `eval_newtonPoly`

**Lemma**

For any parameter of type $\mathord{\text{Multiset}}\left(k\right)$ $s$, For any parameter $j$, $\mathord{\text{eval}}\left(\left(m \mapsto \left(\mathord{\text{s.map}}\left(\left(\mathord{\cdot}^{m}\right)\right)\right).\mathord{\text{sum}}\right), \mathord{\text{newtonPoly}}\left(j, 1\right)\right)$ equals $\mathord{\text{j.factorial}} \cdot \mathord{\text{s.esymm}}\left(j\right)$.

$$
\begin{gathered}
\forall\, s : \mathord{\text{Multiset}}\left(k\right), \\
\forall\, j, \\
\mathord{\text{eval}}\left(\left(m \mapsto \left(\mathord{\text{s.map}}\left(\left(\mathord{\cdot}^{m}\right)\right)\right).\mathord{\text{sum}}\right), \mathord{\text{newtonPoly}}\left(j, 1\right)\right) = \mathord{\text{j.factorial}} \cdot \mathord{\text{s.esymm}}\left(j\right)
\end{gathered}
$$

**Lean declaration (line 129)**

```lean
lemma eval_newtonPoly (s : Multiset k) : ∀ j, eval (fun m ↦ (s.map (· ^ m)).sum) (newtonPoly j 1) =
  j.factorial * s.esymm
  j
```

## `exists_rep_of_pseudo`

> Pseudo-representations (Procesi, Taylor): over an algebraically closed field k of characteristic
> 0, a function T: G → k satisfying every polynomial identity that holds among traces of homomorphisms
> G → GL_n(k) is the trace of a semisimple representation G → GL_n(k).

**Lemma**

For any parameter $T$, assuming an instance of $\mathord{\text{IsAlgClosed}}\left(k\right)$ is available and an instance of $\mathord{\text{CharZero}}\left(k\right)$ is available and For any parameter $B$, if $\left(\forall\, x : G \mathbin{\text{→*}} \mathord{\text{GL}}\left(n, k\right),\quad \mathord{\text{eval}}\left(\left(x\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}.\mathord{\text{trace}}\right), B\right) = 0\right)$ holds, then $\mathord{\text{eval}}\left(T, B\right)$ equals $0$ (denoted by $h$), There exists parameter $r$ such that $\mathord{\text{IsTraceNondeg}}\left(\left(n := n\right), r\right)$ holds and (For any parameter $g$, $r\left(g\right).1.\mathord{\text{trace}}$ equals $T\left(g\right)$).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsAlgClosed}}\left(k\right)\right],\; \left[\mathord{\text{CharZero}}\left(k\right)\right],\; T,\; h : \forall\, B,\quad \left(\forall\, x : G \mathbin{\text{→*}} \mathord{\text{GL}}\left(n, k\right),\quad \mathord{\text{eval}}\left(\left(x\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}.\mathord{\text{trace}}\right), B\right) = 0\right) \Longrightarrow \mathord{\text{eval}}\left(T, B\right) = 0, \\
\exists\, r,\quad \mathord{\text{IsTraceNondeg}}\left(\left(n := n\right), r\right) \land \left(\forall\, g,\quad r\left(g\right).1.\mathord{\text{trace}} = T\left(g\right)\right)
\end{gathered}
$$

**Lean declaration (line 140)**

```lean
lemma exists_rep_of_pseudo [IsAlgClosed k] [CharZero k] {T} (h : ∀ B, (∀ x : G →* GL n k, eval (x ·
    |>.1.trace) B = 0) → eval T B = 0) : ∃ r, IsTraceNondeg (n := n) r ∧ ∀ g, (r g).1.trace =
  T g
```

## `exists_trace_limit`

> Given `IsApproximatingMonoid` s c N and continuous r_x, suppose for each g a proper filter on N
> has first coordinate eventually in a complete L, second tending to (tr r_x(g))_x. Then (tr R(g), (tr
> r_x(g))_x) ∈ N for all g, some continuous semisimple R.

**Lemma**

For any parameter $s$, $c$, $N$, parameter of type $\mathord{\text{IsApproximatingMonoid}}\left(s, c, N\right)$ $h$, parameter of type $G \to \mathord{\text{Filter}}\left(N\right)$ $F$, parameter $L$, parameter of type $\mathord{\text{IsComplete}}\left(L\right)$ $\mathord{\text{hL}}$, parameter of type $\mathord{\text{\_}} \to G \mathbin{\text{→*}} \mathord{\text{GL}}\left(n, K\right)$ $r$, parameter of type $\forall\, x,\quad \mathord{\text{Continuous}}\left(r\left(x\right)\right)$ $\mathord{\text{hr}}$, parameter of type $\forall\, g, x,\quad F\left(g\right).\mathord{\text{Tendsto}}\left(\left(\mathord{\cdot}.1.2\left(x\right)\right), \mathord{\text{nhds}}\left(r\left(x, g\right).1.\mathord{\text{trace}}\right)\right)$ $\mathord{\text{hφ}}$, assuming an instance of $\mathord{\text{TopologicalSpace}}\left(G\right)$ is available and an instance of $\mathord{\text{IsTopologicalGroup}}\left(G\right)$ is available and an instance of $\mathord{\text{IsAlgClosed}}\left(K\right)$ is available and an instance of $\mathord{\text{CharZero}}\left(K\right)$ is available and an instance of $\forall\, g,\quad F\left(g\right).\mathord{\text{NeBot}}$ is available and For any parameter $g$, For any parameter $\mathord{\text{ᶠ}}$, $p$, $\mathord{\text{in}}$, $F$, $g$, $\mathord{\text{p.1.1}}$ belongs to $L$ (denoted by $w$), There exists parameter of type $G \mathbin{\text{→*}} \mathord{\text{GL}}\left(n, K\right)$ $R$ such that $\mathord{\text{Continuous}}\left(R\right)$ holds and ($\mathord{\text{IsTraceNondeg}}\left(R\right)$ holds and (For any parameter $g$, $\left(R\left(g\right).1.\mathord{\text{trace}}, \left(r\left(\mathord{\cdot}, g\right) \mathbin{|\!>} \mathord{\text{.1}}.\mathord{\text{trace}}\right)\right)$ belongs to $N$)).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{TopologicalSpace}}\left(G\right)\right],\; \left[\mathord{\text{IsTopologicalGroup}}\left(G\right)\right],\; \left[\mathord{\text{IsAlgClosed}}\left(K\right)\right],\; \left[\mathord{\text{CharZero}}\left(K\right)\right],\; s, c, N,\; h : \mathord{\text{IsApproximatingMonoid}}\left(s, c, N\right),\; F : G \to \mathord{\text{Filter}}\left(N\right),\; \left[\forall\, g,\quad F\left(g\right).\mathord{\text{NeBot}}\right],\; L,\; \mathord{\text{hL}} : \mathord{\text{IsComplete}}\left(L\right),\; w : \forall\, g,\quad \forall\, \mathord{\text{ᶠ}}, p, \mathord{\text{in}}, F, g,\quad \mathord{\text{p.1.1}} \in L,\; r : \mathord{\text{\_}} \to G \mathbin{\text{→*}} \mathord{\text{GL}}\left(n, K\right),\; \mathord{\text{hr}} : \forall\, x,\quad \mathord{\text{Continuous}}\left(r\left(x\right)\right),\; \mathord{\text{hφ}} : \forall\, g, x,\quad F\left(g\right).\mathord{\text{Tendsto}}\left(\left(\mathord{\cdot}.1.2\left(x\right)\right), \mathord{\text{nhds}}\left(r\left(x, g\right).1.\mathord{\text{trace}}\right)\right), \\
\exists\, R : G \mathbin{\text{→*}} \mathord{\text{GL}}\left(n, K\right),\quad \mathord{\text{Continuous}}\left(R\right) \land \mathord{\text{IsTraceNondeg}}\left(R\right) \land \left(\forall\, g,\quad \left(R\left(g\right).1.\mathord{\text{trace}}, \left(r\left(\mathord{\cdot}, g\right) \mathbin{|\!>} \mathord{\text{.1}}.\mathord{\text{trace}}\right)\right) \in N\right)
\end{gathered}
$$

**Lean declaration (line 175)**

```lean
lemma exists_trace_limit [TopologicalSpace G] [IsTopologicalGroup G] [IsAlgClosed K] [CharZero K] {s
  c N} (h : IsApproximatingMonoid s c N) (F : G → Filter N) [∀ g, (F g).NeBot] {L} (hL : IsComplete
  L) (w : ∀ g, ∀ᶠ p in F g, p.1.1 ∈ L) {r : _ → G →* GL n K} (hr : ∀ x, Continuous (r x)) (hφ : ∀
  g x, (F g).Tendsto (·.1.2 x) (nhds (r x g).1.trace)) : ∃ R : G →* GL n K, Continuous R ∧
  IsTraceNondeg R ∧ ∀ g, ((R g).1.trace, (r · g |>.1.trace)) ∈ N
```

## `det_one_sub_smul_eq_prod_roots`

**Lemma**

For any parameter $n$, parameter of type $\mathord{\text{Matrix}}\left(n, n, \mathbb{C}\right)$ $N$, parameter $c$, assuming $n$ is a finite type, $\left(1 - c \cdot N\right).\mathord{\text{det}}$ equals $\left(\mathord{\text{N.charpoly.roots.map}}\left(\left(1 - c \cdot \mathord{\cdot}\right)\right)\right).\mathord{\text{prod}}$.

$$
\begin{gathered}
\forall\, n,\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; N : \mathord{\text{Matrix}}\left(n, n, \mathbb{C}\right),\; c, \\
\left(1 - c \cdot N\right).\mathord{\text{det}} = \left(\mathord{\text{N.charpoly.roots.map}}\left(\left(1 - c \cdot \mathord{\cdot}\right)\right)\right).\mathord{\text{prod}}
\end{gathered}
$$

**Lean declaration (line 189)**

```lean
lemma det_one_sub_smul_eq_prod_roots {n} [Fintype n] (N : Matrix n n ℂ) c : (1 - c • N).det =
    (N.charpoly.roots.map (1 - c * ·)).prod
```

## `finsum_image_eq_zero_of_fibers`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 193)**

```lean
lemma finsum_image_eq_zero_of_fibers {T C S} (hS : S.Finite) ψ {G : T → ℂ} {F :
  C → ℂ} {D} (h₀ : ∑ᶠ t ∈ S, G t =
  0) (hN : ∀ t ∈ S, F (ψ t) / Nat.card {s ∈ S | ψ s = ψ t} = G t / D) : ∑ᶠ c ∈ ψ '' S, F c = 0 := by
  lift S to Finset T using hS; rw_mod_cast [finsum_mem_finset_eq_sum] at *
  rw [S.sum_image', ← S.sum_div, h₀, zero_div D]
  intros; rw [Finset.sum_eq_card_nsmul, nsmul_eq_mul, mul_div_cancel₀] <;> simp_all [← hN]; tauto
```

## Lean context

```lean
section

variable {k G m : Type} [Field k] [Group G] [Fintype m] (μ : G →* kˣ) (R : G →* GL m k)

open Matrix Polynomial IsAlgClosed

variable {k : _} {n} [Field k] [IsAlgClosed k] [Fintype n] (A : Matrix n n k)

end

open Filter MvPolynomial Finset Submodule Metric Matrix MonoidAlgebra Ideal.Quotient LinearMap
  Module IsAlgClosed IsUniformAddGroup

variable {k K G n ι : Type} [Field k] [NormedField K] [Group G] [Fintype n] (S : Set (ι → K))

variable {S f}

attribute [local simp] Multiset.esymm det_apply DFunLike.ext_iff Finsupp.sum lift_apply
  Function.comp_def mul_assoc Prod.fst_prod Prod.snd_prod eval_monomial mul_sum Finsupp.prod
```
