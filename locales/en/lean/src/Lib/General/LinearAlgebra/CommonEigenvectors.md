# Mathematical notes on `CommonEigenvectors.lean`

Source file `src/Lib/General/LinearAlgebra/CommonEigenvectors.lean`

Declarations identified: 12.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of linear algebra and matrices (textbook or folklore).
> 
> General lemmas of commutative and general algebra (textbook or folklore).
> 
> This file: Auerbach's lemma: basis dual to chosen forms with all forms bounded by one. Steinitz:
> embeddings of a countable ring extend to field isomorphism with C. Embeddings of countable rings
> into C extend to fields of continuum size. Semisimplicity by trace form, free integers, minors
> criterion for linear dependence. Common eigenvectors and eigencharacters of commuting operators;
> sorting by adjacent swaps.

## `exists_auerbach`

> Auerbach's lemma. Let linear forms ℓ_a on a finite-dimensional K-space, a in a compact
> space, have only 0 as common zero, with φ∘ℓ_a(v) continuous in a for φ: K → L normed. Then
> some ℓ_a are the coordinates of a basis z with all ‖φ(ℓ_a(z_k))‖ ≤ 1.

**Lemma**

For any parameter $K$, $U$, $A$, $L$, $\iota$, parameter of type $\mathord{\text{TopologicalSpace}}\left(A\right)$ $\mathord{\text{\_}}$, parameter of type $\mathord{\text{Basis}}\left(\iota, K, U\right)$ $b$, parameter of type $A \to \mathord{\text{Dual}}\left(K, U\right)$ $\mathord{\text{ℓ}}$, parameter of type $K \mathbin{\text{→+*}} L$ $\varphi$, parameter of type $\forall\, v,\quad \mathord{\text{Continuous}}\left(a \mapsto \varphi\left(\mathord{\text{ℓ}}\left(a, v\right)\right)\right)$ $\mathord{\text{hc}}$, assuming $K$ is a field and an instance of $\mathord{\text{AddCommGroup}}\left(U\right)$ is available and an instance of $\mathord{\text{Module}}\left(K, U\right)$ is available and an instance of $\mathord{\text{Module.Finite}}\left(K, U\right)$ is available and $\iota$ is a finite type and an instance of $\mathord{\text{CompactSpace}}\left(A\right)$ is available and an instance of $\mathord{\text{NormedField}}\left(L\right)$ is available and For any parameter $v$, if (For any parameter $a$, $\mathord{\text{ℓ}}\left(a, v\right)$ equals $0$), then $v$ equals $0$ (denoted by $h$), There exists parameter $\mathord{\text{ᵉ}}$, parameter of type $\iota \to A$ $S$, parameter $z$ such that (For any parameter $k$, $\mathord{\text{coord}}\left(z, k\right)$ equals $\mathord{\text{ℓ}}\left(S\left(k\right)\right)$) and (For any parameter $a$, $k$, $\left\lVert \varphi\left(\mathord{\text{ℓ}}\left(a, z\left(k\right)\right)\right) \right\rVert$ is less than or equal to $1$).

$$
\begin{gathered}
\forall\, K, U, A, L, \iota,\; \left[\mathord{\text{Field}}\left(K\right)\right],\; \left[\mathord{\text{AddCommGroup}}\left(U\right)\right],\; \left[\mathord{\text{Module}}\left(K, U\right)\right],\; \left[\mathord{\text{Module.Finite}}\left(K, U\right)\right],\; \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; \mathord{\text{\_}} : \mathord{\text{TopologicalSpace}}\left(A\right),\; \left[\mathord{\text{CompactSpace}}\left(A\right)\right],\; \left[\mathord{\text{NormedField}}\left(L\right)\right],\; b : \mathord{\text{Basis}}\left(\iota, K, U\right),\; \mathord{\text{ℓ}} : A \to \mathord{\text{Dual}}\left(K, U\right),\; h : \forall\, v,\quad \left(\forall\, a,\quad \mathord{\text{ℓ}}\left(a, v\right) = 0\right) \Longrightarrow v = 0,\; \varphi : K \mathbin{\text{→+*}} L,\; \mathord{\text{hc}} : \forall\, v,\quad \mathord{\text{Continuous}}\left(a \mapsto \varphi\left(\mathord{\text{ℓ}}\left(a, v\right)\right)\right), \\
\exists\, \mathord{\text{ᵉ}},\;S : \iota \to A,\;z,\quad \left(\forall\, k,\quad \mathord{\text{coord}}\left(z, k\right) = \mathord{\text{ℓ}}\left(S\left(k\right)\right)\right) \land \left(\forall\, a, k,\quad \left\lVert \varphi\left(\mathord{\text{ℓ}}\left(a, z\left(k\right)\right)\right) \right\rVert \le 1\right)
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
lemma exists_auerbach {K U A L ι} [Field K] [AddCommGroup U] [Module K U] [Module.Finite K U]
    [Fintype ι] {_ : TopologicalSpace A} [CompactSpace A] [NormedField L] (b : Basis ι K U) (ℓ : A →
    Dual K U) (h : ∀ v, (∀ a, ℓ a v = 0) → v = 0) (φ : K →+* L) (hc : ∀ v, Continuous fun a ↦ φ
    (ℓ a v)) : ∃ᵉ (S : ι → A) (z), (∀ k, coord z k = ℓ (S k)) ∧ ∀ a k, ‖φ (ℓ a (z k))‖ ≤ 1
```

## `exists_ringEquiv_extend`

> Let f : K → ℂ and g : K → L be injective ring maps from a nonzero countable commutative
> ring, L an algebraically closed field of the cardinality of ℂ. Then g = σ ∘ f for some
> isomorphism σ : ℂ → L.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 38)**

```lean
lemma exists_ringEquiv_extend {L K} [Field L] [IsAlgClosed L] [CommRing K] [Countable K]
    (e : #ℂ = #L) (f : K →+* ℂ) (g : K →+* L) (hf : (⇑f).Injective := by apply RingHom.injective)
    (hg : (⇑g).Injective := by apply RingHom.injective) : ∃ σ : ℂ ≃+* L, ∀ a, σ (f a) = g a := by
  algebraize [f, g]
  erw [← faithfulSMul_iff_algebraMap_injective] at *
  choose _ E using @exists_isTranscendenceBasis K
  have := f.domain_nontrivial
  use equivOfTranscendenceBasis _ _ (lift_mk_eq'.1 (by simp_all [← e, aleph0_lt_continuum,
    ↓← cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt (R := K) Subtype.val])).some (E ℂ)
    (E L), fun a ↦ by erw [@IsAlgClosure.equivOfEquiv_algebraMap (s := algebraMap _ _ a)]; aesop
```

## `exists_ringHom_complex_extend`

**Lemma**

For any parameter $D$, $K$, parameter of type $D \mathbin{\text{→+*}} K$ $f$, parameter of type $D \mathbin{\text{→+*}} \mathbb{C}$ $\varphi$, parameter of type $\Uparrow f.\mathord{\text{Injective}}$ $\mathord{\text{hf}}$, parameter of type $\Uparrow \varphi.\mathord{\text{Injective}}$ $\mathord{\text{hφ}}$, assuming $D$ is a commutative ring and an instance of $\mathord{\text{Countable}}\left(D\right)$ is available and $K$ is a field and $\#K$ is less than or equal to $\#\mathbb{C}$ (denoted by $\mathord{\text{\_}}$), There exists parameter $\psi$ such that $\mathord{\text{.comp}}\left(\psi, f\right)$ equals $\varphi$.

$$
\begin{gathered}
\forall\, D, K,\; \left[\mathord{\text{CommRing}}\left(D\right)\right],\; \left[\mathord{\text{Countable}}\left(D\right)\right],\; \left[\mathord{\text{Field}}\left(K\right)\right],\; f : D \mathbin{\text{→+*}} K,\; \varphi : D \mathbin{\text{→+*}} \mathbb{C},\; \mathord{\text{hf}} : \Uparrow f.\mathord{\text{Injective}},\; \mathord{\text{hφ}} : \Uparrow \varphi.\mathord{\text{Injective}},\; \mathord{\text{\_}} : \#K \le \#\mathbb{C}, \\
\exists\, \psi,\quad \mathord{\text{.comp}}\left(\psi, f\right) = \varphi
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma exists_ringHom_complex_extend {D K} [CommRing D] [Countable D] [Field K] {f : D →+* K} {φ : D
    →+* ℂ} (hf : (⇑f).Injective) (hφ : (⇑φ).Injective) (_ : #K ≤ #ℂ) : ∃ ψ, .comp ψ f = φ
```

## `IsTraceNondeg`

> Non-degeneracy of the trace form on the span of r(G): any x in that span with tr(x r(g)) = 0
> for all g is zero.

**Definition of the proposition**

For any parameter $x$, if $x$ belongs to $\mathord{\text{span}}\left(k, \left(\mathord{\text{.range}}\left(\left(r\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}\right)\right)\right)\right)$ and (For any parameter $g$, $\left(x \cdot r\left(g\right)\right).\mathord{\text{trace}}$ equals $0$), then $x$ equals $0$.

$$
\begin{gathered}
\forall\, x, \\
x \in \mathord{\text{span}}\left(k, \left(\mathord{\text{.range}}\left(\left(r\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}\right)\right)\right)\right)\;\Longrightarrow \\
\left(\forall\, g,\quad \left(x \cdot r\left(g\right)\right).\mathord{\text{trace}} = 0\right)\;\Longrightarrow \\
x = 0
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
def IsTraceNondeg := ∀ x ∈ span k (.range (r · |>.1)), (∀ g, (x * r g).trace = 0) → x = 0
```

## `FreeInts`

> The integers e_i are free: vectors α, β of natural numbers with Σα_i = Σβ_i ≤ (n+1)² and
> Σα_i e_i = Σβ_i e_i are equal.

**Definition**

Given parameter $n$, parameter of type $\mathord{\text{Fin}}\left(n\right) \to \mathbb{Z}$ $e$, define $\mathord{\text{FreeInts}}\left(n, e\right)$ as $\forall\, d,\quad d \le \left(n + 1\right)^{2} \Longrightarrow \left\{ \alpha \;\middle|\; \mathord{\text{degree}}\left(\alpha\right) = d \right\}.\mathord{\text{InjOn}}\left(\mathord{\text{weight}}\left(e\right)\right)$.

$$
\mathord{\text{FreeInts}}\left(n, e\right) = \forall\, d,\quad d \le \left(n + 1\right)^{2} \Longrightarrow \left\{ \alpha \;\middle|\; \mathord{\text{degree}}\left(\alpha\right) = d \right\}.\mathord{\text{InjOn}}\left(\mathord{\text{weight}}\left(e\right)\right)
$$

**Lean declaration (line 66)**

```lean
def FreeInts {n} (e : Fin n → ℤ) := ∀ d ≤ (n + 1) ^ 2, {α | degree α = d}.InjOn (weight e)
```

## `minors_eq_zero_iff`

> For functions v_i: X → k to a field k, indexed by a finite set n, the determinants
> det(v_j(x_i)) vanish for all families (x_i) of points of X indexed by n if and only if the
> v_i are linearly dependent over k.

**Lemma**

For any parameter $X$, parameter of type $n \to X \to k$ $v$, (For any parameter $x$, $\mathord{\text{Matrix.det}}\left(\mathord{\text{of}}\left(\mathord{\text{\_root\_.flip}}\left(v\right) \circ x\right)\right)$ equals $0$) if and only if it is not the case that $\mathord{\text{LinearIndependent}}\left(k, v\right)$ holds.

$$
\begin{gathered}
\forall\, X,\; v : n \to X \to k, \\
\left(\forall\, x,\quad \mathord{\text{Matrix.det}}\left(\mathord{\text{of}}\left(\mathord{\text{\_root\_.flip}}\left(v\right) \circ x\right)\right) = 0\right) \iff \neg \mathord{\text{LinearIndependent}}\left(k, v\right)
\end{gathered}
$$

**Lean declaration (line 71)**

```lean
lemma minors_eq_zero_iff {X} {v : n → X → k} :
    (∀ x, Matrix.det (of (_root_.flip v ∘ x)) = 0) ↔ ¬LinearIndependent k v
```

## `exists_homogenization`

> Homogenisation by a linear form F: for a polynomial P over R of total degree at most N there
> is a homogeneous G of degree N with φ(G) = φ(P) for every R-algebra map φ with φ(F) = 1.

**Lemma**

For any parameter $\iota$, $R$, $N$, parameter $F$, parameter of type $\mathord{@}\mathord{\text{MvPolynomial.IsHomogeneous}}\left(\iota, R, \mathord{\text{\_}}, F, 1\right)$ $c$, parameter $P$, assuming $R$ is a commutative ring and $\mathord{\text{P.totalDegree}}$ is less than or equal to $N$ (denoted by $h$), There exists parameter $G$ such that $\mathord{\text{MvPolynomial.IsHomogeneous}}\left(G, N\right)$ holds and (For any type $A$, parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₐ}_{R}} A$ $\varphi$, assuming $A$ is a commutative ring and an instance of $\mathord{\text{Algebra}}\left(R, A\right)$ is available, if $\varphi\left(F\right)$ equals $1$, then $\varphi\left(G\right)$ equals $\varphi\left(P\right)$).

$$
\begin{gathered}
\forall\, \iota, R, N,\; \left[\mathord{\text{CommRing}}\left(R\right)\right],\; F,\; c : \mathord{@}\mathord{\text{MvPolynomial.IsHomogeneous}}\left(\iota, R, \mathord{\text{\_}}, F, 1\right),\; P,\; h : \mathord{\text{P.totalDegree}} \le N, \\
\exists\, G,\quad \mathord{\text{MvPolynomial.IsHomogeneous}}\left(G, N\right) \land \left(\forall\, A : \mathord{\text{Type}},\;\left[\mathord{\text{CommRing}}\left(A\right)\right],\;\left[\mathord{\text{Algebra}}\left(R, A\right)\right],\;\varphi : \mathord{\text{\_}} \mathbin{\text{→ₐ}_{R}} A,\quad \varphi\left(F\right) = 1 \Longrightarrow \varphi\left(G\right) = \varphi\left(P\right)\right)
\end{gathered}
$$

**Lean declaration (line 79)**

```lean
lemma exists_homogenization {ι R N} [CommRing R] {F} (c : @MvPolynomial.IsHomogeneous ι R _ F 1) P
    (h : P.totalDegree ≤ N) : ∃ G, MvPolynomial.IsHomogeneous G N ∧ ∀ {A : Type} [CommRing A]
    [Algebra R A] (φ : _ →ₐ[R] A), φ F = 1 → φ G = φ P
```

## `exists_antitone_of_swap`

This declaration is shown in the original Lean. Unsupported symbol ⋖.

**Lean declaration (line 88)**

```lean
lemma exists_antitone_of_swap {α N} [LinearOrder α] (f : Fin N → α) (P : Equiv.Perm _ → _)
    (h0 : ∃ σ, P σ) (h : ∀ σ i j, i ⋖ j → f (σ i) < f (σ j) → P σ → P (σ * .swap i j)) :
    ∃ σ, P σ ∧ Antitone (f ∘ σ) := (Set.exists_max_image P (toLex <| f ∘ ·) Subtype.finite h0).imp
    fun σ ⟨M, m⟩ ↦ ⟨M, (antitone_iff_forall_covBy _).2 fun i _ c ↦ not_lt.1
    (h σ _ _ c · M |> m _ |>.not_gt ⟨i, by simp_all [Equiv.swap_apply_def]; grind [CovBy]⟩)⟩
```

## `exists_eigenvector_of_commute`

> For commuting endomorphisms φ_m of a finite-dimensional space over an algebraically closed
> field and a proper subspace U, there are scalars χ_m whose joint generalised eigenspace is
> not contained in U and which are the eigenvalues of a common nonzero eigenvector.

This declaration is shown in the original Lean. Unsupported term ⨅.

**Lean declaration (line 97)**

```lean
lemma exists_eigenvector_of_commute (hS : ∀ m, ∀ x ∈ S, φ m x ∈ S)
    (c : ∀ m n, ∀ x ∈ S, φ m (φ n x) = φ n (φ m x)) {U} (hU : U ≠ ⊤) : ∃ χ : ι → k, ¬⨅ m,
    End.maxGenEigenspace (restrict _ (hS m)) (χ m) ≤ U ∧ ∃ x ∈ S, x ≠ 0 ∧ ∀ m, φ m x = χ m • x := by
  let := @LieRing.ofAssociativeRing; let L := lieSpan k _ (.range (restrict _ <| hS ·))
  have : IsLieAbelian L := by aesop
  cases' by simpa [*, genWeightSpace] using congr($(iSup_genWeightSpace_eq_top' k L S) ≤ U) with χ H
  exact ⟨_, H ∘ .trans (iInf_mono' (⟨⟨_, subset_lieSpan ⟨·, rfl⟩⟩, le_rfl⟩)),
    (exists_forall_lie_eq_smul _ _ _ χ).imp' (↑) fun _ ⟨h, e⟩ ↦ by simp [← S.coe_smul, ← e, h]⟩
```

## `exists_eigenvector_of_functional'`

**Lemma**

For any parameter of type $\iota \to k$ $\eta$, parameter of type $W \mathbin{\text{→ₗ}_{k}} k$ $l$, assuming For any parameter $m$, For any parameter $x$, if $x$ belongs to $S$, then $\varphi\left(m, x\right)$ belongs to $S$ (denoted by $\mathord{\text{hS}}$) and For any parameter $m$, $n$, For any parameter $x$, if $x$ belongs to $S$, then $\varphi\left(m, \varphi\left(n, x\right)\right)$ equals $\varphi\left(n, \varphi\left(m, x\right)\right)$ (denoted by $c$) and it is not the case that $S$ is less than or equal to $\mathord{\text{l.ker}}$ (denoted by $\mathord{\text{h0}}$) and For any parameter $m$, $x$, $l\left(\varphi\left(m, x\right)\right)$ equals $\eta\left(m\right) \cdot l\left(x\right)$ (denoted by $h$), There exists parameter $x$ such that $x$ belongs to $S$ and ($x$ does not equal $0$ and (For any parameter $m$, $\varphi\left(m, x\right)$ equals $\eta\left(m\right) \cdot x$)).

$$
\begin{gathered}
\forall\, \mathord{\text{hS}} : \forall\, m,\quad \forall\, x,\quad x \in S \Longrightarrow \varphi\left(m, x\right) \in S,\; c : \forall\, m, n,\quad \forall\, x,\quad x \in S \Longrightarrow \varphi\left(m, \varphi\left(n, x\right)\right) = \varphi\left(n, \varphi\left(m, x\right)\right),\; \eta : \iota \to k,\; l : W \mathbin{\text{→ₗ}_{k}} k,\; \mathord{\text{h0}} : \neg S \le \mathord{\text{l.ker}},\; h : \forall\, m, x,\quad l\left(\varphi\left(m, x\right)\right) = \eta\left(m\right) \cdot l\left(x\right), \\
\exists\, x,\quad x \in S \land x \ne 0 \land \left(\forall\, m,\quad \varphi\left(m, x\right) = \eta\left(m\right) \cdot x\right)
\end{gathered}
$$

**Lean declaration (line 106)**

```lean
lemma exists_eigenvector_of_functional' (hS : ∀ m, ∀ x ∈ S, φ m x ∈ S)
    (c : ∀ m n, ∀ x ∈ S, φ m (φ n x) = φ n (φ m x)) {η : ι → k} (l : W →ₗ[k] k) (h0 : ¬S ≤ l.ker)
    (h : ∀ m x, l (φ m x) = η m * l x) : ∃ x ∈ S, x ≠ 0 ∧ ∀ m, φ m x = η m • x
```

## `exists_words_comb_eq_zero`

> Let Φ map words to endomorphisms of a finite-dimensional space, k algebraically closed, with
> Φ[s]Φ(L) = Φ(Ls), the Φ[s] commuting, without joint eigenvector of eigenvalues η_s. Then
> some finitely supported (c_L) has ∑ c_L ∏_{s∈L} η_s = 1 and ∑ c_L Φ(L) = 0.

This declaration is shown in the original Lean. Unsupported symbol [.

**Lean declaration (line 116)**

```lean
lemma exists_words_comb_eq_zero {ι} [Module.Finite k W] (Φ : _ → End k W) (m : ∀ s L, Φ [s] * Φ L =
  Φ (L ++ [s]))
  (c : ∀ s t, Commute (Φ [s]) (Φ [t])) {η : ι → k} (h : ∀ x, (∀ s, Φ [s] x = η s • x) → x = 0) :
  ∃ c : _ →₀ k, c.sum (fun L a ↦ a * (L.map η).prod) = 1 ∧ c.sum (fun L a ↦ a • Φ L) = 0 := by
  obtain ⟨⟨z, x⟩, hx, _, H⟩ := exists_eigenvector_of_functional' (fun s ↦ mulLeft _ (η s, Φ [s]))
    (S := span _ (.range fun L ↦ ((List.map η L).prod, Φ L))) (fun _ ↦ mapsTo_span
    (by simp_all; grind)) (by simp [(c ..).left_comm, field]) (fst ..)
    (one_ne_zero <| · (subset_span ⟨[], rfl⟩)) (by tauto)
  have := smul_mem _ z⁻¹ hx; simp_all [(LinearMap.ext (h _ fun _ ↦ congr($(H _).2 ·)) : x = 0),
    mem_span_range_iff_exists_finsupp, Finsupp.sum, ← prod_mk_sum]
```

## `exists_eigencharacter`

> A representation of a commutative monoid on a non-zero finite-dimensional space over an
> algebraically closed field has a common eigenvector, and its eigenvalues form a character.

**Lemma**

For any parameter $M$, parameter of type $M \mathbin{\text{→*}} \mathord{\text{End}}\left(k, W\right)$ $\rho$, assuming an instance of $\mathord{\text{CommMonoid}}\left(M\right)$ is available and For any parameter $m$, For any parameter $x$, if $x$ belongs to $S$, then $\rho\left(m, x\right)$ belongs to $S$ (denoted by $\mathord{\text{hS}}$) and it is not the case that $S$ is less than or equal to $\bot$ (denoted by $h$), There exists parameter of type $M \mathbin{\text{→*}} k$ $\chi$ such that There exists parameter $x$ such that $x$ belongs to $S$ and ($x$ does not equal $0$ and (For any parameter $m$, $\rho\left(m, x\right)$ equals $\chi\left(m\right) \cdot x$)).

$$
\begin{gathered}
\forall\, M,\; \left[\mathord{\text{CommMonoid}}\left(M\right)\right],\; \rho : M \mathbin{\text{→*}} \mathord{\text{End}}\left(k, W\right),\; \mathord{\text{hS}} : \forall\, m,\quad \forall\, x,\quad x \in S \Longrightarrow \rho\left(m, x\right) \in S,\; h : \neg S \le \bot, \\
\exists\, \chi : M \mathbin{\text{→*}} k,\quad \exists\, x,\quad x \in S \land x \ne 0 \land \left(\forall\, m,\quad \rho\left(m, x\right) = \chi\left(m\right) \cdot x\right)
\end{gathered}
$$

**Lean declaration (line 129)**

```lean
lemma exists_eigencharacter {M} [CommMonoid M] (ρ : M →* End k W) (hS : ∀ m, ∀ x ∈ S, ρ m x ∈ S)
    (h : ¬S ≤ ⊥) : ∃ χ : M →* k, ∃ x ∈ S, x ≠ 0 ∧ ∀ m, ρ m x = χ m • x
```

## Lean context

```lean
open Module Cardinal Finsupp IsAlgClosed LieModule LieSubalgebra LinearMap Matrix Submodule
  Module.Basis

variable {k G n : Type} [Field k] [Group G] [Fintype n] (r : G →* GL n k)

variable {k : Type*} {W ι} [Field k] [IsAlgClosed k] [AddCommGroup W] [Module k W] (φ : ι → End k W)
  {S : Submodule k W} [Module.Finite k S]
```
