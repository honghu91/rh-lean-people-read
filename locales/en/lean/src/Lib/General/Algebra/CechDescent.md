# Mathematical notes on `CechDescent.lean`

Source file `src/Lib/General/Algebra/CechDescent.lean`

Declarations identified: 33.
Declarations shown in the original Lean: 9.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of commutative and general algebra (textbook or folklore).
> 
> Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
> result; see Lib.Cohomology.Etale.ContinuityAtlas).
> 
> This file: Long exact sequences of abelian groups, their morphisms and the shift. Long exact Ext
> sequences, four and five lemmas for ladders. Dévissage for maps of delta-functors; Čech descent of
> bijectivity, step by step.

## `LongExactSeq`

> A long exact sequence 0 → A 0 → B 0 → C 0 → A 1 → …

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 14)**

```lean
structure LongExactSeq.{u} where
  {A B C : ℕ → Ab.{u}} f n : A n →+ B n
  g n : B n →+ C n
  δ n : C n →+ A (n + 1)
  injective_f : Function.Injective (f 0)
  exact_f_g n : Function.Exact (f n) (g n)
  exact_g_delta n : Function.Exact (g n) (δ n)
  exact_delta_f n : Function.Exact (δ n) (f _)
```

## `LongExactSeq.Hom`

> A morphism of long exact sequences L → L': additive maps on all terms, commuting with the
> maps f, g and the connecting maps δ.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 25)**

```lean
structure LongExactSeq.Hom (L L' : LongExactSeq) (a : ∀ n, L.A n →+ L'.A n) (b : ∀ n,
  L.B n →+ L'.B n) (c : ∀ n, L.C n →+ L'.C n) where
  comm_f n x : b n (L.f n x) = L'.f n (a n x)
  comm_g n x : c n (L.g n x) = L'.g n (b n x)
  comm_delta n x : a _ (L.δ n x) = L'.δ n (c n x)
```

## `LongExactSeq.rotate`

> The sequence L moved by one place, 0 → 0 → A⁰ → B⁰ → C⁰ → ⋯: its terms in degree n are
> C^(n-1), Aⁿ, Bⁿ, with C^(-1) = 0.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 33)**

```lean
abbrev LongExactSeq.rotate (L : LongExactSeq) := @mk (·.casesOn (.of PUnit) L.C) _ _
  (·.casesOn 0 L.δ) _ _ (by tauto) (·.casesOn (by simp [Function.Exact, ← L.injective_f.eq_iff,
  eq_comm]) L.exact_delta_f) L.exact_f_g L.exact_g_delta
```

## `LongExactSeq.Hom.rotate`

**Lemma**

For any parameter $L$, $L'$, $a$, $b$, $c$, parameter of type $\mathord{\text{Hom}}\left(L, L', a, b, c\right)$ $h$, $\mathord{\text{L.rotate.Hom}}\left(\mathord{\text{L'.rotate}}, \left(\mathord{\cdot}.\mathord{\text{casesOn}}\left(0, c\right)\right), a, b\right)$ holds.

$$
\begin{gathered}
\forall\, L, L', a, b, c,\; h : \mathord{\text{Hom}}\left(L, L', a, b, c\right), \\
\mathord{\text{L.rotate.Hom}}\left(\mathord{\text{L'.rotate}}, \left(\mathord{\cdot}.\mathord{\text{casesOn}}\left(0, c\right)\right), a, b\right)
\end{gathered}
$$

**Lean declaration (line 37)**

```lean
lemma LongExactSeq.Hom.rotate {L L' a b c} (h : Hom L L' a b c) : L.rotate.Hom L'.rotate
  (·.casesOn 0 c) a b
```

## `BijectiveUpTo`

> For maps f_n: A_n → B_n, the first r of the conditions: f₀ injective, f₀ surjective, f₁
> injective, f₁ surjective, and so on.

**Definition of the proposition**

For any parameter $n$, (if $2 \cdot n$ is less than $r$, then $\mathord{\text{Injective}}\left(f\left(n\right)\right)$ holds) and (if $2 \cdot n + 1$ is less than $r$, then $\mathord{\text{Surjective}}\left(f\left(n\right)\right)$ holds).

$$
\begin{gathered}
\forall\, n, \\
\left(2 \cdot n < r \Longrightarrow \mathord{\text{Injective}}\left(f\left(n\right)\right)\right) \land \left(2 \cdot n + 1 < r \Longrightarrow \mathord{\text{Surjective}}\left(f\left(n\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
def BijectiveUpTo := ∀ n, (2 * n < r → Injective (f n)) ∧ (2 * n + 1 < r → Surjective (f n))
```

## `forall_bijective_iff_bijectiveUpTo`

**Lemma**

$\mathord{\text{AllBijective}}\left(f\right)$ holds if and only if (For any parameter $r$, $\mathord{\text{BijectiveUpTo}}\left(f, r\right)$ holds).

$$
\mathord{\text{AllBijective}}\left(f\right) \iff \left(\forall\, r,\quad \mathord{\text{BijectiveUpTo}}\left(f, r\right)\right)
$$

**Lean declaration (line 50)**

```lean
lemma forall_bijective_iff_bijectiveUpTo : AllBijective f ↔ ∀ r, BijectiveUpTo f r
```

## `BijectiveUpTo.congr`

**Lemma**

For any parameter $g$, $a$, $b$, parameter of type $\mathord{\text{AllBijective}}\left(a\right)$ $\mathord{\text{ha}}$, parameter of type $\mathord{\text{AllBijective}}\left(b\right)$ $\mathord{\text{hb}}$, assuming For any parameter $n$, $x$, $b\left(n, f\left(n, x\right)\right)$ equals $g\left(n, a\left(n, x\right)\right)$ (denoted by $w$), $\mathord{\text{BijectiveUpTo}}\left(f, r\right)$ holds if and only if $\mathord{@}\mathord{\text{BijectiveUpTo}}\left(A', B', g, r\right)$ holds.

$$
\begin{gathered}
\forall\, g, a, b,\; \mathord{\text{ha}} : \mathord{\text{AllBijective}}\left(a\right),\; \mathord{\text{hb}} : \mathord{\text{AllBijective}}\left(b\right),\; w : \forall\, n, x,\quad b\left(n, f\left(n, x\right)\right) = g\left(n, a\left(n, x\right)\right), \\
\mathord{\text{BijectiveUpTo}}\left(f, r\right) \iff \mathord{@}\mathord{\text{BijectiveUpTo}}\left(A', B', g, r\right)
\end{gathered}
$$

**Lean declaration (line 53)**

```lean
lemma BijectiveUpTo.congr {g a b} (ha : AllBijective a) (hb : AllBijective b) (w : ∀ n x,
  b n (f n x) = g n (a n x)) : BijectiveUpTo f r ↔ @BijectiveUpTo A' B' g r
```

## `Comparison.bijective_iff_of_comm_sq`

**Lemma**

For any parameter $A$, $B$, $A'$, $B'$, $f$, $f'$, $g$, $g'$, parameter of type $\mathord{\text{Bijective}}\left(g\right)$ $h$, parameter of type $\mathord{\text{Bijective}}\left(g'\right)$ $h'$, assuming For any parameter $x$, $f'\left(g\left(x\right)\right)$ equals $g'\left(f\left(x\right)\right)$ (denoted by $w$), $\mathord{@}\mathord{\text{Bijective}}\left(A, B, f\right)$ holds if and only if $\mathord{@}\mathord{\text{Bijective}}\left(A', B', f'\right)$ holds.

$$
\begin{gathered}
\forall\, A, B, A', B', f, f', g, g',\; w : \forall\, x,\quad f'\left(g\left(x\right)\right) = g'\left(f\left(x\right)\right),\; h : \mathord{\text{Bijective}}\left(g\right),\; h' : \mathord{\text{Bijective}}\left(g'\right), \\
\mathord{@}\mathord{\text{Bijective}}\left(A, B, f\right) \iff \mathord{@}\mathord{\text{Bijective}}\left(A', B', f'\right)
\end{gathered}
$$

**Lean declaration (line 58)**

```lean
lemma Comparison.bijective_iff_of_comm_sq {A B A' B' f f' g g'} (w : ∀ x, f' (g x) = g' (f x)) (h :
  Bijective g) (h' : Bijective g') : @Bijective A B f ↔ @Bijective A' B' f'
```

## `LongExactSeq.exact_of_shortComplex_exact`

**Lemma**

For any parameter $S$, if $\mathord{@}\mathord{\text{ShortComplex.Exact}}\left(\mathord{\text{Ab}}, \mathord{\text{\_}}, \mathord{\text{\_}}, S\right)$ holds, then $\mathord{\text{Exact}}\left(\mathord{\text{S.f}}, \mathord{\text{S.g}}\right)$ holds.

$$
\begin{gathered}
\forall\, S, \\
\mathord{@}\mathord{\text{ShortComplex.Exact}}\left(\mathord{\text{Ab}}, \mathord{\text{\_}}, \mathord{\text{\_}}, S\right)\;\Longrightarrow \\
\mathord{\text{Exact}}\left(\mathord{\text{S.f}}, \mathord{\text{S.g}}\right)
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
lemma LongExactSeq.exact_of_shortComplex_exact {S} : @ShortComplex.Exact Ab _ _ S → Exact S.f S.g
```

## `LongExactSeq.contravariant`

> For 0 → S₁ → S₂ → S₃ → 0 short exact, the long exact sequence Ext^n(S₃,F) → Ext^n(S₂,F) →
> Ext^n(S₁,F) → Ext^{n+1}(S₃,F) of Z-modules.

This declaration is shown in the original Lean. Unsupported term '.

**Lean declaration (line 67)**

```lean
noncomputable def LongExactSeq.contravariant F :=
  {mk _ _ _ (precomp_mk₀_injective_of_epi F (hg := hS.3)) (exact_of_shortComplex_exact ∘'
  contravariant_sequence_exact₂' hS F) (exact_of_shortComplex_exact <|
  contravariant_sequence_exact₁' hS F · _ (by lia)) fun _ ↦ exact_of_shortComplex_exact
  (contravariant_sequence_exact₃' ..) with f := H.map F _, g := H.map F _}
```

## `LongExactSeq.covariant`

> For 0 → S₁ → S₂ → S₃ → 0 short exact, the long exact sequence Ext^n(N,S₁) → Ext^n(N,S₂) →
> Ext^n(N,S₃) → Ext^{n+1}(N,S₁) of Z-modules.

This declaration is shown in the original Lean. Unsupported term '.

**Lean declaration (line 75)**

```lean
noncomputable def LongExactSeq.covariant N := mk _ _ _ (postcomp_mk₀_injective_of_mono N (hf :=
  hS.2)) (exact_of_shortComplex_exact ∘' covariant_sequence_exact₂' N hS)
  (exact_of_shortComplex_exact <| covariant_sequence_exact₃' _ hS · _ rfl) fun _ ↦
  exact_of_shortComplex_exact (covariant_sequence_exact₁' ..)
```

## `LongExactSeq.Hom.bijective_succ_family`

**Lemma**

For any type $\iota$, parameter of type $\forall\, \mathord{\text{\_}} : \iota,\quad \mathord{\text{\_}}$ $L'$, $a$, $b$, $c$, parameter of type $\forall\, i,\quad \mathord{\text{Hom}}\left(L, L'\left(i\right), a\left(i\right), b\left(i\right), c\left(i\right)\right)$ $k$, parameter of type $\mathord{\text{Bijective}}\left(\left(\mathord{\text{swap}}\left(\left(b\left(\mathord{\cdot}, n, \mathord{\cdot}\right)\right)\right)\right)\right)$ $\mathord{\text{hb}}$, parameter of type $\mathord{\text{Bijective}}\left(\left(\mathord{\text{swap}}\left(\left(c\left(\mathord{\cdot}, n, \mathord{\cdot}\right)\right)\right)\right)\right)$ $\mathord{\text{hc}}$, parameter of type $\mathord{\text{Surjective}}\left(\mathord{\text{L.δ}}\left(n\right)\right)$ $h$, parameter of type $\forall\, i,\quad \mathord{\text{Surjective}}\left(L'\left(i\right).\delta\left(n\right)\right)$ $h'$, $\mathord{\text{Bijective}}\left(\left(\mathord{\text{swap}}\left(\left(a\left(\mathord{\cdot}, \mathord{\text{n.succ}}, \mathord{\cdot}\right)\right)\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \iota : \mathord{\text{Type*}},\; L', a, b, c : \forall\, \mathord{\text{\_}} : \iota,\quad \mathord{\text{\_}},\; k : \forall\, i,\quad \mathord{\text{Hom}}\left(L, L'\left(i\right), a\left(i\right), b\left(i\right), c\left(i\right)\right),\; \mathord{\text{hb}} : \mathord{\text{Bijective}}\left(\left(\mathord{\text{swap}}\left(\left(b\left(\mathord{\cdot}, n, \mathord{\cdot}\right)\right)\right)\right)\right),\; \mathord{\text{hc}} : \mathord{\text{Bijective}}\left(\left(\mathord{\text{swap}}\left(\left(c\left(\mathord{\cdot}, n, \mathord{\cdot}\right)\right)\right)\right)\right),\; h : \mathord{\text{Surjective}}\left(\mathord{\text{L.δ}}\left(n\right)\right),\; h' : \forall\, i,\quad \mathord{\text{Surjective}}\left(L'\left(i\right).\delta\left(n\right)\right), \\
\mathord{\text{Bijective}}\left(\left(\mathord{\text{swap}}\left(\left(a\left(\mathord{\cdot}, \mathord{\text{n.succ}}, \mathord{\cdot}\right)\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 80)**

```lean
lemma LongExactSeq.Hom.bijective_succ_family {ι : Type*} {L' a b c : ∀ _ : ι, _} (k : ∀ i,
  Hom L (L' i) (a i) (b i) (c i)) (hb : Bijective (swap (b · n ·))) (hc :
  Bijective (swap (c · n ·))) (h : Surjective (L.δ n)) (h' : ∀ i, Surjective ((L' i).δ n)) :
  Bijective (swap (a · n.succ ·))
```

## `LongExactSeq.Hom.eq_zero_of_delta_eq_zero`

**Lemma**

For any parameter of type $\mathord{\text{Hom}}\left(L, \mathord{\text{\_}}, a, b, c\right)$ $h$, parameter of type $\mathord{\text{Surjective}}\left(a\left(n\right)\right)$ $\mathord{\text{ha}}$, parameter of type $\mathord{\text{Injective}}\left(b\left(n\right)\right)$ $\mathord{\text{hb}}$, parameter $x$, if $c\left(n, x\right)$ equals $0$ and $\mathord{\text{L.δ}}\left(n, x\right)$ equals $0$, then $x$ equals $0$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{Hom}}\left(L, \mathord{\text{\_}}, a, b, c\right),\; \mathord{\text{ha}} : \mathord{\text{Surjective}}\left(a\left(n\right)\right),\; \mathord{\text{hb}} : \mathord{\text{Injective}}\left(b\left(n\right)\right),\; x, \\
c\left(n, x\right) = 0\;\Longrightarrow \\
\mathord{\text{L.δ}}\left(n, x\right) = 0\;\Longrightarrow \\
x = 0
\end{gathered}
$$

**Lean declaration (line 87)**

```lean
lemma LongExactSeq.Hom.eq_zero_of_delta_eq_zero (h : Hom L _ a b c) (ha : Surjective (a n)) (hb :
  Injective (b n)) x : c n x = 0 → L.δ n x = 0 →
  x = 0
```

## `LongExactSeq.Hom.exists_preimage_mod_f`

**Lemma**

For any parameter of type $\mathord{\text{Hom}}\left(L, \mathord{\text{\_}}, a, b, c\right)$ $h$, parameter of type $\mathord{\text{Injective}}\left(a\left(\mathord{\text{n.succ}}\right)\right)$ $i$, parameter $y$, $x$, assuming $c\left(n, x\right)$ equals $\mathord{\text{L'.g}}\left(n, y\right)$ (denoted by $e$), There exists parameter $z$ such that (There exists parameter $w$ such that $y$ equals $b\left(n, z\right) + \mathord{\text{L'.f}}\left(n, w\right)$) and $\mathord{\text{L.g}}\left(n, z\right)$ equals $x$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{Hom}}\left(L, \mathord{\text{\_}}, a, b, c\right),\; i : \mathord{\text{Injective}}\left(a\left(\mathord{\text{n.succ}}\right)\right),\; y, x,\; e : c\left(n, x\right) = \mathord{\text{L'.g}}\left(n, y\right), \\
\exists\, z,\quad \left(\exists\, w,\quad y = b\left(n, z\right) + \mathord{\text{L'.f}}\left(n, w\right)\right) \land \mathord{\text{L.g}}\left(n, z\right) = x
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
lemma LongExactSeq.Hom.exists_preimage_mod_f (h : Hom L _ a b c) (i : Injective (a n.succ)) y x (e :
  c n x = L'.g n y) : ∃ z, (∃ w, y = b n z + L'.f n w) ∧ L.g n z = x
```

## `LongExactSeq.Hom.exists_preimage`

**Lemma**

For any parameter of type $\mathord{\text{Hom}}\left(L, \mathord{\text{\_}}, a, b, c\right)$ $h$, parameter of type $\mathord{\text{Surjective}}\left(a\left(n\right)\right)$ $\mathord{\text{ha}}$, parameter of type $\mathord{\text{Injective}}\left(a\left(\mathord{\text{n.succ}}\right)\right)$ $i$, parameter $y$, $x$, assuming $c\left(n, x\right)$ equals $\mathord{\text{L'.g}}\left(n, y\right)$ (denoted by $e$), There exists parameter $z$ such that $b\left(n, z\right)$ equals $y$ and $\mathord{\text{L.g}}\left(n, z\right)$ equals $x$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{Hom}}\left(L, \mathord{\text{\_}}, a, b, c\right),\; \mathord{\text{ha}} : \mathord{\text{Surjective}}\left(a\left(n\right)\right),\; i : \mathord{\text{Injective}}\left(a\left(\mathord{\text{n.succ}}\right)\right),\; y, x,\; e : c\left(n, x\right) = \mathord{\text{L'.g}}\left(n, y\right), \\
\exists\, z,\quad b\left(n, z\right) = y \land \mathord{\text{L.g}}\left(n, z\right) = x
\end{gathered}
$$

**Lean declaration (line 96)**

```lean
lemma LongExactSeq.Hom.exists_preimage (h : Hom L _ a b c) (ha : Surjective (a n)) (i :
  Injective (a n.succ)) y x (e : c n x = L'.g n y) : ∃ z, b n z = y ∧ L.g n z =
  x
```

## `LongExactSeq.Hom.four_lemma`

> Four lemma for a morphism (a, b, c) of long exact sequences 0 → A⁰ → B⁰ → C⁰ → A¹ → ⋯: if b
> satisfies the first r conditions of `BijectiveUpTo` and c the first r − 1, then a
> satisfies the first r.

**Lemma**

For any parameter of type $\mathord{\text{BijectiveUpTo}}\left(\left(b\left(\mathord{\cdot}\right)\right), r\right)$ $\mathord{\text{hb}}$, parameter of type $\mathord{\text{BijectiveUpTo}}\left(\left(c\left(\mathord{\cdot}\right)\right), r - 1\right)$ $\mathord{\text{hc}}$, $\mathord{\text{BijectiveUpTo}}\left(\left(a\left(\mathord{\cdot}\right)\right), r\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hb}} : \mathord{\text{BijectiveUpTo}}\left(\left(b\left(\mathord{\cdot}\right)\right), r\right),\; \mathord{\text{hc}} : \mathord{\text{BijectiveUpTo}}\left(\left(c\left(\mathord{\cdot}\right)\right), r - 1\right), \\
\mathord{\text{BijectiveUpTo}}\left(\left(a\left(\mathord{\cdot}\right)\right), r\right)
\end{gathered}
$$

**Lean declaration (line 105)**

```lean
lemma LongExactSeq.Hom.four_lemma (hb : BijectiveUpTo (b ·) r) (hc : BijectiveUpTo (c ·) (r - 1)) :
  BijectiveUpTo (a ·) r
```

## `LongExactSeq.Hom.five_lemma`

**Lemma**

For any parameter of type $\mathord{\text{Hom}}\left(L, \mathord{\text{\_}}, a, b, c\right)$ $h$, parameter of type $\mathord{\text{AllBijective}}\left(\left(c\left(\mathord{\cdot}\right)\right)\right)$ $k$, $\mathord{\text{AllBijective}}\left(\left(b\left(\mathord{\cdot}\right)\right)\right)$ holds if and only if $\mathord{\text{AllBijective}}\left(\left(a\left(\mathord{\cdot}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{Hom}}\left(L, \mathord{\text{\_}}, a, b, c\right),\; k : \mathord{\text{AllBijective}}\left(\left(c\left(\mathord{\cdot}\right)\right)\right), \\
\mathord{\text{AllBijective}}\left(\left(b\left(\mathord{\cdot}\right)\right)\right) \iff \mathord{\text{AllBijective}}\left(\left(a\left(\mathord{\cdot}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 111)**

```lean
lemma LongExactSeq.Hom.five_lemma (h : Hom L _ a b c) (k : AllBijective (c ·)) :
    AllBijective (b ·) ↔ AllBijective (a ·)
```

## `LongExactSeq.f_injective_of_g_surjective`

> In a long exact sequence 0 → A⁰ → B⁰ → C⁰ → A¹ → ⋯, if B^m → C^m is surjective for all m <
> n, then A^n → B^n is injective.

**Lemma**

For any parameter of type $\mathord{\text{LongExactSeq}}$ $L$, if (For any parameter $m$, if $m$ is less than $n$, then $\mathord{\text{Surjective}}\left(\mathord{\text{L.g}}\left(m\right)\right)$ holds), then $\mathord{\text{Injective}}\left(\mathord{\text{L.f}}\left(n\right)\right)$ holds.

$$
\begin{gathered}
\forall\, L : \mathord{\text{LongExactSeq}}, \\
\left(\forall\, m,\quad m < n \Longrightarrow \mathord{\text{Surjective}}\left(\mathord{\text{L.g}}\left(m\right)\right)\right)\;\Longrightarrow \\
\mathord{\text{Injective}}\left(\mathord{\text{L.f}}\left(n\right)\right)
\end{gathered}
$$

**Lean declaration (line 123)**

```lean
lemma LongExactSeq.f_injective_of_g_surjective (L : LongExactSeq) : (∀ m < n, Surjective (L.g m)) →
  Injective (L.f n)
```

## `Comparison.pull_hom_contravariant`

**Lemma**

For any parameter $c$, parameter of type $\mathord{\text{\_}} \longrightarrow \mathord{\text{S.map}}\left(\mathord{\text{restrictAlong}}\left(\mathord{\text{«φ»}}\left(c\right)\right)\right)$ $\tau$, $\mathord{\text{contravariant}}\left(\mathord{\text{hS}}, F\right).\mathord{\text{Hom}}\left(\mathord{\text{contravariant}}\left(\mathord{\text{hS'}}, F'\right), \mathord{\text{c.pull}}\left(\mathord{\text{τ.3}}\right), \mathord{\text{c.pull}}\left(\mathord{\text{τ.2}}\right), \mathord{\text{c.pull}}\left(\mathord{\text{τ.1}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, c,\; \tau : \mathord{\text{\_}} \longrightarrow \mathord{\text{S.map}}\left(\mathord{\text{restrictAlong}}\left(\mathord{\text{«φ»}}\left(c\right)\right)\right), \\
\mathord{\text{contravariant}}\left(\mathord{\text{hS}}, F\right).\mathord{\text{Hom}}\left(\mathord{\text{contravariant}}\left(\mathord{\text{hS'}}, F'\right), \mathord{\text{c.pull}}\left(\mathord{\text{τ.3}}\right), \mathord{\text{c.pull}}\left(\mathord{\text{τ.2}}\right), \mathord{\text{c.pull}}\left(\mathord{\text{τ.1}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 127)**

```lean
lemma Comparison.pull_hom_contravariant c (τ : _ ⟶ S.map (restrictAlong («φ» c))) :
  (contravariant hS F).Hom (contravariant hS' F') (c.pull τ.3) (c.pull τ.2) (c.pull τ.1)
```

## `Comparison.pull_hom_covariant`

**Lemma**

For any parameter $\varphi$, parameter of type $\mathord{\text{S.map}}\left(\mathord{\text{restrictAlong}}\left(\varphi\right)\right) \longrightarrow \mathord{\text{\_}}$ $\tau$, parameter $\alpha$, $\mathord{\text{Hom}}\left(\mathord{\text{covariant}}\left(\mathord{\text{hS}}, N\right), \mathord{\text{covariant}}\left(\mathord{\text{hS'}}, N'\right), \mathord{\text{pull}}\left(\left\langle \varphi, \mathord{\text{τ.1}} \right\rangle, \alpha\right), \mathord{\text{pull}}\left(\left\langle \varphi, \mathord{\text{τ.2}} \right\rangle, \alpha\right), \mathord{\text{pull}}\left(\left\langle \varphi, \mathord{\text{τ.3}} \right\rangle, \alpha\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \varphi,\; \tau : \mathord{\text{S.map}}\left(\mathord{\text{restrictAlong}}\left(\varphi\right)\right) \longrightarrow \mathord{\text{\_}},\; \alpha, \\
\mathord{\text{Hom}}\left(\mathord{\text{covariant}}\left(\mathord{\text{hS}}, N\right), \mathord{\text{covariant}}\left(\mathord{\text{hS'}}, N'\right), \mathord{\text{pull}}\left(\left\langle \varphi, \mathord{\text{τ.1}} \right\rangle, \alpha\right), \mathord{\text{pull}}\left(\left\langle \varphi, \mathord{\text{τ.2}} \right\rangle, \alpha\right), \mathord{\text{pull}}\left(\left\langle \varphi, \mathord{\text{τ.3}} \right\rangle, \alpha\right)\right)
\end{gathered}
$$

**Lean declaration (line 131)**

```lean
lemma Comparison.pull_hom_covariant {φ} (τ : S.map (restrictAlong φ) ⟶ _) α : Hom (covariant hS N)
  (covariant hS' N') (pull ⟨φ, τ.1⟩ α) (pull ⟨φ, τ.2⟩ α) (pull ⟨φ, τ.3⟩ α)
```

## `isCohomEquiv_iff_subsingleton`

**Lemma**

For any parameter of type $\mathord{\text{S.ShortExact}}$ $\mathord{\text{hS}}$, $\mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{S.f}}\right)$ holds if and only if (For any parameter $n$, $\mathord{\text{Subsingleton}}\left(H\left(\mathord{\text{S.X₃}}, F, n\right)\right)$ holds).

$$
\begin{gathered}
\forall\, \mathord{\text{hS}} : \mathord{\text{S.ShortExact}}, \\
\mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{S.f}}\right) \iff \left(\forall\, n,\quad \mathord{\text{Subsingleton}}\left(H\left(\mathord{\text{S.X₃}}, F, n\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 135)**

```lean
lemma isCohomEquiv_iff_subsingleton (hS : S.ShortExact) : IsCohomEquiv F S.f ↔ ∀ n, Subsingleton
  (H S.X₃ F n)
```

## `isCohomEquiv_quotient_of_acyclic`

> For a short exact sequence 0 → X₁ → X₂ → X₃ → 0 of functors with Extⁿ(X₁,F) = 0 for all n,
> the pull-back Extⁿ(X₃,F) → Extⁿ(X₂,F) is bijective for all n.

**Lemma**

For any parameter of type $\mathord{\text{S.ShortExact}}$ $\mathord{\text{hS}}$, assuming For any parameter $n$, parameter of type $H\left(\mathord{\text{S.X₁}}, F, n\right)$ $x$, $x$ equals $0$ (denoted by $h$), $\mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{S.g}}\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hS}} : \mathord{\text{S.ShortExact}},\; h : \forall\, n,\;x : H\left(\mathord{\text{S.X₁}}, F, n\right),\quad x = 0, \\
\mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{S.g}}\right)
\end{gathered}
$$

**Lean declaration (line 142)**

```lean
lemma isCohomEquiv_quotient_of_acyclic (hS : S.ShortExact) (h : ∀ n (x : H S.X₁ F n), x = 0) :
    IsCohomEquiv F S.g
```

## `IsClosedClass`

> The class P contains the zero functors and, for 0 → X₁ → X₂ → X₃ → 0 exact with X₁ in P,
> contains X₂ exactly when it contains X₃.

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 152)**

```lean
def IsClosedClass (P : D ⥤ Ab.{1} → _) := (∀ N, 𝟙 N = 0 → P N) ∧ ∀ S, ShortExact S → P S.X₁ →
  (P S.X₂ ↔ P S.X₃)
```

## `IsClosedClass.iff_of_isIso`

**Lemma**

For any parameter of type $\mathord{\text{IsClosedClass}}\left(P\right)$ $\mathord{\text{hP}}$, parameter of type $D \mathbin{\text{⥤}} \mathord{\text{\_}}$ $M$, $N$, parameter of type $M \longrightarrow N$ $g$, assuming an instance of $\mathord{\text{IsIso}}\left(g\right)$ is available, $P\left(M\right)$ holds if and only if $P\left(N\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hP}} : \mathord{\text{IsClosedClass}}\left(P\right),\; M, N : D \mathbin{\text{⥤}} \mathord{\text{\_}},\; g : M \longrightarrow N,\; \left[\mathord{\text{IsIso}}\left(g\right)\right], \\
P\left(M\right) \iff P\left(N\right)
\end{gathered}
$$

**Lean declaration (line 155)**

```lean
lemma IsClosedClass.iff_of_isIso (hP : IsClosedClass P) {M N : D ⥤ _} (g : M ⟶ N) [IsIso g] : P M ↔
  P N
```

## `H.subsingleton_of_id_eq_zero`

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 158)**

```lean
lemma H.subsingleton_of_id_eq_zero {N} (e : 𝟙 N = 0) F n : Subsingleton (@H C _ N F n) :=
  ⟨(·.mk₀_id_comp ▸ ·.mk₀_id_comp ▸ by aesop)⟩
```

## `StepwiseFourLemma`

> Stepwise four lemma for f: along any short exact 0 → X₁ → X₂ → X₃ → 0, the first r
> conditions of `BijectiveUpTo` at X₂ and the first r − 1 at X₁ give the first r at X₃.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 163)**

```lean
structure StepwiseFourLemma where
  step {X r} : ShortExact X → BijectiveUpTo (f X.X₂) r → BijectiveUpTo (f X.X₁) (r - 1) →
    BijectiveUpTo (f X.X₃) r
```

## `Devissage`

> Five- and four-lemma properties of maps f_{N,n}: bijectivity in all degrees satisfies
> `IsClosedClass`; for 0 → X₁ → X₂ → X₃ → 0 exact, r conditions `BijectiveUpTo` on X₂, r −
> 1 on X₁ give r on X₃.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 170)**

```lean
structure Devissage extends StepwiseFourLemma f where isClosedClass : IsClosedClass (AllBijective <|
  f ·)
```

## `Comparison.devissage`

> For a comparison (φ,β) from F to F', exact functors Φ, Φ' and a natural map η: Φ'N → (ΦN)∘φ,
> the induced maps Ext^n(ΦN,F) → Ext^n(Φ'N,F') have the five- and four-lemma properties
> `Devissage`.

**Lemma**

For any parameter $F$, $F'$, parameter of type $\mathord{@}\mathord{\text{Comparison}}\left(C, C', \mathord{\text{\_}}, \mathord{\text{\_}}, F, F'\right)$ $c$, parameter of type $\left(D \mathbin{\text{⥤}} \mathord{\text{\_}}\right) \mathbin{\text{⥤}} \mathord{\text{\_}}$ $\Phi$, parameter $\mathord{\text{Φ'}}$, parameter of type $\mathord{\text{Φ'}} \longrightarrow \Phi \mathbin{\text{⋙}} \mathord{\text{restrictAlong}}\left(\mathord{\text{c.φ}}\right)$ $\eta$, assuming an instance of $\mathord{\text{IsExactFunctor}}\left(\Phi\right)$ is available and an instance of $\mathord{\text{IsExactFunctor}}\left(\mathord{\text{Φ'}}\right)$ is available, $\mathord{\text{Devissage}}\left(N \mapsto \left(\mathord{\text{c.pull}}\left(\eta\left(N\right), \mathord{\cdot}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, F, F',\; c : \mathord{@}\mathord{\text{Comparison}}\left(C, C', \mathord{\text{\_}}, \mathord{\text{\_}}, F, F'\right),\; \Phi : \left(D \mathbin{\text{⥤}} \mathord{\text{\_}}\right) \mathbin{\text{⥤}} \mathord{\text{\_}},\; \mathord{\text{Φ'}},\; \eta : \mathord{\text{Φ'}} \longrightarrow \Phi \mathbin{\text{⋙}} \mathord{\text{restrictAlong}}\left(\mathord{\text{c.φ}}\right),\; \left[\mathord{\text{IsExactFunctor}}\left(\Phi\right)\right],\; \left[\mathord{\text{IsExactFunctor}}\left(\mathord{\text{Φ'}}\right)\right], \\
\mathord{\text{Devissage}}\left(N \mapsto \left(\mathord{\text{c.pull}}\left(\eta\left(N\right), \mathord{\cdot}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 176)**

```lean
lemma Comparison.devissage {F F'} (c : @Comparison C C' _ _ F F') (Φ : (D ⥤ _) ⥤ _) {Φ'} (η :
  Φ' ⟶ Φ ⋙ restrictAlong c.φ)
  [IsExactFunctor Φ] [IsExactFunctor Φ'] : Devissage fun N ↦ (c.pull (η N) ·)
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{IsIso}}\left(\mathord{\text{proj}}\left(p, 0, 0\right)\right)$.

$$
\mathord{\text{IsIso}}\left(\mathord{\text{proj}}\left(p, 0, 0\right)\right)
$$

**Lean declaration (line 185)**

```lean
instance : IsIso (proj p 0 0)
```

## `cech_descent_step`

> Čech descent. Suppose that, in short exact sequences, r conditions of `BijectiveUpTo` on
> the middle term and r − 1 on the kernel give r on the quotient. Then r on Z[E] and r − 1 on
> all fibre powers of p give r on Z[im p].

**Lemma**

For any parameter of type $\mathord{\text{StepwiseFourLemma}}\left(f\right)$ $\mathord{\text{st}}$, parameter $r$, parameter of type $\mathord{\text{BijectiveUpTo}}\left(f\left(\mathord{\text{freeAb}}\left(E\right)\right), r\right)$ $\mathord{\text{h₀}}$, parameter of type $\forall\, m,\quad \mathord{\text{BijectiveUpTo}}\left(f\left(\mathord{\text{freeAb}}\left(\mathord{\text{cech}}\left(p, m\right)\right)\right), r - 1\right)$ $h$, $\mathord{\text{BijectiveUpTo}}\left(f\left(\mathord{\text{freeAb}}\left(\mathord{\text{range}}\left(p\right).\mathord{\text{toFunctor}}\right)\right), r\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{st}} : \mathord{\text{StepwiseFourLemma}}\left(f\right),\; r,\; \mathord{\text{h₀}} : \mathord{\text{BijectiveUpTo}}\left(f\left(\mathord{\text{freeAb}}\left(E\right)\right), r\right),\; h : \forall\, m,\quad \mathord{\text{BijectiveUpTo}}\left(f\left(\mathord{\text{freeAb}}\left(\mathord{\text{cech}}\left(p, m\right)\right)\right), r - 1\right), \\
\mathord{\text{BijectiveUpTo}}\left(f\left(\mathord{\text{freeAb}}\left(\mathord{\text{range}}\left(p\right).\mathord{\text{toFunctor}}\right)\right), r\right)
\end{gathered}
$$

**Lean declaration (line 191)**

```lean
lemma cech_descent_step (st : StepwiseFourLemma f) {r} (h₀ : BijectiveUpTo (f (freeAb E)) r) (h :
  ∀ m, BijectiveUpTo (f (freeAb (cech p m))) (r - 1)) :
  BijectiveUpTo (f (freeAb (range p).toFunctor)) r
```

## `Devissage.bijective_range_of_cech`

> Čech descent: if the maps f obey the five and four lemmas (`Devissage`) and are
> bijective in all degrees on Z of every fibre power of p: E → Y, E included, then they are so
> on Z[im p].

**Lemma**

For any parameter of type $\mathord{\text{Devissage}}\left(f\right)$ $h$, parameter of type $\forall\, m,\quad \mathord{\text{AllBijective}}\left(f\left(\mathord{\text{freeAb}}\left(\mathord{\text{cech}}\left(p, m\right)\right)\right)\right)$ $H$, $\mathord{\text{AllBijective}}\left(f\left(\mathord{\text{freeAb}}\left(\mathord{\text{range}}\left(p\right).\mathord{\text{toFunctor}}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{Devissage}}\left(f\right),\; H : \forall\, m,\quad \mathord{\text{AllBijective}}\left(f\left(\mathord{\text{freeAb}}\left(\mathord{\text{cech}}\left(p, m\right)\right)\right)\right), \\
\mathord{\text{AllBijective}}\left(f\left(\mathord{\text{freeAb}}\left(\mathord{\text{range}}\left(p\right).\mathord{\text{toFunctor}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 210)**

```lean
lemma Devissage.bijective_range_of_cech (h : Devissage f) (H : ∀ m, AllBijective (f (freeAb (cech p
  m)))) : AllBijective (f (freeAb (range p).toFunctor))
```

## `IsCover`

> p: E → Y is a cover for F: the inclusion of the image of p in Y induces bijections on
> Ext^n(Z[−],F) for all n.

**Definition**

define $\mathord{\text{IsCover}}$ as $\mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{freeAb.map}}\left(\mathord{\text{range}}\left(p\right).\iota\right)\right)$.

$$
\mathord{\text{IsCover}} = \mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{freeAb.map}}\left(\mathord{\text{range}}\left(p\right).\iota\right)\right)
$$

**Lean declaration (line 216)**

```lean
def IsCover := IsCohomEquiv F (freeAb.map (range p).ι)
```

## `IsPointwiseSurjective.isCover`

**Lemma**

For any parameter $F$, parameter of type $\mathord{\text{IsPointwiseSurjective}}\left(p\right)$ $\mathord{\text{hp}}$, $\mathord{\text{IsCover}}\left(F, p\right)$ holds.

$$
\begin{gathered}
\forall\, F,\; \mathord{\text{hp}} : \mathord{\text{IsPointwiseSurjective}}\left(p\right), \\
\mathord{\text{IsCover}}\left(F, p\right)
\end{gathered}
$$

**Lean declaration (line 218)**

```lean
lemma IsPointwiseSurjective.isCover {F} (hp : IsPointwiseSurjective p) :
  IsCover F p
```

## Lean context

```lean
open CategoryTheory Function LongExactSeq Abelian.Ext

variable {A B A' B' : ℕ → Type*} {f : ∀ n, A n → B n} {r C C'} [Category C] [Category C']
  {F N F' n N' L L'} {S : ShortComplex (AbFunctor C)} {S' : ShortComplex (AbFunctor C')} {a b c}
  (hS : S.ShortExact) (hS' : S'.ShortExact) (h : Hom L L' a b c)

variable (f r) in

include h in

set_option backward.isDefEq.respectTransparency false

attribute [local simp] Comparison.pull Surjective H.map H.push LongExactSeq.covariant contravariant

open Subfunctor ShortComplex CartesianMonoidalCategory witnessed abCoker cech Limits

variable {C C' : _} {D} [Category C] [Category C'] [Category D] {Y E : D ⥤ Type 1} (F : _) (p : E ⟶
  Y) {P} {A B : D ⥤ Ab.{1} → ℕ → Type*} (f : ∀ N n, A N n → B N n)

variable {f}
```
