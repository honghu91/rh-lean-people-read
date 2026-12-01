# Mathematical notes on `LocalComponents.lean`

Source file `src/Lib/Adelic/Adeles/LocalComponents.lean`

Declarations identified: 39.
Declarations shown in the original Lean: 7.

See the Lean context at the end for file-level parameters and notation.

> Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus
> (known result; see Lib.Adelic.Adeles.IdeleHilbert90).
> 
> This file: Principal congruence subgroups form a neighbourhood basis of 1 in finite adelic GL_n.
> Local components of finite adelic unitary group; GL_n at split places; restricted product API.

## `exists_congruenceGL_subset`

> For a number field E, every neighbourhood s of 1 in GL_n(𝔸_f) contains a principal
> congruence subgroup: for some integer M ≥ 1, all matrices in GL_n(Ô) congruent to 1 modulo
> MÔ lie in s.

This declaration is shown in the original Lean. Expected ), found ∙.

**Lean declaration (line 17)**

```lean
lemma exists_congruenceGL_subset {s} (h : s ∈ nhds 1) : ∃ M ≠ 0, ∀ g ∈ congruenceGL (Ô E ∙ M.cast)
    (@_root_.id n), g ∈ s := ((((nhds 0).hasBasis_smallSets.comap _).frequently_iff.2 fun _ ↦ .imp
    (by aesop_cat) ∘ mem_nhds_zero_finAdele_iff.1).and_eventually
  (eventually_congruenceGL_subset map_comap_le h)).exists
```

## `map_evalAt_cutGL`

**Lemma**

For any parameter $S$, parameter of type $\mathord{\text{GL}}\left(n, \mathord{\text{\_}}\right)$ $g$, assuming an instance of $\mathord{\text{Decidable}}\left(w \in S\right)$ is available, $\mathord{\text{cutGL}}\left(\mathord{\text{idem\_mul\_self}}\left(S\right), g\right).\mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(w\right)\right)$ equals $\mathord{\text{ite}}\left(w \in S, \mathord{\text{g.map}}\left(\mathord{\text{evalAt}}\left(w\right)\right), 1\right)$.

$$
\begin{gathered}
\forall\, S,\; \left[\mathord{\text{Decidable}}\left(w \in S\right)\right],\; g : \mathord{\text{GL}}\left(n, \mathord{\text{\_}}\right), \\
\mathord{\text{cutGL}}\left(\mathord{\text{idem\_mul\_self}}\left(S\right), g\right).\mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(w\right)\right) = \mathord{\text{ite}}\left(w \in S, \mathord{\text{g.map}}\left(\mathord{\text{evalAt}}\left(w\right)\right), 1\right)
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
lemma map_evalAt_cutGL S [Decidable (w ∈ S)] (g : GL n _) :
    (cutGL (idem_mul_self S) g).map (evalAt w) = ite (w ∈ S) (g.map (evalAt w)) 1
```

## `mem_intGL_Ô`

**Lemma**

For any parameter $g$, $g$ belongs to $\mathord{\text{intGL}}\left(n, \mathord{\text{Ô}}\left(E\right)\right)$ if and only if (For any parameter $w$, $\mathord{\text{g.map}}\left(\mathord{\text{evalAt}}\left(w\right)\right)$ belongs to $\mathord{\text{Kw}}\,\ldots$).

$$
\begin{gathered}
\forall\, g, \\
g \in \mathord{\text{intGL}}\left(n, \mathord{\text{Ô}}\left(E\right)\right) \iff \left(\forall\, w,\quad \mathord{\text{g.map}}\left(\mathord{\text{evalAt}}\left(w\right)\right) \in \mathord{\text{Kw}}\,\ldots\right)
\end{gathered}
$$

**Lean declaration (line 27)**

```lean
lemma mem_intGL_Ô {g} : g ∈ intGL n (Ô E) ↔ ∀ w, g.map (evalAt w) ∈ Kw ..
```

## `isOpen_Kw`

**Lemma**

$\mathord{\text{Kw}}\left(n, w\right).\mathord{\text{IsOpen}}$ holds.

$$
\mathord{\text{Kw}}\left(n, w\right).\mathord{\text{IsOpen}}
$$

**Lean declaration (line 30)**

```lean
lemma isOpen_Kw : (Kw n w).IsOpen
```

## `isCompact_Kw`

**Lemma**

$\mathord{\text{IsCompact}}\left(\mathord{\text{SetLike.coe}}\left(\mathord{\text{Kw}}\left(n, w\right)\right)\right)$ holds.

$$
\mathord{\text{IsCompact}}\left(\mathord{\text{SetLike.coe}}\left(\mathord{\text{Kw}}\left(n, w\right)\right)\right)
$$

**Lean declaration (line 32)**

```lean
lemma isCompact_Kw : IsCompact (SetLike.coe (Kw n w))
```

## `Set.conjClosure`

> The set S ∪ S̄ of the finite places in S and their complex conjugates.

This declaration is shown in the original Lean. Unsupported symbol '.

**Lean declaration (line 38)**

```lean
abbrev Set.conjClosure := S ∪ star ⁻¹' S
```

## `Set.Finite.cj`

**Lemma**

For any parameter of type $\mathord{\text{S.Finite}}$ $h$, $\mathord{\text{S.conjClosure.Finite}}$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{S.Finite}}, \\
\mathord{\text{S.conjClosure.Finite}}
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
lemma Set.Finite.cj (h : S.Finite) : S.conjClosure.Finite
```

## `Set.IsConjDisjoint`

> The set S of finite places is disjoint from its complex conjugate: its places are not
> self-conjugate, and it holds at most one place of each conjugate pair.

This declaration is shown in the original Lean. Expected ), found '.

**Lean declaration (line 44)**

```lean
abbrev Set.IsConjDisjoint := Disjoint S (star ⁻¹' S)
```

## `Gf.continuous_atPlace`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{atPlace}}\left(\left(n := n\right), w\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{atPlace}}\left(\left(n := n\right), w\right)\right)
$$

**Lean declaration (line 46)**

```lean
@[fun_prop] lemma Gf.continuous_atPlace :
  Continuous (atPlace (n := n) w)
```

## `Gf.ext`

**Lemma**

if (For any parameter $w$, $\mathord{\text{g.atPlace}}\left(w\right)$ equals $\mathord{\text{k.atPlace}}\left(w\right)$), then $g$ equals $k$.

$$
\begin{gathered}
\left(\forall\, w,\quad \mathord{\text{g.atPlace}}\left(w\right) = \mathord{\text{k.atPlace}}\left(w\right)\right)\;\Longrightarrow \\
g = k
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
@[ext] lemma Gf.ext : (∀ w, g.atPlace w = k.atPlace w) → g = k
```

## `Gf.atPlace_star`

**Lemma**

For any parameter $u$, parameter of type $\mathord{\text{FinPlace}}\left(E\right)$ $w$, assuming $\mathord{\text{star}}\left(u\right)$ equals $w$ (denoted by $h$), $\mathord{\text{g.atPlace}}\left(w\right)$ equals $\mathord{\text{g.atPlace}}\left(u\right)^{-1}.1.\mathord{\text{map}}\left(\mathord{\text{conjLoc}}\left(h\right), \mathord{\text{ᵀ}}\right)$.

$$
\begin{gathered}
\forall\, u,\; w : \mathord{\text{FinPlace}}\left(E\right),\; h : \mathord{\text{star}}\left(u\right) = w, \\
\mathord{\text{g.atPlace}}\left(w\right) = \mathord{\text{g.atPlace}}\left(u\right)^{-1}.1.\mathord{\text{map}}\left(\mathord{\text{conjLoc}}\left(h\right), \mathord{\text{ᵀ}}\right)
\end{gathered}
$$

**Lean declaration (line 51)**

```lean
lemma Gf.atPlace_star {u} {w : FinPlace E} (h : star u = w) : g.atPlace w = ((g.atPlace u)⁻¹.1.map
  (conjLoc h))ᵀ
```

## `Gf.eventually_atPlace_mem_Kw`

**Lemma**

For any parameter $\mathord{\text{ᶠ}}$, $w$, $\mathord{\text{in}}$, $\mathord{\text{cofinite}}$, $\mathord{\text{g.atPlace}}\left(w\right)$ belongs to $\mathord{\text{Kw}}\,\ldots$.

$$
\begin{gathered}
\forall\, \mathord{\text{ᶠ}}, w, \mathord{\text{in}}, \mathord{\text{cofinite}}, \\
\mathord{\text{g.atPlace}}\left(w\right) \in \mathord{\text{Kw}}\,\ldots
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
lemma Gf.eventually_atPlace_mem_Kw : ∀ᶠ w in cofinite, g.atPlace w ∈ Kw ..
```

## `mem_Kf_iff`

**Lemma**

$g$ belongs to $\mathord{\text{Kf}}\,\ldots$ if and only if (For any parameter $w$, $\mathord{\text{g.atPlace}}\left(w\right)$ belongs to $\mathord{\text{Kw}}\,\ldots$).

$$
g \in \mathord{\text{Kf}}\,\ldots \iff \left(\forall\, w,\quad \mathord{\text{g.atPlace}}\left(w\right) \in \mathord{\text{Kw}}\,\ldots\right)
$$

**Lean declaration (line 57)**

```lean
lemma mem_Kf_iff : g ∈ Kf .. ↔ ∀ w, g.atPlace w ∈ Kw ..
```

## `Gf.atPlace_star_mem_iff`

**Lemma**

$\mathord{\text{g.atPlace}}\left(\mathord{\text{star}}\left(w'\right)\right)$ belongs to $\mathord{\text{Kw}}\,\ldots$ if and only if $\mathord{\text{g.atPlace}}\left(w'\right)$ belongs to $\mathord{\text{Kw}}\,\ldots$.

$$
\mathord{\text{g.atPlace}}\left(\mathord{\text{star}}\left(w'\right)\right) \in \mathord{\text{Kw}}\,\ldots \iff \mathord{\text{g.atPlace}}\left(w'\right) \in \mathord{\text{Kw}}\,\ldots
$$

**Lean declaration (line 61)**

```lean
@[simp] lemma Gf.atPlace_star_mem_iff : g.atPlace (star w') ∈ Kw .. ↔ g.atPlace w' ∈ Kw ..
```

## `Gf.mem_supportedOn`

**Lemma**

$g$ belongs to $\mathord{\text{supportedOn}}\left(n, S\right)$ if and only if (For any parameter $w$, if $w$ does not belong to $S$ and $\mathord{\text{star}}\left(w\right)$ does not belong to $S$, then $\mathord{\text{g.atPlace}}\left(w\right)$ equals $1$).

$$
g \in \mathord{\text{supportedOn}}\left(n, S\right) \iff \left(\forall\, w,\quad w \notin S \Longrightarrow \mathord{\text{star}}\left(w\right) \notin S \Longrightarrow \mathord{\text{g.atPlace}}\left(w\right) = 1\right)
$$

**Lean declaration (line 64)**

```lean
@[simp low] lemma Gf.mem_supportedOn : g ∈ supportedOn n S ↔ ∀ w ∉ S, star w ∉ S →
  g.atPlace w = 1
```

## `Gf.mem_trivialOn`

**Lemma**

$g$ belongs to $\mathord{\text{trivialOn}}\left(n, S\right)$ if and only if (For any parameter $w$, if $w$ belongs to $S$, then $\mathord{\text{g.atPlace}}\left(w\right)$ equals $1$).

$$
g \in \mathord{\text{trivialOn}}\left(n, S\right) \iff \left(\forall\, w,\quad w \in S \Longrightarrow \mathord{\text{g.atPlace}}\left(w\right) = 1\right)
$$

**Lean declaration (line 67)**

```lean
@[simp low] lemma Gf.mem_trivialOn : g ∈ trivialOn n S ↔ ∀ w ∈ S, g.atPlace w = 1
```

## `Gf.atPlace_star_eq_one_iff`

**Lemma**

$\mathord{\text{g.atPlace}}\left(\mathord{\text{star}}\left(w'\right)\right)$ equals $1$ if and only if $\mathord{\text{g.atPlace}}\left(w'\right)$ equals $1$.

$$
\mathord{\text{g.atPlace}}\left(\mathord{\text{star}}\left(w'\right)\right) = 1 \iff \mathord{\text{g.atPlace}}\left(w'\right) = 1
$$

**Lean declaration (line 69)**

```lean
lemma Gf.atPlace_star_eq_one_iff : g.atPlace (star w') = 1 ↔ g.atPlace w' = 1
```

## `Gf.supportedOn_mono`

**Lemma**

For any parameter $T$, if $S$ is contained in $T$, then $\mathord{\text{supportedOn}}\left(n, S\right)$ is less than or equal to $\mathord{\text{supportedOn}}\left(n, T\right)$.

$$
\begin{gathered}
\forall\, T, \\
S \subseteq T\;\Longrightarrow \\
\mathord{\text{supportedOn}}\left(n, S\right) \le \mathord{\text{supportedOn}}\left(n, T\right)
\end{gathered}
$$

**Lean declaration (line 75)**

```lean
lemma Gf.supportedOn_mono {T} : S ⊆ T → supportedOn n S ≤ supportedOn n T
```

## `Gf.atPlace_eq_one_or`

**Lemma**

if $g$ belongs to $\mathord{\text{supportedOn}}\left(n, S\right)$ and $k$ belongs to $\mathord{\text{trivialOn}}\left(n, S\right)$, then For any parameter $u$, $\mathord{\text{g.atPlace}}\left(u\right)$ equals $1$ or $\mathord{\text{k.atPlace}}\left(u\right)$ equals $1$.

$$
\begin{gathered}
g \in \mathord{\text{supportedOn}}\left(n, S\right)\;\Longrightarrow \\
k \in \mathord{\text{trivialOn}}\left(n, S\right)\;\Longrightarrow \\
\forall\, u, \\
\mathord{\text{g.atPlace}}\left(u\right) = 1 \lor \mathord{\text{k.atPlace}}\left(u\right) = 1
\end{gathered}
$$

**Lean declaration (line 77)**

```lean
lemma Gf.atPlace_eq_one_or : g ∈ supportedOn n S → k ∈ trivialOn n S → ∀ u, g.atPlace u = 1 ∨
  k.atPlace u = 1
```

## `Gf.supportedOn_compl`

**Lemma**

$\mathord{\text{supportedOn}}\left(n, \mathord{\text{S.conjClosureᶜ}}\right)$ equals $\mathord{\text{trivialOn}}\left(n, S\right)$.

$$
\mathord{\text{supportedOn}}\left(n, \mathord{\text{S.conjClosureᶜ}}\right) = \mathord{\text{trivialOn}}\left(n, S\right)
$$

**Lean declaration (line 80)**

```lean
lemma Gf.supportedOn_compl : supportedOn n S.conjClosureᶜ = trivialOn n S
```

## `Gf.commute_supportedOn_trivialOn`

**Lemma**

assuming $g$ belongs to $\mathord{\text{supportedOn}}\left(n, S\right)$ (denoted by $\mathord{\text{hg}}$) and $k$ belongs to $\mathord{\text{trivialOn}}\left(n, S\right)$ (denoted by $\mathord{\text{hk}}$), $\mathord{\text{Commute}}\left(g, k\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hg}} : g \in \mathord{\text{supportedOn}}\left(n, S\right),\; \mathord{\text{hk}} : k \in \mathord{\text{trivialOn}}\left(n, S\right), \\
\mathord{\text{Commute}}\left(g, k\right)
\end{gathered}
$$

**Lean declaration (line 82)**

```lean
lemma Gf.commute_supportedOn_trivialOn (hg : g ∈ supportedOn n S) (hk : k ∈ trivialOn n S) :
  Commute g k
```

## `Gf.eq_of_supportedOn`

**Lemma**

if $g$ belongs to $\mathord{\text{supportedOn}}\left(n, S\right)$ and $k$ belongs to $\mathord{\text{supportedOn}}\left(n, S\right)$ and (For any parameter $w$, if $w$ belongs to $S$, then $\mathord{\text{g.atPlace}}\left(w\right)$ equals $\mathord{\text{k.atPlace}}\left(w\right)$), then $g$ equals $k$.

$$
\begin{gathered}
g \in \mathord{\text{supportedOn}}\left(n, S\right)\;\Longrightarrow \\
k \in \mathord{\text{supportedOn}}\left(n, S\right)\;\Longrightarrow \\
\left(\forall\, w,\quad w \in S \Longrightarrow \mathord{\text{g.atPlace}}\left(w\right) = \mathord{\text{k.atPlace}}\left(w\right)\right)\;\Longrightarrow \\
g = k
\end{gathered}
$$

**Lean declaration (line 85)**

```lean
lemma Gf.eq_of_supportedOn : g ∈ supportedOn n S → k ∈ supportedOn n S →
  (∀ w ∈ S, g.atPlace w = k.atPlace w) → g = k
```

## `Gf.mem_Kf_iff_of_supportedOn`

**Lemma**

if $g$ belongs to $\mathord{\text{supportedOn}}\left(n, S\right)$, then $g$ belongs to $\mathord{\text{Kf}}\,\ldots$ if and only if (For any parameter $w$, if $w$ belongs to $S$, then $\mathord{\text{g.atPlace}}\left(w\right)$ belongs to $\mathord{\text{Kw}}\,\ldots$).

$$
\begin{gathered}
g \in \mathord{\text{supportedOn}}\left(n, S\right)\;\Longrightarrow \\
g \in \mathord{\text{Kf}}\,\ldots \iff \left(\forall\, w,\quad w \in S \Longrightarrow \mathord{\text{g.atPlace}}\left(w\right) \in \mathord{\text{Kw}}\,\ldots\right)
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
lemma Gf.mem_Kf_iff_of_supportedOn : g ∈ supportedOn n S →
  (g ∈ Kf .. ↔ ∀ w ∈ S, g.atPlace w ∈ Kw ..)
```

## `star_idem_conjClosure`

**Lemma**

$\mathord{\text{star}}\left(\mathord{\text{idem}}\left(\mathord{\text{S.conjClosure}}\right)\right)$ equals $\mathord{\text{idem}}\left(\mathord{\text{S.conjClosure}}\right)$.

$$
\mathord{\text{star}}\left(\mathord{\text{idem}}\left(\mathord{\text{S.conjClosure}}\right)\right) = \mathord{\text{idem}}\left(\mathord{\text{S.conjClosure}}\right)
$$

**Lean declaration (line 91)**

```lean
@[simp] lemma star_idem_conjClosure : star (idem S.conjClosure) =
  idem S.conjClosure
```

## `Gf.componentOn`

> The endomorphism of G_f that keeps the components of g at the places of S ∪ S̄ and replaces
> all other components by 1.

**Definition**

define $\mathord{\text{Gf.componentOn}}$ as $\mathord{\text{U.cutAt}}\left(\mathord{\text{idem\_mul\_self}}\left(\mathord{\text{S.conjClosure}}\right), \mathord{\text{star\_idem\_conjClosure}}\right)$ with values of type $\mathord{\text{Gf}}\left(E, n\right) \mathbin{\text{→*}} \mathord{\text{Gf}}\left(E, n\right)$.

$$
\mathord{\text{Gf.componentOn}} = \mathord{\text{U.cutAt}}\left(\mathord{\text{idem\_mul\_self}}\left(\mathord{\text{S.conjClosure}}\right), \mathord{\text{star\_idem\_conjClosure}}\right)
$$

**Lean declaration (line 97)**

```lean
noncomputable def Gf.componentOn : Gf E n →* Gf E n :=
  U.cutAt (idem_mul_self S.conjClosure) star_idem_conjClosure
```

## `Gf.atPlace_componentOn`

**Lemma**

$\mathord{\text{componentOn}}\left(n, S, g\right).\mathord{\text{atPlace}}\left(w'\right)$ equals $\mathord{\text{ite}}\left(w' \in \mathord{\text{S.conjClosure}}, \mathord{\text{g.atPlace}}\left(w'\right), 1\right)$.

$$
\mathord{\text{componentOn}}\left(n, S, g\right).\mathord{\text{atPlace}}\left(w'\right) = \mathord{\text{ite}}\left(w' \in \mathord{\text{S.conjClosure}}, \mathord{\text{g.atPlace}}\left(w'\right), 1\right)
$$

**Lean declaration (line 100)**

```lean
@[simp] lemma Gf.atPlace_componentOn : (componentOn n S g).atPlace w' =
  ite (w' ∈ S.conjClosure) (g.atPlace w') 1
```

## `Gf.componentOn_mem_supportedOn`

**Lemma**

$\mathord{\text{componentOn}}\left(n, S, g\right)$ belongs to $\mathord{\text{supportedOn}}\left(n, S\right)$.

$$
\mathord{\text{componentOn}}\left(n, S, g\right) \in \mathord{\text{supportedOn}}\left(n, S\right)
$$

**Lean declaration (line 103)**

```lean
lemma Gf.componentOn_mem_supportedOn : componentOn n S g ∈ supportedOn n S
```

## `Gf.componentOn_mem_Kf`

**Lemma**

if $g$ belongs to $\mathord{\text{Kf}}\,\ldots$, then $\mathord{\text{componentOn}}\left(n, S, g\right)$ belongs to $\mathord{\text{Kf}}\,\ldots$.

$$
\begin{gathered}
g \in \mathord{\text{Kf}}\,\ldots\;\Longrightarrow \\
\mathord{\text{componentOn}}\left(n, S, g\right) \in \mathord{\text{Kf}}\,\ldots
\end{gathered}
$$

**Lean declaration (line 105)**

```lean
lemma Gf.componentOn_mem_Kf : g ∈ Kf .. →
  componentOn n S g ∈ Kf ..
```

## `Gf.exists_supportedOn_mul_trivialOn`

**Lemma**

For any parameter $S$, $g$, There exists parameter $a$ such that $a$ belongs to $\mathord{\text{supportedOn}}\left(n, S\right)$ and (There exists parameter $b$ such that $b$ belongs to $\mathord{\text{trivialOn}}\left(n, S\right)$ and ($g$ equals $a \cdot b$ and (if $g$ belongs to $\mathord{\text{Kf}}\left(E, n\right)$, then $a$ belongs to $\mathord{\text{Kf}}\,\ldots$ and $b$ belongs to $\mathord{\text{Kf}}\,\ldots$))).

$$
\begin{gathered}
\forall\, S, g, \\
\exists\, a,\quad a \in \mathord{\text{supportedOn}}\left(n, S\right) \land \left(\exists\, b,\quad b \in \mathord{\text{trivialOn}}\left(n, S\right) \land g = a \cdot b \land \left(g \in \mathord{\text{Kf}}\left(E, n\right) \Longrightarrow a \in \mathord{\text{Kf}}\,\ldots \land b \in \mathord{\text{Kf}}\,\ldots\right)\right)
\end{gathered}
$$

**Lean declaration (line 108)**

```lean
lemma Gf.exists_supportedOn_mul_trivialOn S g : ∃ a ∈ supportedOn n S, ∃ b ∈ trivialOn n S, g =
  a * b ∧ (g ∈ Kf E n → a ∈ Kf .. ∧ b ∈ Kf ..)
```

## `Gf.mem_of_Kf_le_of_supportedOn_le`

> A subgroup H of the finite adelic unitary group G_f that contains Kf E n and, for every finite
> place w, all elements supported on {w, w̄} is the whole of G_f.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 114)**

```lean
lemma Gf.mem_of_Kf_le_of_supportedOn_le {H} (hK : Kf E n ≤ H) (hw : ∀ w, supportedOn n {w} ≤ H) g :
  g ∈ H := by
  have ⟨S, f, h⟩ := hasBasis_cofinite.eventually_iff.1 g.eventually_atPlace_mem_Kw
  induction S, f using Set.Finite.induction_on generalizing g
  exact hK (by grind)
  grind [g.exists_supportedOn_mul_trivialOn {‹_›}, atPlace_eq_one_or, mul_mem, -mem_supportedOn]
```

## `atPlace_atSplit_of_ne`

**Lemma**

if $u$ does not equal $w$ and $\mathord{\text{star}}\left(u\right)$ does not equal $w$, then $\mathord{\text{atSplit}}\left(\mathord{\text{hw}}, g\right).\mathord{\text{atPlace}}\left(u\right)$ equals $1$.

$$
\begin{gathered}
u \ne w\;\Longrightarrow \\
\mathord{\text{star}}\left(u\right) \ne w\;\Longrightarrow \\
\mathord{\text{atSplit}}\left(\mathord{\text{hw}}, g\right).\mathord{\text{atPlace}}\left(u\right) = 1
\end{gathered}
$$

**Lean declaration (line 124)**

```lean
@[local simp] lemma atPlace_atSplit_of_ne : u ≠ w → star u ≠ w → (atSplit hw g).atPlace u = 1
```

## `atSplit_mem_supportedOn`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 127)**

```lean
@[simp] lemma atSplit_mem_supportedOn : atSplit hw g ∈ supportedOn n {w} := by aesop
```

## `range_atSplit`

> For a split finite place w (w̄ ≠ w), the image of `atSplit` : GL_n(E_w) → G_f is the
> subgroup of elements with component 1 at every place other than w and w̄.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 131)**

```lean
lemma range_atSplit : (atSplit hw).range = supportedOn n {w} := le_antisymm (by aesop_cat)
    (⟨·.atPlace w, eq_of_supportedOn (by aesop) · (by simp)⟩)
```

## `atSplit_mem_Kf`

**Lemma**

$\mathord{\text{atSplit}}\left(\mathord{\text{hw}}, g\right)$ belongs to $\mathord{\text{Kf}}\,\ldots$ if and only if $g$ belongs to $\mathord{\text{Kw}}\,\ldots$.

$$
\mathord{\text{atSplit}}\left(\mathord{\text{hw}}, g\right) \in \mathord{\text{Kf}}\,\ldots \iff g \in \mathord{\text{Kw}}\,\ldots
$$

**Lean declaration (line 134)**

```lean
@[simp] lemma atSplit_mem_Kf : atSplit hw g ∈ Kf .. ↔ g ∈ Kw ..
```

## `continuous_atSplit`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{atSplit}}\left(\left(n := n\right), \mathord{\text{hw}}\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{atSplit}}\left(\left(n := n\right), \mathord{\text{hw}}\right)\right)
$$

**Lean declaration (line 137)**

```lean
@[fun_prop] lemma continuous_atSplit : Continuous (atSplit (n := n) hw)
```

## `atSplits`

> For a finite set S of finite places disjoint from S̄, the homomorphism sending (g_w) in
> ∏_{w∈S} GL_n(E_w) to the unitary element with component g_w at w and 1 off S ∪ S̄.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 143)**

```lean
noncomputable def atSplits := noncommPiCoprod (fun w : S ↦ atSplit (n := n) (w := w.1) (by grind))
    fun _ _ _ _ _ ↦
  commute_supportedOn_trivialOn (atSplit_mem_supportedOn _ _) (by simp (disch := grind))
```

## `atPlace_atSplits`

**Lemma**

For any parameter $g$, parameter of type $S$ $w$, $\mathord{\text{atSplits}}\left(\left(n := n\right), \mathord{\text{hS}}, g\right).\mathord{\text{atPlace}}\left(w\right)$ equals $g\left(w\right)$.

$$
\begin{gathered}
\forall\, g,\; w : S, \\
\mathord{\text{atSplits}}\left(\left(n := n\right), \mathord{\text{hS}}, g\right).\mathord{\text{atPlace}}\left(w\right) = g\left(w\right)
\end{gathered}
$$

**Lean declaration (line 147)**

```lean
@[simp] lemma atPlace_atSplits g (w : S) : (atSplits (n := n) hS g).atPlace w = g w
```

## `atSplits_mem_supportedOn`

**Lemma**

For any parameter $g$, $\mathord{\text{atSplits}}\left(\mathord{\text{hS}}, g\right)$ belongs to $\mathord{\text{supportedOn}}\left(n, S\right)$.

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{atSplits}}\left(\mathord{\text{hS}}, g\right) \in \mathord{\text{supportedOn}}\left(n, S\right)
\end{gathered}
$$

**Lean declaration (line 151)**

```lean
lemma atSplits_mem_supportedOn g : atSplits hS g ∈ supportedOn n S
```

## `atSplits_mem_Kf`

**Lemma**

For any parameter $g$, $\mathord{\text{atSplits}}\left(\mathord{\text{hS}}, g\right)$ belongs to $\mathord{\text{Kf}}\,\ldots$ if and only if (For any parameter $w$, $g\left(w\right)$ belongs to $\mathord{\text{Kw}}\left(n, \mathord{\text{\_}}\right)$).

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{atSplits}}\left(\mathord{\text{hS}}, g\right) \in \mathord{\text{Kf}}\,\ldots \iff \left(\forall\, w,\quad g\left(w\right) \in \mathord{\text{Kw}}\left(n, \mathord{\text{\_}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 154)**

```lean
lemma atSplits_mem_Kf g : atSplits hS g ∈ Kf .. ↔ ∀ w, g w ∈ Kw n _
```

## Lean context

```lean
open Filter Gf Matrix MonoidHom

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] (w : FinPlace E)

attribute [local simp] trivialOn supportedOn cutGL mem_intGL

variable [NumberField.IsCMField E] (hw : _ ≠ w) (g : GL n (LocField w)) (S :
  Set (FinPlace E)) {g k : Gf E n}

variable {S : Set (FinPlace E)} {g : Gf E n} {w' : FinPlace E} {k : Gf E n} {w : FinPlace E}

attribute [local grind .] atPlace_star_eq_one_iff mem_trivialOn mem_supportedOn one_mem
  IsConcreteLE.le_iff mem_Kf_iff star_star

variable (n S) in

variable {S : Finset (FinPlace E)} (hS : ∀ w ∈ S, star w ∉ S) (hw :
  _ ≠ w) (g : GL n (LocField w)) {u : FinPlace E}
```
