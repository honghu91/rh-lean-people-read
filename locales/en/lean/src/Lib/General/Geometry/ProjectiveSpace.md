# Mathematical notes on `ProjectiveSpace.lean`

Source file `src/Lib/General/Geometry/ProjectiveSpace.lean`

Declarations identified: 52.
Declarations shown in the original Lean: 11.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic geometry (textbook or folklore).
> 
> This file: Picard group of a scheme, pull-back, fpqc descent of sections and frames. Projective
> space over Z, O(1), linear systems, maps to projective space, projective embeddings.

## `LineBundle.isUnit_transition`

**Lemma**

For any parameter $t$, if $\mathord{\text{LandsIn}}\left(t, \mathord{\text{K.opens}}\left(i\right)\right)$ holds and $\mathord{\text{LandsIn}}\left(t, \mathord{\text{K.opens}}\left(j\right)\right)$ holds, then $\mathord{\text{IsUnit}}\left(\mathord{\text{K.transition}}\left(i, j, A, t\right)\right)$ holds.

$$
\begin{gathered}
\forall\, t, \\
\mathord{\text{LandsIn}}\left(t, \mathord{\text{K.opens}}\left(i\right)\right)\;\Longrightarrow \\
\mathord{\text{LandsIn}}\left(t, \mathord{\text{K.opens}}\left(j\right)\right)\;\Longrightarrow \\
\mathord{\text{IsUnit}}\left(\mathord{\text{K.transition}}\left(i, j, A, t\right)\right)
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
lemma LineBundle.isUnit_transition {t} : LandsIn t (K.opens i) → LandsIn t (K.opens j) →
  IsUnit (K.transition i j A t)
```

## `LineBundle.pull_comp`

**Lemma**

$\mathord{\text{K.pull}}\left(q \gg p\right)$ equals $\mathord{\text{K.pull}}\left(p\right).\mathord{\text{pull}}\left(q\right)$.

$$
\mathord{\text{K.pull}}\left(q \gg p\right) = \mathord{\text{K.pull}}\left(p\right).\mathord{\text{pull}}\left(q\right)
$$

**Lean declaration (line 25)**

```lean
@[simp] lemma LineBundle.pull_comp : K.pull (q ≫ p) = (K.pull p).pull q
```

## `LineBundle.pull_id`

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 27)**

```lean
@[simp] lemma LineBundle.pull_id : K.pull (𝟙 X) = K := rfl
```

## `LineBundle.exists_section_mul`

> For π: Y → X flat, surjective, quasi-compact, sections s of L and u of π*(M ⊗ L⁻¹), u
> constant on fibres of π, some section r of M, r_i zero off U_i, has r_i(πt) =
> u_(i,a)(t)·s_a(πt) whenever πt lands in U_i and V_a.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 32)**

```lean
lemma LineBundle.exists_section_mul {u} (hu : ((M.mul L.inv).pull π).IsSection u) (hs :
  L.IsSection s) (H : ∀ i B t s, t ≫ π = s ≫ π → LandsIn (t ≫ π) ((M.mul L.inv).opens i) → u i B t =
  u i B s := by simp) : ∃ r, (M.IsSection r ∧ ∀ i A t, ¬LandsIn t (M.opens i) → r i A t = 0) ∧
  (∀ i a A t, LandsIn (t ≫ π) (M.opens i) → LandsIn (t ≫ π) (L.opens a) → r i A (t ≫ π) =
  u (i, a) A t * s a A (t ≫ π)) ∧ (((M.mul L.inv).pull π).IsFrame u → L.IsFrame s → M.IsFrame r) :=
  (Classical.skolem.1 fun i ↦ exists_ofSection_glue π (L.pull π) (u.curry i * PointFn.pull π
  ∘ s) (by simp_all) (by simp_all; grind)).imp' (ofSection <| · ·) fun r K ↦
  (fun e ↦ ⟨⟨e, fun _ _ _ ↦ (dite_eq_right ·)⟩, K,
    fun _ _ ↦ ⟨e, fun i _ _ h ↦ (landsIn_basicOpen h _).1
  (h.mono (π.surjective.forall.2 (le_of_cover (L.pull π) (by simp_all [↓landsIn_preimage]; grind
  [landsIn_basicOpen]) : π ⁻¹ᵁ _ ≤ π ⁻¹ᵁ X.basicOpen _)))⟩⟩) ⟨by grind, by
  intros; apply (((isRegularOn_ofSection _).mono _).ext_of_dominant π ((regular ..).mul
    (isRegularOn_ofSection _)) (L.pull π)) <;> simp_all [inf_assoc]; grind⟩
```

## `LineBundle.exists_isFrame_of_fpqc`

> fpqc descent: a line bundle L on X has a nowhere vanishing global section if its pull-back
> along a flat, surjective, quasi-compact π: Y → X has one whose values at ring-valued points
> depend only on their images under π.

**Lemma**

For any parameter $u$, parameter of type $\mathord{\text{L.pull}}\left(\pi\right).\mathord{\text{IsFrame}}\left(u\right)$ $\mathord{\text{hu}}$, assuming For any parameter $i$, $B$, $t$, $s$, if $t \gg \pi$ equals $s \gg \pi$ and $\mathord{\text{LandsIn}}\left(t \gg \pi, \mathord{\text{L.opens}}\left(i\right)\right)$ holds, then $u\left(i, B, t\right)$ equals $u\left(i, B, s\right)$ (denoted by $H$), There exists parameter $s$ such that $\mathord{\text{L.IsFrame}}\left(s\right)$ holds.

$$
\begin{gathered}
\forall\, u,\; \mathord{\text{hu}} : \mathord{\text{L.pull}}\left(\pi\right).\mathord{\text{IsFrame}}\left(u\right),\; H : \forall\, i, B, t, s,\quad t \gg \pi = s \gg \pi \Longrightarrow \mathord{\text{LandsIn}}\left(t \gg \pi, \mathord{\text{L.opens}}\left(i\right)\right) \Longrightarrow u\left(i, B, t\right) = u\left(i, B, s\right), \\
\exists\, s,\quad \mathord{\text{L.IsFrame}}\left(s\right)
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma LineBundle.exists_isFrame_of_fpqc {u} (hu : (L.pull π).IsFrame u) (H : ∀ i B t s, t ≫ π =
  s ≫ π → LandsIn (t ≫ π) (L.opens i) → u i B t = u i B s) : ∃ s, L.IsFrame s
```

## `LineBundle.IsIsomorphic.refl`

**Lemma**

$\mathord{\text{K.IsIsomorphic}}\left(K\right)$ holds.

$$
\mathord{\text{K.IsIsomorphic}}\left(K\right)
$$

**Lean declaration (line 53)**

```lean
lemma LineBundle.IsIsomorphic.refl : K.IsIsomorphic K
```

## `LineBundle.IsIsomorphic.exists_isFrame`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 56)**

```lean
lemma LineBundle.IsIsomorphic.exists_isFrame : L.IsIsomorphic M → Exists M.IsFrame →
  Exists L.IsFrame | ⟨_, h⟩, ⟨_, k⟩ => (exists_section_mul (𝟙 _) h.1 k.1).imp (by tauto)
```

## `LineBundle.IsIsomorphic.mul`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 59)**

```lean
lemma LineBundle.IsIsomorphic.mul {μ ν N P} : L.IsIsomorphic M → @IsIsomorphic X μ ν N P →
  (L.mul N).IsIsomorphic (M.mul P)
  | ⟨u, _⟩, ⟨v, _⟩ => ⟨fun ((a, b), c, d) ↦ u (a, c) * v (b, d), by simp_all; grind⟩
```

## `LineBundle.IsSection.pull`

**Lemma**

For any parameter of type $\mathord{\text{L.IsSection}}\left(s\right)$ $\mathord{\text{hs}}$, parameter of type $Y \longrightarrow X$ $p$, $\mathord{\text{L.pull}}\left(p\right).\mathord{\text{IsSection}}\left(\left(s\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.pull}}\left(p\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hs}} : \mathord{\text{L.IsSection}}\left(s\right),\; p : Y \longrightarrow X, \\
\mathord{\text{L.pull}}\left(p\right).\mathord{\text{IsSection}}\left(\left(s\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.pull}}\left(p\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 63)**

```lean
lemma LineBundle.IsSection.pull (hs : L.IsSection s) (p : Y ⟶ X) :
  (L.pull p).IsSection (s · |>.pull p)
```

## `pull`

**Lemma**

$\mathord{\text{L.pull}}\left(p\right).\mathord{\text{IsFrame}}\left(\left(u\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.pull}}\left(p\right)\right)\right)$ holds.

$$
\mathord{\text{L.pull}}\left(p\right).\mathord{\text{IsFrame}}\left(\left(u\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.pull}}\left(p\right)\right)\right)
$$

**Lean declaration (line 70)**

```lean
lemma pull : (L.pull p).IsFrame (u · |>.pull p)
```

## `inv`

**Lemma**

$\mathord{\text{L.inv.IsFrame}}\left(\left(\mathord{\text{inverse}} \mathbin{<\!|} u\left(\mathord{\cdot}, \mathord{\cdot}, \mathord{\cdot}\right)\right)\right)$ holds.

$$
\mathord{\text{L.inv.IsFrame}}\left(\left(\mathord{\text{inverse}} \mathbin{<\!|} u\left(\mathord{\cdot}, \mathord{\cdot}, \mathord{\cdot}\right)\right)\right)
$$

**Lean declaration (line 72)**

```lean
lemma inv : L.inv.IsFrame (inverse <| u · · ·)
```

## `mul`

**Lemma**

For any parameter $v$, if $\mathord{\text{M.IsFrame}}\left(v\right)$ holds, then $\mathord{\text{L.mul}}\left(M\right).\mathord{\text{IsFrame}}\left(i \mapsto u\left(\mathord{\text{i.1}}\right) \cdot v\left(\mathord{\text{i.2}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, v, \\
\mathord{\text{M.IsFrame}}\left(v\right)\;\Longrightarrow \\
\mathord{\text{L.mul}}\left(M\right).\mathord{\text{IsFrame}}\left(i \mapsto u\left(\mathord{\text{i.1}}\right) \cdot v\left(\mathord{\text{i.2}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 74)**

```lean
lemma mul {v} : M.IsFrame v → (L.mul M).IsFrame fun i ↦ u i.1 * v i.2
```

## `exists_eq_mul`

> If u is a nowhere vanishing section of L, every section s of L is c·u for some global
> function c in Γ(X, O_X).

**Lemma**

There exists parameter $c$ such that For any parameter $i$, $A$, $t$, if $\mathord{\text{LandsIn}}\left(t, \mathord{\text{L.opens}}\left(i\right)\right)$ holds, then $s\left(i, A, t\right)$ equals $\left(\mathord{@}\mathord{\text{ofSection}}\left(X, \top, c\right) \cdot u\left(i\right)\right)\left(A, t\right)$.

$$
\exists\, c,\quad \forall\, i, A, t,\quad \mathord{\text{LandsIn}}\left(t, \mathord{\text{L.opens}}\left(i\right)\right) \Longrightarrow s\left(i, A, t\right) = \left(\mathord{@}\mathord{\text{ofSection}}\left(X, \top, c\right) \cdot u\left(i\right)\right)\left(A, t\right)
$$

**Lean declaration (line 80)**

```lean
lemma exists_eq_mul : ∃ c, ∀ i A t, LandsIn t (L.opens i) → s i A t =
  (@ofSection X ⊤ c * u i) A t
```

## `Pic`

> The Picard group of X: line bundles given by cocycles, modulo isomorphism; the group law is
> written additively.

**Definition**

Given parameter $X$, define $\mathord{\text{Pic}}\left(X\right)$ as $\mathord{@}\mathord{\text{Quotient}}\left(\mathord{\text{Sigma}}\left(\mathord{\text{LineBundle}}\left(X\right)\right), \left\langle \left(\mathord{\cdot}.2.\mathord{\text{IsIsomorphic}}\left(\mathord{\cdot}.2\right)\right), \left(\mathord{\text{.refl}}\left(\mathord{\cdot}.2\right)\right), \left(\mathord{\text{flip}}\left(\mathord{\text{LineBundle.IsIsomorphic.exists\_isFrame}}, \mathord{\text{LineBundle.IsIsomorphic.refl}}\left(\mathord{\text{\_}}\right)\right) \mathbin{<\!|} \mathord{\text{LineBundle.IsIsomorphic.refl}}\left(\mathord{\text{\_}}\right).\mathord{\text{mul}}\left(\left\langle \mathord{\text{\_}}, \mathord{\cdot}.\mathord{\text{choose\_spec.inv}} \right\rangle\right)\right), \left(\mathord{\cdot}.\mathord{\text{mul}}\left(\mathord{\text{.refl}}\left(\mathord{\text{\_}}\right)\right) \mathbin{|\!>} \mathord{\text{.exists\_isFrame}}\right) \right\rangle\right)$.

$$
\mathord{\text{Pic}}\left(X\right) = \mathord{@}\mathord{\text{Quotient}}\left(\mathord{\text{Sigma}}\left(\mathord{\text{LineBundle}}\left(X\right)\right), \left\langle \left(\mathord{\cdot}.2.\mathord{\text{IsIsomorphic}}\left(\mathord{\cdot}.2\right)\right), \left(\mathord{\text{.refl}}\left(\mathord{\cdot}.2\right)\right), \left(\mathord{\text{flip}}\left(\mathord{\text{LineBundle.IsIsomorphic.exists\_isFrame}}, \mathord{\text{LineBundle.IsIsomorphic.refl}}\left(\mathord{\text{\_}}\right)\right) \mathbin{<\!|} \mathord{\text{LineBundle.IsIsomorphic.refl}}\left(\mathord{\text{\_}}\right).\mathord{\text{mul}}\left(\left\langle \mathord{\text{\_}}, \mathord{\cdot}.\mathord{\text{choose\_spec.inv}} \right\rangle\right)\right), \left(\mathord{\cdot}.\mathord{\text{mul}}\left(\mathord{\text{.refl}}\left(\mathord{\text{\_}}\right)\right) \mathbin{|\!>} \mathord{\text{.exists\_isFrame}}\right) \right\rangle\right)
$$

**Lean declaration (line 88)**

```lean
def Pic X := @Quotient (Sigma (LineBundle X)) ⟨(·.2.IsIsomorphic ·.2), (.refl ·.2),
  (flip LineBundle.IsIsomorphic.exists_isFrame (LineBundle.IsIsomorphic.refl _) <|
  (LineBundle.IsIsomorphic.refl _).mul ⟨_, ·.choose_spec.inv⟩), (·.mul (.refl _) |>.exists_isFrame)⟩
```

## `LineBundle.picClass`

> The class of the line bundle K in the Picard group of X.

This declaration is shown in the original Lean. Unsupported term ⟦.

**Lean declaration (line 93)**

```lean
def LineBundle.picClass : Pic X := ⟦⟨ι, K⟩⟧
```

## `LineBundle.picClass_eq_of_le`

**Lemma**

For any parameter of type $\kappa \to \iota$ $e$, assuming For any parameter $a$, $\mathord{\text{M.opens}}\left(a\right)$ is less than or equal to $\mathord{\text{L.opens}}\left(e\left(a\right)\right)$ (denoted by $\mathord{\text{hU}}$) and For any parameter $a$, $b$, $A$, $t$, if $\mathord{\text{LandsIn}}\left(t, \mathord{\text{M.opens}}\left(a\right)\right)$ holds, then $\mathord{\text{M.transition}}\left(a, b, A, t\right)$ equals $\mathord{\text{L.transition}}\left(e\left(a\right), e\left(b\right), A, t\right)$ (denoted by $h$), $\mathord{\text{L.picClass}}$ equals $\mathord{\text{M.picClass}}$.

$$
\begin{gathered}
\forall\, e : \kappa \to \iota,\; \mathord{\text{hU}} : \forall\, a,\quad \mathord{\text{M.opens}}\left(a\right) \le \mathord{\text{L.opens}}\left(e\left(a\right)\right),\; h : \forall\, a, b, A, t,\quad \mathord{\text{LandsIn}}\left(t, \mathord{\text{M.opens}}\left(a\right)\right) \Longrightarrow \mathord{\text{M.transition}}\left(a, b, A, t\right) = \mathord{\text{L.transition}}\left(e\left(a\right), e\left(b\right), A, t\right), \\
\mathord{\text{L.picClass}} = \mathord{\text{M.picClass}}
\end{gathered}
$$

**Lean declaration (line 95)**

```lean
lemma LineBundle.picClass_eq_of_le (e : κ → ι) (hU : ∀ a, M.opens a ≤ L.opens (e a)) (h : ∀ a b A t,
  LandsIn t (M.opens a) → M.transition a b A t = L.transition (e a) (e b) A t) : L.picClass =
  M.picClass
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{AddCommGroup}}\left(\mathord{\text{Pic}}\left(X\right)\right)$.

$$
\mathord{\text{AddCommGroup}}\left(\mathord{\text{Pic}}\left(X\right)\right)
$$

**Lean declaration (line 99)**

```lean
instance : AddCommGroup (Pic X)
```

## `LineBundle.picClass_eq_iff`

**Lemma**

$\mathord{\text{L.picClass}}$ equals $\mathord{\text{M.picClass}}$ if and only if $\mathord{\text{L.IsIsomorphic}}\left(M\right)$ holds.

$$
\mathord{\text{L.picClass}} = \mathord{\text{M.picClass}} \iff \mathord{\text{L.IsIsomorphic}}\left(M\right)
$$

**Lean declaration (line 105)**

```lean
lemma LineBundle.picClass_eq_iff : L.picClass = M.picClass ↔ L.IsIsomorphic M
```

## `LineBundle.picClass_mul`

**Lemma**

$\mathord{\text{L.mul}}\left(M\right).\mathord{\text{picClass}}$ equals $\mathord{\text{L.picClass}} + \mathord{\text{M.picClass}}$.

$$
\mathord{\text{L.mul}}\left(M\right).\mathord{\text{picClass}} = \mathord{\text{L.picClass}} + \mathord{\text{M.picClass}}
$$

**Lean declaration (line 107)**

```lean
@[simp] lemma LineBundle.picClass_mul : (L.mul M).picClass = L.picClass + M.picClass
```

## `LineBundle.exists_isFrame_of_picClass_eq_zero`

**Lemma**

if $\mathord{\text{L.picClass}}$ equals $0$, then $\mathord{\text{Exists}}\left(\mathord{\text{L.IsFrame}}\right)$ holds.

$$
\begin{gathered}
\mathord{\text{L.picClass}} = 0\;\Longrightarrow \\
\mathord{\text{Exists}}\left(\mathord{\text{L.IsFrame}}\right)
\end{gathered}
$$

**Lean declaration (line 109)**

```lean
lemma LineBundle.exists_isFrame_of_picClass_eq_zero : L.picClass = 0 → Exists L.IsFrame
```

## `Pic.pull`

> For p: Y → X, the homomorphism Pic X → Pic Y sending the class of a line bundle to the class
> of its pull-back.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 114)**

```lean
noncomputable def Pic.pull : Pic X →+ Pic Y := .mk'
    (.map (⟨_, ·.2.pull p⟩) fun _ _ ⟨_, h⟩ ↦ ⟨_, h.pull p⟩) (by rintro ⟨⟩ ⟨⟩; rfl)
```

## `Pic.pull_picClass`

**Lemma**

$\mathord{\text{pull}}\left(p, \mathord{\text{K.picClass}}\right)$ equals $\mathord{\text{K.pull}}\left(p\right).\mathord{\text{picClass}}$.

$$
\mathord{\text{pull}}\left(p, \mathord{\text{K.picClass}}\right) = \mathord{\text{K.pull}}\left(p\right).\mathord{\text{picClass}}
$$

**Lean declaration (line 117)**

```lean
@[simp] lemma Pic.pull_picClass : pull p K.picClass = (K.pull p).picClass
```

## `Pic.pull_comp`

**Lemma**

For any parameter $c$, $\mathord{\text{pull}}\left(q \gg p, c\right)$ equals $\mathord{\text{pull}}\left(q, \mathord{\text{pull}}\left(p, c\right)\right)$.

$$
\begin{gathered}
\forall\, c, \\
\mathord{\text{pull}}\left(q \gg p, c\right) = \mathord{\text{pull}}\left(q, \mathord{\text{pull}}\left(p, c\right)\right)
\end{gathered}
$$

**Lean declaration (line 119)**

```lean
lemma Pic.pull_comp c : pull (q ≫ p) c = pull q (pull p c)
```

## `Pic.pull_id`

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 121)**

```lean
@[simp] lemma Pic.pull_id c : pull (𝟙 X) c = c := c.out_eq ▸ rfl
```

## `Pic.eq_zero_of_isLocalRing`

**Lemma**

For any parameter of type $\mathord{\text{Pic}}\left(\mathord{\text{Spec}}\left(A\right)\right)$ $c$, assuming an instance of $\mathord{\text{IsLocalRing}}\left(A\right)$ is available, $c$ equals $0$.

$$
\begin{gathered}
\forall\, c : \mathord{\text{Pic}}\left(\mathord{\text{Spec}}\left(A\right)\right),\; \left[\mathord{\text{IsLocalRing}}\left(A\right)\right], \\
c = 0
\end{gathered}
$$

**Lean declaration (line 123)**

```lean
lemma Pic.eq_zero_of_isLocalRing (c : Pic (Spec A)) [IsLocalRing A] : c = 0
```

## `eval₂_mul_of_isHomogeneous`

**Lemma**

For any parameter $\sigma$, $R$, $S$, parameter $n$, $a$, parameter of type $\mathord{@}\mathord{\text{IsHomogeneous}}\left(\sigma, R, \mathord{\text{\_}}, a, n\right)$ $h$, parameter $f$, parameter of type $S$ $c$, parameter $v$, assuming $R$ is a commutative ring and $S$ is a commutative ring, $\mathord{\text{eval₂}}\left(f, \left(c \cdot v\left(\mathord{\cdot}\right)\right), a\right)$ equals $c^{n} \cdot \mathord{\text{eval₂}}\left(f, v, a\right)$.

$$
\begin{gathered}
\forall\, \sigma, R, S,\; \left[\mathord{\text{CommRing}}\left(R\right)\right],\; \left[\mathord{\text{CommRing}}\left(S\right)\right],\; n, a,\; h : \mathord{@}\mathord{\text{IsHomogeneous}}\left(\sigma, R, \mathord{\text{\_}}, a, n\right),\; f,\; c : S,\; v, \\
\mathord{\text{eval₂}}\left(f, \left(c \cdot v\left(\mathord{\cdot}\right)\right), a\right) = c^{n} \cdot \mathord{\text{eval₂}}\left(f, v, a\right)
\end{gathered}
$$

**Lean declaration (line 129)**

```lean
lemma eval₂_mul_of_isHomogeneous {σ R S} [CommRing R] [CommRing S] {n a} (h : @IsHomogeneous σ R _ a
    n) f (c : S) v : eval₂ f (c * v ·) a = c ^ n * eval₂ f v a
```

## `ProjSpace.X_mem_homogeneousSubmodule`

**Lemma**

For any type $\iota$, parameter of type $\iota$ $i$, $\mathord{\text{.X}}\left(i\right)$ belongs to $\mathord{\text{homogeneousSubmodule}}\left(\iota, \mathbb{Z}, 1\right)$.

$$
\begin{gathered}
\forall\, \iota : \mathord{\text{Type}},\; i : \iota, \\
\mathord{\text{.X}}\left(i\right) \in \mathord{\text{homogeneousSubmodule}}\left(\iota, \mathbb{Z}, 1\right)
\end{gathered}
$$

**Lean declaration (line 133)**

```lean
lemma ProjSpace.X_mem_homogeneousSubmodule {ι : Type} (i : ι) : .X i ∈ homogeneousSubmodule ι ℤ 1
```

## `ProjSpace`

> Projective space over ℤ with homogeneous coordinates X_i, i in ι: the scheme Proj ℤ[X_i].

**Abbreviation**

Given parameter $\iota$, define $\mathord{\text{ProjSpace}}\left(\iota\right)$ as $\mathord{\text{Proj}}\left(\mathord{\text{homogeneousSubmodule}}.\{\text{0}\}\left(\iota, \mathbb{Z}\right)\right)$.

$$
\mathord{\text{ProjSpace}}\left(\iota\right) = \mathord{\text{Proj}}\left(\mathord{\text{homogeneousSubmodule}}.\{\text{0}\}\left(\iota, \mathbb{Z}\right)\right)
$$

**Lean declaration (line 139)**

```lean
noncomputable abbrev ProjSpace ι := Proj (homogeneousSubmodule.{0} ι ℤ)
```

## `ProjSpace.coordRatio`

> The function X_j/X_i on ring-valued points of projective space landing in D₊(X_i), and zero
> at the other points.

**Abbreviation**

define $\mathord{\text{ProjSpace.coordRatio}}$ as $\mathord{\text{ofSection}}\left(\mathord{\text{awayToSection}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{.isLocalizationElem}}\left(\mathord{\text{X\_mem\_homogeneousSubmodule}}\left(i\right), \mathord{\text{X\_mem\_homogeneousSubmodule}}\left(j\right)\right)\right)\right)$.

$$
\mathord{\text{ProjSpace.coordRatio}} = \mathord{\text{ofSection}}\left(\mathord{\text{awayToSection}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{.isLocalizationElem}}\left(\mathord{\text{X\_mem\_homogeneousSubmodule}}\left(i\right), \mathord{\text{X\_mem\_homogeneousSubmodule}}\left(j\right)\right)\right)\right)
$$

**Lean declaration (line 145)**

```lean
noncomputable abbrev ProjSpace.coordRatio := ofSection (awayToSection _ _
  (.isLocalizationElem (X_mem_homogeneousSubmodule i) (X_mem_homogeneousSubmodule j)))
```

## `ProjSpace.coordRatio_mul`

**Lemma**

For any parameter of type $\iota$ $k$, parameter $t$, parameter of type $\mathord{\text{LandsIn}}\left(t, \mathord{\text{basicOpen}}\left(\mathord{\text{\_}}, \mathord{\text{.X}}\left(i\right)\right) \sqcap \mathord{\text{basicOpen}}\left(\mathord{\text{\_}}, \mathord{\text{.X}}\left(j\right)\right)\right)$ $h$, $\mathord{\text{coordRatio}}\left(i, j, A, t\right) \cdot \mathord{\text{coordRatio}}\left(j, k, A, t\right)$ equals $\mathord{\text{coordRatio}}\left(i, k, A, t\right)$.

$$
\begin{gathered}
\forall\, k : \iota,\; t,\; h : \mathord{\text{LandsIn}}\left(t, \mathord{\text{basicOpen}}\left(\mathord{\text{\_}}, \mathord{\text{.X}}\left(i\right)\right) \sqcap \mathord{\text{basicOpen}}\left(\mathord{\text{\_}}, \mathord{\text{.X}}\left(j\right)\right)\right), \\
\mathord{\text{coordRatio}}\left(i, j, A, t\right) \cdot \mathord{\text{coordRatio}}\left(j, k, A, t\right) = \mathord{\text{coordRatio}}\left(i, k, A, t\right)
\end{gathered}
$$

**Lean declaration (line 148)**

```lean
@[simp] lemma ProjSpace.coordRatio_mul (k : ι) t (h : LandsIn t (basicOpen _ (.X i) ⊓ basicOpen _
  (.X j))) : coordRatio i j A t * coordRatio j k A t = coordRatio i k A t
```

## `ProjSpace.hyperplaneBundle`

> The line bundle O(1) on projective space, with the standard cover D₊(X_i) and transition
> functions X_j/X_i.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 155)**

```lean
noncomputable def ProjSpace.hyperplaneBundle ι : LineBundle (ProjSpace ι) ι :=
  .mk _ coordRatio (iSup_basicOpen_eq_top' _ _ (⟨1, X_mem_homogeneousSubmodule ·⟩)
  (by rw [← Algebra.adjoin_adjoin_of_tower ℤ]; simp)) (by simp [(isRegularOn_ofSection _).mono])
  fun i ↦ by simp_all [ofSection_eq, (by aesop :
  Away.isLocalizationElem (X_mem_homogeneousSubmodule i) (X_mem_homogeneousSubmodule i) = 1)]
```

## `ProjSpace.isAffineOpen_chart`

**Lemma**

$\mathord{\text{IsAffineOpen}}\left(\mathord{\text{hyperplaneBundle}}\left(\iota\right).\mathord{\text{opens}}\left(i\right)\right)$ holds.

$$
\mathord{\text{IsAffineOpen}}\left(\mathord{\text{hyperplaneBundle}}\left(\iota\right).\mathord{\text{opens}}\left(i\right)\right)
$$

**Lean declaration (line 161)**

```lean
lemma ProjSpace.isAffineOpen_chart : IsAffineOpen ((hyperplaneBundle ι).opens i)
```

## `LineBundle.IsHomogCoords`

> v gives homogeneous coordinates of the A-valued point t: t lands in U_j exactly when v_j is
> a unit of A, and then g_jk(t) = v_k/v_j for all k.

**Definition of the proposition**

For any parameter $j$, ($\mathord{\text{LandsIn}}\left(t, \mathord{\text{L.opens}}\left(j\right)\right)$ holds if and only if $\mathord{\text{IsUnit}}\left(v\left(j\right)\right)$ holds) and (For any parameter $k$, if $\mathord{\text{IsUnit}}\left(v\left(j\right)\right)$ holds, then $\mathord{\text{L.transition}}\left(j, k, A, t\right)$ equals $v\left(k\right) \cdot v\left(j\right)^{-1}\left(\mathord{\text{ʳ}}\right)$).

$$
\begin{gathered}
\forall\, j, \\
\left(\mathord{\text{LandsIn}}\left(t, \mathord{\text{L.opens}}\left(j\right)\right) \iff \mathord{\text{IsUnit}}\left(v\left(j\right)\right)\right) \land \left(\forall\, k,\quad \mathord{\text{IsUnit}}\left(v\left(j\right)\right) \Longrightarrow \mathord{\text{L.transition}}\left(j, k, A, t\right) = v\left(k\right) \cdot v\left(j\right)^{-1}\left(\mathord{\text{ʳ}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 166)**

```lean
def LineBundle.IsHomogCoords := ∀ j, (LandsIn t (L.opens j) ↔ IsUnit (v j)) ∧ ∀ k, IsUnit (v j) →
  L.transition j k A t = v k * (v j)⁻¹ʳ
```

## `LineBundle.IsLinearSystem`

> L is a linear system: each g_ij is regular on U_i, zero off U_i, a unit only on U_j, and
> g_ij = g_ik g_kj on U_i ∩ U_k.

**Definition of the proposition**

(For any parameter $i$, $j$, $\mathord{\text{L.transition}}\left(i, j\right).\mathord{\text{IsRegularOn}}\left(\mathord{\text{L.opens}}\left(i\right)\right)$ holds and (For any parameter $A$, $t$, if it is not the case that $\mathord{\text{LandsIn}}\left(t, \mathord{\text{L.opens}}\left(i\right)\right)$ holds, then $\mathord{\text{L.transition}}\left(i, j, A, t\right)$ equals $0$)) and (For any parameter $i$, $A$, $t$, if $\mathord{\text{LandsIn}}\left(t, \mathord{\text{L.opens}}\left(i\right)\right)$ holds, then $\mathord{\text{L.IsHomogCoords}}\left(t, \left(\mathord{\text{L.transition}}\left(i, \mathord{\cdot}, A, t\right)\right)\right)$ holds).

$$
\left(\forall\, i, j,\quad \mathord{\text{L.transition}}\left(i, j\right).\mathord{\text{IsRegularOn}}\left(\mathord{\text{L.opens}}\left(i\right)\right) \land \left(\forall\, A, t,\quad \neg \mathord{\text{LandsIn}}\left(t, \mathord{\text{L.opens}}\left(i\right)\right) \Longrightarrow \mathord{\text{L.transition}}\left(i, j, A, t\right) = 0\right)\right) \land \left(\forall\, i, A, t,\quad \mathord{\text{LandsIn}}\left(t, \mathord{\text{L.opens}}\left(i\right)\right) \Longrightarrow \mathord{\text{L.IsHomogCoords}}\left(t, \left(\mathord{\text{L.transition}}\left(i, \mathord{\cdot}, A, t\right)\right)\right)\right)
$$

**Lean declaration (line 171)**

```lean
def LineBundle.IsLinearSystem := (∀ i j, (L.transition i j).IsRegularOn (L.opens i) ∧ ∀ A t,
  ¬LandsIn t (L.opens i) → L.transition i j A t = 0) ∧
  ∀ {i A t}, LandsIn t (L.opens i) → L.IsHomogCoords t (L.transition i · A t)
```

## `ProjSpace.isLinearSystem_hyperplaneBundle`

> The line bundle O(1) on projective space Proj ℤ[X_i], i in ι, with the standard cover
> D₊(X_i) and transition functions X_j/X_i, is a linear system in the sense of
> `LineBundle.IsLinearSystem`.

**Lemma**

$\mathord{\text{hyperplaneBundle}}\left(\iota\right).\mathord{\text{IsLinearSystem}}$ holds.

$$
\mathord{\text{hyperplaneBundle}}\left(\iota\right).\mathord{\text{IsLinearSystem}}
$$

**Lean declaration (line 178)**

```lean
lemma ProjSpace.isLinearSystem_hyperplaneBundle : (hyperplaneBundle ι).IsLinearSystem
```

## `LineBundle.IsLinearSystem.ext_of_transition_eq_mul`

**Lemma**

For any parameter of type $\mathord{\text{L'.IsLinearSystem}}$ $h$, parameter of type $\mathord{\text{M.IsLinearSystem}}$ $\mathord{\text{hM}}$, assuming For any parameter $i$, $j$, $k$, $A$, $t$, if $\mathord{\text{LandsIn}}\left(t, \mathord{\text{L'.opens}}\left(i\right)\right)$ holds and $\mathord{\text{LandsIn}}\left(t, \mathord{\text{M.opens}}\left(j\right)\right)$ holds, then $\mathord{\text{M.transition}}\left(j, k, A, t\right)$ equals $\mathord{\text{M.transition}}\left(j, i, A, t\right) \cdot \mathord{\text{L'.transition}}\left(i, k, A, t\right)$ (denoted by $H$), $M$ equals $L'$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{L'.IsLinearSystem}},\; \mathord{\text{hM}} : \mathord{\text{M.IsLinearSystem}},\; H : \forall\, i, j, k, A, t,\quad \mathord{\text{LandsIn}}\left(t, \mathord{\text{L'.opens}}\left(i\right)\right) \Longrightarrow \mathord{\text{LandsIn}}\left(t, \mathord{\text{M.opens}}\left(j\right)\right) \Longrightarrow \mathord{\text{M.transition}}\left(j, k, A, t\right) = \mathord{\text{M.transition}}\left(j, i, A, t\right) \cdot \mathord{\text{L'.transition}}\left(i, k, A, t\right), \\
M = L'
\end{gathered}
$$

**Lean declaration (line 187)**

```lean
lemma LineBundle.IsLinearSystem.ext_of_transition_eq_mul (h : L'.IsLinearSystem) (hM :
  M.IsLinearSystem) (H : ∀ i j k A t, LandsIn t (L'.opens i) → LandsIn t (M.opens j) → M.transition
  j k A t = M.transition j i A t * L'.transition i k A t) : M = L'
```

## `LineBundle.IsLinearSystem.isSection`

**Lemma**

For any parameter of type $\mathord{\text{M.IsLinearSystem}}$ $h$, $\mathord{\text{M.IsSection}}\left(\left(\mathord{\text{M.transition}}\left(\mathord{\cdot}, j\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{M.IsLinearSystem}}, \\
\mathord{\text{M.IsSection}}\left(\left(\mathord{\text{M.transition}}\left(\mathord{\cdot}, j\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 192)**

```lean
lemma LineBundle.IsLinearSystem.isSection (h : M.IsLinearSystem) :
  M.IsSection (M.transition · j)
```

## `LineBundle.IsLinearSystem.pull`

**Lemma**

For any parameter of type $\mathord{\text{L.IsLinearSystem}}$ $h$, $\mathord{\text{L.pull}}\left(p\right).\mathord{\text{IsLinearSystem}}$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{L.IsLinearSystem}}, \\
\mathord{\text{L.pull}}\left(p\right).\mathord{\text{IsLinearSystem}}
\end{gathered}
$$

**Lean declaration (line 197)**

```lean
lemma LineBundle.IsLinearSystem.pull (h : L.IsLinearSystem) :
  (L.pull p).IsLinearSystem
```

## `LineBundle.IsLinearSystem.mul`

**Lemma**

For any parameter of type $\mathord{\text{L.IsLinearSystem}}$ $h$, if $\mathord{\text{N.IsLinearSystem}}$ holds, then $\mathord{\text{L.mul}}\left(N\right).\mathord{\text{IsLinearSystem}}$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{L.IsLinearSystem}}, \\
\mathord{\text{N.IsLinearSystem}}\;\Longrightarrow \\
\mathord{\text{L.mul}}\left(N\right).\mathord{\text{IsLinearSystem}}
\end{gathered}
$$

**Lean declaration (line 203)**

```lean
lemma LineBundle.IsLinearSystem.mul (h : L.IsLinearSystem) : N.IsLinearSystem →
  (L.mul N).IsLinearSystem
```

## `LineBundle.IsHomogCoords.pull_iff`

**Lemma**

For any parameter of type $Y \longrightarrow X$ $p$, parameter $t$, $\mathord{\text{L.pull}}\left(p\right).\mathord{\text{IsHomogCoords}}\left(t, v\right)$ holds if and only if $\mathord{\text{L.IsHomogCoords}}\left(t \gg p, v\right)$ holds.

$$
\begin{gathered}
\forall\, p : Y \longrightarrow X,\; t, \\
\mathord{\text{L.pull}}\left(p\right).\mathord{\text{IsHomogCoords}}\left(t, v\right) \iff \mathord{\text{L.IsHomogCoords}}\left(t \gg p, v\right)
\end{gathered}
$$

**Lean declaration (line 206)**

```lean
lemma LineBundle.IsHomogCoords.pull_iff {p : Y ⟶ X} {t} : (L.pull p).IsHomogCoords t v ↔
  L.IsHomogCoords (t ≫ p) v
```

## `LineBundle.IsHomogCoords.smul`

**Lemma**

For any parameter of type $\mathord{\text{L.IsHomogCoords}}\left(t, v\right)$ $l$, parameter of type $A$ $u$, if $\mathord{\text{IsUnit}}\left(u\right)$ holds, then $\mathord{\text{L.IsHomogCoords}}\left(t, u \cdot v\right)$ holds.

$$
\begin{gathered}
\forall\, l : \mathord{\text{L.IsHomogCoords}}\left(t, v\right),\; u : A, \\
\mathord{\text{IsUnit}}\left(u\right)\;\Longrightarrow \\
\mathord{\text{L.IsHomogCoords}}\left(t, u \cdot v\right)
\end{gathered}
$$

**Lean declaration (line 209)**

```lean
lemma LineBundle.IsHomogCoords.smul (l : L.IsHomogCoords t v) {u : A} : IsUnit u →
  L.IsHomogCoords t (u • v)
```

## `LineBundle.IsHomogCoords.map`

**Lemma**

For any parameter of type $\iota$ $i$, parameter of type $\mathord{\text{LineBundle}}\left(X, \iota\right)$ $L$, parameter of type $\mathord{\text{Spec}}\left(A\right) \longrightarrow X$ $t$, parameter of type $\iota \to A$ $v$, parameter of type $\mathord{\text{L.IsHomogCoords}}\left(t, v\right)$ $l$, parameter $R$, if $\mathord{\text{L.IsLinearSystem}}$ holds and $\mathord{\text{IsUnit}}\left(v\left(i\right)\right)$ holds, then For any parameter $\varphi$, $\mathord{\text{L.IsHomogCoords}}\left(\mathord{@}\mathord{\text{Spec.map}}\left(A, R, \varphi\right) \gg t, \varphi \circ v\right)$ holds.

$$
\begin{gathered}
\forall\, i : \iota,\; L : \mathord{\text{LineBundle}}\left(X, \iota\right),\; t : \mathord{\text{Spec}}\left(A\right) \longrightarrow X,\; v : \iota \to A,\; l : \mathord{\text{L.IsHomogCoords}}\left(t, v\right),\; R, \\
\mathord{\text{L.IsLinearSystem}}\;\Longrightarrow \\
\mathord{\text{IsUnit}}\left(v\left(i\right)\right)\;\Longrightarrow \\
\forall\, \varphi, \\
\mathord{\text{L.IsHomogCoords}}\left(\mathord{@}\mathord{\text{Spec.map}}\left(A, R, \varphi\right) \gg t, \varphi \circ v\right)
\end{gathered}
$$

**Lean declaration (line 212)**

```lean
lemma LineBundle.IsHomogCoords.map {i : ι} {L : LineBundle X ι} {t : Spec A ⟶ X} {v : ι → A} (l :
  L.IsHomogCoords t v) {R} :
  L.IsLinearSystem → IsUnit (v i) → ∀ φ, L.IsHomogCoords (@Spec.map A R φ ≫ t) (φ ∘ v)
```

## `LineBundle.IsHomogCoords.mul`

**Lemma**

For any parameter of type $\mathord{\text{L.IsHomogCoords}}\left(t, v\right)$ $l$, parameter $w$, if $\mathord{\text{N.IsHomogCoords}}\left(t, w\right)$ holds, then $\mathord{\text{L.mul}}\left(N\right).\mathord{\text{IsHomogCoords}}\left(t, i \mapsto v\left(\mathord{\text{i.1}}\right) \cdot w\left(\mathord{\text{i.2}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, l : \mathord{\text{L.IsHomogCoords}}\left(t, v\right),\; w, \\
\mathord{\text{N.IsHomogCoords}}\left(t, w\right)\;\Longrightarrow \\
\mathord{\text{L.mul}}\left(N\right).\mathord{\text{IsHomogCoords}}\left(t, i \mapsto v\left(\mathord{\text{i.1}}\right) \cdot w\left(\mathord{\text{i.2}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 216)**

```lean
lemma LineBundle.IsHomogCoords.mul (l : L.IsHomogCoords t v) {w} :
    N.IsHomogCoords t w → (L.mul N).IsHomogCoords t fun i ↦ v i.1 * w i.2
```

## `LineBundle.IsHomogCoords.ne_zero`

**Lemma**

For any parameter of type $\mathord{\text{L.IsHomogCoords}}\left(t, v\right)$ $l$, assuming an instance of $\mathord{\text{IsLocalRing}}\left(A\right)$ is available, There exists parameter $i$ such that $v\left(i\right)$ does not equal $0$.

$$
\begin{gathered}
\forall\, l : \mathord{\text{L.IsHomogCoords}}\left(t, v\right),\; \left[\mathord{\text{IsLocalRing}}\left(A\right)\right], \\
\exists\, i,\quad v\left(i\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 219)**

```lean
lemma LineBundle.IsHomogCoords.ne_zero (l : L.IsHomogCoords t v) [IsLocalRing A] :
    ∃ i, v i ≠ 0
```

## `ProjSpace.exists_isHomogCoords`

> A vector v in A^ι with some entry v_i a unit is a vector of homogeneous coordinates of some
> A-valued point of projective space.

**Lemma**

For any parameter of type $\mathord{\text{Scheme}}$ $S$, type $\iota$, parameter of type $\mathord{\text{CommRingCat}}$ $A$, parameter of type $\iota$ $i$, parameter of type $\iota \to A$ $v$, parameter of type $\mathord{\text{\_}} \longrightarrow S$ $b$, parameter of type $\mathord{\text{IsUnit}}\left(v\left(i\right)\right)$ $h$, There exists parameter $s$ such that $s \gg \mathord{\text{snd}}$ equals $b$ and $\mathord{\text{hyperplaneBundle}}\left(\iota\right).\mathord{\text{pull}}\left(\mathord{\text{fst}}\right).\mathord{\text{IsHomogCoords}}\left(s, v\right)$ holds.

$$
\begin{gathered}
\forall\, S : \mathord{\text{Scheme}},\; \iota : \mathord{\text{Type}},\; A : \mathord{\text{CommRingCat}},\; i : \iota,\; v : \iota \to A,\; b : \mathord{\text{\_}} \longrightarrow S,\; h : \mathord{\text{IsUnit}}\left(v\left(i\right)\right), \\
\exists\, s,\quad s \gg \mathord{\text{snd}} = b \land \mathord{\text{hyperplaneBundle}}\left(\iota\right).\mathord{\text{pull}}\left(\mathord{\text{fst}}\right).\mathord{\text{IsHomogCoords}}\left(s, v\right)
\end{gathered}
$$

**Lean declaration (line 224)**

```lean
lemma ProjSpace.exists_isHomogCoords {S : Scheme} {ι : Type} {A : CommRingCat} {i : ι} {v : ι →
  A} (b : _ ⟶ S) (h : IsUnit (v i)) : ∃ s, s ≫ snd = b ∧
  ((hyperplaneBundle ι).pull fst).IsHomogCoords s v
```

## `LineBundle.IsProjEmbedding`

> L is a linear system, s: X → S is proper, and morphisms to X with the same composite to S
> and the same homogeneous coordinates under L are equal.

**Definition of the proposition**

For any parameter $S$, $\iota$, parameter $L$, parameter of type $X \longrightarrow S$ $s$, $\mathord{\text{IsLinearSystem}}\left(L\right)$ holds and ($\mathord{\text{IsProper}}\left(s\right)$ holds and (For any parameter of type $\iota$ $i$, parameter $A$, $a$, $b$, if ($\mathord{\text{LandsIn}}\left(a, \mathord{\text{L.opens}}\left(i\right)\right)$ holds and ($\mathord{\text{LandsIn}}\left(b, \mathord{\text{L.opens}}\left(i\right)\right)$ holds and (For any parameter $j$, $\mathord{\text{L.transition}}\left(i, j, A, a\right)$ equals $\mathord{\text{L.transition}}\left(i, j, A, b\right)$))) and $a \gg s$ equals $b \gg s$, then $a$ equals $b$)).

$$
\begin{gathered}
\forall\, S, \iota,\; L,\; s : X \longrightarrow S, \\
\mathord{\text{IsLinearSystem}}\left(L\right) \land \mathord{\text{IsProper}}\left(s\right) \land \left(\forall\, i : \iota,\;A, a, b,\quad \mathord{\text{LandsIn}}\left(a, \mathord{\text{L.opens}}\left(i\right)\right) \land \mathord{\text{LandsIn}}\left(b, \mathord{\text{L.opens}}\left(i\right)\right) \land \left(\forall\, j,\quad \mathord{\text{L.transition}}\left(i, j, A, a\right) = \mathord{\text{L.transition}}\left(i, j, A, b\right)\right) \Longrightarrow a \gg s = b \gg s \Longrightarrow a = b\right)
\end{gathered}
$$

**Lean declaration (line 236)**

```lean
def LineBundle.IsProjEmbedding {S ι} L (s : X ⟶ S) := IsLinearSystem L ∧ IsProper s ∧
  ∀ {i : ι} {A a b}, (LandsIn a (L.opens i) ∧ LandsIn b (L.opens i) ∧ ∀ j, L.transition i j A a =
  L.transition i j A b) → a ≫ s = b ≫ s → a = b
```

## `LineBundle.IsProjEmbedding.eq_of_isHomogCoords`

> If L satisfies `LineBundle.IsProjEmbedding` for s: X → S, two A-valued points of X with the same
> image in S and the same homogeneous coordinates v are equal, provided one of them lands in some open
> U_i.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 243)**

```lean
lemma LineBundle.IsProjEmbedding.eq_of_isHomogCoords {a} (h : L.IsProjEmbedding s) (o : a ≫ s =
  t ≫ s) (x : L.IsHomogCoords a v) (y : L.IsHomogCoords t v) (u : ∃ i,
  LandsIn a (L.opens i) := by apply LineBundle.exists_landsIn) : a = t := by grind [IsProjEmbedding]
```

## `LineBundle.IsProjEmbedding.of_isPullback`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 247)**

```lean
protected lemma LineBundle.IsProjEmbedding.of_isPullback {T p t b} : L.IsProjEmbedding s →
  IsPullback p t s b → @IsProjEmbedding Y T _
  (L.pull p) t | ⟨l, o, h⟩, H => ⟨l.pull _, of_isPullback H o, by simp; grind [H.hom_ext, H.w]⟩
```

## `isProjEmbedding_projSpace`

> For finite κ and any scheme S, the pull-back of O(1) to ℙ^κ × S embeds ℙ^κ × S projectively over
> S along the second projection (`LineBundle.IsProjEmbedding`).

**Lemma**

assuming an instance of $\mathord{\text{Finite}}\left(\kappa\right)$ is available, $\mathord{@}\mathord{\text{IsProjEmbedding}}\left(\mathord{\text{\_}}, S, \mathord{\text{\_}}, \mathord{\text{ProjSpace.hyperplaneBundle}}\left(\kappa\right).\mathord{\text{pull}}\left(\mathord{\text{fst}}\right), \mathord{\text{snd}}\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Finite}}\left(\kappa\right)\right], \\
\mathord{@}\mathord{\text{IsProjEmbedding}}\left(\mathord{\text{\_}}, S, \mathord{\text{\_}}, \mathord{\text{ProjSpace.hyperplaneBundle}}\left(\kappa\right).\mathord{\text{pull}}\left(\mathord{\text{fst}}\right), \mathord{\text{snd}}\right)
\end{gathered}
$$

**Lean declaration (line 253)**

```lean
lemma isProjEmbedding_projSpace [Finite κ] :
  @IsProjEmbedding _ S _ ((ProjSpace.hyperplaneBundle κ).pull fst) snd
```

## `LineBundle.exists_picClass_eq_pull_hyperplane`

> Sections s_j (j in κ) of L with no common zero at field points factoring through a
> surjective p give a linear system M of the same class, with homogeneous coordinates (s_j),
> equal to f*O(1) for some f: X → ℙ^κ.

**Lemma**

For any parameter of type $\kappa \to \mathord{\text{\_}}$ $s$, parameter of type $\forall\, j,\quad \mathord{\text{L.IsSection}}\left(s\left(j\right)\right)$ $h$, assuming an instance of $\mathord{\text{Finite}}\left(\kappa\right)$ is available and an instance of $\mathord{\text{Surjective}}\left(p\right)$ is available and For any parameter $i$, $K$, parameter $t$, assuming $K$ is a field, if $\mathord{\text{LandsIn}}\left(t \gg p, \mathord{\text{L.opens}}\left(i\right)\right)$ holds, then There exists parameter $j$ such that $s\left(j, i, \left\langle K \right\rangle, t \gg p\right)$ does not equal $0$ (denoted by $k$), There exists parameter $f$ such that $\mathord{\text{L.picClass}}$ equals $\mathord{\text{ProjSpace.hyperplaneBundle}}\left(\kappa\right).\mathord{\text{pull}}\left(f\right).\mathord{\text{picClass}}$ and (For any parameter $i$, $A$, $t$, if $\mathord{\text{LandsIn}}\left(t, \mathord{\text{L.opens}}\left(i\right)\right)$ holds, then $\mathord{\text{ProjSpace.hyperplaneBundle}}\left(\kappa\right).\mathord{\text{pull}}\left(f\right).\mathord{\text{IsHomogCoords}}\left(t, \left(s\left(\mathord{\cdot}, i, A, t\right)\right)\right)$ holds).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Finite}}\left(\kappa\right)\right],\; \left[o : \mathord{\text{Surjective}}\left(p\right)\right],\; s : \kappa \to \mathord{\text{\_}},\; h : \forall\, j,\quad \mathord{\text{L.IsSection}}\left(s\left(j\right)\right),\; k : \forall\, i, K,\;\left[\mathord{\text{Field}}\left(K\right)\right],\;t,\quad \mathord{\text{LandsIn}}\left(t \gg p, \mathord{\text{L.opens}}\left(i\right)\right) \Longrightarrow \left(\exists\, j,\quad s\left(j, i, \left\langle K \right\rangle, t \gg p\right) \ne 0\right), \\
\exists\, f,\quad \mathord{\text{L.picClass}} = \mathord{\text{ProjSpace.hyperplaneBundle}}\left(\kappa\right).\mathord{\text{pull}}\left(f\right).\mathord{\text{picClass}} \land \left(\forall\, i, A, t,\quad \mathord{\text{LandsIn}}\left(t, \mathord{\text{L.opens}}\left(i\right)\right) \Longrightarrow \mathord{\text{ProjSpace.hyperplaneBundle}}\left(\kappa\right).\mathord{\text{pull}}\left(f\right).\mathord{\text{IsHomogCoords}}\left(t, \left(s\left(\mathord{\cdot}, i, A, t\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 272)**

```lean
lemma LineBundle.exists_picClass_eq_pull_hyperplane [Finite κ] [o : Surjective p] {s : κ → _} (h :
  ∀ j, L.IsSection (s j)) (k : ∀ i K [Field K] t, LandsIn (t ≫ p) (L.opens i) → ∃ j, s j i ⟨K⟩
  (t ≫ p) ≠ 0) : ∃ f, L.picClass = ((ProjSpace.hyperplaneBundle κ).pull f).picClass ∧ ∀ i A t,
  LandsIn t (L.opens i) → ((ProjSpace.hyperplaneBundle κ).pull f).IsHomogCoords t (s · i A t)
```

## `LineBundle.IsLinearSystem.exists_hom_projSpace`

> A linear system N indexed by κ on X, with any s: X → S, is the pull-back of O(1), cover and
> transition functions included, along some morphism X → ℙ^κ × S over S.

**Lemma**

For any parameter of type $\mathord{\text{N.IsLinearSystem}}$ $h$, parameter of type $X \longrightarrow S$ $s$, assuming an instance of $\mathord{\text{Finite}}\left(\kappa\right)$ is available, There exists parameter $j$ such that $j \gg \mathord{\text{snd}}$ equals $s$ and $\mathord{\text{ProjSpace.hyperplaneBundle}}\left(\kappa\right).\mathord{\text{pull}}\left(\mathord{\text{fst}}\right).\mathord{\text{pull}}\left(j\right)$ equals $N$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Finite}}\left(\kappa\right)\right],\; h : \mathord{\text{N.IsLinearSystem}},\; s : X \longrightarrow S, \\
\exists\, j,\quad j \gg \mathord{\text{snd}} = s \land \mathord{\text{ProjSpace.hyperplaneBundle}}\left(\kappa\right).\mathord{\text{pull}}\left(\mathord{\text{fst}}\right).\mathord{\text{pull}}\left(j\right) = N
\end{gathered}
$$

**Lean declaration (line 290)**

```lean
lemma LineBundle.IsLinearSystem.exists_hom_projSpace [Finite κ] (h : N.IsLinearSystem) (s : X ⟶ S) :
  ∃ j, j ≫ snd = s ∧ ((ProjSpace.hyperplaneBundle κ).pull fst).pull j = N
```

## `inductive`

> For s: X → S, some linear system on X with finitely many coordinates satisfies
> `LineBundle.IsProjEmbedding` for s.

This declaration is shown in the original Lean. Lean typeclass declaration.

**Lean declaration (line 298)**

```lean
@[mk_iff] class inductive HasProjEmbedding (s) : Prop
  | mk {I P} [Finite I] (h : @IsProjEmbedding X S I P s)
```

## Lean context

```lean
open Int Localization Quotient AlgebraicGeometry CategoryTheory CommRingCat Finset PointFn
  HomogeneousLocalization LandsIn IsLocalization LineBundle MvPolynomial Ring Proj
  CategoryTheory.Limits MorphismProperty Limits.prod

section

attribute [local grind! .] isRegularOn_ofSection regular LineBundle.transition_trans landsIn_inf

attribute [local simp] IsRegularOn IsFrame IsSection

variable {X Y Z ι κ A} {L : LineBundle X ι} {M : LineBundle X κ} {u s} (hu : L.IsFrame u) (hs :
  L.IsSection s)
  (K : LineBundle X ι) (p π : Y ⟶ X) (q : Z ⟶ Y) [Flat π] [Surjective π] [QuasiCompact π] {i j : ι}

namespace LineBundle.IsFrame

include hu

include hs

end LineBundle.IsFrame

end

attribute [local instance] gradedAlgebra

variable {X ι A} (L : LineBundle X ι) (t : Spec A ⟶ X) (v : ι → A) (i j : ι) {L' M : LineBundle X ι}

attribute [local simp, local grind] IsRegularOn LandsIn.comp IsLinearSystem IsSection IsHomogCoords

variable {Y} {ι : Type} {A : CommRingCat} {L : LineBundle X ι} {v : ι → A} {p : Y ⟶ X} (p : Y ⟶ X)

variable {κ} {A : CommRingCat} {L : LineBundle X ι} {N : LineBundle X κ} {t : Spec A ⟶ X} {v : ι →
  A} {S} {s : X ⟶ S} (p : Y ⟶ X)
```
