# Mathematical notes on `TensorPowers.lean`

Source file `src/Lib/General/Geometry/TensorPowers.lean`

Declarations identified: 14.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic geometry (textbook or folklore).
> 
> This file: Projective embeddings by linear systems: properness, closed immersions, Segre, affine
> charts. Tensor products and powers of line bundles; Segre and Veronese embeddings.

## `Instance 1`

**Typeclass instance**

Given an instance of $\mathord{\text{HasProjEmbedding}}\left(s\right)$ is available, provide an instance of $\mathord{\text{IsProper}}\left(s\right)$.

$$
\mathord{\text{IsProper}}\left(s\right)
$$

**Lean declaration (line 14)**

```lean
instance [h : HasProjEmbedding s] : IsProper s
```

## `LineBundle.IsProjEmbedding.ext`

**Lemma**

For any parameter of type $\mathord{\text{L.IsProjEmbedding}}\left(s\right)$ $h$, parameter of type $Y \longrightarrow X$ $a$, $b$, assuming $\mathord{\text{L.pull}}\left(a\right)$ equals $\mathord{\text{L.pull}}\left(b\right)$ (denoted by $e$) and $a \gg s$ equals $b \gg s$ (denoted by $o$), $a$ equals $b$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{L.IsProjEmbedding}}\left(s\right),\; a, b : Y \longrightarrow X,\; e : \mathord{\text{L.pull}}\left(a\right) = \mathord{\text{L.pull}}\left(b\right),\; o : a \gg s = b \gg s, \\
a = b
\end{gathered}
$$

**Lean declaration (line 16)**

```lean
lemma LineBundle.IsProjEmbedding.ext (h : L.IsProjEmbedding s) {a b : Y ⟶ X} (e : L.pull a =
  L.pull b) (o : a ≫ s = b ≫ s) : a = b
```

## `LineBundle.IsProjEmbedding.comp`

> If the linear system L embeds X projectively over S along s: X → S
> (`LineBundle.IsProjEmbedding`) and p: Y → X is a closed immersion, then p*L embeds Y projectively
> over S along s∘p.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 23)**

```lean
lemma LineBundle.IsProjEmbedding.comp : L.IsProjEmbedding s → ∀ p [@IsClosedImmersion Y X p],
  (L.pull p).IsProjEmbedding (p ≫ s)
  | ⟨l, _, H⟩, p, _ => ⟨l.pull p, {}, ((cancel_mono p).1 <| H · ·)⟩
```

## `LineBundle.IsProjEmbedding.mul`

> Segre embedding of a tower: if L embeds X over S along s, and N embeds S over S' along b (any
> index sets), then L ⊗ s*N embeds X over S' along the composite.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 29)**

```lean
lemma LineBundle.IsProjEmbedding.mul {N b} : L.IsProjEmbedding s → @IsProjEmbedding S Y κ N b →
  (L.mul (N.pull s)).IsProjEmbedding (s ≫ b)
  | ⟨l, _, H⟩, ⟨k, _, G⟩ => ⟨l.mul (k.pull _), {}, by simp_all; grind [→ transition_self]⟩
```

## `LineBundle.IsProjEmbedding.exists_isClosedImmersion`

> If L, with finitely many coordinates ι, is a projective embedding for s: X → S, then L is
> the pull-back of O(1), cover and transition functions included, along a closed immersion of
> X into ℙ^ι × S over S.

**Lemma**

For any parameter of type $\mathord{\text{L.IsProjEmbedding}}\left(s\right)$ $h$, assuming an instance of $\mathord{\text{Finite}}\left(\iota\right)$ is available, There exists parameter $j$ such that $\mathord{\text{IsClosedImmersion}}\left(j\right)$ holds and ($j \gg \mathord{\text{Limits.prod.snd}}$ equals $s$ and $\mathord{\text{hyperplaneBundle}}\left(\iota\right).\mathord{\text{pull}}\left(\mathord{\text{Limits.prod.fst}}\right).\mathord{\text{pull}}\left(j\right)$ equals $L$).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Finite}}\left(\iota\right)\right],\; h : \mathord{\text{L.IsProjEmbedding}}\left(s\right), \\
\exists\, j,\quad \mathord{\text{IsClosedImmersion}}\left(j\right) \land j \gg \mathord{\text{Limits.prod.snd}} = s \land \mathord{\text{hyperplaneBundle}}\left(\iota\right).\mathord{\text{pull}}\left(\mathord{\text{Limits.prod.fst}}\right).\mathord{\text{pull}}\left(j\right) = L
\end{gathered}
$$

**Lean declaration (line 36)**

```lean
lemma LineBundle.IsProjEmbedding.exists_isClosedImmersion [Finite ι] (h : L.IsProjEmbedding s) :
    ∃ j, IsClosedImmersion j ∧ j ≫ Limits.prod.snd = s ∧
  ((hyperplaneBundle ι).pull Limits.prod.fst).pull j = L
```

## `LineBundle.IsProjEmbedding.exists_affine_chart`

> If L embeds X in projective space over Spec R, then each U_i is affine and the chart map
> R[X_j] → Γ(X, U_i), X_j ↦ g_ij (the transition function), is surjective.

**Lemma**

For any parameter $R$, $s$, parameter of type $\mathord{@}\mathord{\text{IsProjEmbedding}}\left(X, \mathord{\text{Spec}}\left(R\right), \iota, L, s\right)$ $h$, parameter $i$, assuming an instance of $\mathord{\text{Finite}}\left(\iota\right)$ is available, There exists parameter of type $\mathord{\text{IsAffineOpen}}\left(\mathord{\text{\_}}\right)$ $u$ such that There exists parameter of type $\mathord{\text{MvPolynomial}}\left(\iota, R\right) \mathbin{\text{→+*}} \Gamma\left(\left(X, \mathord{\text{L.opens}}\left(i\right)\right)\right)$ $\varphi$ such that $\mathord{\text{Surjective}}\left(\varphi\right)$ holds and ($\mathord{\text{specMap}}\left(\mathord{\text{φ.comp}}\left(C\right)\right)$ equals $\mathord{\text{u.fromSpec}} \gg s$ and (For any parameter $A$, $t$, if $\mathord{\text{LandsIn}}\left(t, \mathord{\text{L.opens}}\left(i\right)\right)$ holds, then For any parameter $P$, $\mathord{\text{ofSection}}\left(\varphi\left(P\right), A, t\right)$ equals $\mathord{\text{eval₂Hom}}\left(\mathord{\text{Spec.preimage}}\left(t \gg s\right).\mathord{\text{hom}}, \left(\mathord{\text{L.transition}}\left(i, \mathord{\cdot}, A, t\right)\right), P\right)$)).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Finite}}\left(\iota\right)\right],\; R, s,\; h : \mathord{@}\mathord{\text{IsProjEmbedding}}\left(X, \mathord{\text{Spec}}\left(R\right), \iota, L, s\right),\; i, \\
\exists\, u : \mathord{\text{IsAffineOpen}}\left(\mathord{\text{\_}}\right),\quad \exists\, \varphi : \mathord{\text{MvPolynomial}}\left(\iota, R\right) \mathbin{\text{→+*}} \Gamma\left(\left(X, \mathord{\text{L.opens}}\left(i\right)\right)\right),\quad \mathord{\text{Surjective}}\left(\varphi\right) \land \mathord{\text{specMap}}\left(\mathord{\text{φ.comp}}\left(C\right)\right) = \mathord{\text{u.fromSpec}} \gg s \land \left(\forall\, A, t,\quad \mathord{\text{LandsIn}}\left(t, \mathord{\text{L.opens}}\left(i\right)\right) \Longrightarrow \left(\forall\, P,\quad \mathord{\text{ofSection}}\left(\varphi\left(P\right), A, t\right) = \mathord{\text{eval₂Hom}}\left(\mathord{\text{Spec.preimage}}\left(t \gg s\right).\mathord{\text{hom}}, \left(\mathord{\text{L.transition}}\left(i, \mathord{\cdot}, A, t\right)\right), P\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
lemma LineBundle.IsProjEmbedding.exists_affine_chart [Finite ι] {R s} (h :
  @IsProjEmbedding X (Spec R) ι L s) i : ∃ u : IsAffineOpen _, ∃ φ : MvPolynomial ι R →+* Γ(X,
  L.opens i), Surjective φ ∧ specMap (φ.comp C) = u.fromSpec ≫ s ∧ ∀ {A t}, LandsIn t (L.opens i) →
  ∀ P, ofSection (φ P) A t = eval₂Hom (Spec.preimage (t ≫ s)).hom (L.transition i · A t) P
```

## `LineBundle.pi`

> The tensor product of the N_a over a in s (by default all a), on the common refinement of
> all covers; for linear systems, the Segre product.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 66)**

```lean
@[simps -fullyApplied] noncomputable def LineBundle.pi (s : _ := @univ Λ _) := mk
    (fun i : ∀ l, _ ↦ ⨅ a, (N a).opens (i a)) fun i j ↦ ∏ a ∈ s, (N a).transition (i a) (j a)
```

## `LineBundle.pow`

> The m-th tensor power of L, indexed by m-tuples of indices; for a linear system, the
> Veronese system of all monomials of degree m.

**Definition**

Given parameter of type $\mathord{\text{LineBundle}}\left(X, \iota\right)$ $L$, parameter $m$, define $\mathord{\text{LineBundle.pow}}\left(L, m\right)$ as $\mathord{\text{pi}}\left(\mathord{\text{\_}} : \mathord{\text{Fin}}\left(m\right) \mapsto L\right)$.

$$
\mathord{\text{LineBundle.pow}}\left(L, m\right) = \mathord{\text{pi}}\left(\mathord{\text{\_}} : \mathord{\text{Fin}}\left(m\right) \mapsto L\right)
$$

**Lean declaration (line 71)**

```lean
noncomputable def LineBundle.pow (L : LineBundle X ι) m := pi fun _ : Fin m ↦ L
```

## `LineBundle.picClass_pi`

**Lemma**

For any parameter $s$, $\mathord{\text{pi}}\left(N, s\right).\mathord{\text{picClass}}$ equals $\sum_{l \in s} N\left(l\right).\mathord{\text{picClass}}$.

$$
\begin{gathered}
\forall\, s, \\
\mathord{\text{pi}}\left(N, s\right).\mathord{\text{picClass}} = \sum_{l \in s} N\left(l\right).\mathord{\text{picClass}}
\end{gathered}
$$

**Lean declaration (line 76)**

```lean
@[simp] lemma LineBundle.picClass_pi s : (pi N s).picClass = ∑ l ∈ s, (N l).picClass
```

## `LineBundle.IsLinearSystem.pi`

**Lemma**

For any parameter of type $\forall\, a,\quad N\left(a\right).\mathord{\text{IsLinearSystem}}$ $h$, $\mathord{\text{LineBundle.pi}}\left(N\right).\mathord{\text{IsLinearSystem}}$ holds.

$$
\begin{gathered}
\forall\, h : \forall\, a,\quad N\left(a\right).\mathord{\text{IsLinearSystem}}, \\
\mathord{\text{LineBundle.pi}}\left(N\right).\mathord{\text{IsLinearSystem}}
\end{gathered}
$$

**Lean declaration (line 80)**

```lean
lemma LineBundle.IsLinearSystem.pi (h : ∀ a, (N a).IsLinearSystem) :
  (LineBundle.pi N).IsLinearSystem
```

## `LineBundle.pull_pi`

**Lemma**

$\mathord{\text{pi}}\left(N\right).\mathord{\text{pull}}\left(p\right)$ equals $\mathord{\text{pi}}\left(\left(N\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.pull}}\left(p\right)\right)\right)$.

$$
\mathord{\text{pi}}\left(N\right).\mathord{\text{pull}}\left(p\right) = \mathord{\text{pi}}\left(\left(N\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.pull}}\left(p\right)\right)\right)
$$

**Lean declaration (line 86)**

```lean
lemma LineBundle.pull_pi : (pi N).pull p = pi (N · |>.pull p)
```

## `LineBundle.isProjEmbedding_pi`

> Segre: let W be proper over S, with finitely many S-maps π_l: W → Z_l that jointly separate
> morphisms into W over S. If each N_l satisfies `LineBundle.IsProjEmbedding` on Z_l, so does the
> Segre product of the π_l^*N_l on W.

**Lemma**

For any parameter of type $\mathord{\text{Over}}\left(S\right)$ $W$, parameter of type $\Lambda \to \mathord{\text{\_}}$ $Z$, parameter of type $\forall\, l,\quad W \longrightarrow Z\left(l\right)$ $\pi$, parameter of type $\forall\, l,\quad \mathord{\text{LineBundle}}\left(\mathord{\text{\_}}, \nu\left(l\right)\right)$ $N$, parameter of type $\forall\, l,\quad N\left(l\right).\mathord{\text{IsProjEmbedding}}\left(Z\left(l\right).\mathord{\text{hom}}\right)$ $h$, assuming an instance of $\mathord{\text{IsProper}}\left(\mathord{\text{W.hom}}\right)$ is available and For any parameter $T$, parameter of type $T \longrightarrow W$ $x$, $y$, if (For any parameter $l$, $x \gg \pi\left(l\right)$ equals $y \gg \pi\left(l\right)$), then $x$ equals $y$ (denoted by $H$), $\mathord{\text{pi}}\left(l \mapsto N\left(l\right).\mathord{\text{pull}}\left(\pi\left(l\right).\mathord{\text{left}}\right)\right).\mathord{\text{IsProjEmbedding}}\left(\mathord{\text{W.hom}}\right)$ holds.

$$
\begin{gathered}
\forall\, W : \mathord{\text{Over}}\left(S\right),\; \left[\mathord{\text{IsProper}}\left(\mathord{\text{W.hom}}\right)\right],\; Z : \Lambda \to \mathord{\text{\_}},\; \pi : \forall\, l,\quad W \longrightarrow Z\left(l\right),\; N : \forall\, l,\quad \mathord{\text{LineBundle}}\left(\mathord{\text{\_}}, \nu\left(l\right)\right),\; h : \forall\, l,\quad N\left(l\right).\mathord{\text{IsProjEmbedding}}\left(Z\left(l\right).\mathord{\text{hom}}\right),\; H : \forall\, T,\;x, y : T \longrightarrow W,\quad \left(\forall\, l,\quad x \gg \pi\left(l\right) = y \gg \pi\left(l\right)\right) \Longrightarrow x = y, \\
\mathord{\text{pi}}\left(l \mapsto N\left(l\right).\mathord{\text{pull}}\left(\pi\left(l\right).\mathord{\text{left}}\right)\right).\mathord{\text{IsProjEmbedding}}\left(\mathord{\text{W.hom}}\right)
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
lemma LineBundle.isProjEmbedding_pi {W : Over S} [IsProper W.hom] {Z : Λ → _} (π : ∀ l, W ⟶ Z l)
  {N : ∀ l, LineBundle _ (ν l)} (h : ∀ l, (N l).IsProjEmbedding (Z l).hom) (H : ∀ {T} {x y : T ⟶ W},
  (∀ l, x ≫ π l = y ≫ π l) → x = y) : (pi fun l ↦ (N l).pull (π l).left).IsProjEmbedding W.hom
```

## `LineBundle.picClass_pow`

**Lemma**

$\mathord{\text{L.pow}}\left(m\right).\mathord{\text{picClass}}$ equals $m \cdot \mathord{\text{L.picClass}}$.

$$
\mathord{\text{L.pow}}\left(m\right).\mathord{\text{picClass}} = m \cdot \mathord{\text{L.picClass}}
$$

**Lean declaration (line 98)**

```lean
@[simp] lemma LineBundle.picClass_pow : (L.pow m).picClass = m • L.picClass
```

## `LineBundle.IsProjEmbedding.pow`

**Lemma**

For any parameter $s$, parameter of type $\mathord{@}\mathord{\text{IsProjEmbedding}}\left(X, S, \mathord{\text{\_}}, L, s\right)$ $h$, parameter $m$, assuming $m$ does not equal $0$ (denoted by $\mathord{\text{hm}}$), $\mathord{\text{L.pow}}\left(m\right).\mathord{\text{IsProjEmbedding}}\left(s\right)$ holds.

$$
\begin{gathered}
\forall\, s,\; h : \mathord{@}\mathord{\text{IsProjEmbedding}}\left(X, S, \mathord{\text{\_}}, L, s\right),\; m,\; \mathord{\text{hm}} : m \ne 0, \\
\mathord{\text{L.pow}}\left(m\right).\mathord{\text{IsProjEmbedding}}\left(s\right)
\end{gathered}
$$

**Lean declaration (line 100)**

```lean
lemma LineBundle.IsProjEmbedding.pow {s} (h : @IsProjEmbedding X S _ L s) {m} (hm : m ≠ 0) :
  (L.pow m).IsProjEmbedding s
```

## Lean context

```lean
open AlgebraicGeometry CategoryTheory CommRingCat Finset PointFn Function MvPolynomial ProjSpace
  TopologicalSpace Over

variable {X Y S ι κ} {L : LineBundle X ι} {s : X ⟶ S} {Λ : Type} [Fintype Λ] {ν : Λ → _}
  (N : ∀ l, LineBundle X (ν l))

attribute [local simp] IsRegularOn LineBundle.transition_self landsIn_iInf

variable {S : _} {Λ : Type} [Fintype Λ] {ν : Λ → _} {N : ∀ l, LineBundle X (ν l)} {ι : Type} {L :
  LineBundle X ι} {Y : Scheme} (p : Y ⟶ X) (m)
```
