# Mathematical notes on `IsolatedCoincidences.lean`

Source file `src/Lib/Cohomology/WoodsHole/IsolatedCoincidences.lean`

Declarations identified: 6.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Half of the holomorphic Lefschetz (Woods Hole) formula for h-forms and correspondences
> (known result; see Lib.Cohomology.PointClass.GaloisRep).
> 
> This file: Reduced coincidences of two maps are finitely many; local Jacobian terms.

## `ConstIfCoincident`

> For a k[ε]-point x of W: if c(x) = u(x), then x is constant, that is, comes from the k-point
> below it.

**Definition of the proposition**

For any parameter $x$, if $c\left(\mathord{\text{of}}\left(k, k\left[\varepsilon\right]\right), x\right)$ equals $u\left(\mathord{\text{\_}}, x\right)$, then $x$ equals $\mathord{\text{W.map}}\left(\mathord{\text{fst}} \gg \mathord{\text{structureMap}}, x\right)$.

$$
\begin{gathered}
\forall\, x, \\
c\left(\mathord{\text{of}}\left(k, k\left[\varepsilon\right]\right), x\right) = u\left(\mathord{\text{\_}}, x\right)\;\Longrightarrow \\
x = \mathord{\text{W.map}}\left(\mathord{\text{fst}} \gg \mathord{\text{structureMap}}, x\right)
\end{gathered}
$$

**Lean declaration (line 15)**

```lean
abbrev ConstIfCoincident x := c (of k k[ε]) x = u _ x → x = W.map (fst ≫ structureMap) x
```

## `IsCoincidenceSet`

> The finite set s of k-points of W consists of coincidences of u and c, every field-valued
> coincidence comes from s, and every k[ε]-valued coincidence is constant.

**Definition of the proposition**

For any parameter of type $\mathord{\text{Finset}}\left(\mathord{\text{\_}}\right)$ $s$, (For any parameter $x$, $\mathord{\text{ConstIfCoincident}}\left(u, c, x\right)$ holds) and ((For any parameter $w$, if $w$ belongs to $s$, then $c\left(\mathord{\text{\_}}, w\right)$ equals $u\left(\mathord{\text{\_}}, w\right)$) and (For any parameter $K$, if $\mathord{\text{IsField}}\left(\mathord{\text{K.1}}\right)$ holds, then For any parameter $x$, if $c\left(K, x\right)$ equals $u\left(K, x\right)$, then There exists parameter $w$ such that $w$ belongs to $s$ and $x$ equals $\mathord{\text{W.map}}\left(\mathord{\text{structureMap}}, w\right)$)).

$$
\begin{gathered}
\forall\, s : \mathord{\text{Finset}}\left(\mathord{\text{\_}}\right), \\
\left(\forall\, x,\quad \mathord{\text{ConstIfCoincident}}\left(u, c, x\right)\right) \land \left(\forall\, w,\quad w \in s \Longrightarrow c\left(\mathord{\text{\_}}, w\right) = u\left(\mathord{\text{\_}}, w\right)\right) \land \left(\forall\, K,\quad \mathord{\text{IsField}}\left(\mathord{\text{K.1}}\right) \Longrightarrow \left(\forall\, x,\quad c\left(K, x\right) = u\left(K, x\right) \Longrightarrow \left(\exists\, w,\quad w \in s \land x = \mathord{\text{W.map}}\left(\mathord{\text{structureMap}}, w\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
def IsCoincidenceSet (s : Finset _) := (∀ x, ConstIfCoincident u c x) ∧ (∀ w ∈ s, c _ w = u _ w) ∧
  ∀ K, IsField K.1 → ∀ x, c K x = u K x → ∃ w ∈ s, x = W.map structureMap w
```

## `exists_isCoincidenceSet`

> Let k be algebraically closed, X separated, u, c: W → X with every k[ε]-valued coincidence
> constant and all field-valued coincidences in finitely many charts of W. Then the
> coincidences form a finite set of k-points.

**Lemma**

For any parameter of type $\forall\, x,\quad \mathord{\text{ConstIfCoincident}}\left(u, c, x\right)$ $h$, parameter $\iota$, parameter of type $\iota \to \mathord{\text{EtaleChart}}\left(d, W\right)$ $a$, assuming an instance of $\mathord{\text{IsAlgClosed}}\left(k\right)$ is available and an instance of $\mathord{\text{IsSepFunctor}}\left(X\right)$ is available and an instance of $\mathord{\text{Finite}}\left(\iota\right)$ is available and For any parameter $K$, if $\mathord{\text{IsField}}\left(\mathord{\text{K.1}}\right)$ holds, then For any parameter $x$, if $c\left(K, x\right)$ equals $u\left(K, x\right)$, then There exists parameter $i$ such that $x$ belongs to $a\left(i\right).\mathord{\text{locus}}\left(K\right)$ (denoted by $\mathord{\text{ha}}$), There exists parameter $s$ such that $\mathord{\text{IsCoincidenceSet}}\left(u, c, s\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsAlgClosed}}\left(k\right)\right],\; \left[\mathord{\text{hX}} : \mathord{\text{IsSepFunctor}}\left(X\right)\right],\; h : \forall\, x,\quad \mathord{\text{ConstIfCoincident}}\left(u, c, x\right),\; \iota,\; \left[\mathord{\text{Finite}}\left(\iota\right)\right],\; a : \iota \to \mathord{\text{EtaleChart}}\left(d, W\right),\; \mathord{\text{ha}} : \forall\, K,\quad \mathord{\text{IsField}}\left(\mathord{\text{K.1}}\right) \Longrightarrow \left(\forall\, x,\quad c\left(K, x\right) = u\left(K, x\right) \Longrightarrow \left(\exists\, i,\quad x \in a\left(i\right).\mathord{\text{locus}}\left(K\right)\right)\right), \\
\exists\, s,\quad \mathord{\text{IsCoincidenceSet}}\left(u, c, s\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
lemma exists_isCoincidenceSet [IsAlgClosed k] [hX : IsSepFunctor X] (h : ∀ x,
  ConstIfCoincident u c x) {ι} [Finite ι] (a : ι → EtaleChart d W) (ha : ∀ K, IsField K.1 → ∀ x,
  c K x = u K x → ∃ i, x ∈ (a i).locus K) : ∃ s, IsCoincidenceSet u c s
```

## `HasJacobianRatio`

> In every chart of X with d coordinates containing c(w), some matrix N of determinant n has
> t·du − dc = N(du − dc) on all tangent vectors of W at w.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 45)**

```lean
def HasJacobianRatio {X} (u c : W ⟶ restrictAlg E k ⋙ X) d (t n : k) w := ∀ A : EtaleChart d X,
  c _ w ∈ A.locus _ → let ξ (γ : _ ⟶ (restrictAlg ..) (.of k k[ε])) i := (γ (A.coordinate i)).snd
      ∃ N, N.det = n ∧ ∀ v α γ, W.map fst v = w → X.map α A.point = u _ v →
        X.map γ A.point = c _ v → t • ξ α - ξ γ = N *ᵥ (ξ α - ξ γ)
```

## `EtaleChart.tangent_mem_range_of_jet`

> Let v be a (k ⊕ k^d)-point of X based in a chart with d coordinates, whose k[ε]-points φ(v),
> φ linear forms on k^d, are distinct. Then their chart coordinates are those of φ in some
> basis, and they exhaust the tangent vectors at the base point.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 53)**

```lean
lemma EtaleChart.tangent_mem_range_of_jet {X} (A : EtaleChart d X) {T : FGModuleCat k} (hT : finrank
  k T = d) v : let Y := restrictAlg E k ⋙ X; let f φ := Y.map (ofHom (map (Dual.eval k T φ))) v
    Y.map fst v ∈ A.locus _ → f.Injective → (∀ w, Y.map fst w = Y.map fst v → w ∈ range f) ∧ ∃ D :
      T ≃ₗ[k] _, ∀ φ α, X.map α A.point = f φ → (A.coordinate · |> α |>.snd) = D φ := fun hv h ↦ by
  obtain ⟨⟨⟨γ⟩, ⟨⟩⟩, S : IsSquareZero ((restrictAlg E k).map fst)⟩ :=
    (A.isOpenSub.mem_of_isSquareZero _ · _ hv) (fst_surjective_and_kerIdeal_sq (k := k)),
    fst_surjective_and_kerIdeal_sq (k := k) (M := k)
  have U {α β} a b := (A.injective _).eq_iff.2 (A.lift_unique S a (ext congr($a _) <|
    congrFun b ·) : α = β)
  erw [← funext fun _ ↦ X.map_comp_apply ..] at *
  let B := (0 + LinearMap.pi fun i ↦ (γ.1 _).2).linearEquivOfInjective (by tauto) (by simpa)
  use fun w H ↦ ?_, B, fun _ _ ↦ (A.injective _ · ▸ rfl)
  obtain ⟨_, ⟨⟩⟩ := A.isOpenSub.mem_of_isSquareZero _ S w (H ▸ hv)
  refine (B.surjective _).imp fun φ ↦ U (A.injective _ ?_)
  simpa [SqZeroExt.fst, ← fstHom_comp_map (.applyₗ φ), -fstHom_comp_map] using! H.symm
```

## `IsTangentPoly.hasJacobianRatio`

> Let W have an atlas of dimension d and P be a tangent polynomial of c, u at w with P(1) ≠ 0.
> Then `HasJacobianRatio` holds at w with determinant P(t)/P(1) for all t, and every k[ε]-valued
> coincidence above w is constant.

**Lemma**

For any parameter $X$, parameter of type $W \longrightarrow \mathord{\text{restrictAlg}}\left(E, k\right) \mathbin{\text{⋙}} X$ $c$, $u$, parameter $w$, $P$, parameter of type $\mathord{\text{IsChartCovered}}\left(d, W\right)$ $\mathord{\text{hW}}$, parameter of type $\mathord{\text{IsTangentPoly}}\left(d, c, u, w, P\right)$ $\mathord{\text{hP}}$, assuming $\mathord{\text{P.eval}}\left(1\right)$ does not equal $0$ (denoted by $\mathord{\text{h₁}}$), (For any parameter $t$, $\mathord{\text{HasJacobianRatio}}\left(u, c, d, t, \frac{\mathord{\text{P.eval}}\left(t\right)}{\mathord{\text{P.eval}}\left(1\right)}, w\right)$ holds) and (For any parameter $v$, if $\mathord{\text{W.map}}\left(\mathord{\text{fst}}, v\right)$ equals $w$, then $\mathord{\text{ConstIfCoincident}}\left(u, c, v\right)$ holds).

$$
\begin{gathered}
\forall\, X,\; c, u : W \longrightarrow \mathord{\text{restrictAlg}}\left(E, k\right) \mathbin{\text{⋙}} X,\; w, P,\; \mathord{\text{hW}} : \mathord{\text{IsChartCovered}}\left(d, W\right),\; \mathord{\text{hP}} : \mathord{\text{IsTangentPoly}}\left(d, c, u, w, P\right),\; \mathord{\text{h₁}} : \mathord{\text{P.eval}}\left(1\right) \ne 0, \\
\left(\forall\, t,\quad \mathord{\text{HasJacobianRatio}}\left(u, c, d, t, \frac{\mathord{\text{P.eval}}\left(t\right)}{\mathord{\text{P.eval}}\left(1\right)}, w\right)\right) \land \left(\forall\, v,\quad \mathord{\text{W.map}}\left(\mathord{\text{fst}}, v\right) = w \Longrightarrow \mathord{\text{ConstIfCoincident}}\left(u, c, v\right)\right)
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma IsTangentPoly.hasJacobianRatio {X} {c u : W ⟶ restrictAlg E k ⋙ X} {w P} (hW :
  IsChartCovered d W) (hP : IsTangentPoly d c u w P) (h₁ : P.eval 1 ≠ 0) : (∀ t, HasJacobianRatio u
  c d t (P.eval t / P.eval 1) w) ∧ ∀ v, W.map fst v = w → ConstIfCoincident u c v
```

## Lean context

```lean
open CategoryTheory Ideal CommAlgCat Algebra TrivSqZeroExt Matrix Set SqZeroExt NatTrans DualNumber
  Module

variable {k E d} [Field k] {W X : CommAlg k ⥤ Type 1} (u c : W ⟶ X) [Field E] [Algebra E k]
```
