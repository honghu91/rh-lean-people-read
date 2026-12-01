# Mathematical notes on `SeparatingPoints.lean`

Source file `src/Lib/General/Geometry/SeparatingPoints.lean`

Declarations identified: 7.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic geometry (textbook or folklore).
> 
> This file: Very general point of a holomorphic family by Baire; countable residue fields.
> Schematically dense complex points determine functions, morphisms and maps to projective space.

## `countable_sections`

**Lemma**

For any parameter $W$, parameter of type $\mathord{\text{IsAffineOpen}}\left(W\right)$ $h$, $\mathord{\text{Countable}}\left(\Gamma, \left(X, W\right)\right)$ holds.

$$
\begin{gathered}
\forall\, W,\; h : \mathord{\text{IsAffineOpen}}\left(W\right), \\
\mathord{\text{Countable}}\left(\Gamma, \left(X, W\right)\right)
\end{gathered}
$$

**Lean declaration (line 14)**

```lean
lemma countable_sections {W} (h : IsAffineOpen W) : Countable Γ(X, W)
```

## `exists_countable_residue_point`

> Let X be locally of finite type over a countable ring R. Every field-valued point t of X
> factors through the residue field of some point z of X, and this residue field is countable.

**Lemma**

For any parameter $K$, parameter $t$, assuming $K$ is a field, There exists parameter $\mathord{\text{ᵉ}}$, parameter $z$, parameter of type $\mathord{\text{X.residueField}}\left(z\right) \mathbin{\text{→+*}} K$ $\varphi$ such that $\mathord{\text{specMap}}\left(\varphi\right) \gg \mathord{\text{X.fromSpecResidueField}}\left(z\right)$ equals $t$ and $\mathord{\text{Countable}}\left(\mathord{\text{X.residueField}}\left(z\right)\right)$ holds.

$$
\begin{gathered}
\forall\, K,\; \left[\mathord{\text{Field}}\left(K\right)\right],\; t, \\
\exists\, \mathord{\text{ᵉ}},\;z,\;\varphi : \mathord{\text{X.residueField}}\left(z\right) \mathbin{\text{→+*}} K,\quad \mathord{\text{specMap}}\left(\varphi\right) \gg \mathord{\text{X.fromSpecResidueField}}\left(z\right) = t \land \mathord{\text{Countable}}\left(\mathord{\text{X.residueField}}\left(z\right)\right)
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma exists_countable_residue_point {K} [Field K] t : ∃ᵉ (z) (φ : X.residueField z →+* K), specMap
  φ ≫ X.fromSpecResidueField z = t ∧ Countable (X.residueField z)
```

## `exists_generic_member`

> Let X be locally of finite type over a countable ring R. A family φ of complex points of X,
> holomorphic on a nonempty connected open U, has a member φ(b), b ∈ U, whose Zariski closure
> contains every φ(c), c ∈ U.

This declaration is shown in the original Lean. Unsupported symbol ⤳.

**Lean declaration (line 29)**

```lean
lemma exists_generic_member {φ : P → (_ ⟶ X)} (u : IsOpen U) (n : IsConnected U) (h : ∀ b ∈ U,
  HolomorphicAt φ b) : ∃ b ∈ U, ∀ c ∈ U,
  φ b (closedPoint ℂ) ⤳ φ c (closedPoint ℂ) := have ⟨c, m⟩ := n.1
  have K {V} hV c (hc : c ∈ closure V ∩ U) : ∃ b ∈ V,
    _ := have ⟨W, hW, h0⟩ := exists_isAffineOpen_landsIn _
    have := countable_sections s hW
    have ⟨N, ⟨o, m, k⟩, H⟩ := (LocallyConnectedSpace.open_connected_basis c).mem_iff.1
      ((u.eventually_mem hc.2).and (h _ hc.2 (isRegularOn_ofSection 0) h0).1)
    have A f : AnalyticOnNhd .. := fun _ w ↦ ((H w).elim (h _ · (isRegularOn_ofSection f))).2
    ((dense_of_mem_residual (eventually_countable_forall.2 fun f ↦ closure_residualEq ((A
      f).continuousOn.isOpen_inter_preimage o isOpen_ne).isLocallyClosed)).exists_mem_open (o.inter
      hV) (by grind [mem_closure_iff])).imp fun b ⟨D, hb, v⟩ ↦ ⟨v, interior_maximal (fun e he ↦
      specializes_iff_forall_open.2 fun O p a ↦ (hW.exists_basicOpen_le (V := ⟨O, p⟩) ⟨_, a⟩ ((H
      he).2 ⟨⟩)).elim fun f ⟨l, a⟩ ↦ l ((landsIn_basicOpen (H hb).2 f).2 ((D f).mp (o.inter_closure
      ⟨hb, (Filter.not_eventually.1 (((A f).eqOn_zero_of_preconnected_of_eventuallyEq_zero k.2 hb ·
      he).mt ((landsIn_basicOpen (H he).2 f).1
      (landsIn_iff_mem.2 a)).ne_zero)).mem_closure⟩)).2.isUnit ⟨⟩)) o m⟩
  (K u c ⟨subset_closure m, m⟩).imp fun _ ⟨v, e⟩ ↦ ⟨v, (n.2.subset_of_closure_inter_subset
    isOpen_interior ⟨c, m, e⟩ (K isOpen_interior · · |>.elim fun d ⟨v, e⟩ ↦ interior_mono
    (fun _ ↦ Specializes.trans (interior_subset v)) e)).trans interior_subset⟩
```

## `IsDenseFamily.surjective`

**Lemma**

For any parameter of type $\mathord{\text{IsDenseFamily}}\left(\xi\right)$ $h$, parameter $f$, parameter of type $Z \to \mathord{\text{\_}}$ $y$, assuming an instance of $\mathord{@}\mathord{\text{UniversallyClosed}}\left(Y, X, f\right)$ is available and For any parameter $z$, $y\left(z\right) \gg f$ equals $\xi\left(z\right)$ (denoted by $H$), $\mathord{\text{Surjective}}\left(f\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsDenseFamily}}\left(\xi\right),\; f,\; \left[\mathord{@}\mathord{\text{UniversallyClosed}}\left(Y, X, f\right)\right],\; y : Z \to \mathord{\text{\_}},\; H : \forall\, z,\quad y\left(z\right) \gg f = \xi\left(z\right), \\
\mathord{\text{Surjective}}\left(f\right)
\end{gathered}
$$

**Lean declaration (line 53)**

```lean
lemma IsDenseFamily.surjective (h : IsDenseFamily ξ) f [@UniversallyClosed Y X f] (y : Z → _) (H :
  ∀ z, y z ≫ f = ξ z) :
  Surjective f
```

## `pointFn_ext`

> Let the complex points ξ_z of X be separating (`IsSeparatingFamily`). Two functions regular on
> an open U that agree at all ξ_z lying in U agree at every ring-valued point of U.

**Lemma**

For any parameter of type $\mathord{\text{IsSeparatingFamily}}\left(\xi\right)$ $\mathord{\text{hξ}}$, parameter $U$, $f$, $g$, parameter of type $\mathord{\text{IsRegularOn}}\left(f, U\right)$ $\mathord{\text{hf}}$, parameter of type $\mathord{\text{IsRegularOn}}\left(g, U\right)$ $\mathord{\text{hg}}$, parameter $A$, $t$, assuming For any parameter $z$, if $\mathord{\text{LandsIn}}\left(\xi\left(z\right), U\right)$ holds, then $f\left(\mathord{\text{\_}}, \xi\left(z\right)\right)$ equals $g\left(\mathord{\text{\_}}, \xi\left(z\right)\right)$ (denoted by $h$), if $\mathord{\text{LandsIn}}\left(t, U\right)$ holds, then $f\left(A, t\right)$ equals $g\left(A, t\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hξ}} : \mathord{\text{IsSeparatingFamily}}\left(\xi\right),\; U, f, g,\; \mathord{\text{hf}} : \mathord{\text{IsRegularOn}}\left(f, U\right),\; \mathord{\text{hg}} : \mathord{\text{IsRegularOn}}\left(g, U\right),\; h : \forall\, z,\quad \mathord{\text{LandsIn}}\left(\xi\left(z\right), U\right) \Longrightarrow f\left(\mathord{\text{\_}}, \xi\left(z\right)\right) = g\left(\mathord{\text{\_}}, \xi\left(z\right)\right),\; A, t, \\
\mathord{\text{LandsIn}}\left(t, U\right)\;\Longrightarrow \\
f\left(A, t\right) = g\left(A, t\right)
\end{gathered}
$$

**Lean declaration (line 61)**

```lean
lemma pointFn_ext (hξ : IsSeparatingFamily ξ) {U f g} (hf : IsRegularOn f U) (hg : IsRegularOn g U)
  (h : ∀ z, LandsIn (ξ z) U → f _ (ξ z) = g _ (ξ z)) A t : LandsIn t U → f A t = g A t
```

## `hom_ext`

**Lemma**

For any parameter of type $X \longrightarrow G$ $f$, $g$, assuming an instance of $\mathord{\text{IsSeparated}}\left(\mathord{\text{G.hom}}\right)$ is available and For any parameter $z$, $e\left(z\right) \gg f$ equals $e\left(z\right) \gg g$ (denoted by $h$), $f$ equals $g$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsSeparated}}\left(\mathord{\text{G.hom}}\right)\right],\; f, g : X \longrightarrow G,\; h : \forall\, z,\quad e\left(z\right) \gg f = e\left(z\right) \gg g, \\
f = g
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma hom_ext [IsSeparated G.hom] {f g : X ⟶ G} (h : ∀ z, e z ≫ f = e z ≫ g) : f = g
```

## `exists_map_of_coords`

> Let e_z, p_z be complex points of S-schemes X, G over the same η_z, with X reduced and the e_z
> dense. If a linear system W on X and a projective embedding M of G give e_z, p_z the same
> homogeneous coordinates, then some S-morphism d : X → G has d∘e_z = p_z and d^*M = W.

**Lemma**

For any parameter $W$, $M$, parameter of type $\mathord{\text{IsLinearSystem}}\left(W\right)$ $\mathord{\text{hW}}$, parameter of type $\mathord{\text{IsProjEmbedding}}\left(M, \mathord{\text{G.hom}}\right)$ $\mathord{\text{hM}}$, parameter of type $\forall\, z,\quad \mathord{\text{W.IsHomogCoords}}\left(e\left(z\right).1, v\left(z\right)\right)$ $h$, parameter of type $\forall\, z,\quad \mathord{\text{M.IsHomogCoords}}\left(p\left(z\right).1, v\left(z\right)\right)$ $k$, There exists parameter $d$ such that (For any parameter $z$, $e\left(z\right) \gg d$ equals $p\left(z\right)$) and $\mathord{\text{M.pull}}\left(\mathord{\text{d.left}}\right)$ equals $W$.

$$
\begin{gathered}
\forall\, W, M,\; \mathord{\text{hW}} : \mathord{\text{IsLinearSystem}}\left(W\right),\; \mathord{\text{hM}} : \mathord{\text{IsProjEmbedding}}\left(M, \mathord{\text{G.hom}}\right),\; h : \forall\, z,\quad \mathord{\text{W.IsHomogCoords}}\left(e\left(z\right).1, v\left(z\right)\right),\; k : \forall\, z,\quad \mathord{\text{M.IsHomogCoords}}\left(p\left(z\right).1, v\left(z\right)\right), \\
\exists\, d,\quad \left(\forall\, z,\quad e\left(z\right) \gg d = p\left(z\right)\right) \land \mathord{\text{M.pull}}\left(\mathord{\text{d.left}}\right) = W
\end{gathered}
$$

**Lean declaration (line 79)**

```lean
lemma exists_map_of_coords {W M} (hW : IsLinearSystem W) (hM : IsProjEmbedding M G.hom) (h : ∀ z,
  W.IsHomogCoords (e z).1 (v z)) (k : ∀
  z, M.IsHomogCoords (p z).1 (v z)) : ∃ d, (∀ z, e z ≫ d = p z) ∧ M.pull d.left = W
```

## Lean context

```lean
open CategoryTheory AlgebraicGeometry IsLocalRing PointFn Algebra Spec Limits Set Over LineBundle
  equalizer

variable {P} [FinComplexSpace P] {U : Set P} {X R} (s :
  X ⟶ Spec R) [Countable R] [LocallyOfFiniteType s]

include s

omit s

variable {Z ι} {X Y S : Scheme} {ξ : Z → (_ ⟶ X)} {η : Z → (Spec _ ⟶ S)} [Finite ι] {v : Z → ι → ℂ}

namespace IsSeparatingFamily

variable {X G : Over S} {e : ∀ z, mk (η z) ⟶ X} (he : IsSeparatingFamily (e · |>.left)) {p : ∀ z,
  mk (η z) ⟶ G}

include he
```
