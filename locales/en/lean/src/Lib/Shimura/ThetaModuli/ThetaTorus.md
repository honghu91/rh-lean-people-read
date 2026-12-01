# Mathematical notes on `ThetaTorus.lean`

Source file `src/Lib/Shimura/ThetaModuli/ThetaTorus.lean`

Declarations identified: 51.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Part of: Moduli of abelian varieties by theta values (theta-null embedding, universal family)
> (known result; see Lib.Shimura.ThetaModuli.UniversalFamily).
> 
> This file: Projective embeddability passes to composites and to closed subschemes of finite
> products. A positive Riemann form forces the signature condition on the hermitian form. Canonical
> theta coordinates of PEL complex tori and their Heisenberg law.

## `Instance 1`

**Typeclass instance**

Given parameter $X$, $S$, $s$, $A$, an instance of $\mathord{\text{HasProjEmbedding}}\left(\mathord{\text{A.hom}}\right)$ is available, an instance of $\mathord{@}\mathord{\text{HasProjEmbedding}}\left(X, S, s\right)$ is available, provide an instance of $\mathord{\text{HasProjEmbedding}}\left(\mathord{\text{Over.map}}\left(s\right).\mathord{\text{obj}}\left(A\right).\mathord{\text{hom}}\right)$.

$$
\mathord{\text{HasProjEmbedding}}\left(\mathord{\text{Over.map}}\left(s\right).\mathord{\text{obj}}\left(A\right).\mathord{\text{hom}}\right)
$$

**Lean declaration (line 15)**

```lean
instance {X S s A} [a : HasProjEmbedding A.hom] [b : @HasProjEmbedding X S s] :
    HasProjEmbedding ((Over.map s).obj A).hom
```

## `HasProjEmbedding.pi`

> If an S-scheme W has a closed immersion over S into the fibre product of finitely many
> S-schemes, each a closed subscheme of a projective space over S, then W is also a closed
> subscheme of a projective space over S.

This declaration is shown in the original Lean. The quantifier or function is missing arguments or a delimiter.

**Lean declaration (line 21)**

```lean
lemma HasProjEmbedding.pi {S ι W} [Finite.{1} ι] {A : ι → Over S} (i : W ⟶ ∏ᶜ A)
    [AlgebraicGeometry.IsClosedImmersion i.left] [h : ∀ i, HasProjEmbedding (A i).hom] :
  HasProjEmbedding W.hom := by
  choose _ _ _ h using ((hasProjEmbedding_iff _).1 <| h ·)
  exact ⟨i.w ▸ (LineBundle.isProjEmbedding_pi _ h (Limits.Pi.hom_ext _ _)).comp _⟩
```

## `PeriodMap.isSignedFrameFor`

> For a polarised period map for (g, ℓ) with matrix β: g is a frame for β, and Φ_{v₀}(β)·ℓ and
> the Φ_w(β), w ≠ v₀, are positive definite (`IsSignedFrameFor`).

**Lemma**

For any parameter $E$, parameter $V$, parameter of type $\mathord{\text{PEL}}\left(E\right)$ $D$, parameter $g$, $\mathord{\text{ℓ}}$, parameter of type $\mathord{\text{PeriodMap}}\left(D, g, \mathord{\text{ℓ}}, V\right)$ $x$, assuming $E$ is a field and an instance of $\mathord{\text{CMBase}}\left(E\right)$ is available and an instance of $\mathord{\text{FinComplexSpace}}\left(V\right)$ is available, $\mathord{\text{IsSignedFrameFor}}\left(g, \mathord{\text{ℓ}}, \mathord{\text{x.β}}\right)$ holds.

$$
\begin{gathered}
\forall\, E,\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMBase}}\left(E\right)\right],\; V,\; \left[\mathord{\text{FinComplexSpace}}\left(V\right)\right],\; D : \mathord{\text{PEL}}\left(E\right),\; g, \mathord{\text{ℓ}},\; x : \mathord{\text{PeriodMap}}\left(D, g, \mathord{\text{ℓ}}, V\right), \\
\mathord{\text{IsSignedFrameFor}}\left(g, \mathord{\text{ℓ}}, \mathord{\text{x.β}}\right)
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
lemma PeriodMap.isSignedFrameFor {E} [Field E] [CMBase E] {V} [FinComplexSpace V] {D : PEL E}
    {g ℓ} (x : PeriodMap D g ℓ V) : IsSignedFrameFor g ℓ x.β
```

## `PEL.rescaledBeta`

> The integer β₁ = |T|β − ⌊|T|/2⌋ of E.

**Definition**

define $\mathord{\text{PEL.rescaledBeta}}$ as $\mathord{\text{Nat.card}}\left(\mathord{\text{D.T}}\right) \cdot \mathord{\text{D.β}} - \uparrow \frac{\mathord{\text{Nat.card}}\left(\mathord{\text{D.T}}\right)}{2}$.

$$
\mathord{\text{PEL.rescaledBeta}} = \mathord{\text{Nat.card}}\left(\mathord{\text{D.T}}\right) \cdot \mathord{\text{D.β}} - \uparrow \frac{\mathord{\text{Nat.card}}\left(\mathord{\text{D.T}}\right)}{2}
$$

**Lean declaration (line 46)**

```lean
def PEL.rescaledBeta := Nat.card D.T • D.β - ↑(Nat.card D.T / 2)
```

## `PEL.lagrangian_le_T`

**Lemma**

$\mathord{\text{D.lagrangian}}$ is less than or equal to $\mathord{\text{D.T}}$.

$$
\mathord{\text{D.lagrangian}} \le \mathord{\text{D.T}}
$$

**Lean declaration (line 48)**

```lean
lemma PEL.lagrangian_le_T : D.lagrangian ≤ D.T
```

## `PEL.rTorsion`

> The r-torsion subgroup of the torsion module (E/O_E)^n.

**Definition**

define $\mathord{\text{PEL.rTorsion}}$ as $\mathord{\text{comap}}\left(\mathord{@}\mathord{\text{nsmulAddMonoidHom}}\left(\mathord{\text{\_root\_.AdelicTorsion}}\left(E, \mathord{\text{D.Index}}\right), \mathord{\text{\_}}, \mathord{\text{D.r}}\right), \bot\right)$.

$$
\mathord{\text{PEL.rTorsion}} = \mathord{\text{comap}}\left(\mathord{@}\mathord{\text{nsmulAddMonoidHom}}\left(\mathord{\text{\_root\_.AdelicTorsion}}\left(E, \mathord{\text{D.Index}}\right), \mathord{\text{\_}}, \mathord{\text{D.r}}\right), \bot\right)
$$

**Lean declaration (line 52)**

```lean
def PEL.rTorsion := comap (@nsmulAddMonoidHom (_root_.AdelicTorsion E D.Index) _ D.r) ⊥
```

## `ratLift`

> A chosen vector of E^n whose torsion class with respect to g is s, normalised so that the
> class 0 is represented by 0.

**Definition**

Given parameter $g$, define $\mathord{\text{ratLift}}\left(g\right)$ as $\left(\sigma, s \mapsto \sigma\left(s\right) - \sigma\left(0\right)\right)\left(\mathord{\text{surjInv}}\left(\mathord{@}\mathord{\text{frameTorsionClass\_surjective}}\left(E, n, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, g\right)\right)\right)$.

$$
\mathord{\text{ratLift}}\left(g\right) = \left(\sigma, s \mapsto \sigma\left(s\right) - \sigma\left(0\right)\right)\left(\mathord{\text{surjInv}}\left(\mathord{@}\mathord{\text{frameTorsionClass\_surjective}}\left(E, n, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, g\right)\right)\right)
$$

**Lean declaration (line 58)**

```lean
def ratLift g := (fun σ s ↦ σ s - σ 0) (surjInv (@frameTorsionClass_surjective E n _ _ _ g))
```

## `frameTorsionClass_ratLift`

**Lemma**

For any parameter $s$, $\mathord{\text{frameTorsionClass}}\left(g, \mathord{\text{ratLift}}\left(g, s\right)\right)$ equals $s$.

$$
\begin{gathered}
\forall\, s, \\
\mathord{\text{frameTorsionClass}}\left(g, \mathord{\text{ratLift}}\left(g, s\right)\right) = s
\end{gathered}
$$

**Lean declaration (line 60)**

```lean
@[simp] lemma frameTorsionClass_ratLift s : frameTorsionClass g (ratLift g s) =
  s
```

## `PeriodMap.intAction`

> The ring homomorphism from O_E to the complex endomorphisms of V given by multiplication,
> transported through the period map.

**Definition**

define $\mathord{\text{PeriodMap.intAction}}$ as $\mathord{\text{x.isPeriodMap.complexMul.comp}}\left(\mathord{\text{cmEmbedding.comp}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{𝓞}}\left(E\right), E\right)\right)\right)$.

$$
\mathord{\text{PeriodMap.intAction}} = \mathord{\text{x.isPeriodMap.complexMul.comp}}\left(\mathord{\text{cmEmbedding.comp}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{𝓞}}\left(E\right), E\right)\right)\right)
$$

**Lean declaration (line 65)**

```lean
def PeriodMap.intAction := x.isPeriodMap.complexMul.comp (cmEmbedding.comp (algebraMap (𝓞 E) E))
```

## `ThetaTorus`

> A theta torus: a polarised period map with ℓ a reflection, c̄ adjoint to c for B, and V ≅
> `BallFibre` with a acting by Φ_{v₀}(a), its conjugate, and Φ_w(a).

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 70)**

```lean
structure ThetaTorus extends PeriodMap D g ℓ V where
  reflection : IsReflection ℓ
  adjoint c y z : B (toPeriodMap.intAction c y) z = B y (toPeriodMap.intAction (star c) z)
  exists_std_equiv : ∃ e : V ≃ₗ[ℂ] BallFibre E D.Index, ∀ a, e.1 ∘ₗ toPeriodMap.intAction a ∘ₗ
    e.symm.1 = .prodMap (.prodMap (Φ v₀ a.val • 1) (star (Φ v₀ a.val) • 1)) (.piMap (Φ ·.1 a • 1))
```

## `latticeOver`

> For a subgroup S of the torsion module, the image in V under the period map of the vectors
> of E^n whose class with respect to g lies in S.

**Abbreviation**

Given parameter $S$, define $\mathord{\text{latticeOver}}\left(S\right)$ as $\mathord{\text{classLattice}}\left(g, S, \mathord{\text{x.Q}}\right)$.

$$
\mathord{\text{latticeOver}}\left(S\right) = \mathord{\text{classLattice}}\left(g, S, \mathord{\text{x.Q}}\right)
$$

**Lean declaration (line 80)**

```lean
abbrev latticeOver S := classLattice g S x.Q
```

## `periodLattice`

> The period lattice in V: the image under the period map of the vectors y in E^n with g⁻¹y
> integral.

**Abbreviation**

define $\mathord{\text{periodLattice}}$ as $\mathord{\text{x.latticeOver}}\left(\bot\right)$.

$$
\mathord{\text{periodLattice}} = \mathord{\text{x.latticeOver}}\left(\bot\right)
$$

**Lean declaration (line 84)**

```lean
abbrev periodLattice := x.latticeOver ⊥
```

## `multiplier`

> The function on V sending u to exp(πi·e(β₁u, u)), where e is the Riemann form of B and β₁ =
> |T|β − ⌊|T|/2⌋.

**Abbreviation**

define $\mathord{\text{multiplier}}$ as $\mathord{\text{canonicalMultiplier}}\left(\mathord{\text{x.B}}, \mathord{\text{x.intAction}}\left(\mathord{\text{D.rescaledBeta}}\right)\right)$.

$$
\mathord{\text{multiplier}} = \mathord{\text{canonicalMultiplier}}\left(\mathord{\text{x.B}}, \mathord{\text{x.intAction}}\left(\mathord{\text{D.rescaledBeta}}\right)\right)
$$

**Lean declaration (line 88)**

```lean
abbrev multiplier := canonicalMultiplier x.B (x.intAction D.rescaledBeta)
```

## `periodPoint`

> For y in E^n, the point of V obtained by applying the period map of x to the image of y
> under the CM-type embedding `toRealVectors`.

**Abbreviation**

Given parameter $y$, define $\mathord{\text{periodPoint}}\left(y\right)$ as $\mathord{\text{x.Q}}\left(\mathord{\text{toRealVectors}}\left(y\right)\right)$.

$$
\mathord{\text{periodPoint}}\left(y\right) = \mathord{\text{x.Q}}\left(\mathord{\text{toRealVectors}}\left(y\right)\right)
$$

**Lean declaration (line 92)**

```lean
abbrev periodPoint y := x.Q (toRealVectors y)
```

## `torsionLift`

> For a torsion class s, the vector of V that is the image under the period map of the chosen
> representative of s in E^n.

**Definition**

Given parameter $s$, define $\mathord{\text{torsionLift}}\left(s\right)$ as $\mathord{\text{x.periodPoint}}\left(\mathord{\text{ratLift}}\left(g, s\right)\right)$.

$$
\mathord{\text{torsionLift}}\left(s\right) = \mathord{\text{x.periodPoint}}\left(\mathord{\text{ratLift}}\left(g, s\right)\right)
$$

**Lean declaration (line 96)**

```lean
def torsionLift s := x.periodPoint (ratLift g s)
```

## `torsionLift_zero`

**Lemma**

$\mathord{\text{x.torsionLift}}\left(0\right)$ equals $0$.

$$
\mathord{\text{x.torsionLift}}\left(0\right) = 0
$$

**Lean declaration (line 106)**

```lean
@[simp] lemma torsionLift_zero : x.torsionLift 0 = 0
```

## `mem_latticeOver`

**Lemma**

$\mathord{\text{x.periodPoint}}\left(y\right)$ belongs to $\mathord{\text{x.latticeOver}}\left(S\right)$ if and only if $\mathord{\text{frameTorsionClass}}\left(g, y\right)$ belongs to $S$.

$$
\mathord{\text{x.periodPoint}}\left(y\right) \in \mathord{\text{x.latticeOver}}\left(S\right) \iff \mathord{\text{frameTorsionClass}}\left(g, y\right) \in S
$$

**Lean declaration (line 108)**

```lean
@[simp] lemma mem_latticeOver : x.periodPoint y ∈ x.latticeOver S ↔ frameTorsionClass g y ∈ S
```

## `latticeOver_mono`

**Lemma**

assuming $S$ is less than or equal to $S'$ (denoted by $h$), $\mathord{\text{x.latticeOver}}\left(S\right)$ is less than or equal to $\mathord{\text{x.latticeOver}}\left(S'\right)$.

$$
\begin{gathered}
\forall\, h : S \le S', \\
\mathord{\text{x.latticeOver}}\left(S\right) \le \mathord{\text{x.latticeOver}}\left(S'\right)
\end{gathered}
$$

**Lean declaration (line 111)**

```lean
lemma latticeOver_mono (h : S ≤ S') : x.latticeOver S ≤ x.latticeOver S'
```

## `dualLattice_inf_latticeOver_top`

**Lemma**

assuming For any parameter $y$, $\mathord{\text{torsionClass}}\left(y\right)$ belongs to $S'$ if and only if (For any parameter $w$, if $\mathord{\text{torsionClass}}\left(w\right)$ belongs to $S$, then $\mathord{\text{ψf}}\left(E, \mathord{\text{xiForm}}\left(\mathord{\text{D.ξ}}, y, w\right)\right)$ equals $1$) (denoted by $h$), $\mathord{\text{x.B.dualLattice}}\left(\left(L := \mathord{\text{x.latticeOver}}\left(S\right)\right)\right) \sqcap \mathord{\text{x.latticeOver}}\left(\top\right)$ equals $\mathord{\text{x.latticeOver}}\left(S'\right)$.

$$
\begin{gathered}
\forall\, h : \forall\, y,\quad \mathord{\text{torsionClass}}\left(y\right) \in S' \iff \left(\forall\, w,\quad \mathord{\text{torsionClass}}\left(w\right) \in S \Longrightarrow \mathord{\text{ψf}}\left(E, \mathord{\text{xiForm}}\left(\mathord{\text{D.ξ}}, y, w\right)\right) = 1\right), \\
\mathord{\text{x.B.dualLattice}}\left(\left(L := \mathord{\text{x.latticeOver}}\left(S\right)\right)\right) \sqcap \mathord{\text{x.latticeOver}}\left(\top\right) = \mathord{\text{x.latticeOver}}\left(S'\right)
\end{gathered}
$$

**Lean declaration (line 113)**

```lean
lemma dualLattice_inf_latticeOver_top (h : ∀ y, torsionClass y ∈ S' ↔ ∀ w, torsionClass w ∈ S →
  ψf E (xiForm D.ξ y w) = 1) :
  x.B.dualLattice (L := x.latticeOver S) ⊓ x.latticeOver ⊤ = x.latticeOver S'
```

## `intAction_mem_periodLattice`

**Lemma**

For any parameter $\mathord{\text{bicharacter}}$, For any parameter $l$, if $l$ belongs to $\mathord{\text{x.periodLattice}}$, then $\mathord{\text{x.intAction}}\left(\mathord{\text{bicharacter}}, l\right)$ belongs to $\mathord{\text{x.periodLattice}}$.

$$
\begin{gathered}
\forall\, \mathord{\text{bicharacter}}, \\
\forall\, l, \\
l \in \mathord{\text{x.periodLattice}}\;\Longrightarrow \\
\mathord{\text{x.intAction}}\left(\mathord{\text{bicharacter}}, l\right) \in \mathord{\text{x.periodLattice}}
\end{gathered}
$$

**Lean declaration (line 123)**

```lean
lemma intAction_mem_periodLattice bicharacter : ∀ l ∈ x.periodLattice, x.intAction bicharacter l ∈
  x.periodLattice
```

## `nsmul_mem_latticeOver`

**Lemma**

For any parameter $m$, assuming $m$ does not equal $0$ (denoted by $h$), $m \cdot u$ belongs to $\mathord{\text{x.latticeOver}}\left(S\right)$ if and only if $u$ belongs to $\mathord{\text{x.latticeOver}}\left(\mathord{\text{S.comap}}\left(\mathord{\text{nsmulAddMonoidHom}}\left(m\right)\right)\right)$.

$$
\begin{gathered}
\forall\, m,\; h : m \ne 0, \\
m \cdot u \in \mathord{\text{x.latticeOver}}\left(S\right) \iff u \in \mathord{\text{x.latticeOver}}\left(\mathord{\text{S.comap}}\left(\mathord{\text{nsmulAddMonoidHom}}\left(m\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 126)**

```lean
lemma nsmul_mem_latticeOver {m} (h : m ≠ 0) : m • u ∈ x.latticeOver S ↔ u ∈ x.latticeOver (S.comap
  (nsmulAddMonoidHom m))
```

## `relIndex_latticeOver`

**Lemma**

$\mathord{\text{x.latticeOver}}\left(S\right).\mathord{\text{toAddSubgroup.relIndex}}\left(\mathord{\text{x.latticeOver}}\left(S'\right).\mathord{\text{toAddSubgroup}}\right)$ equals $\mathord{\text{S.relIndex}}\left(S'\right)$.

$$
\mathord{\text{x.latticeOver}}\left(S\right).\mathord{\text{toAddSubgroup.relIndex}}\left(\mathord{\text{x.latticeOver}}\left(S'\right).\mathord{\text{toAddSubgroup}}\right) = \mathord{\text{S.relIndex}}\left(S'\right)
$$

**Lean declaration (line 130)**

```lean
lemma relIndex_latticeOver :
  (x.latticeOver S).toAddSubgroup.relIndex (x.latticeOver S').toAddSubgroup = S.relIndex S'
```

## `card_nsmul_mem_periodLattice`

**Lemma**

assuming $u$ belongs to $\mathord{\text{x.latticeOver}}\left(\mathord{\text{D.T}}\right)$ (denoted by $h$), $\mathord{\text{Nat.card}}\left(\mathord{\text{D.T}}\right) \cdot u$ belongs to $\mathord{\text{x.periodLattice}}$.

$$
\begin{gathered}
\forall\, h : u \in \mathord{\text{x.latticeOver}}\left(\mathord{\text{D.T}}\right), \\
\mathord{\text{Nat.card}}\left(\mathord{\text{D.T}}\right) \cdot u \in \mathord{\text{x.periodLattice}}
\end{gathered}
$$

**Lean declaration (line 134)**

```lean
lemma card_nsmul_mem_periodLattice (h : u ∈ x.latticeOver D.T) : Nat.card D.T • u ∈
  x.periodLattice
```

## `intAction_rescaledBeta_mem_latticeOver`

**Lemma**

assuming $S$ is less than or equal to $\mathord{\text{D.T}}$ (denoted by $h$) and $u$ belongs to $\mathord{\text{x.latticeOver}}\left(S\right)$ (denoted by $k$), $\mathord{\text{x.intAction}}\left(\mathord{\text{D.rescaledBeta}}, u\right)$ belongs to $\mathord{\text{x.latticeOver}}\left(S\right)$.

$$
\begin{gathered}
\forall\, h : S \le \mathord{\text{D.T}},\; k : u \in \mathord{\text{x.latticeOver}}\left(S\right), \\
\mathord{\text{x.intAction}}\left(\mathord{\text{D.rescaledBeta}}, u\right) \in \mathord{\text{x.latticeOver}}\left(S\right)
\end{gathered}
$$

**Lean declaration (line 137)**

```lean
lemma intAction_rescaledBeta_mem_latticeOver (h : S ≤ D.T) (k : u ∈ x.latticeOver S) :
  x.intAction D.rescaledBeta u ∈ x.latticeOver S
```

## `riemannForm_intAction_rescaledBeta`

**Lemma**

For any parameter $u$, $w$, $\mathord{\text{x.B.riemannForm}}\left(\mathord{\text{x.intAction}}\left(\mathord{\text{D.rescaledBeta}}, u\right), w\right)$ equals $\mathord{\text{x.B.riemannForm}}\left(u, w\right) - \mathord{\text{x.B.riemannForm}}\left(u, \mathord{\text{x.intAction}}\left(\mathord{\text{D.rescaledBeta}}, w\right)\right)$.

$$
\begin{gathered}
\forall\, u, w, \\
\mathord{\text{x.B.riemannForm}}\left(\mathord{\text{x.intAction}}\left(\mathord{\text{D.rescaledBeta}}, u\right), w\right) = \mathord{\text{x.B.riemannForm}}\left(u, w\right) - \mathord{\text{x.B.riemannForm}}\left(u, \mathord{\text{x.intAction}}\left(\mathord{\text{D.rescaledBeta}}, w\right)\right)
\end{gathered}
$$

**Lean declaration (line 143)**

```lean
lemma riemannForm_intAction_rescaledBeta : ∀ u w, x.B.riemannForm (x.intAction D.rescaledBeta u) w =
  x.B.riemannForm u w - x.B.riemannForm u (x.intAction D.rescaledBeta w)
```

## `isAppellHumbert_of_le`

**Lemma**

For any parameter $L$, assuming $L$ is less than or equal to $\mathord{\text{x.latticeOver}}\left(\mathord{\text{D.lagrangian}}\right)$ (denoted by $\mathord{\text{hL}}$), $\mathord{\text{IsAppellHumbert}}\left(\left(L := L\right), \mathord{\text{x.B}}, \mathord{\text{x.multiplier}}\right)$ holds.

$$
\begin{gathered}
\forall\, L,\; \mathord{\text{hL}} : L \le \mathord{\text{x.latticeOver}}\left(\mathord{\text{D.lagrangian}}\right), \\
\mathord{\text{IsAppellHumbert}}\left(\left(L := L\right), \mathord{\text{x.B}}, \mathord{\text{x.multiplier}}\right)
\end{gathered}
$$

**Lean declaration (line 149)**

```lean
lemma isAppellHumbert_of_le {L} (hL : L ≤ x.latticeOver D.lagrangian) : IsAppellHumbert (L := L) x.B
  x.multiplier
```

## `isAppellHumbert_periodLattice`

**Typeclass instance**

provide an instance of $\mathord{\text{IsAppellHumbert}}\left(\mathord{\text{x.B}}, \mathord{\text{x.multiplier}}\right)$.

$$
\mathord{\text{IsAppellHumbert}}\left(\mathord{\text{x.B}}, \mathord{\text{x.multiplier}}\right)
$$

**Lean declaration (line 154)**

```lean
instance isAppellHumbert_periodLattice : IsAppellHumbert x.B x.multiplier
```

## `isAppellHumbert_latticeOver_lagrangian`

**Typeclass instance**

provide an instance of $\mathord{\text{IsAppellHumbert}}\left(\left(L := \mathord{\text{x.latticeOver}}\left(\mathord{\text{D.lagrangian}}\right)\right), \mathord{\text{x.B}}, \mathord{\text{x.multiplier}}\right)$.

$$
\mathord{\text{IsAppellHumbert}}\left(\left(L := \mathord{\text{x.latticeOver}}\left(\mathord{\text{D.lagrangian}}\right)\right), \mathord{\text{x.B}}, \mathord{\text{x.multiplier}}\right)
$$

**Lean declaration (line 157)**

```lean
instance isAppellHumbert_latticeOver_lagrangian : IsAppellHumbert (L :=
  x.latticeOver D.lagrangian) x.B x.multiplier
```

## `dualLattice_le_latticeOver_top`

**Lemma**

$\mathord{\text{x.B.dualLattice}}\left(\left(L := \mathord{\text{x.latticeOver}}\left(S\right)\right)\right)$ is less than or equal to $\mathord{\text{x.latticeOver}}\left(\top\right)$.

$$
\mathord{\text{x.B.dualLattice}}\left(\left(L := \mathord{\text{x.latticeOver}}\left(S\right)\right)\right) \le \mathord{\text{x.latticeOver}}\left(\top\right)
$$

**Lean declaration (line 160)**

```lean
lemma dualLattice_le_latticeOver_top : x.B.dualLattice (L := x.latticeOver S) ≤ x.latticeOver ⊤
```

## `dualLattice_periodLattice`

**Lemma**

$\mathord{\text{x.B.dualLattice}}$ equals $\mathord{\text{x.latticeOver}}\left(\mathord{\text{D.T}}\right)$.

$$
\mathord{\text{x.B.dualLattice}} = \mathord{\text{x.latticeOver}}\left(\mathord{\text{D.T}}\right)
$$

**Lean declaration (line 165)**

```lean
lemma dualLattice_periodLattice : x.B.dualLattice = x.latticeOver D.T
```

## `discreteTopology_latticeOver_lagrangian`

**Typeclass instance**

provide an instance of $\mathord{\text{DiscreteTopology}}\left(\mathord{\text{x.latticeOver}}\left(\mathord{\text{D.lagrangian}}\right)\right)$.

$$
\mathord{\text{DiscreteTopology}}\left(\mathord{\text{x.latticeOver}}\left(\mathord{\text{D.lagrangian}}\right)\right)
$$

**Lean declaration (line 168)**

```lean
instance discreteTopology_latticeOver_lagrangian : DiscreteTopology (x.latticeOver D.lagrangian)
```

## `sub_mem_periodLattice_iff`

**Lemma**

$\mathord{\text{x.periodPoint}}\left(y\right) - \mathord{\text{x.periodPoint}}\left(z\right)$ belongs to $\mathord{\text{x.periodLattice}}$ if and only if $\mathord{\text{frameTorsionClass}}\left(g, y\right)$ equals $\mathord{\text{frameTorsionClass}}\left(g, z\right)$.

$$
\mathord{\text{x.periodPoint}}\left(y\right) - \mathord{\text{x.periodPoint}}\left(z\right) \in \mathord{\text{x.periodLattice}} \iff \mathord{\text{frameTorsionClass}}\left(g, y\right) = \mathord{\text{frameTorsionClass}}\left(g, z\right)
$$

**Lean declaration (line 172)**

```lean
lemma sub_mem_periodLattice_iff : x.periodPoint y - x.periodPoint z ∈ x.periodLattice ↔
  frameTorsionClass g y = frameTorsionClass g z
```

## `torsionLift_mem`

**Lemma**

$\mathord{\text{x.torsionLift}}\left(s\right)$ belongs to $\mathord{\text{x.latticeOver}}\left(\mathord{\text{D.T}}\right)$.

$$
\mathord{\text{x.torsionLift}}\left(s\right) \in \mathord{\text{x.latticeOver}}\left(\mathord{\text{D.T}}\right)
$$

**Lean declaration (line 175)**

```lean
lemma torsionLift_mem : x.torsionLift s ∈ x.latticeOver D.T
```

## `riemannPhase_rescaledBeta_eq`

**Lemma**

assuming $u$ belongs to $\mathord{\text{x.latticeOver}}\left(\mathord{\text{D.T}}\right)$ (denoted by $h$) and $\mathord{\text{x.periodPoint}}\left(y\right)$ belongs to $\mathord{\text{x.latticeOver}}\left(\mathord{\text{D.T}}\right)$ (denoted by $t$) and $\mathord{\text{frameTorsionClass}}\left(g, z\right)$ equals $\mathord{\text{frameTorsionClass}}\left(g, y\right)$ (denoted by $k$), $\mathord{\text{x.B.riemannPhase}}\left(\mathord{\text{x.intAction}}\left(\mathord{\text{D.rescaledBeta}}, u\right), \mathord{\text{x.periodPoint}}\left(y\right)\right)$ equals $\mathord{\text{x.B.riemannPhase}}\left(\mathord{\text{x.periodPoint}}\left(z\right), \frac{\mathord{\text{.card}}\left(\mathord{\text{D.T}}\right)}{2} \cdot u\right)$.

$$
\begin{gathered}
\forall\, h : u \in \mathord{\text{x.latticeOver}}\left(\mathord{\text{D.T}}\right),\; t : \mathord{\text{x.periodPoint}}\left(y\right) \in \mathord{\text{x.latticeOver}}\left(\mathord{\text{D.T}}\right),\; k : \mathord{\text{frameTorsionClass}}\left(g, z\right) = \mathord{\text{frameTorsionClass}}\left(g, y\right), \\
\mathord{\text{x.B.riemannPhase}}\left(\mathord{\text{x.intAction}}\left(\mathord{\text{D.rescaledBeta}}, u\right), \mathord{\text{x.periodPoint}}\left(y\right)\right) = \mathord{\text{x.B.riemannPhase}}\left(\mathord{\text{x.periodPoint}}\left(z\right), \frac{\mathord{\text{.card}}\left(\mathord{\text{D.T}}\right)}{2} \cdot u\right)
\end{gathered}
$$

**Lean declaration (line 177)**

```lean
lemma riemannPhase_rescaledBeta_eq (h : u ∈ x.latticeOver D.T) (t : x.periodPoint y ∈ x.latticeOver
  D.T) (k : frameTorsionClass g z = frameTorsionClass g y) : x.B.riemannPhase
  (x.intAction D.rescaledBeta u) (x.periodPoint y) =
  x.B.riemannPhase (x.periodPoint z) ((.card D.T / 2) • u)
```

## `bicharacter`

> For u in the lattice over T, the additive character t ↦ exp(2πi·e(β₁u, a_t)) of T, with e
> the Riemann form of B and a_t the chosen lift of t.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 188)**

```lean
def bicharacter (h : u ∈ x.latticeOver D.T) : AddChar D.T ℂ :=
  ⟨(x.B.riemannPhase (x.intAction D.rescaledBeta u) <| x.torsionLift ·), by simp [ratLift],
  fun s t ↦ by simp [riemannPhase_rescaledBeta_eq (z := ratLift g s + ratLift g t),
  riemannPhase_rescaledBeta_eq _ h _ rfl, add_mem, h]⟩
```

## `bicharacter_neg_eq_swap`

**Lemma**

$\mathord{\text{x.bicharacter}}\left(\mathord{\text{x.torsionLift\_mem}}\left(s\right), -t\right)$ equals $\mathord{\text{x.bicharacter}}\left(\mathord{\text{x.torsionLift\_mem}}\left(t\right), s\right)$.

$$
\mathord{\text{x.bicharacter}}\left(\mathord{\text{x.torsionLift\_mem}}\left(s\right), -t\right) = \mathord{\text{x.bicharacter}}\left(\mathord{\text{x.torsionLift\_mem}}\left(t\right), s\right)
$$

**Lean declaration (line 193)**

```lean
lemma bicharacter_neg_eq_swap : x.bicharacter (x.torsionLift_mem s) (-t) =
  x.bicharacter (x.torsionLift_mem t) s
```

## `mem_lagrangian_of_bicharacter_sq`

> If s in T has `bicharacter`(s)(l)² = 1 for all l in T in the Lagrangian of D, then s lies in the
> Lagrangian.

**Lemma**

assuming For any parameter of type $\mathord{\text{D.lagrangian.addSubgroupOf}}\left(\mathord{\text{D.T}}\right)$ $l$, $\mathord{\text{x.bicharacter}}\left(\mathord{\text{x.torsionLift\_mem}}\left(s\right), l\right)^{2}$ equals $1$ (denoted by $h$), $\uparrow s$ belongs to $\mathord{\text{D.lagrangian}}$.

$$
\begin{gathered}
\forall\, h : \forall\, l : \mathord{\text{D.lagrangian.addSubgroupOf}}\left(\mathord{\text{D.T}}\right),\quad \mathord{\text{x.bicharacter}}\left(\mathord{\text{x.torsionLift\_mem}}\left(s\right), l\right)^{2} = 1, \\
\uparrow s \in \mathord{\text{D.lagrangian}}
\end{gathered}
$$

**Lean declaration (line 199)**

```lean
lemma mem_lagrangian_of_bicharacter_sq (h : ∀ l : D.lagrangian.addSubgroupOf D.T, x.bicharacter
  (x.torsionLift_mem s) l ^ 2 = 1) : ↑s ∈ D.lagrangian
```

## `exists_thetaSpace_lagrangian_le_span`

> A chosen non-zero theta function for B, the canonical multiplier of β₁ and the lattice over
> the self-annihilating subgroup L, of which every such theta function is a complex multiple.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 210)**

```lean
def exists_thetaSpace_lagrangian_le_span := Classical.indefiniteDescription _ (finrank_eq_one_iff'.1
    (by simpa [inf_of_le_left x.dualLattice_le_latticeOver_top ▸
  x.dualLattice_inf_latticeOver_top D.mem_lagrangian] using
  x.isAppellHumbert_latticeOver_lagrangian.finrank_sq_eq_relIndex.2.1))
```

## `thetaCoord`

> For t in T, the function θ_t on V: the normalised translate `normalizedShift`, by the chosen
> lift a_t of t, of a chosen generator of the line in
> `PeriodMap.exists_thetaSpace_lagrangian_le_span`.

**Definition**

define $\mathord{\text{thetaCoord}}$ as $\mathord{\text{normalizedShift}}\left(\mathord{\text{x.B}}, \mathord{\text{x.intAction}}\left(\mathord{\text{D.rescaledBeta}}\right), \mathord{\text{x.torsionLift}}\left(t\right), \mathord{\text{x.exists\_thetaSpace\_lagrangian\_le\_span}}\right)$.

$$
\mathord{\text{thetaCoord}} = \mathord{\text{normalizedShift}}\left(\mathord{\text{x.B}}, \mathord{\text{x.intAction}}\left(\mathord{\text{D.rescaledBeta}}\right), \mathord{\text{x.torsionLift}}\left(t\right), \mathord{\text{x.exists\_thetaSpace\_lagrangian\_le\_span}}\right)
$$

**Lean declaration (line 218)**

```lean
def thetaCoord := normalizedShift x.B (x.intAction D.rescaledBeta) (x.torsionLift t)
  x.exists_thetaSpace_lagrangian_le_span
```

## `thetaCoord_mem_thetaSpace`

**Lemma**

$\mathord{\text{x.thetaCoord}}\left(t\right)$ belongs to $\mathord{\text{x.B.thetaSpace}}\left(\mathord{\text{x.multiplier}}\right)$.

$$
\mathord{\text{x.thetaCoord}}\left(t\right) \in \mathord{\text{x.B.thetaSpace}}\left(\mathord{\text{x.multiplier}}\right)
$$

**Lean declaration (line 221)**

```lean
@[simp] lemma thetaCoord_mem_thetaSpace : x.thetaCoord t ∈ x.B.thetaSpace x.multiplier
```

## `thetaCoord_mem_thetaSpace_lagrangian`

**Lemma**

$\mathord{\text{x.thetaCoord}}\left(t\right)$ belongs to $\mathord{\text{x.B.thetaSpace}}\left(\left(L := \mathord{\text{x.latticeOver}}\left(\mathord{\text{D.lagrangian}}\right)\right), l \mapsto \mathord{\text{x.multiplier}}\left(l\right) \cdot \mathord{\text{x.B.riemannPhase}}\left(l, \mathord{\text{x.torsionLift}}\left(t\right)\right)\right)$.

$$
\mathord{\text{x.thetaCoord}}\left(t\right) \in \mathord{\text{x.B.thetaSpace}}\left(\left(L := \mathord{\text{x.latticeOver}}\left(\mathord{\text{D.lagrangian}}\right)\right), l \mapsto \mathord{\text{x.multiplier}}\left(l\right) \cdot \mathord{\text{x.B.riemannPhase}}\left(l, \mathord{\text{x.torsionLift}}\left(t\right)\right)\right)
$$

**Lean declaration (line 225)**

```lean
lemma thetaCoord_mem_thetaSpace_lagrangian : x.thetaCoord t ∈ x.B.thetaSpace (L :=
  x.latticeOver D.lagrangian) fun l ↦ x.multiplier l * x.B.riemannPhase l (x.torsionLift t)
```

## `thetaCoord_ne_zero`

**Lemma**

$\mathord{\text{x.thetaCoord}}\left(t\right)$ does not equal $0$.

$$
\mathord{\text{x.thetaCoord}}\left(t\right) \ne 0
$$

**Lean declaration (line 229)**

```lean
lemma thetaCoord_ne_zero : x.thetaCoord t ≠ 0
```

## `thetaCoord_eq_of_mem_lagrangian`

**Lemma**

assuming $\uparrow s$ belongs to $\mathord{\text{D.lagrangian}}$ (denoted by $h$), $\mathord{\text{x.thetaCoord}}\left(s\right)$ equals $\mathord{\text{x.thetaCoord}}\left(0\right)$.

$$
\begin{gathered}
\forall\, h : \uparrow s \in \mathord{\text{D.lagrangian}}, \\
\mathord{\text{x.thetaCoord}}\left(s\right) = \mathord{\text{x.thetaCoord}}\left(0\right)
\end{gathered}
$$

**Lean declaration (line 233)**

```lean
lemma thetaCoord_eq_of_mem_lagrangian (h : ↑s ∈ D.lagrangian) : x.thetaCoord s =
  x.thetaCoord 0
```

## `thetaCoord_eq_normalizedShift`

**Lemma**

For any parameter $y$, assuming $\mathord{\text{frameTorsionClass}}\left(g, y\right)$ equals $t$ (denoted by $\mathord{\text{hy}}$), $\mathord{\text{x.thetaCoord}}\left(t\right)$ equals $\mathord{\text{normalizedShift}}\left(\mathord{\text{x.B}}, \mathord{\text{x.intAction}}\left(\mathord{\text{D.rescaledBeta}}\right), \mathord{\text{x.periodPoint}}\left(y\right), \mathord{\text{x.exists\_thetaSpace\_lagrangian\_le\_span}}\right)$.

$$
\begin{gathered}
\forall\, y,\; \mathord{\text{hy}} : \mathord{\text{frameTorsionClass}}\left(g, y\right) = t, \\
\mathord{\text{x.thetaCoord}}\left(t\right) = \mathord{\text{normalizedShift}}\left(\mathord{\text{x.B}}, \mathord{\text{x.intAction}}\left(\mathord{\text{D.rescaledBeta}}\right), \mathord{\text{x.periodPoint}}\left(y\right), \mathord{\text{x.exists\_thetaSpace\_lagrangian\_le\_span}}\right)
\end{gathered}
$$

**Lean declaration (line 239)**

```lean
lemma thetaCoord_eq_normalizedShift y (hy : frameTorsionClass g y = t) : x.thetaCoord t =
  normalizedShift x.B (x.intAction D.rescaledBeta) (x.periodPoint y)
  x.exists_thetaSpace_lagrangian_le_span
```

## `thetaShift_thetaCoord`

This declaration is shown in the original Lean. Expected ), found ▸.

**Lean declaration (line 249)**

```lean
lemma thetaShift_thetaCoord (hy : frameTorsionClass g y = s) t :
  x.B.thetaShift (x.periodPoint y) (x.thetaCoord t) = (x.multiplier (x.periodPoint y) *
  x.bicharacter (x.mem_latticeOver.2 (hy ▸ s.2)) t) • x.thetaCoord (s + t) := by
  simpa [bicharacter, x.thetaCoord_eq_normalizedShift (y + ratLift g t), *, mul_smul,
    ← inv_smul_eq_iff₀] using! x.isAppellHumbert_periodLattice.normalizedShift_normalizedShift
    x.riemannForm_intAction_rescaledBeta
```

## `exists_thetaCoord_sign_smul`

> Symmetry of the theta coordinates: there is a complex number ε such that θ_t(−z) = ε
> θ_{−t}(z) for all z in V and all t in T.

**Lemma**

For any parameter of type $\mathord{\text{ℤˣ}}$ $m$, There exists parameter $\varepsilon$ such that For any parameter $z$, $t$, $\mathord{\text{x.thetaCoord}}\left(t, \mathord{\text{m.1}} \cdot z\right)$ equals $\varepsilon \cdot \mathord{\text{x.thetaCoord}}\left(\mathord{\text{m.1}} \cdot t, z\right)$.

$$
\begin{gathered}
\forall\, m : \mathord{\text{ℤˣ}}, \\
\exists\, \varepsilon,\quad \forall\, z, t,\quad \mathord{\text{x.thetaCoord}}\left(t, \mathord{\text{m.1}} \cdot z\right) = \varepsilon \cdot \mathord{\text{x.thetaCoord}}\left(\mathord{\text{m.1}} \cdot t, z\right)
\end{gathered}
$$

**Lean declaration (line 258)**

```lean
lemma exists_thetaCoord_sign_smul (m : ℤˣ) : ∃ ε, ∀ z t, x.thetaCoord t (m.1 • z) =
  ε * x.thetaCoord (m.1 • t) z
```

## `valuation_multiplier_mul_bicharacter`

**Lemma**

assuming $u$ belongs to $\mathord{\text{x.latticeOver}}\left(\mathord{\text{D.T}}\right)$ (denoted by $h$), $v\left(\mathord{\text{x.multiplier}}\left(u\right) \cdot \mathord{\text{x.bicharacter}}\left(h, t\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, h : u \in \mathord{\text{x.latticeOver}}\left(\mathord{\text{D.T}}\right), \\
v\left(\mathord{\text{x.multiplier}}\left(u\right) \cdot \mathord{\text{x.bicharacter}}\left(h, t\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 267)**

```lean
lemma valuation_multiplier_mul_bicharacter (h : u ∈ x.latticeOver D.T) :
  v (x.multiplier u * x.bicharacter h t) = 1
```

## `hasGoodReduction_trivial`

> Good reduction for the trivial valuation on ℂ: the lattice, form and multiplier of a
> polarised period map satisfy `HasGoodReduction` for the integer r ≥ 3 of D; in particular the
> sup norm is multiplicative.

**Lemma**

$\mathord{\text{HasGoodReduction}}\left(\mathord{\text{x.B}}, \mathord{\text{x.multiplier}}, 1, \mathord{\text{D.r}}\right)$ holds.

$$
\mathord{\text{HasGoodReduction}}\left(\mathord{\text{x.B}}, \mathord{\text{x.multiplier}}, 1, \mathord{\text{D.r}}\right)
$$

**Lean declaration (line 276)**

```lean
lemma hasGoodReduction_trivial : HasGoodReduction x.B x.multiplier 1 D.r
```

## `thetaNorm_thetaCoord`

**Lemma**

For any parameter $i$, $\mathord{\text{x.B.thetaNorm}}\left(v, \mathord{\text{x.thetaCoord}}\left(i\right)\right)$ equals $\mathord{\text{x.B.thetaNorm}}\left(v, \mathord{\text{x.thetaCoord}}\left(0\right)\right)$.

$$
\begin{gathered}
\forall\, i, \\
\mathord{\text{x.B.thetaNorm}}\left(v, \mathord{\text{x.thetaCoord}}\left(i\right)\right) = \mathord{\text{x.B.thetaNorm}}\left(v, \mathord{\text{x.thetaCoord}}\left(0\right)\right)
\end{gathered}
$$

**Lean declaration (line 286)**

```lean
lemma thetaNorm_thetaCoord i : x.B.thetaNorm v (x.thetaCoord i) =
  x.B.thetaNorm v (x.thetaCoord 0)
```

## `formSpan_eq_normBall`

**Lemma**

For any parameter of type $\mathord{\text{HasGoodReduction}}\left(\mathord{\text{x.B}}, \mathord{\text{x.multiplier}}, v, \mathord{\text{D.r}}\right)$ $G$, parameter $\mathord{\text{bicharacter}}$, $j$, $\mathord{\text{\_root\_.formSpan}}\left(\mathord{\text{\_}}, \mathord{\text{x.thetaCoord}}, \mathord{\text{D.r}}^{j}\right)$ equals $\mathord{\text{G.pow}}\left(j\right).\mathord{\text{normBall}}\left(\mathord{\text{x.thetaCoord}}\left(\mathord{\text{bicharacter}}\right)^{\mathord{\text{D.r}}^{j}}\right)$.

$$
\begin{gathered}
\forall\, G : \mathord{\text{HasGoodReduction}}\left(\mathord{\text{x.B}}, \mathord{\text{x.multiplier}}, v, \mathord{\text{D.r}}\right),\; \mathord{\text{bicharacter}}, j, \\
\mathord{\text{\_root\_.formSpan}}\left(\mathord{\text{\_}}, \mathord{\text{x.thetaCoord}}, \mathord{\text{D.r}}^{j}\right) = \mathord{\text{G.pow}}\left(j\right).\mathord{\text{normBall}}\left(\mathord{\text{x.thetaCoord}}\left(\mathord{\text{bicharacter}}\right)^{\mathord{\text{D.r}}^{j}}\right)
\end{gathered}
$$

**Lean declaration (line 292)**

```lean
lemma formSpan_eq_normBall (G : HasGoodReduction x.B x.multiplier v D.r) bicharacter j :
  _root_.formSpan _ x.thetaCoord (D.r ^ j) = (G.pow j).normBall (x.thetaCoord bicharacter ^ D.r ^
  j)
```

## `thetaCoord_vector_ne_zero`

> The theta functions θ_t, t in T, have no common zero: for every z in V the vector (θ_t(z))_t
> is non-zero.

**Lemma**

For any parameter $z$, $\left(\mathord{\text{x.thetaCoord}}\left(\mathord{\cdot}, z\right)\right)$ does not equal $0$.

$$
\begin{gathered}
\forall\, z, \\
\left(\mathord{\text{x.thetaCoord}}\left(\mathord{\cdot}, z\right)\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 305)**

```lean
lemma thetaCoord_vector_ne_zero z : (x.thetaCoord · z) ≠ 0
```

## Lean context

```lean
noncomputable section

open CategoryTheory Fint Pi ComplexOrder

open AddSubgroup Submodule Complex Function NumberField AddChar Set thetaSpace IsAppellHumbert PEL

variable {E n} {v : Valuation ℂ NNReal} [Field E] [CMBase E] [Fintype.{0} n] (D : PEL E)

variable {D g ℓ y z V} [FinComplexSpace V] (x : PeriodMap D g ℓ V) (s t : D.T) {u S S'}

variable (D g ℓ V) in

namespace PeriodMap

attribute [local simp] torsionLift periodPoint canonicalMultiplier RealComplexForm.riemannPhase
  thetaShift_apply map_add_eq_mul map_neg_eq_inv ne_of_gt
  Nat.mul_add_div map_nsmul_eq_pow add_mul toRealVectors_injective frameTorsionClass_surjective

attribute [local simp ←] fourierChar_eq_one

attribute [instance] isPosRiemann

variable {s t}

attribute [irreducible] thetaCoord bicharacter
```
