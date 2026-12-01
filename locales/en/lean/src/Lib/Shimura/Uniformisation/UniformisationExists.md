# Mathematical notes on `UniformisationExists.lean`

Source file `src/Lib/Shimura/Uniformisation/UniformisationExists.lean`

Declarations identified: 11.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
> (known result; see Lib.Shimura.Uniformisation.AppellHumbert).
> 
> Part of: Abelian schemes: isogenies finite flat, [m]*L = L^{m²}, Cartier, unramified torsion (known
> result; see Lib.Shimura.AbelianScheme.ThetaFamily).
> 
> This file: Smooth is geometrically reduced; an abelian scheme over an algebraically closed field is
> integral. Torsion section of
> invertible order vanishing somewhere vanishes (unramified torsion). Rigidified line bundles descend
> along fpqc covers; pairing identities descend along isogenies. A complex abelian variety is a
> complex torus: charts, compactness, uniformisation.

## `isReduced_of_etale`

**Lemma**

For any parameter $A$, $B$, parameter of type $\mathord{\text{Algebra}}\left(A, B\right)$ $\mathord{\text{\_}}$, parameter of type $\mathord{\text{Etale}}\left(A, B\right)$ $\mathord{\text{\_}}$, assuming $A$ is a commutative ring and $B$ is a commutative ring and an instance of $\mathord{\text{IsDomain}}\left(A\right)$ is available, $\mathord{\text{IsReduced}}\left(B\right)$ holds.

$$
\begin{gathered}
\forall\, A, B,\; \left[\mathord{\text{CommRing}}\left(A\right)\right],\; \left[\mathord{\text{CommRing}}\left(B\right)\right],\; \left[\mathord{\text{IsDomain}}\left(A\right)\right],\; \mathord{\text{\_}} : \mathord{\text{Algebra}}\left(A, B\right),\; \mathord{\text{\_}} : \mathord{\text{Etale}}\left(A, B\right), \\
\mathord{\text{IsReduced}}\left(B\right)
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
lemma isReduced_of_etale {A B} [CommRing A] [CommRing B] [IsDomain A] {_ : Algebra A B} (_ : Etale A
    B) : IsReduced B
```

## `Instance 1`

**Typeclass instance**

Given parameter $X$, $Y$, parameter $s$, an instance of $\mathord{@}\mathord{\text{Smooth}}.\{\text{0}\}\left(X, Y, s\right)$ is available, provide an instance of $\mathord{\text{GeometricallyReduced}}\left(s\right)$.

$$
\mathord{\text{GeometricallyReduced}}\left(s\right)
$$

**Lean declaration (line 23)**

```lean
instance {X Y} s [@Smooth.{0} X Y s] : GeometricallyReduced s
```

## `Instance 2`

> An abelian scheme over an algebraically closed field is integral: its points permute its
> finitely many irreducible components.

**Typeclass instance**

Given parameter $k$, $k$ is a field, an instance of $\mathord{\text{IsAlgClosed}}\left(k\right)$ is available, parameter of type $\mathord{\text{Over}}\left(\mathord{\text{Spec}}\left(\left\langle k \right\rangle\right)\right)$ $A$, an instance of $\mathord{\text{IsAbelianScheme}}\left(A\right)$ is available, provide an instance of $\mathord{\text{IsIntegral}}\left(\mathord{\text{A.1}}\right)$.

$$
\mathord{\text{IsIntegral}}\left(\mathord{\text{A.1}}\right)
$$

**Lean declaration (line 31)**

```lean
instance {k} [Field k] [IsAlgClosed k] (A : Over (Spec ⟨k⟩)) [i : IsAbelianScheme A] : IsIntegral
    A.1
```

## `section_eq_zero_of_torsion`

> Let B be an abelian scheme over a local ring R and m a natural number invertible in R. A
> section x with mx = 0 that vanishes at some field-valued point of Spec R is zero.

**Lemma**

For any parameter $R$, $K$, $g$, parameter of type $\mathord{\text{Over}}\left(\mathord{\text{Spec}}\left(\left\langle R \right\rangle\right)\right)$ $B$, parameter of type $\mathord{\text{SmoothOfRelativeDimension}}\left(g, \mathord{\text{B.hom}}\right)$ $\mathord{\text{hd}}$, natural number $m$, parameter of type $\mathord{\text{IsUnit}}\left(\left(m : R\right)\right)$ $u$, parameter $x$, parameter of type $\mathord{\text{Spec}}\left(\left\langle K \right\rangle\right) \longrightarrow \mathord{\text{\_}}$ $s$, assuming $R$ is a commutative ring and an instance of $\mathord{\text{IsLocalRing}}\left(R\right)$ is available and an instance of $\mathord{\text{IsAbelianScheme}}\left(B\right)$ is available and $m \cdot x$ equals $\left(0 : \mathord{\text{\_}} \longrightarrow B\right)$ (denoted by $e$) and $K$ is a commutative ring and an instance of $\mathord{\text{Nontrivial}}\left(K\right)$ is available and $\mathord{\text{toUnit}}\left(\mathord{\text{.mk}}\left(s\right)\right) \gg x$ equals $0$ (denoted by $h$), $x$ equals $0$.

$$
\begin{gathered}
\forall\, R, K, g,\; \left[\mathord{\text{CommRing}}\left(R\right)\right],\; \left[\mathord{\text{IsLocalRing}}\left(R\right)\right],\; B : \mathord{\text{Over}}\left(\mathord{\text{Spec}}\left(\left\langle R \right\rangle\right)\right),\; \left[\mathord{\text{IsAbelianScheme}}\left(B\right)\right],\; \mathord{\text{hd}} : \mathord{\text{SmoothOfRelativeDimension}}\left(g, \mathord{\text{B.hom}}\right),\; m\in \mathbb{N},\; u : \mathord{\text{IsUnit}}\left(\left(m : R\right)\right),\; x,\; e : m \cdot x = \left(0 : \mathord{\text{\_}} \longrightarrow B\right),\; \left[\mathord{\text{CommRing}}\left(K\right)\right],\; \left[\mathord{\text{Nontrivial}}\left(K\right)\right],\; s : \mathord{\text{Spec}}\left(\left\langle K \right\rangle\right) \longrightarrow \mathord{\text{\_}},\; h : \mathord{\text{toUnit}}\left(\mathord{\text{.mk}}\left(s\right)\right) \gg x = 0, \\
x = 0
\end{gathered}
$$

**Lean declaration (line 50)**

```lean
lemma section_eq_zero_of_torsion {R K g} [CommRing R] [IsLocalRing R] {B : Over (Spec ⟨R⟩)}
    [IsAbelianScheme B] (hd : SmoothOfRelativeDimension g B.hom) {m : ℕ} (u : IsUnit (m : R)) {x}
    (e : m • x = (0 : _ ⟶ B)) [CommRing K] [Nontrivial K] {s : Spec ⟨K⟩ ⟶ _} (h : toUnit (.mk s) ≫ x
    = 0) : x = 0
```

## `eq_pull_zero_section`

> Let A' be a base change to S of an abelian variety, and f : A → A₁ flat, surjective,
> quasi-compact over S. A class in Pic(A₁ × A') that is trivial on A × A' equals its pull-back along
> (x, a) ↦ (x, 0).

This declaration is shown in the original Lean. Expected ), found ▷.

**Lean declaration (line 78)**

```lean
lemma eq_pull_zero_section c (h : pull (f ▷ A').1 c = 0) : c = pull (A₁ ◁ 0).1 c := by
  obtain ⟨_, L⟩ := c; have ⟨u, hu⟩ := exists_isFrame_of_picClass_eq_zero h
  have H {T b} (a : T ⟶ _) (e : a ≫ f ▷ A' = b) := congr(L.pull $e.1) ▸ hu.pull a.1
  have hw := hu.mul (H _ (whisker_exchange _ 0)).inv
  refine picClass_eq_iff.2 (@exists_isFrame_of_fpqc _ _ _ _ _ ?_ ?_ ?_ _ hw fun i B t t' E m ↦ ?_)
  iterate 3 apply_rules [MorphismProperty.overPullbackMap]
  have ⟨s, G⟩ : ∃ s, ∃ y x : mk (Y := Spec B) s ⟶ _, x.1 = t ∧ y.1 = t' :=
    ⟨_, homMk _, homMk _ (by simpa using E =≫ hom _), rfl, rfl⟩
  obtain ⟨⟨y, z⟩, ⟨x, _⟩, rfl, rfl⟩ := homEquivToProd.symm.surjective.exists₂.1 G
  obtain ⟨E, _⟩ := congrArg homEquivToProd (OverMorphism.ext E : _ ≫ _ = _ ≫ _), hw.2 i B _ m
  have ⟨r, hr⟩ := (H (y ▷ _) rfl).exists_eq_mul (H (x ▷ _) (by aesop)).1
  have H j a h := (hr j _ (lift (𝟙 (mk s)) a).1 h).trans congr($(hasConstFunctions_of_isPullback
    (.paste_horiz (.flip
    (.of_hasPullback ..)) hp) r _ _ (lift (𝟙 _) z).1 (by simp [Limits.pullback.lift_fst])) * _)
  simp_all [← comp_left, -lift_left]; grind
```

## `pairing_eq_of_fpqc_cover`

> Let A' be a base change of an abelian variety, f : A → A₁ flat, surjective, quasi-compact,
> and b, b' homomorphisms on A'. If ⟨a(x), b(y)⟩_c = ⟨a'(x), b'(y)⟩_c' for all points x of A₁
> factoring through f and y of A', it holds for all x.

**Lemma**

For any parameter $c$, $c'$, parameter $a$, parameter of type $\mathord{\text{\_}} \longrightarrow B$ $b$, parameter $a'$, parameter of type $A' \longrightarrow B'$ $b'$, parameter $T$, parameter of type $T \longrightarrow \mathord{\text{A₁}}$ $x$, parameter $y$, assuming an instance of $\mathord{\text{IsAdditive}}\left(b\right)$ is available and an instance of $\mathord{\text{IsAdditive}}\left(b'\right)$ is available and For any parameter $T$, parameter of type $T \longrightarrow A$ $x$, parameter $y$, $\mathord{\text{pairing}}\left(c, x \gg f \gg a, y \gg b\right)$ equals $\mathord{\text{pairing}}\left(c', x \gg f \gg a', y \gg b'\right)$ (denoted by $h$), $\mathord{\text{c.pairing}}\left(x \gg a, y \gg b\right)$ equals $\mathord{\text{c'.pairing}}\left(x \gg a', y \gg b'\right)$.

$$
\begin{gathered}
\forall\, c, c',\; a,\; b : \mathord{\text{\_}} \longrightarrow B,\; \left[\mathord{\text{IsAdditive}}\left(b\right)\right],\; a',\; b' : A' \longrightarrow B',\; \left[\mathord{\text{IsAdditive}}\left(b'\right)\right],\; h : \forall\, T,\;x : T \longrightarrow A,\;y,\quad \mathord{\text{pairing}}\left(c, x \gg f \gg a, y \gg b\right) = \mathord{\text{pairing}}\left(c', x \gg f \gg a', y \gg b'\right),\; T,\; x : T \longrightarrow \mathord{\text{A₁}},\; y, \\
\mathord{\text{c.pairing}}\left(x \gg a, y \gg b\right) = \mathord{\text{c'.pairing}}\left(x \gg a', y \gg b'\right)
\end{gathered}
$$

**Lean declaration (line 97)**

```lean
lemma pairing_eq_of_fpqc_cover {c c'} a (b : _ ⟶ B) [IsAdditive b] a' (b' : A' ⟶ B') [IsAdditive b']
  (h : ∀ ⦃T⦄ (x : T ⟶ A) y, pairing c (x ≫ f ≫ a) (y ≫ b) =
  pairing c' (x ≫ f ≫ a') (y ≫ b')) ⦃T⦄ (x : T ⟶ A₁) y : c.pairing (x ≫ a) (y ≫ b) =
  c'.pairing (x ≫ a') (y ≫ b')
```

## `Instance 3`

> The classical topology.

**Typeclass instance**

provide an instance of $\mathord{\text{TopologicalSpace}}\left(\mathord{\text{ComplexPoint}}\left(A\right)\right)$.

$$
\mathord{\text{TopologicalSpace}}\left(\mathord{\text{ComplexPoint}}\left(A\right)\right)
$$

**Lean declaration (line 112)**

```lean
instance : TopologicalSpace (ComplexPoint A)
```

## `continuousAt_complexPoint_iff`

**Lemma**

$\mathord{\text{ContinuousAt}}\left(\gamma, \mathord{\text{t₀}}\right)$ holds if and only if $\mathord{\text{HasGermAt}}\left(\left(\mathord{\text{ContinuousAt}}\left(\mathord{\cdot}, \mathord{\text{t₀}}\right)\right), \left(\gamma\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}\right), \mathord{\text{t₀}}\right)$ holds.

$$
\mathord{\text{ContinuousAt}}\left(\gamma, \mathord{\text{t₀}}\right) \iff \mathord{\text{HasGermAt}}\left(\left(\mathord{\text{ContinuousAt}}\left(\mathord{\cdot}, \mathord{\text{t₀}}\right)\right), \left(\gamma\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}\right), \mathord{\text{t₀}}\right)
$$

**Lean declaration (line 115)**

```lean
lemma continuousAt_complexPoint_iff : ContinuousAt γ t₀ ↔
  HasGermAt (ContinuousAt · t₀) (γ · |>.1) t₀
```

## `exists_holomorphic_chart`

> A smooth ℂ-scheme of dimension d has at each complex point x a chart φ to ℂ^d, with
> holomorphic local inverse ψ; φ takes holomorphic families through x to analytic maps, with
> zero derivative in directions where the family is constant to first order.

**Lemma**

For any parameter of type $\mathord{\text{SmoothOfRelativeDimension}}\left(d, \mathord{\text{A.hom}}\right)$ $\mathord{\text{hd}}$, parameter $x$, There exists parameter $\mathord{\text{ᵉ}}$, parameter $\varphi$, parameter of type $\left(\mathord{\text{Fin}}\left(d\right) \to \mathbb{C}\right) \to \mathord{\text{ComplexPoint}}\left(A\right)$ $\psi$ such that $\varphi\left(x\right)$ equals $0$ and ((For any parameter $\mathord{\text{ᶠ}}$, $y$, $\mathord{\text{in}}$, $\mathord{\text{𝓝}}$, $x$, $\psi\left(\varphi\left(y\right)\right)$ equals $y$ and $\mathord{\text{ContinuousAt}}\left(\varphi, y\right)$ holds) and ($\varphi \circ \psi$ equals $\mathord{\text{ᶠ}}\left[\mathord{\text{𝓝}}\left(0\right)\right]\left(\mathord{\text{id}}\right)$ and ($\mathord{\text{HolomorphicAt}}\left(\left(\psi\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}\right), 0\right)$ holds and (For any parameter $P$, parameter $\gamma$, parameter of type $P$ $w$, assuming an instance of $\mathord{\text{FinComplexSpace}}\left(P\right)$ is available, if $\gamma\left(w\right)$ equals $x$ and $\mathord{\text{HolomorphicAt}}\left(\left(\gamma\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}\right), w\right)$ holds, then $\mathord{\text{AnalyticAt}}\left(\mathbb{C}, \varphi \circ \gamma, w\right)$ holds and (For any parameter $v$, if $\mathord{\text{IsFirstOrderConst}}\left(\left(\gamma\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}\right), w, v\right)$ holds, then $\mathord{\text{fderiv}}\left(\mathbb{C}, \varphi \circ \gamma, w, v\right)$ equals $0$))))).

$$
\begin{gathered}
\forall\, \mathord{\text{hd}} : \mathord{\text{SmoothOfRelativeDimension}}\left(d, \mathord{\text{A.hom}}\right),\; x, \\
\exists\, \mathord{\text{ᵉ}},\;\varphi,\;\psi : \left(\mathord{\text{Fin}}\left(d\right) \to \mathbb{C}\right) \to \mathord{\text{ComplexPoint}}\left(A\right),\quad \varphi\left(x\right) = 0 \land \left(\forall\, \mathord{\text{ᶠ}}, y, \mathord{\text{in}}, \mathord{\text{𝓝}}, x,\quad \psi\left(\varphi\left(y\right)\right) = y \land \mathord{\text{ContinuousAt}}\left(\varphi, y\right)\right) \land \varphi \circ \psi = \mathord{\text{ᶠ}}\left[\mathord{\text{𝓝}}\left(0\right)\right]\left(\mathord{\text{id}}\right) \land \mathord{\text{HolomorphicAt}}\left(\left(\psi\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}\right), 0\right) \land \left(\forall\, P,\;\left[\mathord{\text{FinComplexSpace}}\left(P\right)\right],\;\gamma,\;w : P,\quad \gamma\left(w\right) = x \Longrightarrow \mathord{\text{HolomorphicAt}}\left(\left(\gamma\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}\right), w\right) \Longrightarrow \mathord{\text{AnalyticAt}}\left(\mathbb{C}, \varphi \circ \gamma, w\right) \land \left(\forall\, v,\quad \mathord{\text{IsFirstOrderConst}}\left(\left(\gamma\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}\right), w, v\right) \Longrightarrow \mathord{\text{fderiv}}\left(\mathbb{C}, \varphi \circ \gamma, w, v\right) = 0\right)\right)
\end{gathered}
$$

**Lean declaration (line 123)**

```lean
lemma exists_holomorphic_chart (hd : SmoothOfRelativeDimension d A.hom) x :
    ∃ᵉ (φ) (ψ : (Fin d → ℂ) → ComplexPoint A), φ x = 0 ∧
  (∀ᶠ y in 𝓝 x, ψ (φ y) = y ∧ ContinuousAt φ y) ∧ φ ∘ ψ =ᶠ[𝓝 0] id ∧ HolomorphicAt (ψ · |>.1) 0 ∧
  ∀ {P} [FinComplexSpace P] {γ} {w : P}, γ w = x → HolomorphicAt (γ · |>.1) w →
  AnalyticAt ℂ (φ ∘ γ) w ∧ ∀ v, IsFirstOrderConst (γ · |>.1) w v → fderiv ℂ (φ ∘ γ) w v = 0
```

## `LineBundle.IsProjEmbedding.compactSpace_complexPoint`

> The complex points of a ℂ-scheme with a closed embedding in projective space form a compact
> space.

**Lemma**

For any parameter of type $\mathord{\text{N.IsProjEmbedding}}\left(\mathord{\text{A.hom}}\right)$ $\mathord{\text{hN}}$, $\mathord{\text{CompactSpace}}\left(\mathord{\text{ComplexPoint}}\left(A\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hN}} : \mathord{\text{N.IsProjEmbedding}}\left(\mathord{\text{A.hom}}\right), \\
\mathord{\text{CompactSpace}}\left(\mathord{\text{ComplexPoint}}\left(A\right)\right)
\end{gathered}
$$

**Lean declaration (line 173)**

```lean
lemma LineBundle.IsProjEmbedding.compactSpace_complexPoint (hN : N.IsProjEmbedding A.hom) :
  CompactSpace (ComplexPoint A)
```

## `LineBundle.IsProjEmbedding.nonempty_uniformisation`

> Uniformisation: an abelian variety A over ℂ, smooth of relative dimension d and embedded in
> projective space by a linear system N, admits a uniformisation ℂ^d/L ≅ A(ℂ).

**Lemma**

For any parameter of type $\mathord{\text{N.IsProjEmbedding}}\left(\mathord{\text{A.hom}}\right)$ $\mathord{\text{hN}}$, parameter of type $\mathord{\text{SmoothOfRelativeDimension}}\left(d, \mathord{\text{A.hom}}\right)$ $\mathord{\text{hd}}$, assuming an instance of $\mathord{\text{IsAbelianScheme}}\left(A\right)$ is available, $\mathord{\text{Nonempty}}\left(\mathord{\text{Uniformisation}}\left(A, \mathord{\text{Fin}}\left(d\right) \to \mathbb{C}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsAbelianScheme}}\left(A\right)\right],\; \mathord{\text{hN}} : \mathord{\text{N.IsProjEmbedding}}\left(\mathord{\text{A.hom}}\right),\; \mathord{\text{hd}} : \mathord{\text{SmoothOfRelativeDimension}}\left(d, \mathord{\text{A.hom}}\right), \\
\mathord{\text{Nonempty}}\left(\mathord{\text{Uniformisation}}\left(A, \mathord{\text{Fin}}\left(d\right) \to \mathbb{C}\right)\right)
\end{gathered}
$$

**Lean declaration (line 194)**

```lean
lemma LineBundle.IsProjEmbedding.nonempty_uniformisation [IsAbelianScheme A] (hN : N.IsProjEmbedding
  A.hom) (hd : SmoothOfRelativeDimension d A.hom) : Nonempty (Uniformisation A (Fin d → ℂ))
```

## Lean context

```lean
section

open CategoryTheory AlgebraicGeometry Algebra MorphismProperty TensorProduct Set LocallyOfFiniteType

open CartesianMonoidalCategory IsLocalRing Ideal Ideal.Quotient Spec AddMonObj

end

attribute [-simp] CategoryTheory.MonoidalPreadditive.whiskerLeft_zero

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Over LineBundle Pic

variable {k} [Field k] {A₀ : Over (Spec ⟨k⟩)} [IsAbelianScheme A₀] [IsIntegral A₀.left] {S}
  {A A₁ A' B B' : Over S} [AddObj A'] [AddObj B] [AddObj B'] {p q}
  (hp : IsPullback p A'.hom A₀.hom q) (f : A ⟶ A₁) [Flat f.1] [Surjective f.1] [QuasiCompact f.1]

include hp

omit hp

open AnalyticAt ContinuousLinearEquiv Fint PointFn IsLocalRing Matrix MvPolynomial TopologicalSpace
  Topology ContinuousLinearMap.HasRightInverse

variable {A : _} {T ι d t₀} [TopologicalSpace T] {γ : T → ComplexPoint A} [Finite ι] {N :
  LineBundle A.left ι}
```
