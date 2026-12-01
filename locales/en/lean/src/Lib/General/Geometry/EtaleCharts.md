# Mathematical notes on `EtaleCharts.lean`

Source file `src/Lib/General/Geometry/EtaleCharts.lean`

Declarations identified: 29.
Declarations shown in the original Lean: 10.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic geometry (textbook or folklore).
> 
> This file: Charts with étale coordinates on functors: lifting criterion, shrinking, products,
> intersections, atlases.

## `Instance 1`

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 17)**

```lean
instance [IsSepFunctor X] [IsSepFunctor Y] : IsSepFunctor (X ⊗ Y) := ⟨fun _ _ _ ↦ ⟨_, fun _ _ ↦ by
  erw [Prod.ext_iff, sup_le_iff]; repeat erw [(IsSepFunctor.exists_ideal ..).choose_spec]⟩⟩
```

## `CommAlg.toAway`

> The localisation map A → A[1/g] of k-algebras.

**Abbreviation**

Given parameter of type $A$ $g$, define $\mathord{\text{CommAlg.toAway}}\left(g\right)$ as $\mathord{\text{ofHom}}\left(\mathord{\text{IsScalarTower.toAlgHom}}\left(k, A, \mathord{\text{Localization.Away}}\left(g\right)\right)\right)$.

$$
\mathord{\text{CommAlg.toAway}}\left(g\right) = \mathord{\text{ofHom}}\left(\mathord{\text{IsScalarTower.toAlgHom}}\left(k, A, \mathord{\text{Localization.Away}}\left(g\right)\right)\right)
$$

**Lean declaration (line 21)**

```lean
abbrev CommAlg.toAway (g : A) := ofHom (IsScalarTower.toAlgHom k A (Localization.Away g))
```

## `CommAlg.exists_toAway_comp_iff`

**Lemma**

For any parameter $g$, parameter of type $A \longrightarrow B$ $\varphi$, (There exists parameter $\chi$ such that $\mathord{\text{toAway}}\left(g\right) \gg \chi$ equals $\varphi$) if and only if $\mathord{\text{IsUnit}}\left(\varphi\left(g\right)\right)$ holds.

$$
\begin{gathered}
\forall\, g,\; \varphi : A \longrightarrow B, \\
\left(\exists\, \chi,\quad \mathord{\text{toAway}}\left(g\right) \gg \chi = \varphi\right) \iff \mathord{\text{IsUnit}}\left(\varphi\left(g\right)\right)
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma CommAlg.exists_toAway_comp_iff g (φ : A ⟶ B) : (∃ χ, toAway g ≫ χ = φ) ↔ IsUnit (φ g)
```

## `EtaleChart.point_mem_locus`

**Lemma**

$\mathord{\text{a.point}}$ belongs to $\mathord{\text{a.locus}}\left(\mathord{\text{\_}}\right)$.

$$
\mathord{\text{a.point}} \in \mathord{\text{a.locus}}\left(\mathord{\text{\_}}\right)
$$

**Lean declaration (line 26)**

```lean
lemma EtaleChart.point_mem_locus : a.point ∈ a.locus _
```

## `EtaleChart.isOpenSub_of_le_locus`

> Let a be a chart of a functor X on algebras over a commutative ring k. A subfunctor V of X that
> is contained in the image of a and open in that image is open in X.

**Lemma**

For any parameter $V$, parameter of type $\mathord{\text{IsOpenSub}}\left(\mathord{\text{V.preimage}}\left(\mathord{\text{a.locus.ι}}\right)\right)$ $o$, assuming $V$ is less than or equal to $\mathord{\text{a.locus}}$ (denoted by $h$), $\mathord{\text{IsOpenSub}}\left(V\right)$ holds.

$$
\begin{gathered}
\forall\, V,\; h : V \le \mathord{\text{a.locus}},\; o : \mathord{\text{IsOpenSub}}\left(\mathord{\text{V.preimage}}\left(\mathord{\text{a.locus.ι}}\right)\right), \\
\mathord{\text{IsOpenSub}}\left(V\right)
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma EtaleChart.isOpenSub_of_le_locus {V} (h : V ≤ a.locus) (o : IsOpenSub (V.preimage
  a.locus.ι)) : IsOpenSub V
```

## `polyEval`

> The ring homomorphism k[X_i] → R sending X_i to x_i.

**Abbreviation**

define $\mathord{\text{polyEval}}$ as $\mathord{\text{aeval}}\left(\left(R := k\right), x\right).1$.

$$
\mathord{\text{polyEval}} = \mathord{\text{aeval}}\left(\left(R := k\right), x\right).1
$$

**Lean declaration (line 40)**

```lean
abbrev polyEval := (aeval (R := k) x).1
```

## `EtaleChart.polyAlgebra`

> The ring of a chart a as an algebra over the polynomial ring k[X_1, …, X_d], with X_i sent
> to the i-th coordinate of a.

**Abbreviation**

define $\mathord{\text{EtaleChart.polyAlgebra}}$ as $\mathord{\text{polyEval}}\left(\mathord{\text{a.coordinate}}\right).\mathord{\text{toAlgebra}}$.

$$
\mathord{\text{EtaleChart.polyAlgebra}} = \mathord{\text{polyEval}}\left(\mathord{\text{a.coordinate}}\right).\mathord{\text{toAlgebra}}
$$

**Lean declaration (line 44)**

```lean
abbrev EtaleChart.polyAlgebra := (polyEval a.coordinate).toAlgebra
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{Smooth}}\left(k, \mathord{\text{a.R}}\right)$.

$$
\mathord{\text{Smooth}}\left(k, \mathord{\text{a.R}}\right)
$$

**Lean declaration (line 48)**

```lean
instance : Smooth k a.R
```

## `etale_polyEval_iff`

> Infinitesimal criterion: for k Noetherian, R of finite type and finitely many x_i ∈ R,
> k[X_i] → R, X_i ↦ x_i, is étale iff each ζ: R → A lifts uniquely along square-zero
> extensions B → A of k-algebras once lifts of the ζ(x_i) are prescribed.

**Lemma**

assuming an instance of $\mathord{\text{FiniteType}}\left(k, R\right)$ is available, $\mathord{\text{polyEval}}\left(x\right).\mathord{\text{Etale}}$ holds if and only if (For any parameter $A$, $B$, parameter of type $B \longrightarrow A$ $\pi$, if $\mathord{\text{IsSquareZero}}\left(\pi\right)$ holds, then For any parameter $\zeta$, parameter of type $\mathord{\text{\_}} \to B$ $b$, if (For any parameter $i$, $\pi\left(b\left(i\right)\right)$ equals $\zeta\left(x\left(i\right)\right)$), then There is a unique parameter $s$ such that $s \gg \pi$ equals $\zeta$ and (For any parameter $i$, $s\left(x\left(i\right)\right)$ equals $b\left(i\right)$)).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{FiniteType}}\left(k, R\right)\right], \\
\mathord{\text{polyEval}}\left(x\right).\mathord{\text{Etale}} \iff \left(\forall\, A, B,\;\pi : B \longrightarrow A,\quad \mathord{\text{IsSquareZero}}\left(\pi\right) \Longrightarrow \left(\forall\, \zeta,\;b : \mathord{\text{\_}} \to B,\quad \left(\forall\, i,\quad \pi\left(b\left(i\right)\right) = \zeta\left(x\left(i\right)\right)\right) \Longrightarrow \left(\exists!\, s,\quad s \gg \pi = \zeta \land \left(\forall\, i,\quad s\left(x\left(i\right)\right) = b\left(i\right)\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 55)**

```lean
lemma etale_polyEval_iff [FiniteType k R] : (polyEval x).Etale ↔ ∀ ⦃A B⦄ (π : B ⟶ A),
  IsSquareZero π → ∀ ζ (b : _ → B),
  (∀ i, π (b i) = ζ (x i)) → ∃! s, s ≫ π = ζ ∧ ∀ i, s (x i) = b i
```

## `EtaleChart.lift_unique`

**Lemma**

For any parameter of type $B \longrightarrow A$ $\pi$, parameter of type $\mathord{\text{IsSquareZero}}\left(\pi\right)$ $h$, parameter $s$, $t$, assuming $s \gg \pi$ equals $t \gg \pi$ (denoted by $e$) and For any parameter $i$, $s\left(\mathord{\text{a.coordinate}}\left(i\right)\right)$ equals $t\left(\mathord{\text{a.coordinate}}\left(i\right)\right)$ (denoted by $H$), $s$ equals $t$.

$$
\begin{gathered}
\forall\, \pi : B \longrightarrow A,\; h : \mathord{\text{IsSquareZero}}\left(\pi\right),\; s, t,\; e : s \gg \pi = t \gg \pi,\; H : \forall\, i,\quad s\left(\mathord{\text{a.coordinate}}\left(i\right)\right) = t\left(\mathord{\text{a.coordinate}}\left(i\right)\right), \\
s = t
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma EtaleChart.lift_unique {π : B ⟶ A} (h : IsSquareZero π) {s t} (e : s ≫ π = t ≫ π) (H : ∀ i,
  s (a.coordinate i) = t (a.coordinate i)) :
  s = t
```

## `EtaleChart.restrict`

> For a chart a and φ from its ring to a finite-type algebra R, the chart on R with
> transported point and coordinates, provided Spec R embeds as an open subfunctor.

This declaration is shown in the original Lean. Unsupported term have.

**Lean declaration (line 78)**

```lean
def EtaleChart.restrict [FiniteType k R] {φ y} (e : X.map φ a.point = y) i h :=
  mk R y (φ ∘ _) (etale_polyEval_iff.2
  fun _ _ _ S _ _ l ↦ have ⟨s, hs, H⟩ := etale_polyEval_iff.1 a.etale _ S (_ ≫ _) _ l
  by obtain ⟨⟨⟩, ⟨t⟩, ht⟩ := e,
       h.mem_of_isSquareZero _ S _ ⟨_, e ▸ X.map_comp_apply .. ▸ hs.1 ▸ map_comp_apply ..⟩
     cases a.eq_comp_of_map_point_eq _ ht.symm
     use t; simp_rw [← (i _).eq_iff, ← map_comp_apply, (injective ..).eq_iff]; bound) i h
```

## `EtaleChart.away`

> For a chart a of X and an element g of its ring R, the chart on R[1/g] with the images of
> the point and coordinates of a.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 88)**

```lean
def EtaleChart.away g := a.restrict (φ := CommAlg.toAway g) rfl (fun _ _ _ e ↦ by
  ext; congrm $(a.eq_comp_of_map_point_eq _ ((map_comp_apply ..).trans e)) _) (a.isOpenSub_of_le_locus
  (fun | _, _, ⟨_, rfl⟩ => a.locus.2 _ ⟨_, rfl⟩) fun | _, ⟨_, _, rfl⟩ => ⟨span {_}, fun _ φ ↦
      ULift.exists.trans (by simpa [← (injective ..).eq_iff] using! CommAlg.exists_toAway_comp_iff g (_ ≫ φ))⟩)
```

## `EtaleChart.mem_locus_away`

**Lemma**

For any parameter $g$, $\varphi$, $\mathord{\text{X.map}}\left(\varphi, \mathord{\text{a.point}}\right)$ belongs to $\mathord{\text{a.away}}\left(g\right).\mathord{\text{locus}}\left(B\right)$ if and only if $\mathord{\text{IsUnit}}\left(\varphi\left(g\right)\right)$ holds.

$$
\begin{gathered}
\forall\, g, \varphi, \\
\mathord{\text{X.map}}\left(\varphi, \mathord{\text{a.point}}\right) \in \mathord{\text{a.away}}\left(g\right).\mathord{\text{locus}}\left(B\right) \iff \mathord{\text{IsUnit}}\left(\varphi\left(g\right)\right)
\end{gathered}
$$

**Lean declaration (line 93)**

```lean
lemma EtaleChart.mem_locus_away g φ : X.map φ a.point ∈ (a.away g).locus B ↔ IsUnit (φ g)
```

## `IsOpenSub.exists_chart_le`

> Charts can be shrunk: if U ⊂ X is open, charts of dimension d cover the points of X in
> fields, and x ∈ U(A) with A a field, then x lies in a chart of dimension d contained in U.

**Lemma**

For any parameter $U$, $x$, parameter of type $\mathord{\text{IsOpenSub}}\left(U\right)$ $o$, parameter of type $\mathord{\text{IsField}}\left(A\right)$ $l$, assuming an instance of $\mathord{\text{IsChartCovered}}\left(d, X\right)$ is available and $x$ belongs to $U\left(A\right)$ (denoted by $m$), There exists parameter of type $\mathord{\text{EtaleChart}}\left(d, X\right)$ $a$ such that $x$ belongs to $\mathord{\text{a.locus}}\left(A\right)$ and $\mathord{\text{a.point}}$ belongs to $U\left(\mathord{\text{\_}}\right)$.

$$
\begin{gathered}
\forall\, U, x,\; o : \mathord{\text{IsOpenSub}}\left(U\right),\; l : \mathord{\text{IsField}}\left(A\right),\; \left[\mathord{\text{IsChartCovered}}\left(d, X\right)\right],\; m : x \in U\left(A\right), \\
\exists\, a : \mathord{\text{EtaleChart}}\left(d, X\right),\quad x \in \mathord{\text{a.locus}}\left(A\right) \land \mathord{\text{a.point}} \in U\left(\mathord{\text{\_}}\right)
\end{gathered}
$$

**Lean declaration (line 98)**

```lean
lemma IsOpenSub.exists_chart_le {U x} (o : IsOpenSub U) (l : IsField A) [IsChartCovered d X] (m :
  x ∈ U A) : ∃ a : EtaleChart d X, x ∈ a.locus A ∧ a.point ∈ U _
```

## `tensorInl`

> For commutative k-algebras A and B, the k-algebra map A → A ⊗_k B, a ↦ a ⊗ 1, as a morphism
> in `CommAlg` k.

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 105)**

```lean
abbrev tensorInl : A ⟶ of k (A ⊗[k] B) := ofHom includeLeft
```

## `tensorInr`

> For commutative k-algebras A and B, the k-algebra map B → A ⊗_k B, b ↦ 1 ⊗ b, as a morphism
> in `CommAlg` k.

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 109)**

```lean
abbrev tensorInr : B ⟶ of k (A ⊗[k] B) := ofHom includeRight
```

## `existsUnique_tensor_desc`

**Lemma**

For any parameter of type $A \longrightarrow R$ $\varphi$, parameter of type $B \longrightarrow R$ $\psi$, There is a unique parameter $\chi$ such that $\mathord{\text{tensorInl}} \gg \chi$ equals $\varphi$ and $\mathord{\text{tensorInr}} \gg \chi$ equals $\psi$.

$$
\begin{gathered}
\forall\, \varphi : A \longrightarrow R,\; \psi : B \longrightarrow R, \\
\exists!\, \chi,\quad \mathord{\text{tensorInl}} \gg \chi = \varphi \land \mathord{\text{tensorInr}} \gg \chi = \psi
\end{gathered}
$$

**Lean declaration (line 112)**

```lean
lemma existsUnique_tensor_desc (φ : A ⟶ R) (ψ : B ⟶ R) : ∃! χ, tensorInl ≫ χ = φ ∧ tensorInr ≫ χ =
  ψ
```

## `range_pointMap_prod`

**Lemma**

$\mathord{\text{.range}}\left(\mathord{\text{pointMap}}\left(\left(\mathord{\text{X.map}}\left(\mathord{\text{tensorInl}}, \mathord{\text{a.point}}\right), \mathord{\text{Y.map}}\left(\mathord{\text{tensorInr}}, \mathord{\text{b.point}}\right)\right)\right)\right)$ equals $\mathord{\text{a.locus.preimage}}\left(\mathord{\text{fst}}\,\ldots\right) \sqcap \mathord{\text{b.locus.preimage}}\left(\mathord{\text{snd}}\,\ldots\right)$.

$$
\mathord{\text{.range}}\left(\mathord{\text{pointMap}}\left(\left(\mathord{\text{X.map}}\left(\mathord{\text{tensorInl}}, \mathord{\text{a.point}}\right), \mathord{\text{Y.map}}\left(\mathord{\text{tensorInr}}, \mathord{\text{b.point}}\right)\right)\right)\right) = \mathord{\text{a.locus.preimage}}\left(\mathord{\text{fst}}\,\ldots\right) \sqcap \mathord{\text{b.locus.preimage}}\left(\mathord{\text{snd}}\,\ldots\right)
$$

**Lean declaration (line 116)**

```lean
lemma range_pointMap_prod : .range (pointMap (X.map tensorInl a.point, Y.map tensorInr b.point)) =
  a.locus.preimage (fst ..) ⊓ b.locus.preimage (snd ..)
```

## `EtaleChart.prod`

> For charts a of X and b of Y, the chart of X×Y on the tensor product of their rings, with
> coordinates x_i⊗1 and 1⊗y_j.

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 123)**

```lean
def EtaleChart.prod := mk _ _
  (append (a.coordinate · ⊗ₜ 1) (1 ⊗ₜ b.coordinate ·)) (have := Smooth.comp k a.R (a.R ⊗[k] b.R)
  etale_polyEval_iff.2 fun _ _ π e ζ _ h ↦ by
    simp_all [forall_fin_add]
    obtain ⟨⟨s, _⟩, t, _⟩ := etale_polyEval_iff.1 a.etale π e (tensorInl ≫ ζ) _ h.1,
      etale_polyEval_iff.1 b.etale π e (tensorInr ≫ ζ) _ h.2
    obtain ⟨χ, ⟨⟨⟩, ⟨⟩⟩, _⟩ := existsUnique_tensor_desc s t
    use χ, ⟨(existsUnique_tensor_desc ..).unique ?_ ⟨rfl, rfl⟩, ?_⟩ <;> bound) (fun _ _ _ e ↦
  (existsUnique_tensor_desc ..).unique (by simpa [← (injective ..).eq_iff] using! Prod.mk.inj e)
  ⟨rfl, rfl⟩) (range_pointMap_prod a _ ▸ (a.isOpenSub.preimage _).inf (b.isOpenSub.preimage _))
```

## `HasAtlas.isChartCovered`

**Typeclass instance**

Given an instance of $\mathord{\text{HasAtlas}}\left(d, X\right)$ is available, provide an instance of $\mathord{\text{IsChartCovered}}\left(d, X\right)$.

$$
\mathord{\text{IsChartCovered}}\left(d, X\right)
$$

**Lean declaration (line 134)**

```lean
instance HasAtlas.isChartCovered [h : HasAtlas d X] : IsChartCovered d X
```

## `IsChartCovered.prod`

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 137)**

```lean
instance IsChartCovered.prod [IsChartCovered d X] [IsChartCovered n Y] :
  IsChartCovered (d + n) (X ⊗ Y) := ⟨fun _ k _ ↦ ⟨.prod .., (range_pointMap_prod ..).ge _
  ⟨(exists_chart _ k _).choose_spec, (exists_chart _ k _).choose_spec⟩⟩⟩
```

## `EtaleChart.exists_locus_eq_inf`

**Lemma**

For any parameter of type $\mathord{\text{EtaleChart}}\left(n, X\right)$ $b$, assuming an instance of $\mathord{\text{IsSepFunctor}}\left(X\right)$ is available, There exists parameter of type $\mathord{\text{EtaleChart}}\left(n, X\right)$ $c$ such that $\mathord{\text{c.locus}}$ equals $\mathord{\text{a.locus}} \sqcap \mathord{\text{b.locus}}$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsSepFunctor}}\left(X\right)\right],\; b : \mathord{\text{EtaleChart}}\left(n, X\right), \\
\exists\, c : \mathord{\text{EtaleChart}}\left(n, X\right),\quad \mathord{\text{c.locus}} = \mathord{\text{a.locus}} \sqcap \mathord{\text{b.locus}}
\end{gathered}
$$

**Lean declaration (line 141)**

```lean
lemma EtaleChart.exists_locus_eq_inf [IsSepFunctor X] (b : EtaleChart n X) : ∃ c : EtaleChart n X,
  c.locus = a.locus ⊓ b.locus
```

## `EtaleChart.nonempty_basis_kaehler`

This declaration is shown in the original Lean. Expected ], found ⁄.

**Lean declaration (line 153)**

```lean
lemma EtaleChart.nonempty_basis_kaehler :
  Nonempty (Module.Basis (Fin d) a.R Ω[a.R⁄k]) := have := a.etale.1
  ⟨(isBaseChange_of_formallyEtale ..).basis (mvPolynomialBasis ..)⟩
```

## `EtaleChart.exists_eq_iff_coordinate_eq`

> For a chart a with ring R there are finitely many pairs (s_j, t_j) in R such that points p,
> q of the chart agree in X exactly when ∑ q(s_j)p(t_j) is a unit and p, q have equal
> coordinates.

This declaration is shown in the original Lean. Unsupported symbol ⊗.

**Lean declaration (line 160)**

```lean
lemma EtaleChart.exists_eq_iff_coordinate_eq : ∃ e, ∀ C (χ : a.R ⊗ a.R ⟶ C),
  X.map χ (a.prod a).point.1 = X.map χ (a.prod a).point.2 ↔
  IsUnit (χ e) ∧ ∀ i, χ (a.coordinate i ⊗ₜ 1 - 1 ⊗ₜ a.coordinate i) = 0 := have := a.etale.toAlgebra
  (elem (MvPolynomial (Fin d) k) _).exists_finset.rec fun T e ↦ ⟨∑ j ∈ T, j.1 ⊗ₜ j.2, fun C χ ↦ by
    have ⟨⟨⟨p, q⟩, _⟩, h⟩ := liftEquiv.surjective χ.hom
    algebraize [polyEval (p ∘ a.coordinate)]; simp [← h, prod, ← map_comp_apply, -Functor.map_comp,
      (injective ..).eq_iff, CommAlgCat.hom_ext_iff]
    use (· ▸ by simpa [lmul_elem] using congr(IsUnit (p (lmul' _ $e)))), fun ⟨u, E⟩ ↦
      ext fun s ↦ u.mul_right_cancel (by simpa [e] using (congr(productMap ⟨_, comp_aeval_apply
      _ _⟩ ⟨_, (funext E ▸ comp_aeval_apply _ q :)⟩ $(one_tmul_mul_elem s))).symm)⟩
```

## `EtaleChart.locus_comap`

**Lemma**

For any parameter $y$, assuming $u\left(\mathord{\text{\_}}, y\right)$ equals $\mathord{\text{a.point}}$ (denoted by $h$), $\mathord{\text{.range}}\left(\mathord{\text{pointMap}}\left(y\right)\right)$ equals $\mathord{\text{a.locus.preimage}}\left(u\right)$.

$$
\begin{gathered}
\forall\, y,\; h : u\left(\mathord{\text{\_}}, y\right) = \mathord{\text{a.point}}, \\
\mathord{\text{.range}}\left(\mathord{\text{pointMap}}\left(y\right)\right) = \mathord{\text{a.locus.preimage}}\left(u\right)
\end{gathered}
$$

**Lean declaration (line 172)**

```lean
lemma EtaleChart.locus_comap {y} (h : u _ y = a.point) : .range (pointMap y) =
  a.locus.preimage u
```

## `EtaleChart.comap`

> For u: Y → X injective on points and a chart a of X whose point is u(y), the chart of Y with
> the same ring and coordinates and the point y.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 177)**

```lean
def EtaleChart.comap y h := mk _ y _ a.etale (fun _ _ _ e ↦ a.injective _ (by
  simpa [h] using congr(u _ $e))) (a.locus_comap u h ▸ a.isOpenSub.preimage _)
```

## `IsChartCovered.comap`

> Let u: Y → X be a monomorphism, with open image, of functors on algebras over a noetherian
> ring k. If charts of dimension d cover the field-valued points of X (`IsChartCovered`), the
> same holds for Y.

**Lemma**

For any parameter of type $\mathord{\text{IsOpenSub}}\left(\mathord{\text{.range}}\left(u\right)\right)$ $o$, assuming an instance of $\mathord{\text{IsChartCovered}}\left(d, X\right)$ is available, $\mathord{\text{IsChartCovered}}\left(d, Y\right)$ holds.

$$
\begin{gathered}
\forall\, \left[h : \mathord{\text{IsChartCovered}}\left(d, X\right)\right],\; o : \mathord{\text{IsOpenSub}}\left(\mathord{\text{.range}}\left(u\right)\right), \\
\mathord{\text{IsChartCovered}}\left(d, Y\right)
\end{gathered}
$$

**Lean declaration (line 183)**

```lean
lemma IsChartCovered.comap [h : IsChartCovered d X] (o : IsOpenSub (.range u)) :
  IsChartCovered d Y
```

## `IsCharting`

> V is locally everything in X, and ℤ[V] lies in every closed class (`IsClosedClass`)
> containing ℤ[h_R] for all charts Spec R of X whose étale coordinates are units.

**Definition of the proposition**

For any parameter of type $\mathord{\text{Subfunctor}}\left(X\right)$ $V$, $\mathord{\text{IsLocallyEverything}}\left(\mathord{\text{forget₂}}\,\ldots, V\right)$ holds and (For any parameter $P$, if $\mathord{\text{IsClosedClass}}\left(P\right)$ holds and (For any parameter $d$, parameter of type $\mathord{\text{EtaleChart}}\left(d, X\right)$ $b$, if (For any parameter $j$, $\mathord{\text{IsUnit}}\left(\mathord{\text{b.coordinate}}\left(j\right)\right)$ holds), then $P\left(\mathord{\text{freeAb}}\left(\mathord{\text{reprBy}}\left(\mathord{\text{b.R}}\right)\right)\right)$ holds), then $P\left(\mathord{\text{freeAb}}\left(\mathord{\text{V.toFunctor}}\right)\right)$ holds).

$$
\begin{gathered}
\forall\, V : \mathord{\text{Subfunctor}}\left(X\right), \\
\mathord{\text{IsLocallyEverything}}\left(\mathord{\text{forget₂}}\,\ldots, V\right) \land \left(\forall\, P,\quad \mathord{\text{IsClosedClass}}\left(P\right) \Longrightarrow \left(\forall\, d,\;b : \mathord{\text{EtaleChart}}\left(d, X\right),\quad \left(\forall\, j,\quad \mathord{\text{IsUnit}}\left(\mathord{\text{b.coordinate}}\left(j\right)\right)\right) \Longrightarrow P\left(\mathord{\text{freeAb}}\left(\mathord{\text{reprBy}}\left(\mathord{\text{b.R}}\right)\right)\right)\right) \Longrightarrow P\left(\mathord{\text{freeAb}}\left(\mathord{\text{V.toFunctor}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 189)**

```lean
def IsCharting (V : Subfunctor X) := IsLocallyEverything (forget₂ ..) V ∧ ∀ P, IsClosedClass P →
  (∀ {d} (b : EtaleChart d X), (∀ j,
  IsUnit (b.coordinate j)) → P (freeAb (reprBy b.R))) → P (freeAb V.toFunctor)
```

## `HasAtlas.exists_isCharting`

> If X has an atlas of dimension d, there is a subfunctor V of X satisfying `IsCharting`.

**Lemma**

if $\mathord{\text{HasAtlas}}\left(d, X\right)$ holds, then There exists parameter $V$ such that $\mathord{@}\mathord{\text{IsCharting}}\left(k, \mathord{\text{\_}}, X, V\right)$ holds.

$$
\begin{gathered}
\mathord{\text{HasAtlas}}\left(d, X\right)\;\Longrightarrow \\
\exists\, V,\quad \mathord{@}\mathord{\text{IsCharting}}\left(k, \mathord{\text{\_}}, X, V\right)
\end{gathered}
$$

**Lean declaration (line 194)**

```lean
lemma HasAtlas.exists_isCharting : HasAtlas d X → ∃ V, @IsCharting k _ X V
```

## Lean context

```lean
noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Algebra TensorProduct EtaleChart
  CommAlgCat MvPolynomial Ideal IsLocalization.Away KaehlerDifferential Set Functor Fin Quotient
  AlgHom FormallyUnramified

variable {k} [CommRing k] {X Y : CommAlg k ⥤ Type 1} {A B R : CommAlg k} {d n} (x : Fin d → R) (a :
  EtaleChart d X) (b : EtaleChart n Y) (u : Y ⟶ X) [Mono u]

attribute [local instance] EtaleChart.polyAlgebra

variable {x} [IsNoetherianRing k]

omit [IsNoetherianRing k] in

omit [IsNoetherianRing k] in

omit [IsNoetherianRing k] in

omit [IsNoetherianRing k] in
```
