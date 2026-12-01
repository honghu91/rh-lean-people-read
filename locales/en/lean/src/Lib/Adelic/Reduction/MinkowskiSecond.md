# Mathematical notes on `MinkowskiSecond.lean`

Source file `src/Lib/Adelic/Reduction/MinkowskiSecond.lean`

Declarations identified: 28.
Declarations shown in the original Lean: 10.

See the Lean context at the end for file-level parameters and notation.

> Known result: adelic points of unitary groups, levels and Haar measures. Here a hermitian space
> comes with an adelic frame to a fixed diagonal form that is the identity at all finite places. Hence
> all spaces of one signature share one adelic group. Source: V. Platonov, A. Rapinchuk, Algebraic
> Groups and Number Theory, 1994, ch. 5.
> 
> Part of: Reduction theory: Mahler-Godement compactness, finite covolume, adelic Minkowski theorems
> (known result; see Lib.Adelic.Reduction.Defs).
> 
> This file: A nonzero algebraic integer has a conjugate of modulus at least one. Adelic Blichfeldt
> count and Minkowski's first theorem with multiplicity. First minimum, height, moderate growth, rapid
> decay, dilations along an isotropic subspace. Adelic unitary group closed in matrices; definite
> rational points discrete in finite part. Adelic Minkowski second theorem with crude constant;
> counting field points in dilated boxes.

## `eq_zero_of_norm_Φ`

**Lemma**

For any parameter $E$, parameter of type $E$ $x$, parameter of type $\mathord{\text{IsIntegral}}\left(\mathbb{Z}, x\right)$ $h$, assuming $E$ is a field and an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available and an instance of $\mathord{\text{PlaceEmbedding}}\left(E\right)$ is available, if (For any parameter $v$, $\left\lVert \Phi\left(v, x\right) \right\rVert$ is less than $1$), then $x$ equals $0$.

$$
\begin{gathered}
\forall\, E,\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{NumberField}}\left(E\right)\right],\; \left[\mathord{\text{PlaceEmbedding}}\left(E\right)\right],\; x : E,\; h : \mathord{\text{IsIntegral}}\left(\mathbb{Z}, x\right), \\
\left(\forall\, v,\quad \left\lVert \Phi\left(v, x\right) \right\rVert < 1\right)\;\Longrightarrow \\
x = 0
\end{gathered}
$$

**Lean declaration (line 18)**

```lean
lemma eq_zero_of_norm_Φ {E} [Field E] [NumberField E] [PlaceEmbedding E] {x : E} (h : IsIntegral ℤ
  x) : (∀ v, ‖Φ v x‖ < 1) → x = 0
```

## `lintegral_encard_rat_points`

> For E CM, y ∈ GL_n(𝔸) and measurable S ⊂ 𝔸^n, |det y|·vol(S) is the integral over x in
> 𝔸^n/E^n, for the quotient measure, of #{ξ ∈ E^n : y⁻¹(ξ + x) ∈ S}.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 27)**

```lean
lemma lintegral_encard_rat_points {S} (hS : MeasurableSet S) : .ofReal (ideleAbs y.det) * volume S =
    ∫⁻ x, {ξ | y⁻¹.1 *ᵥ (toAdele ∘ ξ + x) ∈ S}.encard ∂(ratVectors E n).qms := .trans (by simp)
  (((MeasurePreserving.comp ⟨by fun_prop, volume_map_mulVec_adele _⟩
  measurePreserving_addOrbitMeasure).measure_preimage (by aesop)).symm.trans (.trans (prod_apply (by
  measurability)) (lintegral_congr fun _ ↦ (count_apply .of_discrete).trans (mod_cast encard_congr
  (Equiv.ofInjective _ (@toAdele E ..).injective.comp_left).subtypeEquivOfSubtype.symm))))
```

## `minkowski_first`

> Minkowski's first theorem with multiplicity: for y in GL_n(𝔸), |det y| is at most (2
> rd)^{fn} times the number of ξ in E^n with y⁻¹ξ integral at finite places and all entries of
> absolute value below 1 at the f infinite places.

**Lemma**

$\mathord{\text{ENNReal.ofReal}}\left(\mathord{\text{ideleAbs}}\left(\mathord{\text{y.det}}\right)\right)$ is less than or equal to $\mathord{\text{.ofReal}}\left(\left(\left(2 \cdot \mathord{\text{rootDiscr}}\left(E\right)\right)^{\mathord{\text{numInfPlaces}}\left(E\right)}\right)^{\mathord{\text{card}}\left(n\right)}\right) \cdot \left\{ \xi \;\middle|\; \forall\, i,\quad \left(y^{-1}.1 \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{toAdele}}\right) \circ \xi\right)\left(i\right) \in \mathord{\text{ball}}\left(0, 1\right) \times \mathord{\text{ˢ}}\left(\mathord{\text{Ô}}, E\right) \right\}.\mathord{\text{encard}}$.

$$
\mathord{\text{ENNReal.ofReal}}\left(\mathord{\text{ideleAbs}}\left(\mathord{\text{y.det}}\right)\right) \le \mathord{\text{.ofReal}}\left(\left(\left(2 \cdot \mathord{\text{rootDiscr}}\left(E\right)\right)^{\mathord{\text{numInfPlaces}}\left(E\right)}\right)^{\mathord{\text{card}}\left(n\right)}\right) \cdot \left\{ \xi \;\middle|\; \forall\, i,\quad \left(y^{-1}.1 \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{toAdele}}\right) \circ \xi\right)\left(i\right) \in \mathord{\text{ball}}\left(0, 1\right) \times \mathord{\text{ˢ}}\left(\mathord{\text{Ô}}, E\right) \right\}.\mathord{\text{encard}}
$$

**Lean declaration (line 37)**

```lean
lemma minkowski_first : ENNReal.ofReal (ideleAbs y.det) ≤ .ofReal (((2 * rootDiscr E) ^ numInfPlaces
  E) ^ card n) * {ξ | ∀ i, (y⁻¹.1 *ᵥ toAdele ∘ ξ) i ∈ ball 0 1 ×ˢ Ô E}.encard
```

## `exists_ne_zero_inv_mulVec_mem`

**Lemma**

assuming $\left(\left(2 \cdot \mathord{\text{rootDiscr}}\left(E\right)\right)^{\mathord{\text{numInfPlaces}}\left(E\right)}\right)^{\mathord{\text{card}}\left(n\right)}$ is less than $\mathord{\text{ideleAbs}}\left(\mathord{\text{y.det}}\right)$ (denoted by $h$), There exists parameter $\xi$ such that (For any parameter $i$, $\left(y^{-1}.1 \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{toAdele}}\right) \circ \xi\right)\left(i\right) \in \mathord{\text{ball}}\left(0, 1\right) \times \mathord{\text{ˢ}}\left(\mathord{\text{Ô}}, E\right)$ holds) and $\xi$ does not equal $0$.

$$
\begin{gathered}
\forall\, h : \left(\left(2 \cdot \mathord{\text{rootDiscr}}\left(E\right)\right)^{\mathord{\text{numInfPlaces}}\left(E\right)}\right)^{\mathord{\text{card}}\left(n\right)} < \mathord{\text{ideleAbs}}\left(\mathord{\text{y.det}}\right), \\
\exists\, \xi,\quad \left(\forall\, i,\quad \left(y^{-1}.1 \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{toAdele}}\right) \circ \xi\right)\left(i\right) \in \mathord{\text{ball}}\left(0, 1\right) \times \mathord{\text{ˢ}}\left(\mathord{\text{Ô}}, E\right)\right) \land \xi \ne 0
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
lemma exists_ne_zero_inv_mulVec_mem (h :
  ((2 * rootDiscr E) ^ numInfPlaces E) ^ card n < ideleAbs y.det) :
  ∃ ξ, (∀ i, (y⁻¹.1 *ᵥ toAdele ∘ ξ) i ∈ ball 0 1 ×ˢ Ô E) ∧ ξ ≠ 0
```

## `dilationGroup`

> The group of pairs (g, c) in U(J) × Rˣ with gA = cA and wᴴJgv = wᴴJv for all square matrices
> v, w with AᴴJv = AᴴJw = 0.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 58)**

```lean
noncomputable def dilationGroup {R : Type*} [CommRing R] [StarRing R] {m : Type*} (A : Matrix n m R)
  {J} := Subgroup.ofDiv {g : U J × Rˣ | g.1.1.1 * A = g.2 • A ∧ ∀ v w : Matrix n n R, Aᴴ * (J *
  v) = 0 → Aᴴ * (J * w) = 0 → wᴴ * (J * (g.1.1.1 * v)) = wᴴ * (J * v)} ⟨1, by simp⟩ fun _ g k h ↦ by
    constructor <;> intros <;> [rw [← smul_left_cancel_iff k.2, ← Matrix.mul_smul, ← h.1];
      erw [mul_assoc, g.2, ← h.2]] <;> simp_all [↓← Matrix.mul_assoc, smul_smul,
      ← U.gram_invariant k.1 _ _⁻¹]
```

## `Space.archCoords`

> For a space (J, x), the additive map sending y ∈ E^n to the archimedean components of x⁻¹y
> in Euclidean space ℂ^{fn}; its norm is the length of y.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 67)**

```lean
noncomputable def Space.archCoords := AddMonoidHom.mk' (G := EuclideanSpace ℂ (_ × n))
    (.toLp 2 fun p ↦ V.vecAtPoint · p.2 |>.1 p.1) (by aesop)
```

## `Space.latticeBall`

> The set of vectors y of the lattice of V (`Space.baseLattice`) whose length (`Space.archCoords`)
> is at most r.

**Abbreviation**

Given parameter $r$, define $\mathord{\text{Space.latticeBall}}\left(r\right)$ as $\left\{ y \in \mathord{\text{V.baseLattice}} \;\middle|\; \left\lVert \mathord{\text{V.archCoords}}\left(y\right) \right\rVert \le r \right\}$.

$$
\mathord{\text{Space.latticeBall}}\left(r\right) = \left\{ y \in \mathord{\text{V.baseLattice}} \;\middle|\; \left\lVert \mathord{\text{V.archCoords}}\left(y\right) \right\rVert \le r \right\}
$$

**Lean declaration (line 72)**

```lean
abbrev Space.latticeBall r := {y ∈ V.baseLattice | ‖V.archCoords y‖ ≤ r}
```

## `Space.firstMinimum`

> The first minimum of the lattice of V, cut off at 1: the infimum of 1 and the lengths
> (`Space.archCoords`) of the nonzero lattice vectors.

This declaration is shown in the original Lean. Expected ), found '.

**Lean declaration (line 76)**

```lean
noncomputable def Space.firstMinimum :=
  sInf (insert 1 ((‖V.archCoords ·‖) '' {y ∈ V.baseLattice | y ≠ 0}))
```

## `Space.height`

> The height ht(g) = 1/λ(g), with λ(g) the first minimum of V moved by g, cut off at 1
> (`Space.firstMinimum`).

**Definition**

Given parameter $g$, define $\mathord{\text{Space.height}}\left(g\right)$ as $\mathord{\text{V.move}}\left(g\right).\mathord{\text{firstMinimum}}^{-1}$.

$$
\mathord{\text{Space.height}}\left(g\right) = \mathord{\text{V.move}}\left(g\right).\mathord{\text{firstMinimum}}^{-1}
$$

**Lean declaration (line 81)**

```lean
noncomputable def Space.height g := (V.move g).firstMinimum⁻¹
```

## `Space.IsModerate`

> F on G has moderate growth: |F(g)| ≤ C·ht(g)^B for all g, for some real C and natural number
> B.

**Definition of the proposition**

There exists parameter $C$, $B$ such that For any parameter $g$, $\left\lVert F\left(g\right) \right\rVert$ is less than or equal to $C \cdot \mathord{\text{V.height}}\left(g\right)^{B}$.

$$
\exists\, C, B,\quad \forall\, g,\quad \left\lVert F\left(g\right) \right\rVert \le C \cdot \mathord{\text{V.height}}\left(g\right)^{B}
$$

**Lean declaration (line 85)**

```lean
def Space.IsModerate := ∃ C B, ∀ g, ‖F g‖ ≤ C * V.height g ^ B
```

## `Space.IsRapid`

> F on G has rapid decay: |F(g)|·ht(g)^B is bounded on G for every natural number B.

**Definition of the proposition**

For any parameter $B$, There exists parameter $C$ such that For any parameter $g$, $\left\lVert F\left(g\right) \right\rVert \cdot \mathord{\text{V.height}}\left(g\right)^{B}$ is less than or equal to $C$.

$$
\begin{gathered}
\forall\, B, \\
\exists\, C,\quad \forall\, g,\quad \left\lVert F\left(g\right) \right\rVert \cdot \mathord{\text{V.height}}\left(g\right)^{B} \le C
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
def Space.IsRapid := ∀ B, ∃ C, ∀ g, ‖F g‖ * V.height g ^ B ≤ C
```

## `G.isClosedEmbedding_mat`

> The map sending an element of the adelic unitary group G to its matrix over the adeles is a
> closed embedding.

**Lemma**

$\mathord{\text{Topology.IsClosedEmbedding}}\left(\left(\mathord{\text{mat}} : G\left(E, s\right) \to \mathord{\text{\_}}\right)\right)$ holds.

$$
\mathord{\text{Topology.IsClosedEmbedding}}\left(\left(\mathord{\text{mat}} : G\left(E, s\right) \to \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 95)**

```lean
lemma G.isClosedEmbedding_mat : Topology.IsClosedEmbedding (mat : G E s → _)
```

## `G.ext_mat`

**Lemma**

For any parameter of type $G\left(E, s\right)$ $g$, $g'$, if $\mathord{\text{g.mat}}$ equals $\mathord{\text{g'.mat}}$, then $g$ equals $g'$.

$$
\begin{gathered}
\forall\, g, g' : G\left(E, s\right), \\
\mathord{\text{g.mat}} = \mathord{\text{g'.mat}}\;\Longrightarrow \\
g = g'
\end{gathered}
$$

**Lean declaration (line 101)**

```lean
lemma G.ext_mat {g g' : G E s} : g.mat = g'.mat → g = g'
```

## `G.continuous_iff`

**Lemma**

For any parameter $X$, parameter of type $X \to G\left(E, s\right)$ $f$, assuming an instance of $\mathord{\text{TopologicalSpace}}\left(X\right)$ is available, $\mathord{\text{Continuous}}\left(f\right)$ holds if and only if $\mathord{\text{Continuous}}\left(\left(f\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.mat}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, X,\; \left[\mathord{\text{TopologicalSpace}}\left(X\right)\right],\; f : X \to G\left(E, s\right), \\
\mathord{\text{Continuous}}\left(f\right) \iff \mathord{\text{Continuous}}\left(\left(f\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.mat}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 103)**

```lean
lemma G.continuous_iff {X} [TopologicalSpace X] {f : X → G E s} :
    Continuous f ↔ Continuous (f · |>.mat)
```

## `Instance 1`

**Typeclass instance**

Given type $E$, $E$ is a field, an instance of $\mathord{\text{CMType}}\left(E\right)$ is available, parameter of type $\mathord{\text{Space}}\left(E, n, 1\right)$ $W$, provide an instance of $\mathord{\text{DiscreteTopology}}\left(\mathord{\text{W.Γf}}\right)$.

$$
\mathord{\text{DiscreteTopology}}\left(\mathord{\text{W.Γf}}\right)
$$

**Lean declaration (line 106)**

```lean
instance {E : Type _} [Field E] [CMType E] (W : Space E n 1) : DiscreteTopology W.Γf
```

## `twoAtInfinity`

> The idele of E that is 2 at all infinite places and 1 at the finite places.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 118)**

```lean
noncomputable def twoAtInfinity : (𝔸 E)ˣ :=
  .map ⟨⟨(fun _ ↦ ·, 1), rfl⟩, by aesop⟩ (.mk0 2 (by simp))
```

## `sum_norm_sq_mulVec_of_isometry`

**Lemma**

For any parameter $m$, parameter of type $\mathord{\text{Matrix}}\left(m, n, \mathbb{C}\right)$ $Q$, parameter $v$, assuming $m$ is a finite type and $\mathord{\text{Qᴴ}} \cdot Q$ equals $1$ (denoted by $h$), $\sum_{i} \left\lVert \left(Q \cdot \mathord{\text{ᵥ}}\left(v\right)\right)\left(i\right) \right\rVert^{2}$ equals $\sum_{i} \left\lVert v\left(i\right) \right\rVert^{2}$.

$$
\begin{gathered}
\forall\, m,\; \left[\mathord{\text{Fintype}}\left(m\right)\right],\; Q : \mathord{\text{Matrix}}\left(m, n, \mathbb{C}\right),\; h : \mathord{\text{Qᴴ}} \cdot Q = 1,\; v, \\
\sum_{i} \left\lVert \left(Q \cdot \mathord{\text{ᵥ}}\left(v\right)\right)\left(i\right) \right\rVert^{2} = \sum_{i} \left\lVert v\left(i\right) \right\rVert^{2}
\end{gathered}
$$

**Lean declaration (line 126)**

```lean
lemma sum_norm_sq_mulVec_of_isometry {m} [Fintype m] {Q : Matrix m n ℂ} (h : Qᴴ * Q = 1) v :
    ∑ i, ‖(Q *ᵥ v) i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2
```

## `ideleAbs_det_mkAdelicGL`

**Lemma**

For any parameter $a$, parameter of type $\mathord{\text{GL}}\left(n, \mathord{\text{𝔸f}}\left(E\right)\right)$ $b$, $\mathord{\text{ideleAbs}}\left(\mathord{\text{mkAdelicGL}}\left(\left(a, b\right)\right).\mathord{\text{det}}\right)$ equals $\left(\prod_{w} \left\lVert a\left(w\right).1.\mathord{\text{det}} \right\rVert^{2}\right) \cdot \mathord{\text{finIdeleAbs}}\left(\mathord{\text{b.det}}\right)$.

$$
\begin{gathered}
\forall\, a,\; b : \mathord{\text{GL}}\left(n, \mathord{\text{𝔸f}}\left(E\right)\right), \\
\mathord{\text{ideleAbs}}\left(\mathord{\text{mkAdelicGL}}\left(\left(a, b\right)\right).\mathord{\text{det}}\right) = \left(\prod_{w} \left\lVert a\left(w\right).1.\mathord{\text{det}} \right\rVert^{2}\right) \cdot \mathord{\text{finIdeleAbs}}\left(\mathord{\text{b.det}}\right)
\end{gathered}
$$

**Lean declaration (line 130)**

```lean
lemma ideleAbs_det_mkAdelicGL a (b : GL n (𝔸f E)) : ideleAbs (mkAdelicGL (a, b)).det =
  (∏ w, ‖(a w).1.det‖ ^ 2) * finIdeleAbs b.det
```

## `dyadicDiag`

> For an integer vector x, the diagonal adelic matrix whose i-th entry is 2^{x_i} at the
> infinite places and 1 at the finite places.

**Definition**

Given type $E$, $E$ is a field, an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available, type $n$, $n$ is a finite type, parameter of type $n \to \mathbb{Z}$ $x$, define $\mathord{\text{dyadicDiag}}\left(E, n, x\right)$ as $\mathord{\text{diagGL}}\left(\left(\mathord{\text{twoAtInfinity}}\left(E\right)^{x\left(\mathord{\cdot}\right)}\right)\right)$.

$$
\mathord{\text{dyadicDiag}}\left(E, n, x\right) = \mathord{\text{diagGL}}\left(\left(\mathord{\text{twoAtInfinity}}\left(E\right)^{x\left(\mathord{\cdot}\right)}\right)\right)
$$

**Lean declaration (line 135)**

```lean
noncomputable def dyadicDiag {E : Type _} [Field E] [NumberField E] {n : Type _} [Fintype n]
    (x : n → ℤ) := diagGL (twoAtInfinity E ^ x ·)
```

## `profileBases`

> The set of Y in GL_n(E) with y⁻¹ Y D⁻¹ in M, where D is diagonal with entries 2^{x_i} at
> infinity and 1 at finite places.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 140)**

```lean
def profileBases (M : Set _) x y := {Y : GL n E | y⁻¹ * Y.map toAdele * (dyadicDiag x)⁻¹ ∈ M}
```

## `isCompact_closedBall_prod_integral`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 142)**

```lean
lemma isCompact_closedBall_prod_integral (r := 1) :
    @IsCompact (𝔸 E) _ (closedBall 0 r ×ˢ Ô E) := (isCompact_closedBall ..).prod isCompact_Ô
```

## `ideleAbs_det_dyadicDiag`

**Lemma**

$\mathord{@}\mathord{\text{ideleAbs}}\left(E, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{dyadicDiag}}\left(x\right).\mathord{\text{det}}\right)$ equals $\left(2^{2 \cdot \mathord{\text{numInfPlaces}}\left(E\right)}\right)^{\sum_{i} x\left(i\right)}$.

$$
\mathord{@}\mathord{\text{ideleAbs}}\left(E, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{dyadicDiag}}\left(x\right).\mathord{\text{det}}\right) = \left(2^{2 \cdot \mathord{\text{numInfPlaces}}\left(E\right)}\right)^{\sum_{i} x\left(i\right)}
$$

**Lean declaration (line 145)**

```lean
lemma ideleAbs_det_dyadicDiag : @ideleAbs E _ _ (dyadicDiag x).det = (2 ^ (2 * numInfPlaces E)) ^
  ∑ i, x i
```

## `ideleAbs_det_dyadicDiag_natCast`

**Lemma**

For any parameter of type $n \to \mathbb{N}$ $x$, $\mathord{@}\mathord{\text{ideleAbs}}\left(E, \mathord{\text{\_}}, \mathord{\text{\_}}, \left(\mathord{\text{dyadicDiag}}\left(\left(x\left(\mathord{\cdot}\right)\right)\right)\right).\mathord{\text{det}}\right)$ equals $\left(\left(2^{\mathord{\text{numInfPlaces}}\left(E\right)}\right)^{\sum_{i} x\left(i\right)}\right)^{2}$.

$$
\begin{gathered}
\forall\, x : n \to \mathbb{N}, \\
\mathord{@}\mathord{\text{ideleAbs}}\left(E, \mathord{\text{\_}}, \mathord{\text{\_}}, \left(\mathord{\text{dyadicDiag}}\left(\left(x\left(\mathord{\cdot}\right)\right)\right)\right).\mathord{\text{det}}\right) = \left(\left(2^{\mathord{\text{numInfPlaces}}\left(E\right)}\right)^{\sum_{i} x\left(i\right)}\right)^{2}
\end{gathered}
$$

**Lean declaration (line 148)**

```lean
lemma ideleAbs_det_dyadicDiag_natCast (x : n → ℕ) : @ideleAbs E _ _ (dyadicDiag (x ·)).det =
  ((2 ^ numInfPlaces E) ^ ∑ i, x i) ^ 2
```

## `dyadicDiag_inv_mem`

**Lemma**

For any parameter of type $n \to \mathbb{N}$ $x$, $\left(\mathord{\text{dyadicDiag}}\left(\left(x\left(\mathord{\cdot}\right)\right)\right)\right)^{-1}.1$ belongs to $\mathord{\text{Set.matrix}}\left(\mathord{\text{closedBall}}\left(0, 1\right) \times \mathord{\text{ˢ}}\left(\mathord{\text{Ô}}, E\right)\right)$.

$$
\begin{gathered}
\forall\, x : n \to \mathbb{N}, \\
\left(\mathord{\text{dyadicDiag}}\left(\left(x\left(\mathord{\cdot}\right)\right)\right)\right)^{-1}.1 \in \mathord{\text{Set.matrix}}\left(\mathord{\text{closedBall}}\left(0, 1\right) \times \mathord{\text{ˢ}}\left(\mathord{\text{Ô}}, E\right)\right)
\end{gathered}
$$

**Lean declaration (line 151)**

```lean
lemma dyadicDiag_inv_mem (x : n → ℕ) : (dyadicDiag (x ·))⁻¹.1 ∈ Set.matrix
  (closedBall 0 1 ×ˢ Ô E)
```

## `ideleAbs_det_map_toAdele`

**Lemma**

For any parameter of type $\mathord{\text{GL}}\left(n, E\right)$ $Y$, $\mathord{\text{ideleAbs}}\left(\mathord{\text{Y.map}}\left(\mathord{\text{toAdele}}\right).\mathord{\text{det}}\right)$ equals $1$.

$$
\begin{gathered}
\forall\, Y : \mathord{\text{GL}}\left(n, E\right), \\
\mathord{\text{ideleAbs}}\left(\mathord{\text{Y.map}}\left(\mathord{\text{toAdele}}\right).\mathord{\text{det}}\right) = 1
\end{gathered}
$$

**Lean declaration (line 154)**

```lean
@[simp↓] lemma ideleAbs_det_map_toAdele (Y : GL n E) : ideleAbs (Y.map toAdele).det = 1
```

## `minkowski_second`

> A form of Minkowski's second theorem: for y in GL_n(𝔸) there are a basis Y_j of E^n and
> integers x_j with y⁻¹Y_j integral at finite places, of Euclidean length ≤ 2^{x_j} over all f
> infinite places together, and |det y|_𝔸 · 4^{f∑x_j} ≤ (8fn·rd)^{fn}, rd the root
> discriminant.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 161)**

```lean
lemma minkowski_second (y : GL n _) : ∃ᵉ (Y) (x : n → ℤ), (det Y ≠ 0 ∧ ∀ j,
  let v := y⁻¹.1 *ᵥ toAdele ∘ Y j
  (∀ i, (v i).2 ∈ Ô E) ∧ ‖WithLp.toLp 2 fun p : _ × _ ↦ (v p.2).1 p.1‖ ≤ 2 ^ x j) ∧ ideleAbs y.det *
  (2 ^ (2 * numInfPlaces E)) ^ ∑ i, x i ≤
  (8 * (numInfPlaces E * card n) * NumberField.rootDiscr E) ^ (numInfPlaces E * card n) := by
  cases isEmpty_or_nonempty n; simp [univ_eq_empty, ideleAbs]; by_contra! H
  choose N o h using exists_forall_mul_mem_Ô (Prod.snd ∘ y.2.uncurry)
  obtain ⟨_, ⟨Y, x, hY, ⟨⟩⟩, hm⟩ :=
    @exists_least_of_bdd (∃ Y x, _ ∧ Finset.univ.sum x = ·) ⟨_, fun _ ⟨Y, x, h, e⟩ ↦
    e ▸ (le_zpow_iff_clog_le (by simp) (by simp [rootDiscr_pos, zero_lt_iff])).1 (@cast_pow .. ▸
    (div_le_iff₀' ideleAbs_pos).2 (H Y x h).le)⟩ ⟨_, Matrix.diagonal N, _, ⟨by simpa, fun j ↦
    ⟨by simpa [apply_ite, mul_comm] using! (h ⟨·, j⟩), self_le_zpow_clog _root_.one_lt_two _⟩⟩, rfl⟩
  let g := .map toAdele (.mk'' Yᵀ (by simp [*]))⁻¹ * y
  let A w := g.map (evalInf w); let B := g.map (.snd ..)
  choose b t u using fun w ↦
    exists_orthonormal_mul x ⟨_, (Units.mk0 (2 * √(numInfPlaces E * card n)) (by simp) • (A w)⁻¹).4⟩
  choose c hc _ using exists_ne_zero_inv_mulVec_mem (mkAdelicGL (b, B) * dyadicDiag x) (by
    contrapose! H; use Y, x, hY
    have e w := by simpa [field, (A _).det_ne_zero] using congr(‖$(u w).det‖).symm
    have : ideleAbs g.det = _ := ideleAbs_det_mkAdelicGL A B
    simp_all [g, ideleAbs_det_dyadicDiag, ideleAbs_det_mkAdelicGL]
    grw [H]; ring; norm_num [pow_mul', mul_comm])
  choose j hj hj' using c.support.exists_max_image x Subtype.finite (by simpa)
  refine (hm _ ⟨_, x - Pi.single j 1, ⟨(Y.det_updateRow_sum j c).trans_ne (by simp_all),
    (and_forall_ne j).1 ⟨?_, fun i k ↦ by simpa [k] using hY.2 i⟩⟩, rfl⟩).not_gt (by simp)
  simp [← mulVec_mulVec, dyadicDiag, -coe_units_inv, field, forall_and, pi_norm_lt_iff] at hc
  simpa [← vecMul_eq_sum, comp_def, RingHom.map_vecMul, mulVec_vecMul, zpow_sub₀, sum_prod_type,
    PiLp.norm_eq_of_L2, mul_pow, @mul_comm ℝ, field, ← mul_sum, -coe_units_inv, Real.sqrt_le_iff]
    using! (hc.symm.imp_right fun h ↦ sum_mono fun w ↦ (sum_norm_sq_mulVec_of_isometry (u w)
    ((b w).2 *ᵥ _)).trans_le (sum_le_card_nsmul _ _ ((2 ^ x j) ^ 2) fun l _ ↦ by
      gcongr; by_contra! k; have := by simpa using k.trans (h ..)
      simp +contextual [Finset.sum_eq_zero, or_iff_not_imp_right, not_lt.2,
        blockTriangular_inv_of_blockTriangular (t w) (this.trans_le' (hj' ..))] at k) :)
```

## `tsum_prod_le_prod_tsum`

> For f : α → [0, ∞] and a finite index set n, the sum over all tuples x ∈ α^n of ∏_i f(x_i)
> is at most (∑_a f(a))^|n|.

This declaration is shown in the original Lean. Unsupported symbol ∞.

**Lean declaration (line 197)**

```lean
lemma tsum_prod_le_prod_tsum {α} (f : α → ℝ≥0∞) : ∑' x : n → α, ∏ i, f (x i) ≤ ∏ _ : n, tsum f :=
    tsum_le_of_sum_le' bot_le fun s ↦ by grw [(by grind : s ⊆ piFinset (s.image ∘ eval)),
    ← prod_univ_sum, ENNReal.sum_le_tsum]
```

## `encard_le_of_dyadic_box`

This declaration is shown in the original Lean. Unsupported term ∞.

**Lean declaration (line 201)**

```lean
lemma encard_le_of_dyadic_box {α B} (hB : IsCompact B) : ∃ C ≠ ∞, ∀ (x : n → ℤ) {S} (f : α → n → E),
  Set.InjOn f S → (∀ a ∈ S, (fun i ↦ (twoAtInfinity E ^ (-x i)).1 * f a i) ∈ B) → S.encard ≤
  C * .ofReal (((2 ^ numInfPlaces E) ^ ∑ i, (x i).toNat) ^ 2) := by
  choose _ hF _ a s using IsCovolOneLattice.exists_compact_cover (ratVectors E n)
  have hS := isCompact_univ_pi (fun _ ↦ isCompact_closedBall_prod_integral) |> fun p ↦
    (p.mul hB).add (p.mul hF)
  exists volume _, hS.measure_ne_top; introv u k
  grw [← ideleAbs_det_dyadicDiag_natCast, mul_comm, lintegral_encard_rat_points _ hS.measurableSet,
    ← iInf_le_lintegral]
  use le_iInf fun v ↦ mod_cast Set.encard_le_encard_of_injOn (fun ξ h ↦ ⟨_, ⟨(twoAtInfinity E ^
    (-x⁺ + x) · |>.1), ?_, _, k ξ h, rfl⟩, _, ⟨_, ?_, _, (a v).choose_spec ▸ s v, rfl⟩, by
    ext1; simp [dyadicDiag, -map_zpow, _root_.zpow_add]; ring!⟩)
    ((add_left_injective _).comp_injOn u) <;> simp [field, posPart]
```

## Lean context

```lean
open Set ENNReal Fintype Matrix MeasureTheory Metric NumberField Measure Classical

variable {E : Type _} [Field E] [CMType E] {n : Type _} [Fintype n] (y : GL n (𝔸 E))

variable {n : Type _} [Fintype n] {E : Type _} [Field E] [CMType E]
  {s : n → ℤˣ} (V : Space E n s) (F : _ → ℂ)

variable {E : Type _} [Field E] [NumberField E] [NumberField.IsCMField E] {n : Type _} [Fintype n]
  {s : n → _}

open Complex Int _root_.Matrix Finset Function

variable {E : Type _} [Field E] [CMType E] {n : Type _} [Fintype n] (x : n → ℤ)

variable {E : Type _} [Field E] [NumberField E] in

variable (E) in

attribute [local simp low] diagonal_apply mulVec_apply Prod.fst_prod Prod.fst_sum Prod.snd_prod
  Prod.snd_sum Units.smul_def dotProduct mul_assoc twoAtInfinity zpow_nonneg

attribute [local simp ←] map_inv map_zpow
```
