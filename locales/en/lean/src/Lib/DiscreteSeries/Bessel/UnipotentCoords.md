# Mathematical notes on `UnipotentCoords.lean`

Source file `src/Lib/DiscreteSeries/Bessel/UnipotentCoords.lean`

Declarations identified: 43.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of measure and integration (textbook or folklore).
> 
> Part of: Bessel subgroup of a real unitary group: coordinates, Haar measure, Bessel functions (known
> result; see Lib.DiscreteSeries.Bessel.RealMeasures).
> 
> This file: Names for the real unitary group, frames, coordinates and measures on unipotent
> subgroups. Lebesgue measure on complex matrices in Gauss (LDU) coordinates, with its Jacobian.
> Matrix coordinates for the unipotent and compact subgroups fixing the frame.

## `Shape.G₁`

> The complex unitary group G₁ of the whole space, for the form with ϱ hyperbolic planes, Gram
> matrix 1 on X₀ and −1 at z.

**Abbreviation**

define $\mathord{\text{Shape.G₁}}$ as $\mathord{\text{𝔰.middleGram}}\left(\left(1 : \mathbb{C}\right)\right).G$.

$$
\mathord{\text{Shape.G₁}} = \mathord{\text{𝔰.middleGram}}\left(\left(1 : \mathbb{C}\right)\right).G
$$

**Lean declaration (line 22)**

```lean
abbrev Shape.G₁ := (𝔰.middleGram (1 : ℂ)).G
```

## `Shape.FrameMat`

> The space of complex n×n matrices, where n = ϱ + 1 is the length of a frame.

**Abbreviation**

define $\mathord{\text{Shape.FrameMat}}$ as $\mathord{\text{Matrix}}\left(\mathord{\text{Fin}}\left(\mathord{\text{𝔰.ϱ}} + 1\right), \mathord{\text{Fin}}\left(\mathord{\text{𝔰.ϱ}} + 1\right), \mathbb{C}\right)$.

$$
\mathord{\text{Shape.FrameMat}} = \mathord{\text{Matrix}}\left(\mathord{\text{Fin}}\left(\mathord{\text{𝔰.ϱ}} + 1\right), \mathord{\text{Fin}}\left(\mathord{\text{𝔰.ϱ}} + 1\right), \mathbb{C}\right)
$$

**Lean declaration (line 25)**

```lean
abbrev Shape.FrameMat := Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℂ
```

## `Shape.J₁`

> The complex Gram matrix J₁ of the whole space in the standard basis: ϱ hyperbolic planes, 1
> on X₀ and −1 at z; G₁ is its unitary group.

**Abbreviation**

define $\mathord{\text{Shape.J₁}}$ as $\mathord{\text{𝔰.middleGram}}\left(\left(1 : \mathbb{C}\right)\right).\mathord{\text{splitGram}}$.

$$
\mathord{\text{Shape.J₁}} = \mathord{\text{𝔰.middleGram}}\left(\left(1 : \mathbb{C}\right)\right).\mathord{\text{splitGram}}
$$

**Lean declaration (line 29)**

```lean
abbrev Shape.J₁ := (𝔰.middleGram (1 : ℂ)).splitGram
```

## `Shape.frameCols`

> The complex matrix whose columns are the frame vectors e₁, …, e_ϱ, z in the standard basis.

**Abbreviation**

define $\mathord{\text{Shape.frameCols}}$ as $\mathord{\text{inclMatrix}}\left(\mathbb{C}, \mathord{\text{𝔰.besselFrame}}\right)$.

$$
\mathord{\text{Shape.frameCols}} = \mathord{\text{inclMatrix}}\left(\mathbb{C}, \mathord{\text{𝔰.besselFrame}}\right)
$$

**Lean declaration (line 32)**

```lean
abbrev Shape.frameCols := inclMatrix ℂ 𝔰.besselFrame
```

## `Shape.dualFrameCols`

> The complex matrix with ϱ+1 columns: the basis vectors e*₁, …, e*_ϱ, then the chosen basis
> vector of X₀ of index k₀.

**Abbreviation**

define $\mathord{\text{Shape.dualFrameCols}}$ as $\mathord{\text{inclMatrix}}\left(\mathbb{C}, \mathord{\text{Fin.snoc}}\left(\mathord{\text{eStar}}, \mathord{\text{𝔰.indexX₀}}\left(\mathord{\text{𝔰.k₀}}\right)\right)\right)$.

$$
\mathord{\text{Shape.dualFrameCols}} = \mathord{\text{inclMatrix}}\left(\mathbb{C}, \mathord{\text{Fin.snoc}}\left(\mathord{\text{eStar}}, \mathord{\text{𝔰.indexX₀}}\left(\mathord{\text{𝔰.k₀}}\right)\right)\right)
$$

**Lean declaration (line 36)**

```lean
abbrev Shape.dualFrameCols := inclMatrix ℂ (Fin.snoc eStar (𝔰.indexX₀ 𝔰.k₀))
```

## `Shape.isotropicCols`

> The complex matrix whose columns are the standard basis vectors e₁, …, e_ϱ of the first
> block.

**Abbreviation**

define $\mathord{\text{Shape.isotropicCols}}$ as $\mathord{\text{inclMatrix}}\left(\mathbb{C}, \left(\mathord{\text{.inl}} : \mathord{\text{\_}} \to \mathord{\text{𝔰.BesselIndex}}\right)\right)$.

$$
\mathord{\text{Shape.isotropicCols}} = \mathord{\text{inclMatrix}}\left(\mathbb{C}, \left(\mathord{\text{.inl}} : \mathord{\text{\_}} \to \mathord{\text{𝔰.BesselIndex}}\right)\right)
$$

**Lean declaration (line 40)**

```lean
abbrev Shape.isotropicCols := inclMatrix ℂ (.inl : _ → 𝔰.BesselIndex)
```

## `Shape.definiteCols`

> The complex matrix whose columns are the standard basis vectors of X₀, indexed by κ.

**Abbreviation**

define $\mathord{\text{Shape.definiteCols}}$ as $\mathord{\text{inclMatrix}}\left(\mathbb{C}, \mathord{\text{𝔰.indexX₀}}\right)$.

$$
\mathord{\text{Shape.definiteCols}} = \mathord{\text{inclMatrix}}\left(\mathbb{C}, \mathord{\text{𝔰.indexX₀}}\right)
$$

**Lean declaration (line 43)**

```lean
abbrev Shape.definiteCols := inclMatrix ℂ 𝔰.indexX₀
```

## `Shape.dualCols`

> The complex matrix whose columns are the standard basis vectors e*₁, …, e*_ϱ of the last
> block.

**Abbreviation**

define $\mathord{\text{Shape.dualCols}}$ as $\mathord{\text{inclMatrix}}\left(\mathbb{C}, \left(\mathord{\text{eStar}} : \mathord{\text{\_}} \to \mathord{\text{𝔰.BesselIndex}}\right)\right)$.

$$
\mathord{\text{Shape.dualCols}} = \mathord{\text{inclMatrix}}\left(\mathbb{C}, \left(\mathord{\text{eStar}} : \mathord{\text{\_}} \to \mathord{\text{𝔰.BesselIndex}}\right)\right)
$$

**Lean declaration (line 47)**

```lean
abbrev Shape.dualCols := inclMatrix ℂ (eStar : _ → 𝔰.BesselIndex)
```

## `Shape.zCol`

> The complex matrix with a single column, the standard basis vector z.

**Abbreviation**

define $\mathord{\text{Shape.zCol}}$ as $\mathord{\text{inclMatrix}}\left(\mathbb{C}, \mathord{\text{\_}} : \mathord{\text{Unit}} \mapsto \mathord{\text{𝔰.z}}\right)$.

$$
\mathord{\text{Shape.zCol}} = \mathord{\text{inclMatrix}}\left(\mathbb{C}, \mathord{\text{\_}} : \mathord{\text{Unit}} \mapsto \mathord{\text{𝔰.z}}\right)
$$

**Lean declaration (line 50)**

```lean
abbrev Shape.zCol := inclMatrix ℂ fun _ : Unit ↦ 𝔰.z
```

## `Shape.UnipotentParams`

> The space of pairs (a, b) with a a complex ϱ×κ matrix and b a real ϱ×ϱ matrix: the
> parameters of the isometries `unipotentOf`.

**Abbreviation**

define $\mathord{\text{Shape.UnipotentParams}}$ as $\mathord{\text{Matrix}}\left(\mathord{\text{Fin}}\left(\mathord{\text{𝔰.ϱ}}\right), \mathord{\text{𝔰.κ}}, \mathbb{C}\right) \times \mathord{\text{Matrix}}\left(\mathord{\text{Fin}}\left(\mathord{\text{𝔰.ϱ}}\right), \mathord{\text{Fin}}\left(\mathord{\text{𝔰.ϱ}}\right), \mathbb{R}\right)$.

$$
\mathord{\text{Shape.UnipotentParams}} = \mathord{\text{Matrix}}\left(\mathord{\text{Fin}}\left(\mathord{\text{𝔰.ϱ}}\right), \mathord{\text{𝔰.κ}}, \mathbb{C}\right) \times \mathord{\text{Matrix}}\left(\mathord{\text{Fin}}\left(\mathord{\text{𝔰.ϱ}}\right), \mathord{\text{Fin}}\left(\mathord{\text{𝔰.ϱ}}\right), \mathbb{R}\right)
$$

**Lean declaration (line 54)**

```lean
abbrev Shape.UnipotentParams := Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ × Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℝ
```

## `frameVector`

> For y in G₁, the a-th vector y⁻¹f_a of the frame moved by y⁻¹, as a vector of the standard
> Euclidean space.

**Definition**

define $\mathord{\text{frameVector}}$ as $\mathord{\text{.toLp}}\left(2, \left(y^{-1}.1\left(\mathord{\cdot}, \mathord{\text{𝔰.besselFrame}}\left(a\right)\right)\right)\right)$ with values of type $\mathord{\text{EuclideanSpace}}\left(\mathbb{C}, \mathord{\text{𝔰.BesselIndex}}\right)$.

$$
\mathord{\text{frameVector}} = \mathord{\text{.toLp}}\left(2, \left(y^{-1}.1\left(\mathord{\cdot}, \mathord{\text{𝔰.besselFrame}}\left(a\right)\right)\right)\right)
$$

**Lean declaration (line 60)**

```lean
def frameVector : EuclideanSpace ℂ 𝔰.BesselIndex := .toLp 2 (y⁻¹.1 · (𝔰.besselFrame a))
```

## `realFrameGram`

> For y∈G₁, the (ϱ+1)×(ϱ+1) complex matrix Z(y) of products h(f_j, y f_l) of the frame with
> its translate.

**Abbreviation**

define $\mathord{\text{realFrameGram}}$ as $\mathord{\text{𝔰.middleGram}}\left(1\right).\mathord{\text{frameGram}}\left(\mathord{\text{y.1.1}}\right)$.

$$
\mathord{\text{realFrameGram}} = \mathord{\text{𝔰.middleGram}}\left(1\right).\mathord{\text{frameGram}}\left(\mathord{\text{y.1.1}}\right)
$$

**Lean declaration (line 64)**

```lean
abbrev realFrameGram := (𝔰.middleGram 1).frameGram y.1.1
```

## `freeEntries`

> The continuous ℝ-linear map sending a matrix M to its entries M(e_a, i) at the positions (a,
> i) satisfying p, together with the imaginary parts of the entries M(e_a, e*_a).

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 68)**

```lean
@[simps apply_fst apply_snd] def freeEntries (p : Fin 𝔰.ϱ × 𝔰.BesselIndex → _) :
    Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ →L[ℝ] (Subtype p → ℂ) × (Fin 𝔰.ϱ → ℝ) where
  toFun M := (fun x ↦ M (.inl x.1.1) x.1.2, fun a ↦ (M (.inl a) (eStar a)).im)
  map_add' := by simp [funext_iff]
  map_smul' := by simp [funext_iff]
```

## `IsFreeEntry₀`

> The matrix positions (a,i), a among the first ϱ rows, with column in the κ part of the
> middle block or column e*_j for j>a.

**Definition of the proposition**

For any parameter of type $\mathord{\text{\_}} \times \mathord{\text{\_}}$ $x$, (There exists parameter $i$ such that $\mathord{\text{x.2}}$ equals $\mathord{\text{𝔰.indexX₀}}\left(i\right)$) or (There exists parameter $b$ such that $b$ is greater than $\mathord{\text{x.1}}$ and $\mathord{\text{x.2}}$ equals $\mathord{\text{eStar}}\left(b\right)$).

$$
\begin{gathered}
\forall\, x : \mathord{\text{\_}} \times \mathord{\text{\_}}, \\
\left(\exists\, i,\quad \mathord{\text{x.2}} = \mathord{\text{𝔰.indexX₀}}\left(i\right)\right) \lor \left(\exists\, b,\quad b > \mathord{\text{x.1}} \land \mathord{\text{x.2}} = \mathord{\text{eStar}}\left(b\right)\right)
\end{gathered}
$$

**Lean declaration (line 76)**

```lean
@[simp] def IsFreeEntry₀ (x : _ × _) := (∃ i, x.2 = 𝔰.indexX₀ i) ∨ ∃ b > x.1, x.2 = eStar b
```

## `IsFreeEntry`

> The matrix positions (a,i), a among the first ϱ rows, with column e_j or e*_j for j>a, or
> any column of the middle block.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 80)**

```lean
def IsFreeEntry :
  Fin 𝔰.ϱ × 𝔰.BesselIndex → Prop | (a, .inl b) | (a, eStar b) => a < b | (_, .inr (.inl _)) => True
```

## `actOnCols`

> The matrix 1 − CCᴴ + ChCᴴ; for orthonormal columns C it acts by h on their span and fixes
> the orthogonal complement.

**Definition**

Given parameter $m$, $m$ is a finite type, parameter of type $\mathord{\text{Matrix}}\left(\mathord{\text{𝔰.BesselIndex}}, m, \mathbb{C}\right)$ $C$, parameter of type $\mathord{\text{Matrix}}\left(m, m, \mathbb{C}\right)$ $h$, define $\mathord{\text{actOnCols}}\left(m, C, h\right)$ as $1 - C \cdot \mathord{\text{Cᴴ}} + C \cdot h \cdot \mathord{\text{Cᴴ}}$.

$$
\mathord{\text{actOnCols}}\left(m, C, h\right) = 1 - C \cdot \mathord{\text{Cᴴ}} + C \cdot h \cdot \mathord{\text{Cᴴ}}
$$

**Lean declaration (line 87)**

```lean
def actOnCols {m} [Fintype m] (C : Matrix 𝔰.BesselIndex m ℂ) (h :
  Matrix m m ℂ) := 1 - C * Cᴴ + C * h * Cᴴ
```

## `UpperEntries`

> The space of complex families indexed by the pairs a < b among j indices: the entries of a
> j×j matrix strictly above the diagonal.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 92)**

```lean
abbrev UpperEntries j := {p : Fin j × _ // p.1 < p.2} → ℂ
```

## `unitriMatrix`

> The upper unitriangular j×j complex matrix whose entries above the diagonal are the given
> family x.

**Definition**

Given parameter of type $\mathord{\text{UpperEntries}}\left(j\right)$ $x$, define $\mathord{\text{unitriMatrix}}\left(x\right)$ as $\mathord{\text{of}}\left(a, b \mapsto \mathord{\text{dite}}\left(a < b, \left(x\left(\left\langle \left(a, b\right), \mathord{\cdot} \right\rangle\right)\right), \mathord{\text{\_}} \mapsto \mathord{\text{ite}}\left(a = b, 1, 0\right)\right)\right)$.

$$
\mathord{\text{unitriMatrix}}\left(x\right) = \mathord{\text{of}}\left(a, b \mapsto \mathord{\text{dite}}\left(a < b, \left(x\left(\left\langle \left(a, b\right), \mathord{\cdot} \right\rangle\right)\right), \mathord{\text{\_}} \mapsto \mathord{\text{ite}}\left(a = b, 1, 0\right)\right)\right)
$$

**Lean declaration (line 96)**

```lean
def unitriMatrix (x : UpperEntries j) := of fun a b ↦ dite (a < b) (x ⟨(a, b), ·⟩) fun _ ↦
  ite (a = b) 1 0
```

## `continuous_unitriMatrix`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{@}\mathord{\text{unitriMatrix}}\left(j\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{@}\mathord{\text{unitriMatrix}}\left(j\right)\right)
$$

**Lean declaration (line 99)**

```lean
@[fun_prop] lemma continuous_unitriMatrix :
  Continuous (@unitriMatrix j)
```

## `isHermInvolution_J₁`

**Typeclass instance**

provide an instance of $\mathord{\text{IsHermInvolution}}\left(\mathord{\text{𝔰.J₁}}\right)$.

$$
\mathord{\text{IsHermInvolution}}\left(\mathord{\text{𝔰.J₁}}\right)
$$

**Lean declaration (line 102)**

```lean
instance isHermInvolution_J₁ : IsHermInvolution 𝔰.J₁
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{IsHermUnit}}\left(\mathord{\text{𝔰.J₁}}\right)$.

$$
\mathord{\text{IsHermUnit}}\left(\mathord{\text{𝔰.J₁}}\right)
$$

**Lean declaration (line 105)**

```lean
instance : IsHermUnit 𝔰.J₁
```

## `lintegral_bruhat_coords`

> Integration in Bruhat coordinates Z = x⁻ diag(c) x⁺, x^± unitriangular: for measurable f ≥ 0
> on n×n complex matrices, ∫ f dZ = ∫ ∏_a |c_a|^{4(n−1−a)} ∫ f(x⁻ diag(c) x⁺) dx⁻dx⁺ dc, with
> a numbered from 0.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 116)**

```lean
lemma lintegral_bruhat_coords {n f} (hf : Measurable f) : ∫⁻ c : Fin n → ℂ,
  (∏ a : Fin n, ‖c a‖ₑ ^ (4 * a.rev.1))
  * ∫⁻ q : _ × _, f ((unitriMatrix q.1)ᴴ * diagonal c * unitriMatrix q.2).row = ∫⁻ Z, f Z := by
  have A := volume_measurePreserving_arrowProdEquivProdArrow ℂ ℂ
  induction' n with n ih <;> simp (disch := with_unfolding_all fun_prop [row]) only [volume,
    lintegral_map, lintegral_prod, ← (measurePreserving_piFinSuccAbove _ 0).symm.2,
    ← pi_map_pi, ← (measurePreserving_arrowProdEquivProdArrow ..).symm.2]
  simp [empty_eq]
  apply lintegral_congr_ae ((ae_ne _ 0).mono fun c _ ↦ .symm ?_)
  erw [lintegral_eq_det_mul (c • 1), lintegral_lintegral_swap, lintegral_eq_det_mul
    (c • 1), lintegral_lintegral, ← funext fun u ↦ lintegral_add_left_eq_self _
    (u.1 · • c • u.2), lintegral_lintegral_swap, ← ih]
  simp [consEquiv, prod_univ_succ, ← lintegral_const_mul']
  ring_nf; congr!
  erw [lintegral_lintegral, lintegral_lintegral, ← (((A _).prod ((A _).comp (volume_preserving_pi
    fun _ ↦ conjLIE.measurePreserving.prod (.id _)))).comp ((measurePreserving_sumPiEquivProdPi
    _).comp ((measurePreserving_piCongrLeft _ (.ofBijective ((⟨·.1.map succ succ, by grind⟩) ⊕ᵥ
    (⟨⟨0, succ ·⟩, by simp⟩)) (.of_existsUnique _ ?_))).trans (A _)).symm)).lintegral_comp
    (α := UpperEntries _ × _)]
  congr!
  all_goals first | fun_prop [row] | simp [funext_iff, diagonal, sumPiEquivProdPi, mul_apply,
    unitriMatrix,
    piCongrLeft, arrowProdEquivProdArrow, forall_fin_succ, sum_univ_succ, ExistsUnique]; grind
```

## `conjTranspose_inclMatrix_mul`

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(\mathord{\text{\_}}, l, \mathbb{C}\right)$ $M$, $\mathord{\text{inclMatrix}}\left(\mathbb{C}, e, \mathord{\text{ᴴ}}\right) \cdot M$ equals $\mathord{\text{M.submatrix}}\left(e, \mathord{\text{id}}\right)$.

$$
\begin{gathered}
\forall\, M : \mathord{\text{Matrix}}\left(\mathord{\text{\_}}, l, \mathbb{C}\right), \\
\mathord{\text{inclMatrix}}\left(\mathbb{C}, e, \mathord{\text{ᴴ}}\right) \cdot M = \mathord{\text{M.submatrix}}\left(e, \mathord{\text{id}}\right)
\end{gathered}
$$

**Lean declaration (line 149)**

```lean
lemma conjTranspose_inclMatrix_mul (M : Matrix _ l ℂ) : (inclMatrix ℂ e)ᴴ * M =
  M.submatrix e id
```

## `inclMatrix_gram_eq_zero`

**Lemma**

if (For any parameter $i$, $j$, $e'\left(i\right)$ does not equal $e\left(j\right)$), then $\mathord{\text{inclMatrix}}\left(\mathbb{C}, e', \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{inclMatrix}}\left(\mathbb{C}, e\right)$ equals $0$.

$$
\begin{gathered}
\left(\forall\, i, j,\quad e'\left(i\right) \ne e\left(j\right)\right)\;\Longrightarrow \\
\mathord{\text{inclMatrix}}\left(\mathbb{C}, e', \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{inclMatrix}}\left(\mathbb{C}, e\right) = 0
\end{gathered}
$$

**Lean declaration (line 152)**

```lean
lemma inclMatrix_gram_eq_zero : (∀ i j, e' i ≠ e j) →
  (inclMatrix ℂ e')ᴴ * inclMatrix ℂ e = 0
```

## `inclMatrix_gram_eq_one`

**Lemma**

if (For any parameter $i$, $j$, if $e\left(i\right)$ equals $e\left(j\right)$, then $i$ equals $j$), then $\mathord{\text{inclMatrix}}\left(\mathbb{C}, e, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{inclMatrix}}\left(\mathbb{C}, e\right)$ equals $1$.

$$
\begin{gathered}
\left(\forall\, i, j,\quad e\left(i\right) = e\left(j\right) \Longrightarrow i = j\right)\;\Longrightarrow \\
\mathord{\text{inclMatrix}}\left(\mathbb{C}, e, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{inclMatrix}}\left(\mathbb{C}, e\right) = 1
\end{gathered}
$$

**Lean declaration (line 155)**

```lean
lemma inclMatrix_gram_eq_one : (∀ i j, e i = e j → i = j) →
  (inclMatrix ℂ e)ᴴ * inclMatrix ℂ e = 1
```

## `mul_mul_eq_of_mul_eq`

**Lemma**

For any parameter $C$, if $A \cdot B$ equals $C$, then $A \cdot \left(B \cdot M\right)$ equals $C \cdot M$.

$$
\begin{gathered}
\forall\, C, \\
A \cdot B = C\;\Longrightarrow \\
A \cdot \left(B \cdot M\right) = C \cdot M
\end{gathered}
$$

**Lean declaration (line 160)**

```lean
lemma mul_mul_eq_of_mul_eq {C} : A * B = C → A * (B * M) = C * M
```

## `inclMatrix_gram_mul_eq_zero`

**Lemma**

if (For any parameter $i$, $j$, $e'\left(i\right)$ does not equal $e\left(j\right)$), then $\mathord{\text{inclMatrix}}\left(\mathbb{C}, e', \mathord{\text{ᴴ}}\right) \cdot \left(\mathord{\text{inclMatrix}}\left(\mathbb{C}, e\right) \cdot M\right)$ equals $0$.

$$
\begin{gathered}
\left(\forall\, i, j,\quad e'\left(i\right) \ne e\left(j\right)\right)\;\Longrightarrow \\
\mathord{\text{inclMatrix}}\left(\mathbb{C}, e', \mathord{\text{ᴴ}}\right) \cdot \left(\mathord{\text{inclMatrix}}\left(\mathbb{C}, e\right) \cdot M\right) = 0
\end{gathered}
$$

**Lean declaration (line 162)**

```lean
lemma inclMatrix_gram_mul_eq_zero : (∀ i j, e' i ≠ e j) →
  (inclMatrix ℂ e')ᴴ * (inclMatrix ℂ e * M) = 0
```

## `inclMatrix_gram_mul_eq_self`

**Lemma**

assuming For any parameter $i$, $j$, if $e\left(i\right)$ equals $e\left(j\right)$, then $i$ equals $j$ (denoted by $h$), $\mathord{\text{inclMatrix}}\left(\mathbb{C}, e, \mathord{\text{ᴴ}}\right) \cdot \left(\mathord{\text{inclMatrix}}\left(\mathbb{C}, e\right) \cdot M\right)$ equals $M$.

$$
\begin{gathered}
\forall\, h : \forall\, i, j,\quad e\left(i\right) = e\left(j\right) \Longrightarrow i = j, \\
\mathord{\text{inclMatrix}}\left(\mathbb{C}, e, \mathord{\text{ᴴ}}\right) \cdot \left(\mathord{\text{inclMatrix}}\left(\mathbb{C}, e\right) \cdot M\right) = M
\end{gathered}
$$

**Lean declaration (line 165)**

```lean
lemma inclMatrix_gram_mul_eq_self (h : ∀ i j, e i = e j → i = j) : (inclMatrix ℂ e)ᴴ *
  (inclMatrix ℂ e * M) = M
```

## `J₁_eq`

**Lemma**

$\mathord{\text{𝔰.J₁}}$ equals $\mathord{\text{𝔰.isotropicCols}} \cdot \mathord{\text{𝔰.dualColsᴴ}} + \mathord{\text{𝔰.dualCols}} \cdot \mathord{\text{𝔰.isotropicColsᴴ}} + \mathord{\text{𝔰.definiteCols}} \cdot \mathord{\text{𝔰.definiteColsᴴ}} - \mathord{\text{𝔰.zCol}} \cdot \mathord{\text{𝔰.zColᴴ}}$.

$$
\mathord{\text{𝔰.J₁}} = \mathord{\text{𝔰.isotropicCols}} \cdot \mathord{\text{𝔰.dualColsᴴ}} + \mathord{\text{𝔰.dualCols}} \cdot \mathord{\text{𝔰.isotropicColsᴴ}} + \mathord{\text{𝔰.definiteCols}} \cdot \mathord{\text{𝔰.definiteColsᴴ}} - \mathord{\text{𝔰.zCol}} \cdot \mathord{\text{𝔰.zColᴴ}}
$$

**Lean declaration (line 168)**

```lean
lemma J₁_eq : 𝔰.J₁ = 𝔰.isotropicCols * 𝔰.dualColsᴴ + 𝔰.dualCols * 𝔰.isotropicColsᴴ +
  𝔰.definiteCols * 𝔰.definiteColsᴴ - 𝔰.zCol * 𝔰.zColᴴ
```

## `unipotentOf`

> For q = (a, b), a complex ϱ×κ, b real ϱ×ϱ: the isometry 1 + XaWᴴ − WaᴴDᴴ + X(sk b − ½aaᴴ)Dᴴ,
> where X, W, D have columns e_i, x_i, e*_i and sk = `skewOfReal`.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 176)**

```lean
def unipotentOf : 𝔰.G₁ := U.of IsHermUnit.isUnit (1 + 𝔰.isotropicCols * q.1 * 𝔰.definiteColsᴴ -
  𝔰.definiteCols * q.1ᴴ * 𝔰.dualColsᴴ + 𝔰.isotropicCols *
  (skewOfReal q.2 - (2⁻¹ : ℂ) • (q.1 * q.1ᴴ)) * 𝔰.dualColsᴴ) (by simp [-inclMatrix]; module)
```

## `embedH`

> For h in the unitary group U(κ), the element of G₁ acting as h on X₀ and as the identity on
> the other basis vectors.

**Abbreviation**

Given parameter $h$, define $\mathord{\text{embedH}}\left(h\right)$ as $\left(\mathord{\text{toBesselH}}\left(\mathord{\text{𝔰}}, 1, h\right) : \mathord{\text{𝔰.G₁}}\right)$.

$$
\mathord{\text{embedH}}\left(h\right) = \left(\mathord{\text{toBesselH}}\left(\mathord{\text{𝔰}}, 1, h\right) : \mathord{\text{𝔰.G₁}}\right)
$$

**Lean declaration (line 182)**

```lean
abbrev embedH h := (toBesselH 𝔰 1 h : 𝔰.G₁)
```

## `norm_embedH_mul`

**Lemma**

For any parameter $h$, $\left\lVert \left(\mathord{\text{embedH}}\left(h\right) \cdot u\right).1.1 \right\rVert$ equals $\left\lVert \mathord{\text{u.1.1}} \right\rVert$.

$$
\begin{gathered}
\forall\, h, \\
\left\lVert \left(\mathord{\text{embedH}}\left(h\right) \cdot u\right).1.1 \right\rVert = \left\lVert \mathord{\text{u.1.1}} \right\rVert
\end{gathered}
$$

**Lean declaration (line 184)**

```lean
lemma norm_embedH_mul h : ‖(embedH h * u).1.1‖ = ‖u.1.1‖
```

## `liftUnitri`

> The lift to G₁ of the upper unitriangular matrix `unitriMatrix` x of size ϱ+1: an explicit
> isometry acting by this matrix on the frame e₁, …, e_ϱ, z and fixing X₀.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 189)**

```lean
def liftUnitri : 𝔰.G₁ := let v := (unitriMatrix x).submatrix castSucc fun _ : Unit ↦ 𝔰.top
  let a := (unitriMatrix x).submatrix castSucc castSucc
  U.of IsHermUnit.isUnit (𝔰.definiteCols * 𝔰.definiteColsᴴ + 𝔰.zCol * 𝔰.zColᴴ + 𝔰.isotropicCols *
    (a * 𝔰.isotropicColsᴴ + v * 𝔰.zColᴴ) + (𝔰.dualCols + 𝔰.zCol * vᴴ + (2⁻¹ : ℂ) •
    (𝔰.isotropicCols * v * vᴴ)) * a.adjugateᴴ * 𝔰.dualColsᴴ) (by simp [det_eq_one_of_unitriangular
    (lev := id) (Z := a) (by simp [a]; lia), adjugate_conjTranspose, mul_mul_eq_of_mul_eq
    (mul_adjugate _), mul_mul_eq_of_mul_eq (adjugate_mul _), -inclMatrix]; module)
```

## `coe_embedH`

**Lemma**

For any parameter $h$, $\mathord{\text{embedH}}\left(h\right).1.1$ equals $\mathord{\text{actOnCols}}\left(\mathord{\text{𝔰.definiteCols}}, h\right)$.

$$
\begin{gathered}
\forall\, h, \\
\mathord{\text{embedH}}\left(h\right).1.1 = \mathord{\text{actOnCols}}\left(\mathord{\text{𝔰.definiteCols}}, h\right)
\end{gathered}
$$

**Lean declaration (line 202)**

```lean
lemma coe_embedH h : (embedH h).1.1 = actOnCols 𝔰.definiteCols h
```

## `unipotentOf_mem_besselU0`

**Lemma**

$\mathord{\text{unipotentOf}}\left(q\right)$ belongs to $\mathord{\text{besselU0}}$.

$$
\mathord{\text{unipotentOf}}\left(q\right) \in \mathord{\text{besselU0}}
$$

**Lean declaration (line 204)**

```lean
lemma unipotentOf_mem_besselU0 : unipotentOf q ∈ besselU0
```

## `frameMatrix_liftUnitri`

> The block of the lift of x on the rows and columns of the frame (e₁, …, e_ϱ, z) is the upper
> unitriangular matrix with entries x above the diagonal.

**Lemma**

$\mathord{\text{frameMatrix}}\left(\mathord{\text{liftUnitri}}\left(x\right)\right)$ equals $\mathord{\text{unitriMatrix}}\left(x\right)$.

$$
\mathord{\text{frameMatrix}}\left(\mathord{\text{liftUnitri}}\left(x\right)\right) = \mathord{\text{unitriMatrix}}\left(x\right)
$$

**Lean declaration (line 208)**

```lean
@[simp] lemma frameMatrix_liftUnitri : frameMatrix (liftUnitri x) = unitriMatrix x
```

## `liftUnitri_mem_besselU`

> For every family x of entries above the diagonal of a (ϱ+1)×(ϱ+1) complex matrix, the lift
> of x lies in the subgroup 𝖴 (`Shape.Form.besselU`) of G₁.

**Lemma**

$\mathord{\text{liftUnitri}}\left(x\right)$ belongs to $\mathord{\text{besselU}}$.

$$
\mathord{\text{liftUnitri}}\left(x\right) \in \mathord{\text{besselU}}
$$

**Lean declaration (line 212)**

```lean
lemma liftUnitri_mem_besselU : liftUnitri x ∈ besselU
```

## `exists_mul_unipotentOf_dualCols_eq`

> If B has ϱ columns that span an isotropic space and are dual to the frame sf (h(sf_a, B_b) =
> δ_ab, with h(sz, B_b) = 0), then B = su(e*₁, …, e*_ϱ) for some u = `unipotentOf` q in 𝖴⁰.

**Lemma**

For any parameter $B$, assuming $\left(\mathord{\text{s.1.1}} \cdot \mathord{\text{𝔰.frameCols}}\right)\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{𝔰.J₁}} \cdot B$ equals $\mathord{\text{inclMatrix}}\left(\mathbb{C}, \mathord{\text{castSucc}}\right)$ (denoted by $a$) and $\mathord{\text{Bᴴ}} \cdot \mathord{\text{𝔰.J₁}} \cdot B$ equals $0$ (denoted by $b$), There exists parameter $q$ such that $\left(s \cdot \mathord{\text{unipotentOf}}\left(q\right)\right).1.1 \cdot \mathord{\text{𝔰.dualCols}}$ equals $B$.

$$
\begin{gathered}
\forall\, B,\; a : \left(\mathord{\text{s.1.1}} \cdot \mathord{\text{𝔰.frameCols}}\right)\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{𝔰.J₁}} \cdot B = \mathord{\text{inclMatrix}}\left(\mathbb{C}, \mathord{\text{castSucc}}\right),\; b : \mathord{\text{Bᴴ}} \cdot \mathord{\text{𝔰.J₁}} \cdot B = 0, \\
\exists\, q,\quad \left(s \cdot \mathord{\text{unipotentOf}}\left(q\right)\right).1.1 \cdot \mathord{\text{𝔰.dualCols}} = B
\end{gathered}
$$

**Lean declaration (line 217)**

```lean
lemma exists_mul_unipotentOf_dualCols_eq {B} (a : (s.1.1 * 𝔰.frameCols)ᴴ * 𝔰.J₁ * B = inclMatrix ℂ
  castSucc) (b : Bᴴ * 𝔰.J₁ * B = 0) : ∃ q, (s * unipotentOf q).1.1 * 𝔰.dualCols = B
```

## `exists_embedH_eq_of_fix_frameCols`

**Lemma**

assuming $\mathord{\text{s.1.1}} \cdot \mathord{\text{𝔰.frameCols}}$ equals $\mathord{\text{𝔰.frameCols}}$ (denoted by $H$), There exists parameter $q$, $h$ such that $s \cdot \mathord{\text{unipotentOf}}\left(q\right)$ equals $\mathord{\text{embedH}}\left(h\right)$.

$$
\begin{gathered}
\forall\, H : \mathord{\text{s.1.1}} \cdot \mathord{\text{𝔰.frameCols}} = \mathord{\text{𝔰.frameCols}}, \\
\exists\, q, h,\quad s \cdot \mathord{\text{unipotentOf}}\left(q\right) = \mathord{\text{embedH}}\left(h\right)
\end{gathered}
$$

**Lean declaration (line 223)**

```lean
lemma exists_embedH_eq_of_fix_frameCols (H : s.1.1 * 𝔰.frameCols = 𝔰.frameCols) : ∃ q h,
  s * unipotentOf q = embedH h
```

## `mem_besselU0_iff_unipotentOf`

**Lemma**

$u$ belongs to $\mathord{\text{besselU0}}$ if and only if (There exists parameter $q$ such that $u$ equals $\mathord{\text{unipotentOf}}\left(q\right)$).

$$
u \in \mathord{\text{besselU0}} \iff \left(\exists\, q,\quad u = \mathord{\text{unipotentOf}}\left(q\right)\right)
$$

**Lean declaration (line 228)**

```lean
lemma mem_besselU0_iff_unipotentOf : u ∈ besselU0 ↔ ∃ q, u = unipotentOf q
```

## `Shape.besselHaar₀`

> The measure on 𝖴⁰ that is the image of Lebesgue measure on the parameter space
> `Shape.UnipotentParams` under the parametrisation `unipotentOf`.

**Definition**

define $\mathord{\text{Shape.besselHaar₀}}$ as $\mathord{\text{volume.map}}\left(\left(\beta := \mathord{\text{besselU0}}\right), \left(\left\langle \mathord{\text{\_}}, \mathord{@}\mathord{\text{unipotentOf\_mem\_besselU0}}\left(\mathord{\text{𝔰}}, \mathord{\cdot}\right) \right\rangle\right)\right)$.

$$
\mathord{\text{Shape.besselHaar₀}} = \mathord{\text{volume.map}}\left(\left(\beta := \mathord{\text{besselU0}}\right), \left(\left\langle \mathord{\text{\_}}, \mathord{@}\mathord{\text{unipotentOf\_mem\_besselU0}}\left(\mathord{\text{𝔰}}, \mathord{\cdot}\right) \right\rangle\right)\right)
$$

**Lean declaration (line 235)**

```lean
def Shape.besselHaar₀ := volume.map (β := besselU0) (⟨_, @unipotentOf_mem_besselU0 𝔰 ·⟩)
```

## `Shape.besselHaar`

> The measure on 𝖴 that is the image of dx du under (x, u) ↦ u·x̃, with x unitriangular, x̃
> its lift, dx Lebesgue measure and du = `Shape.besselHaar₀`.

**Definition**

define $\mathord{\text{Shape.besselHaar}}$ as $\mathord{\text{volume.prod}}\left(\mathord{\text{𝔰.besselHaar₀}}\right).\mathord{\text{map}}\left(\left(\beta := \mathord{\text{besselU}}\right), q \mapsto \left\langle \mathord{\text{\_}}, \mathord{\text{mul\_mem}}\left(\mathord{\text{q.2.2.1}}, \mathord{\text{liftUnitri\_mem\_besselU}}\left(\mathord{\text{q.1}}\right)\right) \right\rangle\right)$.

$$
\mathord{\text{Shape.besselHaar}} = \mathord{\text{volume.prod}}\left(\mathord{\text{𝔰.besselHaar₀}}\right).\mathord{\text{map}}\left(\left(\beta := \mathord{\text{besselU}}\right), q \mapsto \left\langle \mathord{\text{\_}}, \mathord{\text{mul\_mem}}\left(\mathord{\text{q.2.2.1}}, \mathord{\text{liftUnitri\_mem\_besselU}}\left(\mathord{\text{q.1}}\right)\right) \right\rangle\right)
$$

**Lean declaration (line 239)**

```lean
def Shape.besselHaar := (volume.prod 𝔰.besselHaar₀).map (β := besselU) fun q ↦
  ⟨_, mul_mem q.2.2.1 (liftUnitri_mem_besselU q.1)⟩
```

## `besselQuotMeasure`

> The measure on G₁ that computes integrals over 𝖴\G₁: Haar measure weighted by a chosen
> cutoff for the measure `Shape.besselHaar` on 𝖴.

**Abbreviation**

define $\mathord{\text{besselQuotMeasure}}$ as $\mathord{\text{orbitMeasure}}\left(\mathord{\text{𝔰.besselHaar}}, \mathord{\text{volume}}\right)$ with values of type $\mathord{\text{Measure}}\left(\mathord{\text{𝔰.G₁}}\right)$.

$$
\mathord{\text{besselQuotMeasure}} = \mathord{\text{orbitMeasure}}\left(\mathord{\text{𝔰.besselHaar}}, \mathord{\text{volume}}\right)
$$

**Lean declaration (line 244)**

```lean
abbrev besselQuotMeasure : Measure 𝔰.G₁ := orbitMeasure 𝔰.besselHaar volume
```

## Lean context

```lean
noncomputable section

section

open Matrix

variable (𝔰 : Shape)

variable {𝔰} (y : 𝔰.G₁) (a : Fin (𝔰.ϱ + 1)) {j}

attribute [simp] IsFreeEntry.eq_1 IsFreeEntry.eq_2 IsFreeEntry.eq_3

end

open Matrix MeasureTheory Measure Complex MeasurableEquiv Fin

attribute [local instance] sigmaFinite_map

open MatMul Norms.L2Operator

attribute [local simp] forall_fin_succ' Matrix.mul_apply frameMatrix inclMatrix
  val_toBesselH_apply_coe

variable {𝔰 : Shape} {s u : 𝔰.G₁} {l m n o : Type} [Fintype n] {e : m → n} {e' : l → n}
  (q : 𝔰.UnipotentParams) {M : Matrix m o ℂ} (x : UpperEntries 𝔰.n) {A : Matrix l n ℂ} {B :
  Matrix n m ℂ}

variable [Fintype m]

attribute [local simp] FI.level Fin.ne_of_gt J₁_eq inclMatrix_gram_mul_eq_zero
  inclMatrix_gram_mul_eq_self mem_besselU mem_besselU0_iff unitriMatrix

attribute [local simp ←] ext_iff

attribute [simps (attr := local simp) (rhsMd := .default) -isSimp coe_val,
  irreducible] liftUnitri unipotentOf
```
