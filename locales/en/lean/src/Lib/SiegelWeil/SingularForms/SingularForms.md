# Mathematical notes on `SingularForms.lean`

Source file `src/Lib/SiegelWeil/SingularForms/SingularForms.lean`

Declarations identified: 29.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Known result: Singular forms are governed by their coefficients at unimodular indices. The
> setting here is adelic, unitary and not holomorphic, and singularity comes from one split place.
> Only the vanishing half is proved, by induction on the index of a lattice in its dual. Source: E.
> Freitag, Singular Modular Forms and Theta Relations, Lecture Notes in Math. 1487, Springer 1991; see
> also J.-S. Li, Automorphic forms with degenerate Fourier coefficients, Amer. J. Math. 119 (1997).
> 
> This file: Adapted hyperbolic splittings compose, reindex and factor in stages. Coefficient at a
> degenerate index; definition of invariance under the radical at split places. Fourier expansion
> along a larger isotropic space; coefficient vanishes with singular-index ones. Singular forms:
> coefficients vanish if unimodular ones do, by induction on lattice index.

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{IsBaseAdapted}}\left(\mathord{\text{D.symm}}\right)$.

$$
\mathord{\text{IsBaseAdapted}}\left(\mathord{\text{D.symm}}\right)
$$

**Lean declaration (line 24)**

```lean
instance : IsBaseAdapted D.symm
```

## `isIntMatrix_kAdelic_and_lCoord`

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 27)**

```lean
lemma isIntMatrix_kAdelic_and_lCoord : let O := (Ô E).comap (.snd ..); IsIntMatrix O D.kAdelic ∧
    IsIntMatrix O D.lCoord := h.rec
  (by simp_all [IsOrthoIntegral, IsIntMatrix, lCoord, stdForm, star_mem_Ô])
```

## `exists_isBaseAdapted_reindex`

**Lemma**

For any parameter of type $\mathord{\text{Unit}} \simeq p$ $e$, There exists parameter of type $\mathord{\text{V'.Splitting}}\left(V, \mathord{\text{\_}}\right)$ $A'$ such that $\mathord{\text{IsBaseAdapted}}\left(A'\right)$ holds and ($\mathord{\text{A'.k}}$ equals $\mathord{\text{D.k.submatrix}}\left(\mathord{\text{id}}, e\right)$ and $\mathord{\text{A'.i}}$ equals $\mathord{\text{D.i}}$).

$$
\begin{gathered}
\forall\, e : \mathord{\text{Unit}} \simeq p, \\
\exists\, A' : \mathord{\text{V'.Splitting}}\left(V, \mathord{\text{\_}}\right),\quad \mathord{\text{IsBaseAdapted}}\left(A'\right) \land \mathord{\text{A'.k}} = \mathord{\text{D.k.submatrix}}\left(\mathord{\text{id}}, e\right) \land \mathord{\text{A'.i}} = \mathord{\text{D.i}}
\end{gathered}
$$

**Lean declaration (line 33)**

```lean
lemma exists_isBaseAdapted_reindex (e : Unit ≃ p) : ∃ A' : V'.Splitting V _, IsBaseAdapted A' ∧
  A'.k = D.k.submatrix id e ∧ A'.i = D.i
```

## `exists_isBaseAdapted_stage`

> An adapted splitting D of V′ over V factors in two stages: for a bijection e from n₁ ⊕ q to p,
> some adapted splitting of V′ over V plus q planes, followed by removing these planes, has the frame
> k (reindexed) and embedding i of D.

**Lemma**

For any parameter of type $\mathord{\text{\_}} \simeq p$ $e$, There exists parameter of type $\mathord{\text{V'.Splitting}}\left(\mathord{\text{\_}}, \mathord{\text{n₁}}\right)$ $\mathord{\text{A₁}}$ such that $\mathord{\text{IsBaseAdapted}}\left(\mathord{\text{A₁}}\right)$ holds and ($\mathord{\text{A₁.comp}}\left(\mathord{\text{removePlanes}}\left(q, V\right)\right).k$ equals $\mathord{\text{D.k.submatrix}}\left(\mathord{\text{id}}, e\right)$ and $\mathord{\text{A₁.comp}}\left(\mathord{\text{removePlanes}}\,\ldots\right).i$ equals $\mathord{\text{D.i}}$).

$$
\begin{gathered}
\forall\, e : \mathord{\text{\_}} \simeq p, \\
\exists\, \mathord{\text{A₁}} : \mathord{\text{V'.Splitting}}\left(\mathord{\text{\_}}, \mathord{\text{n₁}}\right),\quad \mathord{\text{IsBaseAdapted}}\left(\mathord{\text{A₁}}\right) \land \mathord{\text{A₁.comp}}\left(\mathord{\text{removePlanes}}\left(q, V\right)\right).k = \mathord{\text{D.k.submatrix}}\left(\mathord{\text{id}}, e\right) \land \mathord{\text{A₁.comp}}\left(\mathord{\text{removePlanes}}\,\ldots\right).i = \mathord{\text{D.i}}
\end{gathered}
$$

**Lean declaration (line 41)**

```lean
lemma exists_isBaseAdapted_stage (e : _ ≃ p) : ∃ A₁ : V'.Splitting _ n₁, IsBaseAdapted A₁ ∧
    (A₁.comp (removePlanes q V)).k = D.k.submatrix id e ∧ (A₁.comp (removePlanes ..)).i = D.i
```

## `Instance 2`

**Typeclass instance**

Given parameter $r$, parameter of type $\mathord{\text{Space}}\left(E, \mathord{\text{n₁}}, r\right)$ $W$, parameter of type $\mathord{\text{V.Splitting}}\left(W, q\right)$ $A$, an instance of $\mathord{\text{IsBaseAdapted}}\left(A\right)$ is available, provide an instance of $\mathord{\text{IsBaseAdapted}}\left(\mathord{\text{D.comp}}\left(A\right)\right)$.

$$
\mathord{\text{IsBaseAdapted}}\left(\mathord{\text{D.comp}}\left(A\right)\right)
$$

**Lean declaration (line 51)**

```lean
instance {r} {W : Space E n₁ r} {A : V.Splitting W q} [h' : IsBaseAdapted A] :
  IsBaseAdapted (D.comp A)
```

## `symm_adelic`

**Lemma**

For any parameter of type $\mathord{\text{W.Splitting}}\left(\mathord{\text{W₂}}, p\right)$ $A$, $\mathord{\text{A.symm.kAdelic}}$ equals $\mathord{\text{A.lAdelic}}$ and ($\mathord{\text{A.symm.iAdelic}}$ equals $\mathord{\text{A.iAdelic}}$ and ($\mathord{\text{A.symm.lCoord}}$ equals $\mathord{\text{A.kCoord}}$ and ($\mathord{\text{A.symm.iCoord}}$ equals $\mathord{\text{A.iCoord}}$ and $\mathord{\text{A.symm.symm}}$ equals $A$))).

$$
\begin{gathered}
\forall\, A : \mathord{\text{W.Splitting}}\left(\mathord{\text{W₂}}, p\right), \\
\mathord{\text{A.symm.kAdelic}} = \mathord{\text{A.lAdelic}} \land \mathord{\text{A.symm.iAdelic}} = \mathord{\text{A.iAdelic}} \land \mathord{\text{A.symm.lCoord}} = \mathord{\text{A.kCoord}} \land \mathord{\text{A.symm.iCoord}} = \mathord{\text{A.iCoord}} \land \mathord{\text{A.symm.symm}} = A
\end{gathered}
$$

**Lean declaration (line 69)**

```lean
@[simp] lemma symm_adelic (A : W.Splitting W₂ p) : A.symm.kAdelic = A.lAdelic ∧ A.symm.iAdelic =
  A.iAdelic ∧ A.symm.lCoord = A.kCoord ∧ A.symm.iCoord = A.iCoord ∧ A.symm.symm = A
```

## `comp_lCoord`

**Lemma**

$\mathord{\text{A.comp}}\left(B\right).\mathord{\text{lCoord}}$ equals $\mathord{\text{fromRows}}\left(\mathord{\text{A.lCoord}}, \mathord{\text{B.lCoord}} \cdot \mathord{\text{A.iCoord}}\right)$.

$$
\mathord{\text{A.comp}}\left(B\right).\mathord{\text{lCoord}} = \mathord{\text{fromRows}}\left(\mathord{\text{A.lCoord}}, \mathord{\text{B.lCoord}} \cdot \mathord{\text{A.iCoord}}\right)
$$

**Lean declaration (line 73)**

```lean
@[simp] lemma comp_lCoord : (A.comp B).lCoord =
  fromRows A.lCoord (B.lCoord * A.iCoord)
```

## `borderedCentreCoeff`

> The Fourier coefficient of f along the composite of the splittings A (one isotropic line)
> and B, at the index with first row σ and remaining rows (0 T).

**Abbreviation**

Given parameter $\sigma$, define $\mathord{\text{borderedCentreCoeff}}\left(\sigma\right)$ as $\mathord{\text{A.comp}}\left(B\right).\mathord{\text{centreCoeff}}\left(\mathord{\text{fromRows}}\left(\sigma, \mathord{\text{fromCols}}\left(0, T\right)\right), f\right)$.

$$
\mathord{\text{borderedCentreCoeff}}\left(\sigma\right) = \mathord{\text{A.comp}}\left(B\right).\mathord{\text{centreCoeff}}\left(\mathord{\text{fromRows}}\left(\sigma, \mathord{\text{fromCols}}\left(0, T\right)\right), f\right)
$$

**Lean declaration (line 78)**

```lean
abbrev borderedCentreCoeff σ := (A.comp B).centreCoeff (fromRows σ (fromCols 0 T)) f
```

## `RadicalInvariant`

> For every first row σ, the coefficient `Space.Splitting.borderedCentreCoeff` of f agrees at g
> and νg whenever ν = 1 + ē·kc − e·a with ck = 0, k the isotropic vector of A.

**Definition of the proposition**

For any parameter of type $\mathord{\text{𝔸}}\left(E\right)$ $e$, parameter $g$, For any parameter $\sigma$, $\nu$, parameter of type $\mathord{\text{Matrix}}\left(\mathord{\text{Unit}}, n, \mathord{\text{𝔸}}\left(E\right)\right)$ $c$, parameter $a$, if $c \cdot \mathord{\text{A.kAdelic}}$ equals $0$ and $\mathord{\text{ν.mat}}$ equals $1 + \left(\mathord{\text{star}}\left(e\right) \cdot \left(\mathord{\text{A.kAdelic}} \cdot c\right) - e \cdot a\right)$, then $\mathord{\text{A.borderedCentreCoeff}}\left(B, T, f, \sigma, \nu \cdot g\right)$ equals $\mathord{\text{A.borderedCentreCoeff}}\left(B, T, f, \sigma, g\right)$.

$$
\begin{gathered}
\forall\, e : \mathord{\text{𝔸}}\left(E\right),\; g, \\
\forall\, \sigma, \nu,\; c : \mathord{\text{Matrix}}\left(\mathord{\text{Unit}}, n, \mathord{\text{𝔸}}\left(E\right)\right),\; a, \\
c \cdot \mathord{\text{A.kAdelic}} = 0\;\Longrightarrow \\
\mathord{\text{ν.mat}} = 1 + \left(\mathord{\text{star}}\left(e\right) \cdot \left(\mathord{\text{A.kAdelic}} \cdot c\right) - e \cdot a\right)\;\Longrightarrow \\
\mathord{\text{A.borderedCentreCoeff}}\left(B, T, f, \sigma, \nu \cdot g\right) = \mathord{\text{A.borderedCentreCoeff}}\left(B, T, f, \sigma, g\right)
\end{gathered}
$$

**Lean declaration (line 82)**

```lean
def RadicalInvariant (e : 𝔸 E) g := ∀ ⦃σ ν⦄ (c : Matrix Unit n (𝔸 E)) a, c * A.kAdelic = 0 →
  ν.mat = 1 + (star e •
  (A.kAdelic * c) - e • a) → A.borderedCentreCoeff B T f σ (ν * g) = A.borderedCentreCoeff B T f σ g
```

## `shearElt`

> The shift u ↦ u − k_B xᴴ of the isotropic vector u of A by the frame of B: a central element of
> the radical for the opposite of A followed by B.

**Definition**

Given parameter of type $\mathord{\text{W₀.Splitting}}\left(\mathord{\text{W₂}}, p\right)$ $B$, parameter $x$, define $\mathord{\text{shearElt}}\left(B, x\right)$ as $\mathord{\text{A.symm.comp}}\left(B\right).\mathord{\text{radicalCentre}}\left(\mathord{\text{fromBlocks}}\left(0, x, 0, 0\right)\right)$.

$$
\mathord{\text{shearElt}}\left(B, x\right) = \mathord{\text{A.symm.comp}}\left(B\right).\mathord{\text{radicalCentre}}\left(\mathord{\text{fromBlocks}}\left(0, x, 0, 0\right)\right)
$$

**Lean declaration (line 97)**

```lean
def shearElt (B : W₀.Splitting W₂ p) x := (A.symm.comp B).radicalCentre (fromBlocks 0 x 0 0)
```

## `actsOnFrame_shearElt`

**Lemma**

For any parameter of type $\mathord{\text{W₀.Splitting}}\left(\mathord{\text{W₂}}, p\right)$ $B$, parameter $x$, $\mathord{\text{A.comp}}\left(B\right).\mathord{\text{ActsOnFrame}}\left(\mathord{\text{A.shearElt}}\left(B, x\right), \mathord{\text{fromBlocks}}\left(1, 0, -\mathord{\text{xᴴ}}, 1\right)\right)$ holds.

$$
\begin{gathered}
\forall\, B : \mathord{\text{W₀.Splitting}}\left(\mathord{\text{W₂}}, p\right),\; x, \\
\mathord{\text{A.comp}}\left(B\right).\mathord{\text{ActsOnFrame}}\left(\mathord{\text{A.shearElt}}\left(B, x\right), \mathord{\text{fromBlocks}}\left(1, 0, -\mathord{\text{xᴴ}}, 1\right)\right)
\end{gathered}
$$

**Lean declaration (line 103)**

```lean
lemma actsOnFrame_shearElt (B : W₀.Splitting W₂ p) x :
  (A.comp B).ActsOnFrame (A.shearElt B x) (fromBlocks 1 0 (-xᴴ) 1)
```

## `RadicalInvariant.borderedCentreCoeff_radicalElt_mul`

> Let f be automorphic, S non-empty, and `Space.Splitting.RadicalInvariant` hold at g for the
> idempotent of S. If the coefficient `Space.Splitting.borderedCentreCoeff` at σ, g is non-zero, it
> equals the coefficient at index σ = 0 at every n(c, z)g, n = `Space.Splitting.radicalElt`.

**Lemma**

For any parameter of type $\mathord{\text{IsAutFunction}}\left(W, f\right)$ $\mathord{\text{hf}}$, parameter $S$, $g$, $\sigma$, parameter of type $\mathord{\text{A.RadicalInvariant}}\left(B, T, f, \mathord{\text{idemAdele}}\left(S\right), g\right)$ $h$, parameter of type $\mathord{\text{S.Nonempty}}$ $\mathord{\text{he}}$, parameter $z$, assuming $\mathord{\text{A.borderedCentreCoeff}}\left(B, T, f, \sigma, g\right)$ does not equal $0$ (denoted by $k$), For any parameter $c$, $\mathord{\text{A.borderedCentreCoeff}}\left(B, T, f, 0, \mathord{\text{A.radicalElt}}\left(c, z\right) \cdot g\right)$ equals $\mathord{\text{A.borderedCentreCoeff}}\left(B, T, f, \sigma, g\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hf}} : \mathord{\text{IsAutFunction}}\left(W, f\right),\; S, g, \sigma,\; h : \mathord{\text{A.RadicalInvariant}}\left(B, T, f, \mathord{\text{idemAdele}}\left(S\right), g\right),\; \mathord{\text{he}} : \mathord{\text{S.Nonempty}},\; k : \mathord{\text{A.borderedCentreCoeff}}\left(B, T, f, \sigma, g\right) \ne 0,\; z, \\
\forall\, c, \\
\mathord{\text{A.borderedCentreCoeff}}\left(B, T, f, 0, \mathord{\text{A.radicalElt}}\left(c, z\right) \cdot g\right) = \mathord{\text{A.borderedCentreCoeff}}\left(B, T, f, \sigma, g\right)
\end{gathered}
$$

**Lean declaration (line 109)**

```lean
lemma RadicalInvariant.borderedCentreCoeff_radicalElt_mul (hf : IsAutFunction W f) {S g σ} (h :
  A.RadicalInvariant B T f (idemAdele S) g) (he : S.Nonempty) (k : A.borderedCentreCoeff B T f σ
  g ≠ 0) z : ∀ c, A.borderedCentreCoeff B T f 0 (A.radicalElt c z * g) = A.borderedCentreCoeff B T f
  σ g
```

## `radicalCentre_eq_comp`

**Lemma**

For any parameter $M$, $\mathord{\text{D.radicalCentre}}\left(M\right)$ equals $\mathord{\text{A.comp}}\left(B\right).\mathord{\text{radicalCentre}}\left(\mathord{\text{fromBlocks}}\left(0, 0, 0, M\right)\right)$.

$$
\begin{gathered}
\forall\, M, \\
\mathord{\text{D.radicalCentre}}\left(M\right) = \mathord{\text{A.comp}}\left(B\right).\mathord{\text{radicalCentre}}\left(\mathord{\text{fromBlocks}}\left(0, 0, 0, M\right)\right)
\end{gathered}
$$

**Lean declaration (line 130)**

```lean
lemma radicalCentre_eq_comp M : D.radicalCentre M = (A.comp B).radicalCentre (fromBlocks 0 0 0 M)
```

## `isContPeriodic_centreCoeff`

**Lemma**

For any parameter $X$, $\mathord{\text{IsContPeriodic}}\left(\mathord{\text{ratMatrices}}\,\ldots, \left(\mathord{\text{D.centreCoeff}}\left(T, f\right) \mathbin{<\!|} \mathord{\text{A.comp}}\left(B\right).\mathord{\text{radicalCentre}}\left(\mathord{\cdot}\right) \cdot X\right)\right)$ holds.

$$
\begin{gathered}
\forall\, X, \\
\mathord{\text{IsContPeriodic}}\left(\mathord{\text{ratMatrices}}\,\ldots, \left(\mathord{\text{D.centreCoeff}}\left(T, f\right) \mathbin{<\!|} \mathord{\text{A.comp}}\left(B\right).\mathord{\text{radicalCentre}}\left(\mathord{\cdot}\right) \cdot X\right)\right)
\end{gathered}
$$

**Lean declaration (line 133)**

```lean
lemma isContPeriodic_centreCoeff X : IsContPeriodic (ratMatrices ..) (D.centreCoeff T f <|
  (A.comp B).radicalCentre · * X)
```

## `centreCoeff_centreCoeff`

> Let D split W along the image of the isotropic frame of B, and f be automorphic. The Fourier
> coefficient along the composite of A and B, at the block index [[σ, a], [η, T]], is the same
> for f and for its coefficient along D at T.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 139)**

```lean
lemma centreCoeff_centreCoeff {R X} : let F := (A.comp B).centreCoeff R; F
    (D.centreCoeff R.toBlocks₂₂ f) X = F f X :=
  R.fromBlocks_toBlocks ▸ by
  refine' .trans (by
    simp [centreCoeff, ← quotMean_const_mul, radicalCentre_eq_comp hD, mul_left_comm]
    rfl) (quotMean_quotMean _
  (isDualFamily_ratMatrices.isContPeriodic_mul (isContPeriodic_radicalCentre _ hf _) _) _
  (.comp (.mk' (fromBlocks 0 0 0) _) (.snd ..) +
  .fst ..) (.add _ _) _ (⟨⟨·, 0⟩, _⟩)) <;> simp_all [add_mem] <;> fun_prop
```

## `centreCoeff_eq_zero_of_shearElt`

> Let f be automorphic, det T ≠ 0, and D have the isotropic frame k of B carried into W. If
> the coefficients `Space.Splitting.borderedCentreCoeff` vanish for all σ at all shears s_x X
> (`Space.Splitting.shearElt`), the T-th coefficient along D vanishes at X.

**Lemma**

For any parameter $X$, assuming $\mathord{\text{det}}\left(T\right)$ does not equal $0$ (denoted by $\mathord{\text{hT}}$) and For any parameter $x$, $\sigma$, $\mathord{\text{A.borderedCentreCoeff}}\left(B, T, f, \sigma, \mathord{\text{A.shearElt}}\left(B, x\right) \cdot X\right)$ equals $0$ (denoted by $H$), $\mathord{\text{D.centreCoeff}}\left(T, f, X\right)$ equals $0$.

$$
\begin{gathered}
\forall\, \mathord{\text{hT}} : \mathord{\text{det}}\left(T\right) \ne 0,\; X,\; H : \forall\, x, \sigma,\quad \mathord{\text{A.borderedCentreCoeff}}\left(B, T, f, \sigma, \mathord{\text{A.shearElt}}\left(B, x\right) \cdot X\right) = 0, \\
\mathord{\text{D.centreCoeff}}\left(T, f, X\right) = 0
\end{gathered}
$$

**Lean declaration (line 152)**

```lean
lemma centreCoeff_eq_zero_of_shearElt (hT : det T ≠ 0) {X} (H : ∀ x σ, A.borderedCentreCoeff B T f σ
  (A.shearElt B x * X) = 0) : D.centreCoeff T f X = 0
```

## `closureIntegers`

> The ring of adeles that are integral at the places of S ∪ S̄.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 181)**

```lean
def closureIntegers : Subring (𝔸 E) := by
  use! {x | (idemAdele S.conjClosure * x).2 ∈ Ô E} <;> simp [Ô, idem_apply, ite_mem] <;> bound
```

## `closurePart`

> The endomorphism of the adelic unitary group that keeps the components on S ∪ S̄ and
> replaces all others by 1.

**Definition**

define $\mathord{\text{closurePart}}$ as $\mathord{\text{.prodMap}}\left(1, \mathord{\text{componentOn}}\left(n, S\right)\right)$ with values of type $G\left(E, s\right) \mathbin{\text{→*}} G\left(E, s\right)$.

$$
\mathord{\text{closurePart}} = \mathord{\text{.prodMap}}\left(1, \mathord{\text{componentOn}}\left(n, S\right)\right)
$$

**Lean declaration (line 186)**

```lean
def closurePart : G E s →* G E s := .prodMap 1 (componentOn n S)
```

## `idemAdele_cj_mul_self`

**Lemma**

$\mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right) \cdot \mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right)$ equals $\mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right)$.

$$
\mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right) \cdot \mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right) = \mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right)
$$

**Lean declaration (line 192)**

```lean
@[simp high] lemma idemAdele_cj_mul_self : idemAdele S.conjClosure * idemAdele S.conjClosure =
  idemAdele S.conjClosure
```

## `star_idemAdele_cj`

**Lemma**

$\mathord{\text{star}}\left(\mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right)\right)$ equals $\mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right)$.

$$
\mathord{\text{star}}\left(\mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right)\right) = \mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right)
$$

**Lean declaration (line 195)**

```lean
@[simp] lemma star_idemAdele_cj : star (idemAdele S.conjClosure) =
  idemAdele S.conjClosure
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{IsStarStable}}\left(\mathord{\text{closureIntegers}}\left(S\right)\right)$.

$$
\mathord{\text{IsStarStable}}\left(\mathord{\text{closureIntegers}}\left(S\right)\right)
$$

**Lean declaration (line 199)**

```lean
instance : IsStarStable (closureIntegers S)
```

## `mat_closurePart`

**Lemma**

For any parameter $g$, $\mathord{\text{closurePart}}\left(\left(s := s\right), S, g\right).\mathord{\text{mat}}$ equals $\mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right) \cdot \mathord{\text{g.mat}} + \left(1 - \mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right)\right) \cdot 1$.

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{closurePart}}\left(\left(s := s\right), S, g\right).\mathord{\text{mat}} = \mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right) \cdot \mathord{\text{g.mat}} + \left(1 - \mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right)\right) \cdot 1
\end{gathered}
$$

**Lean declaration (line 201)**

```lean
@[simp] lemma mat_closurePart g : (closurePart (s := s) S g).mat =
  idemAdele S.conjClosure • g.mat + (1 - idemAdele S.conjClosure) • 1
```

## `invDifferentIdele`

> The idele ȷκκ̄, with κ = `WeilData.scaleIdele`; its finite part is ȷαᾱ.

**Definition**

define $\mathord{\text{invDifferentIdele}}$ as $\mathord{\text{.map}}\left(\mathord{\text{toAdele}}\left(\left(E := E\right)\right), \mathord{\text{.mk0}}\left(\left(j : E\right), \mathord{\text{j\_ne\_zero}}\right)\right) \cdot \mathord{\text{scaleIdele}}\left(E\right) \cdot \mathord{\text{star}}\left(\mathord{\text{scaleIdele}}\left(E\right)\right)$.

$$
\mathord{\text{invDifferentIdele}} = \mathord{\text{.map}}\left(\mathord{\text{toAdele}}\left(\left(E := E\right)\right), \mathord{\text{.mk0}}\left(\left(j : E\right), \mathord{\text{j\_ne\_zero}}\right)\right) \cdot \mathord{\text{scaleIdele}}\left(E\right) \cdot \mathord{\text{star}}\left(\mathord{\text{scaleIdele}}\left(E\right)\right)
$$

**Lean declaration (line 209)**

```lean
def invDifferentIdele :=
  .map (toAdele (E := E)) (.mk0 (j : E) j_ne_zero) * scaleIdele E * star (scaleIdele E)
```

## `siegelBracket`

> Siegel's T[γ] = γᴴTγ for a rational matrix T and an adelic matrix γ, divided by the idele δ
> = ȷκκ̄ (`invDifferentIdele`).

**Definition**

Given parameter of type $\mathord{\text{Matrix}}\left(p, p, E\right)$ $T$, parameter $\gamma$, define $\mathord{\text{siegelBracket}}\left(T, \gamma\right)$ as $\mathord{\text{invDifferentIdele}}\left(E\right)^{-1}.1 \cdot \left(\mathord{\text{γᴴ}} \cdot \mathord{\text{T.map}}\left(\mathord{\text{toAdele}}\right) \cdot \gamma\right)$.

$$
\mathord{\text{siegelBracket}}\left(T, \gamma\right) = \mathord{\text{invDifferentIdele}}\left(E\right)^{-1}.1 \cdot \left(\mathord{\text{γᴴ}} \cdot \mathord{\text{T.map}}\left(\mathord{\text{toAdele}}\right) \cdot \gamma\right)
$$

**Lean declaration (line 214)**

```lean
def siegelBracket (T : Matrix p p E) γ := (invDifferentIdele E)⁻¹.1 • (γᴴ * T.map toAdele * γ)
```

## `star_invDifferentIdele_inv`

**Lemma**

$\mathord{\text{star}}\left(\mathord{\text{invDifferentIdele}}\left(E\right)^{-1}.1\right)$ equals $-\mathord{\text{invDifferentIdele}}\left(E\right)^{-1}.1$.

$$
\mathord{\text{star}}\left(\mathord{\text{invDifferentIdele}}\left(E\right)^{-1}.1\right) = -\mathord{\text{invDifferentIdele}}\left(E\right)^{-1}.1
$$

**Lean declaration (line 216)**

```lean
lemma star_invDifferentIdele_inv : star (invDifferentIdele E)⁻¹.1 = -(invDifferentIdele
  E)⁻¹.1
```

## `closurePart_radicalElt`

**Lemma**

For any parameter $c$, $z$, $\mathord{\text{closurePart}}\left(S, \mathord{\text{D.radicalElt}}\left(c, z\right)\right)$ equals $\mathord{\text{D.radicalElt}}\left(\mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right) \cdot c, \mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right) \cdot z\right)$.

$$
\begin{gathered}
\forall\, c, z, \\
\mathord{\text{closurePart}}\left(S, \mathord{\text{D.radicalElt}}\left(c, z\right)\right) = \mathord{\text{D.radicalElt}}\left(\mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right) \cdot c, \mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right) \cdot z\right)
\end{gathered}
$$

**Lean declaration (line 222)**

```lean
lemma closurePart_radicalElt c z : closurePart S (D.radicalElt c z) = D.radicalElt (idemAdele
  S.conjClosure • c) (idemAdele S.conjClosure • z)
```

## `closurePart_radicalCentre`

**Lemma**

For any parameter $M$, $\mathord{\text{closurePart}}\left(S, \mathord{\text{D.radicalCentre}}\left(M\right)\right)$ equals $\mathord{\text{D.radicalCentre}}\left(\mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right) \cdot M\right)$.

$$
\begin{gathered}
\forall\, M, \\
\mathord{\text{closurePart}}\left(S, \mathord{\text{D.radicalCentre}}\left(M\right)\right) = \mathord{\text{D.radicalCentre}}\left(\mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right) \cdot M\right)
\end{gathered}
$$

**Lean declaration (line 227)**

```lean
lemma closurePart_radicalCentre M : closurePart S (D.radicalCentre M) =
  D.radicalCentre (idemAdele S.conjClosure • M)
```

## `centreCoeff_mul_radicalCentre`

**Lemma**

For any parameter $T$, $X$, $g$, $c$, parameter of type $\mathord{\text{D.ActsOnFrame}}\left(g, c\right)$ $h$, parameter $M$, assuming $\mathord{\text{closurePart}}\left(S, X\right)$ equals $\mathord{\text{closurePart}}\left(S, g\right)$ (denoted by $\mathord{\text{hX}}$), $\mathord{\text{psi₀}}\left(E, \left(\mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right) \cdot \left(M \cdot \mathord{\text{siegelBracket}}\left(T, c\right)\right).\mathord{\text{trace}}\right).2\right) \cdot \mathord{\text{D.centreCoeff}}\left(T, f, X \cdot \mathord{\text{closurePart}}\left(S, \mathord{\text{D.radicalCentre}}\left(M\right)\right)\right)$ equals $\mathord{\text{D.centreCoeff}}\left(T, f, X\right)$.

$$
\begin{gathered}
\forall\, T, X, g, c,\; \mathord{\text{hX}} : \mathord{\text{closurePart}}\left(S, X\right) = \mathord{\text{closurePart}}\left(S, g\right),\; h : \mathord{\text{D.ActsOnFrame}}\left(g, c\right),\; M, \\
\mathord{\text{psi₀}}\left(E, \left(\mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right) \cdot \left(M \cdot \mathord{\text{siegelBracket}}\left(T, c\right)\right).\mathord{\text{trace}}\right).2\right) \cdot \mathord{\text{D.centreCoeff}}\left(T, f, X \cdot \mathord{\text{closurePart}}\left(S, \mathord{\text{D.radicalCentre}}\left(M\right)\right)\right) = \mathord{\text{D.centreCoeff}}\left(T, f, X\right)
\end{gathered}
$$

**Lean declaration (line 233)**

```lean
lemma centreCoeff_mul_radicalCentre {T X g c} (hX : closurePart S X = closurePart S g) (h :
  D.ActsOnFrame g c) M : psi₀ E (idemAdele S.conjClosure * (M * siegelBracket T c).trace).2 *
  D.centreCoeff T f (X * closurePart S (D.radicalCentre M)) = D.centreCoeff T f X
```

## `freitag`

> After Freitag: let f be automorphic, fixed by integral points on S, with
> `Space.Splitting.RadicalInvariant` along an extra line; det T ≠ 0. If its T-coefficient vanishes at
> points acting on the frame by γ on S with δ⁻¹γᴴTγ unimodular, it vanishes at all points
> supported on S ∪ S̄.
> 
> Known result: Singular forms are governed by their coefficients at unimodular indices.

**Lemma**

For any parameter $T$, $U$, $\mathord{\text{s₂}}$, $\mathord{\text{W₀}}$, parameter of type $\mathord{\text{Space}}\left(E, \mathord{\text{n₂}}, \mathord{\text{s₂}}\right)$ $\mathord{\text{W₂}}$, parameter of type $\mathord{\text{W.Splitting}}\left(\mathord{\text{W₀}}, \mathord{\text{Unit}}\right)$ $A$, parameter of type $\mathord{\text{W₀.Splitting}}\left(\mathord{\text{W₂}}, p\right)$ $B$, parameter of type $\mathord{\text{U.Nonempty}}$ $\mathord{\text{he}}$, parameter of type $\forall\, A : \mathord{\text{W.Splitting}}\,\ldots,\quad \mathord{\text{D.kAdelic}} = \mathord{\text{A.iAdelic}} \cdot \mathord{\text{B.kAdelic}} \Longrightarrow \left(\forall\, g,\quad \mathord{\text{mat}}\left(g\right) \cdot \left(1 - \mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right)\right) \cdot \mathord{\text{D.kAdelic}} = \left(1 - \mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right)\right) \cdot \mathord{\text{D.kAdelic}} \Longrightarrow \mathord{\text{A.RadicalInvariant}}\left(B, T, f, \mathord{\text{idemAdele}}\left(U\right), g\right)\right)$ $\mathord{\text{hl}}$, parameter $g$, assuming an instance of $\mathord{\text{IsBaseAdapted}}\left(A\right)$ is available and an instance of $\mathord{\text{IsBaseAdapted}}\left(B\right)$ is available and $\mathord{\text{D.kAdelic}}$ equals $\mathord{\text{A.iAdelic}} \cdot \mathord{\text{B.kAdelic}}$ (denoted by $\mathord{\text{hD}}$) and $\mathord{\text{T.det}}$ does not equal $0$ (denoted by $\mathord{\text{hT}}$) and For any parameter $X$, $\gamma$, if $\mathord{\text{D.ActsOnFrame}}\left(X, \mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right) \cdot \gamma + \left(1 - \mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right)\right) \cdot 1\right)$ holds and $\mathord{\text{IsPrimitiveMatrix}}\left(\mathord{\text{closureIntegers}}\left(S\right), \mathord{\text{siegelBracket}}\left(T, \gamma\right)\right)$ holds, then $\mathord{\text{D.centreCoeff}}\left(T, f, X\right)$ equals $0$ (denoted by $\mathord{\text{base}}$) and $\mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right) \cdot \mathord{\text{idemAdele}}\left(U\right)$ equals $0$ (denoted by $\mathord{\text{hU}}$) and $g$ belongs to $\mathord{\text{supportedOn}}\left(n, S\right)$ (denoted by $\mathord{\text{hg}}$), $\mathord{\text{D.centreCoeff}}\left(T, f, g\right)$ equals $0$.

$$
\begin{gathered}
\forall\, T, U, \mathord{\text{s₂}}, \mathord{\text{W₀}},\; \mathord{\text{W₂}} : \mathord{\text{Space}}\left(E, \mathord{\text{n₂}}, \mathord{\text{s₂}}\right),\; A : \mathord{\text{W.Splitting}}\left(\mathord{\text{W₀}}, \mathord{\text{Unit}}\right),\; B : \mathord{\text{W₀.Splitting}}\left(\mathord{\text{W₂}}, p\right),\; \left[\mathord{\text{IsBaseAdapted}}\left(A\right)\right],\; \left[\mathord{\text{IsBaseAdapted}}\left(B\right)\right],\; \mathord{\text{hD}} : \mathord{\text{D.kAdelic}} = \mathord{\text{A.iAdelic}} \cdot \mathord{\text{B.kAdelic}},\; \mathord{\text{hT}} : \mathord{\text{T.det}} \ne 0,\; \mathord{\text{he}} : \mathord{\text{U.Nonempty}},\; \mathord{\text{hl}} : \forall\, A : \mathord{\text{W.Splitting}}\,\ldots,\quad \mathord{\text{D.kAdelic}} = \mathord{\text{A.iAdelic}} \cdot \mathord{\text{B.kAdelic}} \Longrightarrow \left(\forall\, g,\quad \mathord{\text{mat}}\left(g\right) \cdot \left(1 - \mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right)\right) \cdot \mathord{\text{D.kAdelic}} = \left(1 - \mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right)\right) \cdot \mathord{\text{D.kAdelic}} \Longrightarrow \mathord{\text{A.RadicalInvariant}}\left(B, T, f, \mathord{\text{idemAdele}}\left(U\right), g\right)\right),\; \mathord{\text{base}} : \forall\, X, \gamma,\quad \mathord{\text{D.ActsOnFrame}}\left(X, \mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right) \cdot \gamma + \left(1 - \mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right)\right) \cdot 1\right) \Longrightarrow \mathord{\text{IsPrimitiveMatrix}}\left(\mathord{\text{closureIntegers}}\left(S\right), \mathord{\text{siegelBracket}}\left(T, \gamma\right)\right) \Longrightarrow \mathord{\text{D.centreCoeff}}\left(T, f, X\right) = 0,\; \mathord{\text{hU}} : \mathord{\text{idemAdele}}\left(\mathord{\text{S.conjClosure}}\right) \cdot \mathord{\text{idemAdele}}\left(U\right) = 0,\; g,\; \mathord{\text{hg}} : g \in \mathord{\text{supportedOn}}\left(n, S\right), \\
\mathord{\text{D.centreCoeff}}\left(T, f, g\right) = 0
\end{gathered}
$$

**Lean declaration (line 248)**

```lean
lemma freitag {T U s₂ W₀} {W₂ : Space E n₂ s₂} (A : W.Splitting W₀ Unit) (B : W₀.Splitting W₂ p)
    [IsBaseAdapted A] [IsBaseAdapted B] (hD : D.kAdelic = A.iAdelic * B.kAdelic) (hT :
  T.det ≠ 0) (he : U.Nonempty) (hl : ∀ A : W.Splitting .., D.kAdelic = A.iAdelic * B.kAdelic → ∀ g,
  mat g * (1 - idemAdele S.conjClosure) • D.kAdelic = (1 - idemAdele S.conjClosure) • D.kAdelic →
  A.RadicalInvariant B T f (idemAdele U) g) (base : ∀ X γ, D.ActsOnFrame X (idemAdele
  S.conjClosure • γ + (1 - idemAdele S.conjClosure) • 1) → IsPrimitiveMatrix (closureIntegers S)
  (siegelBracket T γ) → D.centreCoeff T f X = 0) (hU : idemAdele S.conjClosure * idemAdele U = 0)
  {g} (hg : g ∈ supportedOn n S) : D.centreCoeff T f g = 0
```

## Lean context

```lean
noncomputable section

section

open Matrix Space Splitting Fintype Equiv

variable {E : Type} [Field E] [CMType E] [WeilData E] {n m p q n₁ : Type} [Fintype n] [Fintype m]
  [Fintype p] [Fintype q] [Fintype n₁] {s : n → ℤˣ} {t : m → ℤˣ} {V' : Space E m t}
  {V : Space E n s} (D : V'.Splitting V p) [h : IsBaseAdapted D]

omit [WeilData E] in

attribute [local simp] kAdelic lAdelic iAdelic Splitting.comp hypSum Space.ratMap

open MatMul

end

namespace Space.Splitting

open Matrix MatMul WeilData

section

variable {E n n₂ p : Type _} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype n₂] [Fintype p]
  {s : n → ℤˣ} {s₂ : n₂ → ℤˣ} {W : Space E n s} {W₂ : Space E n₂ s₂}
  {W₀ : Space E _ (hypSigns p ⊕ᵥ s₂)} (A : W.Splitting W₀ Unit) (B : W₀.Splitting W₂ p)
  (T : Matrix p p E) (f : G E s → ℂ)

omit [WeilData E] in

omit [WeilData E] in

end

variable {E n n₁ n₂ p : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype n₁]
  [Fintype n₂] [Fintype p] {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {W : Space E n s}
  {W₀ : Space E _ (hypSigns p ⊕ᵥ s₂)} {W₁ : Space E n₁ s₁} {W₂ : Space E n₂ s₂}
  {A : W.Splitting W₀ Unit} {B : W₀.Splitting W₂ p} {D : W.Splitting W₁ p}
  (hD : D.kAdelic = A.iAdelic * B.kAdelic) {f : G E s → ℂ} {T : Matrix p p E}
  (hf : IsAutFunction W f)

attribute [local simp] AddChar.map_add_eq_mul fromBlocks_add Matrix.map_neg trace
  comp_kAdelic radicalElt_mul_iAdelic
  radicalElt_mul_kAdelic shearElt mem_ratMatrices mul_assoc ratAdeles sub_eq_add_neg

include hD hf

omit hf in

end Space.Splitting

open AddSubgroup Matrix Circle RingHom NumberField WeilData G Gf Space Splitting Prod MatMul
  stdLattice

variable {E n n₁ n₂ p : Type} [Field E] [CMType E]
  [Fintype n] [Fintype n₁] [Fintype n₂] [Fintype p] {s : n → ℤˣ} {s₁ : n₁ → ℤˣ}
  (S : Set (FinPlace E)) {W : Space E n s} {W₁ : Space E n₁ s₁} {f : G E s → ℂ}
  {D : W.Splitting W₁ p} (hK : HasLevel f (Kf E n ⊓ supportedOn n S)) (hf : IsAutFunction W f)

attribute [-instance] Prod.instNonAssocRing

section

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] {s : n → ℤˣ}
  (S : Set (FinPlace E))

end

variable {S}

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {S : Set (FinPlace E)} in

variable [WeilData E]

variable (E) in

attribute [local simp] actsOnFrame_shearElt smul_smul mul_sub sub_mul stdAddChar star_mem_Ô
  siegelBracket

attribute [-simp] map_smul

include hK hf

omit hK in
```
