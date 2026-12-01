# Mathematical notes on `FillingTheorem.lean`

Source file `src/New/Filling/FillingTheorem.lean`

Declarations identified: 3.

See the Lean context at the end for file-level parameters and notation.

> Translates of the columns fill the rows. For every subspace F of the rows, some level translate of the projected Poincaré series keeps, modulo F, ramified columns of dimension at least nearly ½(1 − dim F/dim rows) times that of all columns, so rows exist and few translates span almost all rows, which gives the basis for the Gram determinant. Spanning by Poincaré series and the link between least second moment and tight frames are known. Related work: Petersson, Über die Entwicklungskoeffizienten der automorphen Formen, 1932; Benedetto–Fickus, Finite normalized tight frames, 2003; Muić, Compactly supported Poincaré series and existence of cusp forms, 2010.

## `Data.poincare`

> The Poincaré series 𝒫 as a linear map from columns on X₀ to forms of parameter ς and level g
> on Y₀, chosen to realise `Filling.Fits.poincare`.

**Definition**

define $\mathord{\text{Data.poincare}}$ as $\mathord{\text{D.filling\_fits.poincareMap.1}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{D.columnCoords}}\right)$ with values of type $\mathord{\text{D.Column}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{D.principalForms}}\left(\mathord{\text{D.spaceY}}\left(0\right)\right)$.

$$
\mathord{\text{Data.poincare}} = \mathord{\text{D.filling\_fits.poincareMap.1}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{D.columnCoords}}\right)
$$

**Lean declaration (line 13)**

```lean
noncomputable def Data.poincare : D.Column →ₗ[ℂ] D.principalForms (D.spaceY 0) :=
  D.filling_fits.poincareMap.1 ∘ₗ D.columnCoords
```

## `Data.ramifiedColumns_fill_rows`

> Filling theorem: for c ≠ 0 and each space F of rows, with φ = dim F / dim(rows), some s in the
> finite level group 𝖦 = `Data.G` (e₀ = `Data.e₀` projects to rows) has dim
> (|𝖦|e₀s𝒫cE)⁻¹F ≤ ((1 + φ)/2 + b⁻²) dim Col. Here 𝒫 is the Poincaré series and E = `Data.ramifyingOp`
> univ maps columns onto ramified columns.
> 
> Translates of the columns fill the rows.

**Lemma**

$\mathord{\text{IsSpread}}\left(\left(\mathord{\text{D.goodProjTranslate}}\left(\mathord{\cdot}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{D.poincare}}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{c.1}} \cdot \mathord{\text{D.ramifyingOp}}\left(\mathord{\text{.univ}}\right)\right)\right), \left(\mathord{\text{D.b}}^{2}\right)^{-1}\right)$ holds.

$$
\mathord{\text{IsSpread}}\left(\left(\mathord{\text{D.goodProjTranslate}}\left(\mathord{\cdot}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{D.poincare}}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{c.1}} \cdot \mathord{\text{D.ramifyingOp}}\left(\mathord{\text{.univ}}\right)\right)\right), \left(\mathord{\text{D.b}}^{2}\right)^{-1}\right)
$$

**Lean declaration (line 22)**

```lean
lemma Data.ramifiedColumns_fill_rows :
  IsSpread (D.goodProjTranslate · ∘ₗ D.poincare ∘ₗ (c.1 • D.ramifyingOp .univ)) (D.b ^ 2)⁻¹
```

## `Data.finrank_rows_ne_zero`

> For admissible data D, the space of rows has nonzero finite dimension over ℂ.
> 
> Translates of the columns fill the rows.

**Lemma**

$\mathord{\text{finrank}}\left(\mathbb{C}, \mathord{\text{D.rows}}\right)$ does not equal $0$.

$$
\mathord{\text{finrank}}\left(\mathbb{C}, \mathord{\text{D.rows}}\right) \ne 0
$$

**Lean declaration (line 45)**

```lean
lemma Data.finrank_rows_ne_zero : finrank ℂ D.rows ≠ 0
```

## Lean context

```lean
open Filling Module Submodule

variable {P} (D : Data P) (c : ℂˣ)
```
