# Mathematical notes on `FillingAdmissible.lean`

Source file `src/New/Filling/FillingAdmissible.lean`

Declarations identified: 3.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: size bookkeeping for the data of this proof.
> 
> This file: Index and class counts of columns; the filling data are admissible.

## `relIndex_latStabilizer`

> The elements of the stabiliser of the standard lattice of X₀ that preserve the lattice of Y₀
> have
> index (N^k − 1)^f.

**Lemma**

$\mathord{\text{comap}}\left(\mathord{\text{D.filling.inclHFin}}, \mathord{\text{D.filling.latStabilizer}}\right).\mathord{\text{relIndex}}\left(\mathord{\text{Kf}}\,\ldots\right)$ equals $\left(\mathord{\text{D.N}}^{\mathord{\text{D.k}}} - 1 : \mathbb{R}\right)^{\mathord{\text{D.f}}}$.

$$
\mathord{\text{comap}}\left(\mathord{\text{D.filling.inclHFin}}, \mathord{\text{D.filling.latStabilizer}}\right).\mathord{\text{relIndex}}\left(\mathord{\text{Kf}}\,\ldots\right) = \left(\mathord{\text{D.N}}^{\mathord{\text{D.k}}} - 1 : \mathbb{R}\right)^{\mathord{\text{D.f}}}
$$

**Lean declaration (line 16)**

```lean
lemma relIndex_latStabilizer : (comap D.filling.inclHFin D.filling.latStabilizer).relIndex (Kf ..) =
  (D.N ^ D.k - 1 : ℝ) ^ D.f
```

## `card_classes_filling`

**Lemma**

$\mathord{\text{card}}\left(\mathord{\text{D.filling.Classes}}\right)$ equals $\mathord{\text{Nat.card}}\left(\mathord{\text{D.filling.reducedImage}}\left(\mathord{\text{besselH}}\right)\right) \cdot \left(\mathord{\text{D.N}}^{\mathord{\text{D.k}}} - 1\right)^{\mathord{\text{D.f}}} \cdot \mathord{\text{mass}}\left(\mathord{\text{D.E}}, \mathord{\text{D.k}}\right)$.

$$
\mathord{\text{card}}\left(\mathord{\text{D.filling.Classes}}\right) = \mathord{\text{Nat.card}}\left(\mathord{\text{D.filling.reducedImage}}\left(\mathord{\text{besselH}}\right)\right) \cdot \left(\mathord{\text{D.N}}^{\mathord{\text{D.k}}} - 1\right)^{\mathord{\text{D.f}}} \cdot \mathord{\text{mass}}\left(\mathord{\text{D.E}}, \mathord{\text{D.k}}\right)
$$

**Lean declaration (line 30)**

```lean
lemma card_classes_filling : card D.filling.Classes =
  Nat.card (D.filling.reducedImage besselH) * (D.N ^ D.k - 1) ^ D.f * mass D.E D.k
```

## `Instance 1`

> The filling data of D satisfies `Filling.IsAdmissible`.

**Typeclass instance**

provide an instance of $\mathord{\text{D.filling.IsAdmissible}}$.

$$
\mathord{\text{D.filling.IsAdmissible}}
$$

**Lean declaration (line 40)**

```lean
instance : D.filling.IsAdmissible
```

## Lean context

```lean
namespace Data

open Finset Real Filling Subgroup MulAction Fintype Shape NeZero NumberField

variable {P} (D : Data P)
```
