# Mathematical notes on `RowDimension.lean`

Source file `src/New/Filling/RowDimension.lean`

Declarations identified: 2.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: general results applied to the objects of this proof.
> 
> This file: Dimension of rows at most group order times degree times mass.

## `Data.decrPosition_paramW`

**Lemma**

For any parameter $v$, $i$, $\mathord{\text{decrPosition}}\left(\mathord{\text{D.paramW}}\left(v\right), i\right)$ equals $\mathord{\text{D.basisNumber}}\left(i\right)$.

$$
\begin{gathered}
\forall\, v, i, \\
\mathord{\text{decrPosition}}\left(\mathord{\text{D.paramW}}\left(v\right), i\right) = \mathord{\text{D.basisNumber}}\left(i\right)
\end{gathered}
$$

**Lean declaration (line 10)**

```lean
lemma Data.decrPosition_paramW v i : decrPosition (D.paramW v) i = D.basisNumber i
```

## `Data.finrank_rows_le_mass`

> The complex dimension of the space of rows is at most |𝖦|·deg·mass_r, with 𝖦 = `Data.G`, deg the
> product of the local degrees of the Bessel systems, and mass_r the mass of the genus of O_E^r.

**Lemma**

$\mathord{\text{D.rowDim}}$ is less than or equal to $\mathord{\text{Nat.card}}\left(\mathord{\text{D.G}}\right) \cdot \mathord{\text{D.filling.besselDegree}} \cdot \mathord{\text{mass}}\left(\mathord{\text{D.E}}, \mathord{\text{D.r}}\right)$.

$$
\mathord{\text{D.rowDim}} \le \mathord{\text{Nat.card}}\left(\mathord{\text{D.G}}\right) \cdot \mathord{\text{D.filling.besselDegree}} \cdot \mathord{\text{mass}}\left(\mathord{\text{D.E}}, \mathord{\text{D.r}}\right)
$$

**Lean declaration (line 15)**

```lean
lemma Data.finrank_rows_le_mass : D.rowDim ≤
  Nat.card D.G * D.filling.besselDegree * mass D.E D.r
```

## Lean context

```lean
variable {P} (D : Data P)
```
