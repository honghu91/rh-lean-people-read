# Mathematical notes on `DegreeOfT.lean`

Source file `src/Lib/Weil/Periods/DegreeOfT.lean`

Declarations identified: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Transfer of Bessel and Fourier–Jacobi periods under a theta lift (one unfolding step)
> (known result; see Lib.Weil.Periods.UnfoldingStep).
> 
> This file: Minus the additive valuation, −ord_w, of a finite idele. The base point T: degree,
> invariance modulo degree zero, T*T equals the shift.

## `ideleLogVal`

> For a finite idele x, the integer −ord_w(x): the logarithm of its multiplicative valuation
> at w, equal to −1 on a uniformiser.

**Definition**

Given parameter $E$, $E$ is a field, an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available, parameter of type $\mathord{\text{𝔸f}}\left(E, \mathord{\text{ˣ}}\right)$ $x$, parameter $w$, define $\mathord{\text{ideleLogVal}}\left(E, x, w\right)$ as $\mathord{\text{Valued.v}}\left(\mathord{\text{x.1}}\left(w\right)\right).\mathord{\text{log}}$.

$$
\mathord{\text{ideleLogVal}}\left(E, x, w\right) = \mathord{\text{Valued.v}}\left(\mathord{\text{x.1}}\left(w\right)\right).\mathord{\text{log}}
$$

**Lean declaration (line 11)**

```lean
noncomputable def ideleLogVal {E} [Field E] [NumberField E] (x : (𝔸f E)ˣ) w :=
  (Valued.v (x.1 w)).log
```

## `Grading.hasDegreeGe_neg_one_stringMap`

**Lemma**

$\mathord{\text{HasDegreeGe}}\left(\mathord{\text{Y'.gradeOf}}, \mathord{\text{Y.gradeOf}}, -1, \mathord{\text{Y.stringMap}}\left(Y'\right)\right)$ holds.

$$
\mathord{\text{HasDegreeGe}}\left(\mathord{\text{Y'.gradeOf}}, \mathord{\text{Y.gradeOf}}, -1, \mathord{\text{Y.stringMap}}\left(Y'\right)\right)
$$

**Lean declaration (line 23)**

```lean
lemma Grading.hasDegreeGe_neg_one_stringMap : HasDegreeGe Y'.gradeOf Y.gradeOf (-1)
  (Y.stringMap Y')
```

## `Grading.hasDegreeGe_zero_mul_stringMap_mul_sub`

> Let s' = s − 1. For g in `Grading.besselGroup` of Y and δ in that of Y', the map δTg − T has
> degree at least 0, where T = `Grading.stringMap` and δ, g are read in rational coordinates.

**Lemma**

For any parameter $g$, $\delta$, if $g$ belongs to $\mathord{\text{Y.besselGroup}}$ and $\delta$ belongs to $\mathord{\text{Y'.besselGroup}}$, then $\mathord{\text{HasDegreeGe}}\left(\mathord{\text{Y'.gradeOf}}, \mathord{\text{Y.gradeOf}}, 0, \mathord{\text{V'.ratCoordMatrix}}\left(\delta\right) \cdot \left(\mathord{\text{Y.stringMap}}\left(Y'\right) \cdot \mathord{\text{V.ratCoordMatrix}}\left(g\right)\right) - \mathord{\text{Y.stringMap}}\left(Y'\right)\right)$ holds.

$$
\begin{gathered}
\forall\, g, \delta, \\
g \in \mathord{\text{Y.besselGroup}}\;\Longrightarrow \\
\delta \in \mathord{\text{Y'.besselGroup}}\;\Longrightarrow \\
\mathord{\text{HasDegreeGe}}\left(\mathord{\text{Y'.gradeOf}}, \mathord{\text{Y.gradeOf}}, 0, \mathord{\text{V'.ratCoordMatrix}}\left(\delta\right) \cdot \left(\mathord{\text{Y.stringMap}}\left(Y'\right) \cdot \mathord{\text{V.ratCoordMatrix}}\left(g\right)\right) - \mathord{\text{Y.stringMap}}\left(Y'\right)\right)
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
lemma Grading.hasDegreeGe_zero_mul_stringMap_mul_sub {g δ} :
    g ∈ Y.besselGroup → δ ∈ Y'.besselGroup → HasDegreeGe Y'.gradeOf Y.gradeOf 0
  (V'.ratCoordMatrix δ * (Y.stringMap Y' * V.ratCoordMatrix g) - Y.stringMap Y')
```

## `Grading.formAdjoint_stringMap_mul_stringMap`

> For s' = s − 1, 𝖳*𝖳 is the shift `Grading.shift` of Y (X ↦ 0, e_i ↦ c·e_{i+1}, times −N at grade
> 0 and −Nc at grade 1); if Y, Y' have the same c, 𝖳𝖳* is the shift of Y'.

**Lemma**

$\mathord{\text{V.formAdjoint}}\left(V', \mathord{\text{Y.stringMap}}\left(Y'\right)\right) \cdot \mathord{\text{Y.stringMap}}\left(Y'\right)$ equals $\mathord{\text{Y.shift}}$ and (if $\mathord{\text{Y'.c}}$ equals $\mathord{\text{Y.c}}$, then $\mathord{\text{Y.stringMap}}\left(Y'\right) \cdot \mathord{\text{V.formAdjoint}}\left(V', \mathord{\text{Y.stringMap}}\left(Y'\right)\right)$ equals $\mathord{\text{Y'.shift}}$).

$$
\mathord{\text{V.formAdjoint}}\left(V', \mathord{\text{Y.stringMap}}\left(Y'\right)\right) \cdot \mathord{\text{Y.stringMap}}\left(Y'\right) = \mathord{\text{Y.shift}} \land \left(\mathord{\text{Y'.c}} = \mathord{\text{Y.c}} \Longrightarrow \mathord{\text{Y.stringMap}}\left(Y'\right) \cdot \mathord{\text{V.formAdjoint}}\left(V', \mathord{\text{Y.stringMap}}\left(Y'\right)\right) = \mathord{\text{Y'.shift}}\right)
$$

**Lean declaration (line 37)**

```lean
lemma Grading.formAdjoint_stringMap_mul_stringMap : V.formAdjoint V' (Y.stringMap Y') * Y.stringMap
  Y' = Y.shift ∧ (Y'.c = Y.c → Y.stringMap Y' * V.formAdjoint V' (Y.stringMap Y') =
  Y'.shift)
```

## Lean context

```lean
attribute [-instance] IsAddTorsionFree.of_isDomain_charZero instCharZeroOfIsSemireal

attribute [local simp] HasDegreeGe Grading.stringMap Grading.mem_besselGroup_iff entrywise

variable {E ι ι' X X' : Type} [Field E] [CMType E] [Fintype ι] [Fintype ι'] [Fintype X] [Fintype X']
  {s ε ε' N} {V : Space E ι ε} {V' : Space E ι' ε'} (Y : Grading V N X s) {Y' :
  Grading V' N X' (s - 1)}

omit [Fintype X] [Fintype X'] in
```
