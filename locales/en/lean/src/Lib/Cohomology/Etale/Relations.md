# Mathematical notes on `Relations.lean`

Source file `src/Lib/Cohomology/Etale/Relations.lean`

Declarations identified: 3.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
> result; see Lib.Cohomology.Etale.ContinuityAtlas).
> 
> This file: A relation among maps on a locus with the same cohomology gives a relation among
> pull-backs.

## `relationLocus`

> For finitely many f_i: W → Y and integers c_i, the subfunctor of W of points x with ∑ c_i
> [f_i(x)] = 0 in Z[Y(A)], expressed by `Cancels`.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 15)**

```lean
def relationLocus := mk ({x | Cancels c fun i ↦ f i · x}) fun _ _ ↦ (·.mono fun _ ↦ by simp_all)
```

## `relationLocus_sum_eq_zero`

**Lemma**

$\mathord{\text{freeAb.map}}\left(\mathord{\text{relationLocus}}\left(c, f\right).\iota\right) \gg \left(\sum_{i} c\left(i\right) \cdot \mathord{\text{freeAb.map}}\left(f\left(i\right)\right)\right)$ equals $0$.

$$
\mathord{\text{freeAb.map}}\left(\mathord{\text{relationLocus}}\left(c, f\right).\iota\right) \gg \left(\sum_{i} c\left(i\right) \cdot \mathord{\text{freeAb.map}}\left(f\left(i\right)\right)\right) = 0
$$

**Lean declaration (line 17)**

```lean
lemma relationLocus_sum_eq_zero : freeAb.map (relationLocus c f).ι ≫ ∑ i,
  c i • freeAb.map (f i) = 0
```

## `H.sum_map_eq_zero_of_relationLocus`

> For finitely many f_i: W → Y and integers c_i, if the inclusion into W of the locus where ∑
> c_i [f_i(w)] = 0 is an equivalence for F, then ∑ c_i f_i^* x = 0 for every x in H^n(Y,F).

**Lemma**

For any parameter of type $\mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{freeAb.map}}\left(\mathord{\text{relationLocus}}\left(c, f\right).\iota\right)\right)$ $h$, parameter $x$, $\sum_{i} c\left(i\right) \cdot \mathord{\text{map}}\left(F, \mathord{\text{freeAb.map}}\left(f\left(i\right)\right), n, x\right)$ equals $0$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{freeAb.map}}\left(\mathord{\text{relationLocus}}\left(c, f\right).\iota\right)\right),\; x, \\
\sum_{i} c\left(i\right) \cdot \mathord{\text{map}}\left(F, \mathord{\text{freeAb.map}}\left(f\left(i\right)\right), n, x\right) = 0
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
lemma H.sum_map_eq_zero_of_relationLocus (h : IsCohomEquiv F (freeAb.map (relationLocus c f).ι)) x :
  ∑ i, c i • map F (freeAb.map (f i)) n x = 0
```

## Lean context

```lean
open CategoryTheory Preadditive Subfunctor

variable {C} [Category C] {Y W : C ⥤ Type 1} {F n ι} [Fintype ι] (c) (f : ι → (W ⟶ Y))
```
