# Mathematical notes on `PsiSmooth.lean`

Source file `src/Lib/DiscreteSeries/FlenstedJensen/PsiSmooth.lean`

Declarations identified: 2.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Flensted-Jensen's function: coefficient of the lowest K-type of a discrete series
> (known result; see Lib.DiscreteSeries.FlenstedJensen.KTypeProjection).
> 
> This file: The coefficient as a smooth function on the group; continuity.

## `HCParam.dsCoeffSmooth`

> The restriction of ψ_λ to U(diag ε), as an element of the space of smooth complex-valued
> functions on that group.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 16)**

```lean
@[simps] noncomputable def HCParam.dsCoeffSmooth : SmoothU ε ℂ := ⟨(l.dsCoeff ·),
  (SmoothPartitionOfUnity.exists_isSubordinate _ isClosedEmbedding_U.2 _ (fun _ ↦ isOpen_analyticAt
  ℂ l.dsCoeff) (subset_iUnion_of_subset () (range_subset_iff.2 analyticAt_dsCoeff))).elim fun f h ↦
  ⟨⟨_,
  (f.contMDiff_finsum_smul fun i _ x ↦ (h i x).restrictScalars.contDiffAt.contMDiffAt).contDiff⟩,
  funext (by simp [↓← finsum_smul, f.sum_eq_one])⟩⟩
```

## `continuous_dsCoeff`

**Lemma**

For any parameter $X$, parameter of type $X \to \mathord{\text{USign}}\left(\varepsilon\right)$ $f$, assuming an instance of $\mathord{\text{TopologicalSpace}}\left(X\right)$ is available, if $\mathord{\text{Continuous}}\left(f\right)$ holds, then $\mathord{\text{Continuous}}\left(\left(\mathord{\text{l.dsCoeff}} \mathbin{<\!|} f\left(\mathord{\cdot}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, X,\; \left[\mathord{\text{TopologicalSpace}}\left(X\right)\right],\; f : X \to \mathord{\text{USign}}\left(\varepsilon\right), \\
\mathord{\text{Continuous}}\left(f\right)\;\Longrightarrow \\
\mathord{\text{Continuous}}\left(\left(\mathord{\text{l.dsCoeff}} \mathbin{<\!|} f\left(\mathord{\cdot}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
@[fun_prop] lemma continuous_dsCoeff {X} [TopologicalSpace X] {f : X → USign ε} :
    Continuous f → Continuous (l.dsCoeff <| f ·)
```

## Lean context

```lean
open Set Matrix.Norms.L2Operator

attribute [-simp] finsum_eq_sum_of_fintype

variable {n : Type} [Fintype n] {ε} (l : @HCParam n ε)
```
