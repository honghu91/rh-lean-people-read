# Mathematical notes on `MixedModelIntegrable.lean`

Source file `src/Lib/Weil/MixedModel/MixedModelIntegrable.lean`

Declarations identified: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
> (known result; see Lib.Weil.MixedModel.ZeroTermLaw).
> 
> This file: The mixed Schrödinger model function of a vector is continuous and integrable.

## `continuous_mixedTerm`

**Lemma**

For any parameter $f$, $\mathord{\text{Continuous}}\left(\left(\mathord{\text{D.mixedTerm}}\left(\mathord{\cdot}, f\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, f, \\
\mathord{\text{Continuous}}\left(\left(\mathord{\text{D.mixedTerm}}\left(\mathord{\cdot}, f\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 15)**

```lean
@[fun_prop] lemma continuous_mixedTerm f :
  Continuous (D.mixedTerm · f)
```

## `integrable_mixedTerm`

> For a splitting of V over V₀ with p hyperbolic planes and f in 𝒮(V), the 𝒮(V₀)-valued
> function x ↦ f[x] of the mixed model is integrable on 𝔸^p.

**Lemma**

For any parameter $f$, $\mathord{\text{Integrable}}\left(\left(\mathord{\text{D.mixedTerm}}\left(\mathord{\cdot}, f\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, f, \\
\mathord{\text{Integrable}}\left(\left(\mathord{\text{D.mixedTerm}}\left(\mathord{\cdot}, f\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
@[fun_prop] lemma integrable_mixedTerm f : Integrable (D.mixedTerm · f)
```

## Lean context

```lean
open MeasureTheory Equiv

namespace Space.Splitting

variable {E} [Field E] [CMType E] [WeilData E] {n} [Fintype n] {s n₀ p} [Fintype n₀] [Fintype p]
  {s₀} {V : Space E n s} {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ p)
```
