# Mathematical notes on `RealData.lean`

Source file `src/Lib/Weil/Fock/RealData.lean`

Declarations identified: 2.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q) (known
> result; see Lib.Weil.Fock.OscillatorPair).

## `dataInner_integrated`

> For v, w in the Fock space and f, f′ in 𝒮(V), ⟨v⊗f, w⊗f′⟩ = ⟨v,w⟩·⟨Pf, Pf′⟩, where
> v⊗f = ∫v(y)ϱ(y)f dy over real vectors y and P is this operator for the Gaussian.

**Lemma**

$\mathord{\text{V.dataInner}}\left(\mathord{\text{V.integrated}}\left(v, f\right), \mathord{\text{V.integrated}}\left(w, f'\right)\right)$ equals $\mathord{\text{realInner}}\left(v, w\right) \cdot \mathord{\text{V.dataInner}}\left(\mathord{\text{V.projReal}}\left(f\right), \mathord{\text{V.projReal}}\left(f'\right)\right)$.

$$
\mathord{\text{V.dataInner}}\left(\mathord{\text{V.integrated}}\left(v, f\right), \mathord{\text{V.integrated}}\left(w, f'\right)\right) = \mathord{\text{realInner}}\left(v, w\right) \cdot \mathord{\text{V.dataInner}}\left(\mathord{\text{V.projReal}}\left(f\right), \mathord{\text{V.projReal}}\left(f'\right)\right)
$$

**Lean declaration (line 12)**

```lean
lemma dataInner_integrated : V.dataInner (V.integrated v f) (V.integrated w f') =
  realInner v w * V.dataInner (V.projReal f) (V.projReal f')
```

## `theta_integrated`

> For v in the Fock space and f in 𝒮(V), θ(v ⊗ f) = ∫ v(y) f̃(y) dy, with f̃(x) = θ(ϱ(x)f), y
> over real vectors in Fock coordinates with the measure `realMeasure`.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 20)**

```lean
lemma theta_integrated : V.θ (V.integrated v f) = ∫ y, v y * f (realVec y) ∂realMeasure
  _ := by simp [integrated, Heisenberg.Rep.map_integrated_eq_integral]
```

## Lean context

```lean
variable {E n s} [Field E] [CMType E] [WeilData E] [Fintype n] (V : Space E n s) (v w f f')

namespace Space
```
