# Mathematical notes on `GaloisOnFrames.lean`

Source file `src/Lib/PadicHodge/WachGamma/GaloisOnFrames.lean`

Declarations identified: 3.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Kisin modules: Galois action trivial modulo the variable, Hodge–Tate weights read off
> (known result; see Lib.PadicHodge.WachGamma.Letters).
> 
> This file: Galois stability of the Kisin lattice; congruence step towards triviality modulo the
> variable.

## `pow_smul_gal_sub_mem_span_of_dvd`

This declaration is shown in the original Lean. Unsupported symbol ∙.

**Lean declaration (line 14)**

```lean
lemma pow_smul_gal_sub_mem_span_of_dvd {g : Gp p} {d m x} (o : ∀ {y}, y ∈ k.bicommutant →
  d ∣ g • y - y) : (∃ s ∈ k.bicommutant, k.E.1 ^ m • x = algebraMap _ BdR s) → k.E.1 ^ (2 * m) •
  (g • x - x) ∈ BPlus ∙ algebraMap _ _ d := fun ⟨s, f, e⟩ ↦ Submodule.mem_span_singleton.2 (by
  obtain ⟨_, ⟨v, _⟩, ⟨r, _⟩, t, _⟩ := congr(g • $e), pow_dvd_pow_of_dvd (k.associated_smul_E g).dvd'
    m, o (k.ainfToBPlus_mem_bicommutant (k.E ^ m)), o f
  apply_fun algebraMap _ BdR at *
  use v • (k.E.1 ^ m • t - r * s)
  simp [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, pow_mul'] at *
  grind)
```

## `conjForm_mem_forms`

**Lemma**

assuming $\mu$ belongs to $\mathord{\text{L.forms}}$ (denoted by $h$), $\mathord{\text{conjForm}}\left(\mu, g\right)$ belongs to $\mathord{\text{L.forms}}$.

$$
\begin{gathered}
\forall\, h : \mu \in \mathord{\text{L.forms}}, \\
\mathord{\text{conjForm}}\left(\mu, g\right) \in \mathord{\text{L.forms}}
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
lemma conjForm_mem_forms (h : μ ∈ L.forms) : conjForm μ g ∈ L.forms
```

## `smul_mem_kisinAinf`

> If g in Γ satisfies gΓ'g⁻¹ ⊂ Γ', then g maps the module `Lift.KummerChart.JumpLattice.kisinAinf`
> of L into itself.

**Lemma**

if $x$ belongs to $\mathord{\text{kisinAinf}}$, then $\mathord{\text{FrobGroup.inr}}\left(g\right) \cdot x$ belongs to $\mathord{\text{L.kisinAinf}}$.

$$
\begin{gathered}
x \in \mathord{\text{kisinAinf}}\;\Longrightarrow \\
\mathord{\text{FrobGroup.inr}}\left(g\right) \cdot x \in \mathord{\text{L.kisinAinf}}
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
lemma smul_mem_kisinAinf : x ∈ kisinAinf → FrobGroup.inr g • x ∈ L.kisinAinf
```

## Lean context

```lean
variable {p} [ThePrime p] [Γ : GroupOverGp p] {k : Lift.KummerChart Γ} {O} {L :
  Lift.KummerChart.JumpLattice O} {x μ g} (hg : ∀ h ∈ k.Γ', g * h * g⁻¹ ∈ k.Γ')

namespace Lift.KummerChart.JumpLattice

include hg
```
