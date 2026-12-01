# Mathematical notes on `HighestVectors.lean`

Source file `src/Lib/DiscreteSeries/Rigidity/HighestVectors.lean`

Declarations identified: 5.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Supporting lemmas (textbook or folklore).
> 
> Part of: Lowest K-type and Casimir value determine a discrete series coefficient; analytic vectors
> (known result; see Lib.DiscreteSeries.Rigidity.CasimirGrowth).
> 
> This file: Highest weight vectors exist; filtration steps are spanned by lowering words,
> finite-dimensional.

## `wordWeight`

> For a list of index pairs (a, b), the vector ν + Σ (e_a − e_b): the weight of the product of
> the E_ab applied to a vector of weight ν.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 19)**

```lean
noncomputable def wordWeight (ν : n → ℤ) :=
  List.foldr (fun (a, b) ↦ (· + (single a 1 - single b 1))) ν
```

## `HCParam.exists_highest_vector`

**Lemma**

For any parameter of type $\mathord{\text{Submodule}}\left(\mathbb{C}, H\right)$ $W$, assuming an instance of $\mathord{\text{Module.Finite}}\left(\mathbb{C}, W\right)$ is available and $W$ does not equal $\bot$ (denoted by $\mathord{\text{h0}}$) and For any parameter $a$, $b$, if $\varepsilon\left(a\right)$ equals $\varepsilon\left(b\right)$, then $W$ belongs to $\mathord{\text{ρ.E}}\left(a, b\right).\mathord{\text{invtSubmodule}}$ (denoted by $\mathord{\text{hW}}$), There exists parameter of type $n \to \mathbb{C}$ $\mu$ such that There exists parameter $v$ such that $v$ belongs to $W$ and ($v$ does not equal $0$ and ((For any parameter $a$, $\mathord{\text{ρ.E}}\left(a, a, v\right)$ equals $\mu\left(a\right) \cdot v$) and $\mathord{\text{ρ.IsCompactPrimitive}}\left(l, v\right)$ holds)).

$$
\begin{gathered}
\forall\, W : \mathord{\text{Submodule}}\left(\mathbb{C}, H\right),\; \left[\mathord{\text{Module.Finite}}\left(\mathbb{C}, W\right)\right],\; \mathord{\text{h0}} : W \ne \bot,\; \mathord{\text{hW}} : \forall\, a, b,\quad \varepsilon\left(a\right) = \varepsilon\left(b\right) \Longrightarrow W \in \mathord{\text{ρ.E}}\left(a, b\right).\mathord{\text{invtSubmodule}}, \\
\exists\, \mu : n \to \mathbb{C},\quad \exists\, v,\quad v \in W \land v \ne 0 \land \left(\forall\, a,\quad \mathord{\text{ρ.E}}\left(a, a, v\right) = \mu\left(a\right) \cdot v\right) \land \mathord{\text{ρ.IsCompactPrimitive}}\left(l, v\right)
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
lemma HCParam.exists_highest_vector (W : Submodule ℂ H) [Module.Finite ℂ W] (h0 : W ≠ ⊥) (hW : ∀ a
  b, ε a = ε b → W ∈ (ρ.E a b).invtSubmodule) : ∃ μ : n → ℂ, ∃ v ∈ W, v ≠ 0 ∧ (∀ a, ρ.E a a v = μ
  a • v) ∧ ρ.IsCompactPrimitive l v
```

## `HCParam.IsKHighest.E_word_eq_wordWeight_smul`

**Lemma**

For any parameter $w$, $a$, $\mathord{\text{ρ.E}}\left(a, a, \mathord{\text{ρ.word}}\left(w, x\right)\right)$ equals $\left(\mathord{\text{wordWeight}}\left(\nu, w, a\right) : \mathbb{C}\right) \cdot \mathord{\text{ρ.word}}\left(w, x\right)$ and $\left\lvert \mathord{\text{wordWeight}}\left(\nu, w, a\right) - \nu\left(a\right) \right\rvert$ is less than or equal to $\mathord{\text{w.length}}$.

$$
\begin{gathered}
\forall\, w, a, \\
\mathord{\text{ρ.E}}\left(a, a, \mathord{\text{ρ.word}}\left(w, x\right)\right) = \left(\mathord{\text{wordWeight}}\left(\nu, w, a\right) : \mathbb{C}\right) \cdot \mathord{\text{ρ.word}}\left(w, x\right) \land \left\lvert \mathord{\text{wordWeight}}\left(\nu, w, a\right) - \nu\left(a\right) \right\rvert \le \mathord{\text{w.length}}
\end{gathered}
$$

**Lean declaration (line 36)**

```lean
lemma HCParam.IsKHighest.E_word_eq_wordWeight_smul w a : ρ.E a a (ρ.word w x) =
  (wordWeight ν w a : ℂ) • ρ.word w x ∧
  |wordWeight ν w a - ν a| ≤ w.length
```

## `HCParam.IsKHighest.filtration_le_of_word_mem`

> Let l have distinct entries and x be K-highest. A subspace that is stable under the compact
> lowering operators and contains all words of length ≤ s in the E_ab applied to x contains
> M_s, where M_0 = U(𝔨)x, M_{s+1} = M_s + 𝔤M_s.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 46)**

```lean
lemma HCParam.IsKHighest.filtration_le_of_word_mem : let Q T := ∀ a b, ε a = ε b → l a < l b →
    T ∈ (ρ.E a b).invtSubmodule
  ∀ T, Q T → (∀ w, w.length ≤ s → ρ.word w x ∈ T) → ρ.filtration ε x s ≤ T := by
  intro Q T o g
  have k r {T} : Q T → Q ((pi (Prod.map ε ε ⁻¹' r) fun _ ↦ T).comap (.pi ρ.E.uncurry)) := by aesop
  induction' s with s i generalizing T
  apply sInf_le_of_le _ (sInf_le (s := {T | Q T ∧ x ∈ T}) (by simp_all))
  simpa using fun a b e y u T o t ↦ u _ (k (.diagonal _) o)
    (by simp_all; grind [smul_mem, zero_mem, HasGap]) (a, b) e
  simp! [map_le_iff_le_comap]
  use by grind, fun a b _ ↦ (i _ (k ⊤ o) (fun w e p _ ↦ g (w.cons p) (by simpa)) · (a, b) ⟨⟩)
```

## `HCParam.IsKHighest.finite_filtration`

**Lemma**

For any parameter of type $\mathord{\text{IsUnitaryCasimirGe}}\left(l, \rho\right)$ $h$, parameter $s$, $\mathord{\text{Module.Finite}}\left(\mathbb{C}, \mathord{\text{ρ.filtration}}\left(\varepsilon, x, s\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsUnitaryCasimirGe}}\left(l, \rho\right),\; s, \\
\mathord{\text{Module.Finite}}\left(\mathbb{C}, \mathord{\text{ρ.filtration}}\left(\varepsilon, x, s\right)\right)
\end{gathered}
$$

**Lean declaration (line 58)**

```lean
lemma HCParam.IsKHighest.finite_filtration (h : IsUnitaryCasimirGe l ρ) s :
  Module.Finite ℂ (ρ.filtration ε x s)
```

## Lean context

```lean
open Finset Pi Submodule Module GlModule LinearMap End

variable {n} [Fintype n] {H} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε} {l :
  HCParam ε} {ρ : GlModule n H} {ν x s g} (hx : l.IsKHighest ρ ν x) [hg : l.HasGap g]

attribute [local simp] word wordWeight map_single_mul_single add_smul HCParam.IsKHighest
  hasEigenvalue_iff Submodule.eq_bot_iff
local add_aesop_rules 1% (by rw [apply_apply_eq_swap_add_bracket])

include hx

include hg
```
