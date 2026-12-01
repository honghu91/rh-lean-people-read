# Mathematical notes on `Definite.lean`

Source file `src/Lib/Adelic/CuspForms/Definite.lean`

Declarations identified: 12.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms
> (known result; see Lib.Adelic.CuspForms.Petersson).
> 
> Continuous automorphic functions on definite groups are rapidly decreasing, by compactness.

## `inf_le_firstMinimum_sum`

> The shortest vector length, cut off at 1 (`Space.firstMinimum`), of the lattice of V ⊕ W at (g,
> h) is at least the minimum of those of V at g and W at h.

**Lemma**

For any parameter $E$, $n$, $n'$, parameter $s$, $s'$, $g$, $h$, parameter of type $\mathord{\text{Space}}\left(E, n, s\right)$ $V$, parameter of type $\mathord{\text{Space}}\left(E, n', s'\right)$ $W$, assuming $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available and $n$ is a finite type and $n'$ is a finite type, $\mathord{\text{V.move}}\left(g\right).\mathord{\text{firstMinimum}} \sqcap \mathord{\text{W.move}}\left(h\right).\mathord{\text{firstMinimum}}$ is less than or equal to $\mathord{\text{V.sum}}\left(W\right).\mathord{\text{move}}\left(\mathord{\text{.sum}}\left(\left(g, h\right)\right)\right).\mathord{\text{firstMinimum}}$.

$$
\begin{gathered}
\forall\, E, n, n',\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; \left[\mathord{\text{Fintype}}\left(n'\right)\right],\; s, s', g, h,\; V : \mathord{\text{Space}}\left(E, n, s\right),\; W : \mathord{\text{Space}}\left(E, n', s'\right), \\
\mathord{\text{V.move}}\left(g\right).\mathord{\text{firstMinimum}} \sqcap \mathord{\text{W.move}}\left(h\right).\mathord{\text{firstMinimum}} \le \mathord{\text{V.sum}}\left(W\right).\mathord{\text{move}}\left(\mathord{\text{.sum}}\left(\left(g, h\right)\right)\right).\mathord{\text{firstMinimum}}
\end{gathered}
$$

**Lean declaration (line 13)**

```lean
lemma inf_le_firstMinimum_sum {E n n'} [Field E] [CMType E] [Fintype n] [Fintype n'] {s s' g h} {V :
  Space E n s} {W : Space E n' s'} : (V.move g).firstMinimum ⊓ (W.move h).firstMinimum ≤
  ((V.sum W).move (.sum (g, h))).firstMinimum
```

## `one_le_height`

**Lemma**

For any parameter $g$, $1$ is less than or equal to $\mathord{\text{V.height}}\left(g\right)$.

$$
\begin{gathered}
\forall\, g, \\
1 \le \mathord{\text{V.height}}\left(g\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
lemma one_le_height g : 1 ≤ V.height g
```

## `height_pos`

**Lemma**

For any parameter $g$, $0$ is less than $\mathord{\text{V.height}}\left(g\right)$.

$$
\begin{gathered}
\forall\, g, \\
0 < \mathord{\text{V.height}}\left(g\right)
\end{gathered}
$$

**Lean declaration (line 27)**

```lean
@[simp] lemma height_pos g : 0 < V.height g
```

## `exists_height_le_mul`

> For compact K ⊆ G there is C ≥ 1 with ht(k) ≤ C·ht(g) whenever g⁻¹γk ∈ K for some γ ∈ Γ.

**Lemma**

For any parameter of type $\mathord{\text{IsCompact}}\left(K\right)$ $h$, There exists parameter $C$ such that $C$ is greater than or equal to $1$ and (For any parameter $\gamma$, $g$, $k$, if $g^{-1} \cdot \mathord{\text{V.ratEmbed}}\left(\gamma\right) \cdot k$ belongs to $K$, then $\mathord{\text{V.height}}\left(k\right)$ is less than or equal to $C \cdot \mathord{\text{V.height}}\left(g\right)$).

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsCompact}}\left(K\right), \\
\exists\, C,\quad C \ge 1 \land \left(\forall\, \gamma, g, k,\quad g^{-1} \cdot \mathord{\text{V.ratEmbed}}\left(\gamma\right) \cdot k \in K \Longrightarrow \mathord{\text{V.height}}\left(k\right) \le C \cdot \mathord{\text{V.height}}\left(g\right)\right)
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma exists_height_le_mul (h : IsCompact K) :
    ∃ C ≥ 1, ∀ γ g k, g⁻¹ * V.ratEmbed γ * k ∈ K → V.height k ≤ C * V.height g
```

## `exists_mul_height_pow_le`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 41)**

```lean
lemma exists_mul_height_pow_le (h : IsCompact K) C : ∃ D, ∀ᵉ (g) (γ ∈ V.Γ), γ * g ∈ K →
  C * V.height g ^ B ≤ D :=
  ⟨_, fun _ _ ⟨γ, _⟩ ↦ by grw [le_abs_self C, (exists_height_le_mul h).choose_spec.2 γ 1] <;> aesop⟩
```

## `IsRapid.bounded`

**Lemma**

if $\mathord{\text{V.IsRapid}}\left(F\right)$ holds, then There exists parameter $C$ such that For any parameter $g$, $\left\lVert F\left(g\right) \right\rVert$ is less than or equal to $C$.

$$
\begin{gathered}
\mathord{\text{V.IsRapid}}\left(F\right)\;\Longrightarrow \\
\exists\, C,\quad \forall\, g,\quad \left\lVert F\left(g\right) \right\rVert \le C
\end{gathered}
$$

**Lean declaration (line 45)**

```lean
lemma IsRapid.bounded : V.IsRapid F → ∃ C, ∀ g, ‖F g‖ ≤ C
```

## `IsRapid.mul`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 47)**

```lean
lemma IsRapid.mul : V.IsRapid F → V.IsModerate M → V.IsRapid (M * F) | h, ⟨C, _, b⟩, _ => ⟨_, (by simp; grw
          [b ·, le_abs_self C, mul_mul_mul_comm, ← pow_add, mul_assoc, (h _).choose_spec] <;> simp)⟩
```

## `IsRapid.comp_mul_right`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 50)**

```lean
lemma IsRapid.comp_mul_right (h : V.IsRapid F) {x} : V.IsRapid (F <| · * x) | B => ⟨_, (by
  grw [(exists_height_le_mul isCompact_singleton).choose_spec.2 1 _ ·, mul_pow, mul_left_comm,
    le_abs_self (_ ^ B), (h B).choose_spec] <;> aesop)⟩
```

## `IsRapid.integrable`

**Lemma**

if $\mathord{\text{V.IsRapid}}\left(F\right)$ holds and $\mathord{\text{Continuous}}\left(F\right)$ holds, then $\mathord{\text{MeasureTheory.Integrable}}\left(F, \mathord{\text{V.quotMeasure}}\right)$ holds.

$$
\begin{gathered}
\mathord{\text{V.IsRapid}}\left(F\right)\;\Longrightarrow \\
\mathord{\text{Continuous}}\left(F\right)\;\Longrightarrow \\
\mathord{\text{MeasureTheory.Integrable}}\left(F, \mathord{\text{V.quotMeasure}}\right)
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
lemma IsRapid.integrable : V.IsRapid F → Continuous F → MeasureTheory.Integrable F V.quotMeasure
```

## `rapidFunctions`

> The automorphic functions of rapid decay for the space V, as a subrepresentation of the
> complex functions on G under right translation by G_f.

This declaration is shown in the original Lean. Expected ,, found {.

**Lean declaration (line 59)**

```lean
noncomputable def rapidFunctions : Subrepresentation (finRightRep E s) := ⟨.ofLinearComb {y |
  V.IsAutomorphic y ∧ V.IsRapid y} ⟨0, isAutomorphic_const .., (⟨·, by simp⟩)⟩ fun _ ⟨a, c⟩ _ ⟨b,
  d⟩ u v ↦ ⟨a.map₂ b
  (u * · + v * ·), fun _ ↦ ⟨_, (by simp; grw [norm_add_le, add_mul] <;> simp; grw [(c _).choose_spec
  ·, (d _).choose_spec])⟩⟩, fun _ _ ↦ .imp (·.comp_mul_right _) (·.comp_mul_right)⟩
```

## `Space.isRapid_of_isCocompact`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 69)**

```lean
lemma Space.isRapid_of_isCocompact : Continuous F → V.Γ.FixesLeft F → V.Γ.Cocpt → V.IsRapid F
  | c, h, ⟨_, K, H⟩, _ => ⟨_, (H · |>.elim fun γ _ ↦ by grw [← h γ, (K.exists_bound_of_continuousOn
    c.continuousOn).choose_spec,
    (exists_mul_height_pow_le K _).choose_spec _ γ] <;> simp_all [le_of_lt])⟩
```

## `Space.IsAutomorphic.mem_rapidFunctions`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 74)**

```lean
lemma Space.IsAutomorphic.mem_rapidFunctions (h : V.IsAutomorphic F) (d : ∀ i j, s i =
  s j := by simp) :
  F ∈ V.rapidFunctions := ⟨h, isRapid_of_isCocompact h.1 h.2 (V.exists_isCompact_of_definite d)⟩
```

## Lean context

```lean
open Function Space EuclideanSpace Matrix.Norms.L2Operator

namespace Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] {s} {V : Space E n s} {F M B K}

attribute [local simp] le_of_lt mul_assoc

end Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] {s} {V : Space E n s} {F}
```
