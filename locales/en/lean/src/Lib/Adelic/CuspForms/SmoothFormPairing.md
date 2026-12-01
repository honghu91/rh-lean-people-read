# Mathematical notes on `SmoothFormPairing.lean`

Source file `src/Lib/Adelic/CuspForms/SmoothFormPairing.lean`

Declarations identified: 7.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms
> (known result; see Lib.Adelic.CuspForms.Petersson).
> 
> Part of: Congruence subgroups and level structures of adelic groups (known result; see
> Lib.Adelic.Unitary.CongruenceLevel).
> 
> This file: Integral elements supported off a modulus are congruent to one; block embedding. Smooth
> algebraic modular forms on definite unitary groups, right translation, invariant pairing.

## `sub_one_mem_span_iff_atPlace`

This declaration is shown in the original Lean. Unsupported symbol ∙.

**Lean declaration (line 19)**

```lean
lemma sub_one_mem_span_iff_atPlace {g i j} (hg : g ∈ Kf E n) :
  (g.1.1 - 1) i j ∈ Ô E ∙ algebraMap _ _ a ↔ ∀ u, a ∈ u.1 → v (((g.atPlace u).1 - 1) i j) ≤
  u.intValuation a := mem_span_iff_valuation_le.trans (by aesop (add simp mem_Kf))
```

## `inf_supportedOn_le_principalLevel`

**Lemma**

For any parameter $S$, assuming For any parameter $w$, if $w$ belongs to $S$, then $a$ does not belong to $\mathord{\text{w.1}}$ and $a$ does not belong to $\mathord{\text{star}}\left(w\right).1$ (denoted by $h$), $\mathord{\text{Kf}}\,\ldots \sqcap \mathord{\text{Gf.supportedOn}}\left(n, S\right)$ is less than or equal to $\mathord{\text{principalLevel}}\left(n, a\right)$.

$$
\begin{gathered}
\forall\, S,\; h : \forall\, w,\quad w \in S \Longrightarrow a \notin \mathord{\text{w.1}} \land a \notin \mathord{\text{star}}\left(w\right).1, \\
\mathord{\text{Kf}}\,\ldots \sqcap \mathord{\text{Gf.supportedOn}}\left(n, S\right) \le \mathord{\text{principalLevel}}\left(n, a\right)
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma inf_supportedOn_le_principalLevel {S} (h : ∀ w ∈ S, a ∉ w.1 ∧ a ∉ (star w).1) :
  Kf .. ⊓ Gf.supportedOn n S ≤ principalLevel n a
```

## `block_embFin`

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 28)**

```lean
lemma block_embFin {E : Type} [Field E] [CMType E]
    (ε : _ ⊕ Unit ≃ n') γ : U.block ε ((stdSpace E n).embFin γ, 1) =
  stdEmbFin (U.block ε (γ, 1)) := by ext : 2; erw [stdSpace_embFin]; simp [← submatrix_map]
```

## `Space.forms`

> Algebraic modular forms of weight κ on a definite space V: functions f on G_f with open
> right stabiliser and f(γg) = ρ_κ(γ)f(g) for rational γ, ρ_κ = `Space.weightRep`.

**Definition**

define $\mathord{\text{Space.forms}}$ as $\mathord{\text{SmoothForm}}\left(\mathord{\text{V.embFin}}, \mathord{\text{V.weightRep}}\left(\mathord{\text{κ.1}}, \mathord{\text{κ.2}}\right)\right)$.

$$
\mathord{\text{Space.forms}} = \mathord{\text{SmoothForm}}\left(\mathord{\text{V.embFin}}, \mathord{\text{V.weightRep}}\left(\mathord{\text{κ.1}}, \mathord{\text{κ.2}}\right)\right)
$$

**Lean declaration (line 37)**

```lean
def Space.forms := SmoothForm V.embFin (V.weightRep κ.1 κ.2)
```

## `Space.formTranslation`

> The representation of the finite adelic unitary group on forms of weight κ on V by right
> translation.

**Definition**

define $\mathord{\text{Space.formTranslation}}$ as $\mathord{\text{rightRegular}}\,\ldots.\mathord{\text{subrepresentation}}\left(\mathord{\text{V.forms}}\left(\kappa\right), a, \varphi, h \mapsto \mathord{\text{smoothFormRep}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, a, \left\langle \varphi, h \right\rangle\right).2\right)$.

$$
\mathord{\text{Space.formTranslation}} = \mathord{\text{rightRegular}}\,\ldots.\mathord{\text{subrepresentation}}\left(\mathord{\text{V.forms}}\left(\kappa\right), a, \varphi, h \mapsto \mathord{\text{smoothFormRep}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, a, \left\langle \varphi, h \right\rangle\right).2\right)
$$

**Lean declaration (line 41)**

```lean
@[simps! -fullyApplied apply_apply_coe] def Space.formTranslation :=
  (rightRegular ..).subrepresentation (V.forms κ) fun a φ h ↦ (smoothFormRep _ _ a ⟨φ, h⟩).2
```

## `smoothPairing`

> For a σ-sesquilinear B invariant under the weight κ action of U(J)(E), V definite, the
> pairing (φ, φ') ↦ ∫ B(φ(g), φ'(g)) dg of forms, over Γ\G_f with vol K₀ = 1.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 54)**

```lean
def smoothPairing : V.forms κ →ₛₗ[σ] V.forms κ →ₗ[ℂ] ℂ := by apply (LinearMap.mk₂'ₛₗ _ _ fun φ φ' ↦
           classIntegral V.Γf (Kf ..) fun g ↦ B (φ.1 g) (φ'.1 g)) <;> simp [classIntegral_add,
  ← Pi.add_def, *]
```

## `smoothPairing_formTranslation`

**Lemma**

For any parameter $a$, $\varphi$, $\mathord{\text{φ'}}$, $\mathord{\text{smoothPairing}}\left(B, \mathord{\text{hB}}, \mathord{\text{V.formTranslation}}\left(\kappa, a, \varphi\right), \mathord{\text{V.formTranslation}}\left(\kappa, a, \mathord{\text{φ'}}\right)\right)$ equals $\mathord{\text{smoothPairing}}\left(B, \mathord{\text{hB}}, \varphi, \mathord{\text{φ'}}\right)$.

$$
\begin{gathered}
\forall\, a, \varphi, \mathord{\text{φ'}}, \\
\mathord{\text{smoothPairing}}\left(B, \mathord{\text{hB}}, \mathord{\text{V.formTranslation}}\left(\kappa, a, \varphi\right), \mathord{\text{V.formTranslation}}\left(\kappa, a, \mathord{\text{φ'}}\right)\right) = \mathord{\text{smoothPairing}}\left(B, \mathord{\text{hB}}, \varphi, \mathord{\text{φ'}}\right)
\end{gathered}
$$

**Lean declaration (line 58)**

```lean
lemma smoothPairing_formTranslation a φ φ' : smoothPairing B hB (V.formTranslation κ a φ)
  (V.formTranslation κ a φ') = smoothPairing B hB φ φ'
```

## Lean context

```lean
noncomputable section

open NumberField Matrix Valued

variable {E n n' : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [Fintype n'] {a : 𝓞 E}

variable {E n : Type} [Field E] [CMType E] [Fintype n]
  (V : Space E n 1) (κ : Weight E)

variable {V κ} {σ : ℂ →+* ℂ} {B : _ →ₛₗ[σ] _ →ₗ[ℂ] ℂ}
  (hB : ∀ γ v v', B (V.weightRep _ κ.2 γ v) (V.weightRep _ κ.2 γ v') = B v v')

include hB in @[local simp] lemma pairing_mem_smoothInvariants (φ ψ : V.forms κ) : (fun g ↦
  B (φ.1 g) (ψ.1 g)) ∈ smoothInvariants V.Γf := ⟨fun | _, ⟨_, rfl⟩ => by simp [φ.2.2 _, ψ.2.2 _, *],
  (rightStab _ ⊓ _).isOpen_mono (by aesop_cat) (.and φ.2.1 ψ.2.1)⟩

variable (B) in
```
