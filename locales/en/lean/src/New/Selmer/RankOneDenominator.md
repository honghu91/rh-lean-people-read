# Mathematical notes on `RankOneDenominator.lean`

Source file `src/New/Selmer/RankOneDenominator.lean`

Declarations identified: 6.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: general results applied to the objects of this proof.
> 
> Part of: A twist with few congruences for each prime (see New.Selmer.FitTwistsExist).
> 
> This file: Rank-one denominator bound for test forms by averaging over classes of U(1).

## `LValueData.centralRep`

> The representation of the finite adelic group U(1) on the forms on V of the auxiliary pair
> `LValueData.auxPair`, with z acting by right translation by the central scalar `scalarFin` z.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 13)**

```lean
noncomputable def LValueData.centralRep : Representation ℂ (Gf D.E Unit) Y.auxPair.FormV :=
  algFormCentralRep.comp (U.det (by simp))
```

## `LValueData.twistedCentralOp`

> The operator on forms on V equal to `LValueData.centralRep` z multiplied by the value of the
> character `AuxPair.b` at det(1, z), for z in the finite adelic U(1).

**Definition**

define $\mathord{\text{LValueData.twistedCentralOp}}$ as $\mathord{\text{Y.auxPair.b.1}}\left(\mathord{\text{detFin}}\left(1, z\right)\right).1 \cdot \mathord{\text{Y.centralRep}}\left(z\right)$.

$$
\mathord{\text{LValueData.twistedCentralOp}} = \mathord{\text{Y.auxPair.b.1}}\left(\mathord{\text{detFin}}\left(1, z\right)\right).1 \cdot \mathord{\text{Y.centralRep}}\left(z\right)
$$

**Lean declaration (line 18)**

```lean
noncomputable def LValueData.twistedCentralOp := (Y.auxPair.b.1 (detFin 1 z)).1 • Y.centralRep z
```

## `LValueData.inner_twistedCentralOp`

**Lemma**

For any parameter $x$, $y$, $\mathord{\text{inner}}\left(\mathbb{C}, x, \mathord{\text{Y.twistedCentralOp}}\left(z, y\right)\right)$ equals $\mathord{\text{inner}}\left(\mathbb{C}, \mathord{\text{Y.twistedCentralOp}}\left(z^{-1}, x\right), y\right)$.

$$
\begin{gathered}
\forall\, x, y, \\
\mathord{\text{inner}}\left(\mathbb{C}, x, \mathord{\text{Y.twistedCentralOp}}\left(z, y\right)\right) = \mathord{\text{inner}}\left(\mathbb{C}, \mathord{\text{Y.twistedCentralOp}}\left(z^{-1}, x\right), y\right)
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma LValueData.inner_twistedCentralOp x y : inner ℂ x (Y.twistedCentralOp z y) =
  inner ℂ (Y.twistedCentralOp z⁻¹ x) y
```

## `LValueData.twistedCentralOp_kernelForm`

> For a lift datum Y and z in U(1)(𝔸_f), the operator `LValueData.twistedCentralOp` at z⁻¹ carries
> the kernel form `LValueData.kernelForm` at g to the kernel form at gz.

**Lemma**

For any parameter $g$, $\mathord{\text{Y.twistedCentralOp}}\left(z^{-1}, \mathord{\text{Y.kernelForm}}\left(g\right)\right)$ equals $\mathord{\text{Y.kernelForm}}\left(g \cdot z\right)$.

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{Y.twistedCentralOp}}\left(z^{-1}, \mathord{\text{Y.kernelForm}}\left(g\right)\right) = \mathord{\text{Y.kernelForm}}\left(g \cdot z\right)
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
lemma LValueData.twistedCentralOp_kernelForm g : Y.twistedCentralOp z⁻¹ (Y.kernelForm g) =
  Y.kernelForm (g * z)
```

## `LValueData.twistedCentralOp_trivialLift`

**Lemma**

$\mathord{\text{Y.twistedCentralOp}}\left(z, \mathord{\text{Y.trivialLift}}\right)$ equals $\mathord{\text{Y.trivialLift}}$.

$$
\mathord{\text{Y.twistedCentralOp}}\left(z, \mathord{\text{Y.trivialLift}}\right) = \mathord{\text{Y.trivialLift}}
$$

**Lean declaration (line 34)**

```lean
lemma LValueData.twistedCentralOp_trivialLift : Y.twistedCentralOp z Y.trivialLift =
  Y.trivialLift
```

## `DenominatorLe.rank_one_bound`

> Let the line spanned by the lift `Y.trivialLift` from U(1) have denominator ≤ β at ι, and U(1)
> have trivial stabilisers and h' classes at principal level at the chosen places. Then test forms at
> ℓ satisfy ‖ι(h'⟨Ξ, pr Ξ'⟩)‖ ≤ e^β, pr projecting orthogonally onto that line.

This declaration is shown in the original Lean. Expected ), found ∙.

**Lean declaration (line 43)**

```lean
lemma DenominatorLe.rank_one_bound {l : PrimePadicIso} {β} (h :
  DenominatorLe l.2 Y.auxPair (tupleIdem _ fun _ ↦ .X - 1) (ℂ ∙ Y.trivialLift) β)
  (hA : ∀ g, classAut stdRatPoints Y.chosenLevel g = ⊥) {Ξ Ξ'} (hΞ :
  Y.auxPair.IsTestForm l.1 Ξ) (hΞ' : Y.auxPair.IsTestForm l.1 Ξ') : ‖l.2 (Nat.card
  (StdClasses Y.chosenLevel) * inner ℂ Ξ ((ℂ ∙ Y.trivialLift).starProjection Ξ'))‖ ≤ .exp β := by
  by_cases Y.trivialLift = 0; simp [*, Real.exp_nonneg]
  choose s hs _ using exists_reps_integralAbove (K := Y.chosenLevel) l.1
  simpa [inner_sum, inner_twistedCentralOp, twistedCentralOp_trivialLift,
    Submodule.starProjection_singleton ℂ, field] using h _ (finrank_span_singleton ‹_›) _ ![∑ i,
    Y.twistedCentralOp (s i)⁻¹ Ξ'] (fun _ ↦ hΞ.1) fun 0 ↦ ⟨sum_mem fun _ _ _ ↦ by
    erw [weylGauge_smul, Y.b_hasWeight.norm_padic_det, one_mul, ← weylGauge_mul]; apply hΞ'.1
    all_goals simp_rw [mem_localLevel, mem_intGL, ← map_inv] at *
              simp_all [scalarFin, U.det, Matrix.diagonal, apply_ite, Gf.atPlace, -map_inv], fun _
    hw hS _ ⟨⟨E, hH⟩, m⟩ ↦ by simp [inner_sum, inner_twistedCentralOp, ← sum_inner]; exact hΞ'.2 _
                                hw hS _ ⟨sum_mem fun _ _ ↦ Submodule.smul_mem _ _
    ⟨AuxPair.range_groupAlgAction_mem_invtSubmodule _ (fun _ _ ↦ (map_smul ..).trans congr(_ •
    $((commute_scalarFin _).map (algFormRep ..)) _)) E, Subtype.ext ((map_heckePolyOp
    (algFormRep _ _ _) _ fun _ _ ↦ by simpa using congr($((commute_scalarFin _).map (algFormRep ..))
                                        _)).symm.trans congr((Y.centralRep _
    $hH).1))⟩, funext fun ⟨_, g⟩ ↦ by simpa [hA, twistedCentralOp_kernelForm, mul_comm' g,
    theta_eq_inner_kernelForm, sum_inner, inner_twistedCentralOp, trivialLift,
    classSum, (hs · ▸ Y.kernelForm_invariant.elim apply_doubleCoset_out _), -MonoidHom.coe_range,
    Submodule.mem_orthogonal_singleton_iff_inner_right] using
    (Y.twistedCentralOp_trivialLift g⁻¹ ▸ m :)⟩⟩
```

## Lean context

```lean
variable {P} {D : Data P} {n} [Fintype n] (Y : LValueData D.E n) (z)

open LValueData
```
