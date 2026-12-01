# Mathematical notes on `LabelRigidity.lean`

Source file `src/New/Trace/LabelRigidity.lean`

Declarations identified: 4.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: dictionaries between two encodings of the same objects.
> 
> Part of: Good forms on different unitary groups have equal traces (see New.Trace.GoodFormTransfer).
> 
> This file: A Hecke eigensystem meets at most one primitive cuspidal type at a chosen place.

## `Data.hasParahoricType_chosenGLRep`

> Let w in M be split, u of level `AuxPair.levelGroup` and character `AuxPair.auxLevelChar`,
> π(k)u = kf for k in GL_n(E_w), F(g) = `AuxPair.chosenGLRep`(g at w)u. Then `HasParahoricType` holds:
> integral k preserving the ι-span mod w, with ι-block x, give kf = ψ_w(det x)⁻¹F(x).

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 15)**

```lean
lemma Data.hasParahoricType_chosenGLRep {P} (D : Data P) {n} [Fintype n] {r} [Fintype r] {O :
  AuxPair D.E r n} {S : Submodule ℂ (_ → WeylIndex n O.κ → ℂ)} {π : Representation ℂ _ S} {u i v f}
  (e : ∀ k, (π (atSplit v k) u.1).1 = rightRegular ℂ _ _ (atSplit v k) f) :
  HasParahoricType f v O.incl (if · ∈ Set.range O.incl then 0 else 1) (O.ψ _)⁻¹ (s := 1) 1 fun g ↦
  (O.chosenGLRep π (Pi.mulSingle i g) u).1.1 := by
  use by simp, fun k g a b ↦ e _ ▸ congr($(O.smul_chosenGLRep_eq u (Sum.rec (Pi.mulSingle i g) 1)
    (reduceFamily_atSplit (.inl i) k) (Sum.rec (fun j ↦ ?_) (by simp))).1).symm.trans (by
    simp +contextual [Finset.prod_eq_single i, -Matrix.GeneralLinearGroup.val_det_apply]; rfl)
  obtain rfl | _ := eq_or_ne j i <;> simp [*]
  erw [← b, mul_inclMatrix, eq_inclMatrix_mul_iff]
  aesop
```

## `Data.HasRigidLabels`

> For every eigensystem p and every chosen place x over g, at most one primitive label occurs
> at x in the p-part of the forms on V (`Data.occurringLabels`).

**Abbreviation**

Given parameter $P$, parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, parameter $s$, parameter of type $\mathord{\text{Space}}\left(\mathord{\text{D.E}}, \mathord{\text{D.RowIndex}}, s\right)$ $V$, define $\mathord{\text{Data.HasRigidLabels}}\left(P, D, s, V\right)$ as $\forall\, p, x,\quad \mathord{\text{D.occurringLabels}}\left(V, p, x\right).\mathord{\text{Subsingleton}}$.

$$
\mathord{\text{Data.HasRigidLabels}}\left(P, D, s, V\right) = \forall\, p, x,\quad \mathord{\text{D.occurringLabels}}\left(V, p, x\right).\mathord{\text{Subsingleton}}
$$

**Lean declaration (line 29)**

```lean
abbrev Data.HasRigidLabels {P} (D : Data P) {s} (V : Space D.E D.RowIndex s) := ∀ p x,
  (D.occurringLabels V p x).Subsingleton
```

## `Data.hasRigidLabels_spaceW`

> For 1 ≤ j ≤ m, the space W_j satisfies `Data.HasRigidLabels`: at each chosen place over g, at
> most one primitive label of degree r occurs in each p-part of the forms on W_j.

**Lemma**

For any parameter $P$, parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, parameter of type $\mathord{\text{D.LiftIndex}}$ $j$, $\mathord{\text{D.HasRigidLabels}}\left(\mathord{\text{D.spaceW}}\left(j\right)\right)$ holds.

$$
\begin{gathered}
\forall\, P,\; D : \mathord{\text{Data}}\left(P\right),\; j : \mathord{\text{D.LiftIndex}}, \\
\mathord{\text{D.HasRigidLabels}}\left(\mathord{\text{D.spaceW}}\left(j\right)\right)
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma Data.hasRigidLabels_spaceW {P} (D : Data P) (j : D.LiftIndex) : D.HasRigidLabels (D.spaceW
  j)
```

## `Data.hasRigidLabels_spaceY_zero`

> Y₀ satisfies `Data.HasRigidLabels`: for each eigensystem p and chosen place above g, the
> idempotent e_c kills the p-part for all but at most one primitive label c of degree r.

**Lemma**

For any parameter $P$, parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, $\mathord{\text{D.HasRigidLabels}}\left(\mathord{\text{D.spaceY}}\left(0\right)\right)$ holds.

$$
\begin{gathered}
\forall\, P,\; D : \mathord{\text{Data}}\left(P\right), \\
\mathord{\text{D.HasRigidLabels}}\left(\mathord{\text{D.spaceY}}\left(0\right)\right)
\end{gathered}
$$

**Lean declaration (line 42)**

```lean
lemma Data.hasRigidLabels_spaceY_zero {P} (D : Data P) : D.HasRigidLabels (D.spaceY 0)
```

## Lean context

```lean
set_option backward.isDefEq.respectTransparency false
```
