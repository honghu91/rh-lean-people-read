# Mathematical notes on `FillingData.lean`

Source file `src/New/Filling/FillingData.lean`

Declarations identified: 7.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Band limits, energy and open-cell bound for real-place Bessel integrals. At a real place,
> integrals of a Bessel function on an indefinite unitary group against its translates have bounded
> energy, Fourier transforms decaying beyond a band and a mean-square bound on the open cell, and they
> replace Petersson's J-Bessel kernel in showing that few translates almost span the rows. Rank one is
> classical and Bessel kernels are studied for GL(n) and GSp(4). Related work: Petersson, Über die
> Entwicklungskoeffizienten der automorphen Formen, 1932; NIST DLMF §10.22; Baruch, Bessel
> distributions on the open cell, 2001–2004; Comtat et al., Effective Kuznetsov trace formula for
> GSp(4), 2025.
> 
> This file: A polynomial identity that splits a product of determinants (used in
> New.Rows.Separation). Existence of a Bessel
> system with tail, Schur and band bounds for the data. Builds the filling record from the global
> data, with chosen Bessel systems.

## `Data.stdClassSum_carrierXi_eq_lineMultiplier`

> The product L of the determinants det(η; x), η from `Data.detRows`, equals ∑_l P_l·Q_l, with
> P_l the polynomial `letterPoly` of the l-th basis vector in the positive letters of W_j and Q_l
> from `Data.linePolyCoords`; columns of W_j are renamed by f, those of L⁺ by g.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 26)**

```lean
lemma Data.stdClassSum_carrierXi_eq_lineMultiplier {P} {D : Data P} j i {n} (f g : _ → n) :
  renameRowsCols id (f ∘ D.basisVec ∘ (↑) ⊕ᵥ g) (stackedDetProd (posEquiv j) (detRows j i)) = ∑ l,
  renameRowsCols id f (letterPoly (D.signsW j) (untwistedAuxPair j).ord 1 _ (Pi.single l 1)) *
  renameRowsCols id g ((linePolyCoords j i) l) := by
  rw [(?_ : renameRowsCols .. = (aevalTower (renameRowsCols id g) (renameRowsCols id f <|
    fockLetters _ _ 1 <| .X ·)).comp inFirstCols)]
  simpa [← toPoly_linePolyCoords, toPoly, letterPoly, entrywise, nablaBasis, tableauPoly, minor,
    smul_eq_C_mul, AlgHom.map_det, Matrix.map,
    Fintype.linearCombination_apply, sum_mul, mul_right_comm _ (rename _ _)] using! sum_comm
  ext1 ⟨τ, a, s | s⟩ <;> simp [inFirstCols, fockLetters, auxPair]
  rw [sum_eq_single] <;> grind [basisVec, D.basisNumber.eq_symm_apply, signsW]
```

## `Data.card_X₀`

**Lemma**

$\mathord{\text{Fintype.card}}\left(\mathord{\text{D.X}}\left(0\right)\right)$ equals $\mathord{\text{D.k}}$.

$$
\mathord{\text{Fintype.card}}\left(\mathord{\text{D.X}}\left(0\right)\right) = \mathord{\text{D.k}}
$$

**Lean declaration (line 42)**

```lean
lemma Data.card_X₀ : Fintype.card (D.X 0) = D.k
```

## `Data.unitarySignFrameY`

> An orthonormal frame with the signs of Y₀ (`Data.signsY` 0).

**Typeclass instance**

provide an instance of $\mathord{\text{Frame}}\left(\mathord{\text{\_}}, \left(\mathord{\text{D.signsY}}\left(0, \mathord{\cdot}\right)\right)\right)$.

$$
\mathord{\text{Frame}}\left(\mathord{\text{\_}}, \left(\mathord{\text{D.signsY}}\left(0, \mathord{\cdot}\right)\right)\right)
$$

**Lean declaration (line 45)**

```lean
noncomputable instance Data.unitarySignFrameY : Frame _ (D.signsY 0 ·)
```

## `Data.exists_besselSystem`

> For every infinite place v there is a Bessel system on G₁ with the formal degree and the
> reproducing property of the parameter ς(v) (doubled: `Data.paramW` v) and the U(X₀)-type with column
> numbers `Data.κ` v, in the sense of `Filling.IsBessel`.
> 
> Real-place Bessel integrals: band limits, energy and open-cell bound.

**Lemma**

For any parameter $v$, There exists parameter of type $\mathord{\text{BesselSystem}}\left(\mathord{\text{\_}}, \mathord{\text{D.b}}, \mathord{\text{D.f}}\right)$ $B$ such that $\mathord{\text{IsBessel}}\left(B, \mathord{\text{D.paramW}}\left(v\right), \mathord{\text{D.κ}}\left(v\right)\right)$ holds.

$$
\begin{gathered}
\forall\, v, \\
\exists\, B : \mathord{\text{BesselSystem}}\left(\mathord{\text{\_}}, \mathord{\text{D.b}}, \mathord{\text{D.f}}\right),\quad \mathord{\text{IsBessel}}\left(B, \mathord{\text{D.paramW}}\left(v\right), \mathord{\text{D.κ}}\left(v\right)\right)
\end{gathered}
$$

**Lean declaration (line 56)**

```lean
lemma Data.exists_besselSystem v : ∃ B : BesselSystem _ D.b D.f,
  IsBessel B (D.paramW v) (D.κ v)
```

## `Data.instLbHPowRealNatOfNatϱHMulLb`

**Typeclass instance**

provide an instance of $\mathord{\text{D.HasLogLower}}\left(\mathord{\text{ofNat}}\left(2\right)^{\mathord{\text{D.ϱ}}}, 10 \cdot \mathord{\text{D.logB}}\right)$.

$$
\mathord{\text{D.HasLogLower}}\left(\mathord{\text{ofNat}}\left(2\right)^{\mathord{\text{D.ϱ}}}, 10 \cdot \mathord{\text{D.logB}}\right)
$$

**Lean declaration (line 122)**

```lean
instance Data.instLbHPowRealNatOfNatϱHMulLb : D.HasLogLower (ofNat(2) ^ D.ϱ) (10 * D.logB)
```

## `Data.filling`

> The filling data `Filling` attached to the admissible data D: its level N with π̄, primes
> g₀, g₁ with chosen places, ϖ, and Bessel systems chosen from `Data.exists_besselSystem`.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 127)**

```lean
noncomputable def Data.filling := by refine' (Filling.mk (fintypeChosen := _) _ _ D.piIdele _ _ _ _
  D.classAut_columnLevel_eq_bot (D.exists_besselSystem · |>.choose) (mod_cast D.piIdele_spec.1.symm)
  D.N_prime (by grind [D.piIdele_spec.2, D.isSplitLevel_piPlaces.q_eq]) (coe_mem_Ô _) (⟨D.g_prime ·,
  D.nat_lt_of_hasLogBound.ne⟩) (D.g_mem · |>.1) (D.g_mem · |>.2)
  (@q_eq_g _ D · · ·.2) D.isConjApart_chosen.1 (IsChosen.not_star ·.1 ·.1) (fun r ↦ by
       refine .trans ?_ (.trans (forall_congr' fun i ↦ (dvd_iff_reduceAt_eq_zero
         (Parameters.intValuation_p · (Parameters.not_dvd_N₁_mul_d_of_modEq_one (D.g_modEq_one i)))
         r).trans ?_) Sigma.forall.symm) <;> simp
       use (by grw [← ·]; simp),
         And.elim (Nat.Coprime.cast (by grind [Nat.coprime_primes, Data])).mul_dvd
       use fun h a ⟨_, k⟩ ↦ ⟨h a k, h _ (by simpa)⟩, fun h w k ↦ by_cases (h w ⟨·, k⟩ |>.1) fun n ↦
         star_star w ▸ (h _ ⟨(D.isChosen_star_iff k).2 n, by simpa⟩).2) D.card_chosenPlace P.star_ϖ
  P.different_eq_span_varpi ..) <;> and_intros <;> (try rify [Shape.k, card_X₀,
  finrank_eq_two_mul_card_infinitePlace, inv_pow, pow_mul']) <;> use D.le_of_hasLogBound
```

## `Data.columnLevel_zero_eq_comap`

> The level group `Data.columnLevel` on X₀ is the preimage of the principal congruence subgroup
> K(g) under the embedding of the finite adelic points of U(X₀) in those of U(Y₀).

**Lemma**

$\mathord{\text{D.columnLevel}}\left(0\right)$ equals $\mathord{\text{D.filling.principalLevel.comap}}\left(\mathord{\text{D.filling.inclHFin}}\right)$.

$$
\mathord{\text{D.columnLevel}}\left(0\right) = \mathord{\text{D.filling.principalLevel.comap}}\left(\mathord{\text{D.filling.inclHFin}}\right)
$$

**Lean declaration (line 144)**

```lean
lemma Data.columnLevel_zero_eq_comap : D.columnLevel 0 =
  D.filling.principalLevel.comap D.filling.inclHFin
```

## Lean context

```lean
open Matrix MvPolynomial Finset Filling MatrixOrder MeasureTheory Norms.L2Operator

attribute [local simp] ConjAct.units_smul_def

variable {P} (D : Data P)

variable {P : _} (D : Data P)
```
