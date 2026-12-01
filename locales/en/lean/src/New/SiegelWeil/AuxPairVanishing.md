# Mathematical notes on `AuxPairVanishing.lean`

Source file `src/New/SiegelWeil/AuxPairVanishing.lean`

Declarations identified: 5.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Non-lifts sharing one Hecke root have zero theta periods (see
> New.Rows.MemberOrthogonality).
> 
> This file: Vanishing descent for one level datum passes to all data, via reflection sums.

## `AuxPair.exists_atPlace_eq`

**Lemma**

For any parameter $m$, parameter $g$, assuming $m$ is a finite type, $g$ belongs to $\mathord{\text{supportedOn}}\left(m, \mathord{\text{O.places}}\right).\mathord{\text{map}}\left(\mathord{\text{.pi}}\left(i \mapsto \mathord{\text{atPlace}}\left(\mathord{\text{O.placeAt}}\left(i\right)\right)\right)\right)$.

$$
\begin{gathered}
\forall\, m,\; \left[\mathord{\text{Fintype}}\left(m\right)\right],\; g, \\
g \in \mathord{\text{supportedOn}}\left(m, \mathord{\text{O.places}}\right).\mathord{\text{map}}\left(\mathord{\text{.pi}}\left(i \mapsto \mathord{\text{atPlace}}\left(\mathord{\text{O.placeAt}}\left(i\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 12)**

```lean
lemma AuxPair.exists_atPlace_eq {m} [Fintype m] g : g ∈ (supportedOn m O.places).map (.pi fun i ↦
  atPlace (O.placeAt i))
```

## `AuxPair.exists_annihilator_or_congr_inclMatrix`

This declaration is shown in the original Lean. Unsupported symbol ↪.

**Lean declaration (line 20)**

```lean
lemma AuxPair.exists_annihilator_or_congr_inclMatrix {ι : r ↪ n} {w : FinPlace E} (x :
  Matrix n r (LocField w)) (h : HasLeftInv x) : ∃ l :
  Matrix n n _, l.map (LocInt w).subtype * x = 0 ∧ ((∀ c, residue _ ∘ l c ∘ ι = 0) → ∃ a : GL r
  (LocField w), ∀ i j, v ((x * a.1) i j - inclMatrix (LocInt w) ι i j) < 1) := by
  obtain ⟨b, -, h⟩ := (isValuationPair_valuationSubring (LocInt w)).exists_isPrimitiveMatrix_mul h
  obtain ⟨P, ⟨L, e⟩, rfl⟩ := by simpa [← mul_inv_eq_iff_eq_mul_of_invertible] using
    h.exists_map_subtype_eq
  use P * L - 1, (congr($Matrix.map_mul * _).trans (Matrix.mul_assoc ..)).symm.trans (by simp
    [e]), fun H ↦ (isUnit_of_mapMatrix _ (.of_mul_eq_one_right _ (ext
    (by simpa [mul_apply, funext_iff] using H <| ι ·)))).elim fun T e ↦ ⟨b * .map (algebraMap ..) T,
    by simpa [↓Matrix.mul_assoc, e, mul_apply] using!
    (residue_eq_iff_valuation_sub_lt_one.1 <| congrFun₂ (funext H) · ·)⟩

seal CStarMatrix in
```

## `AuxPair.smul_chosenGLRep_eq`

> Let k ∈ K₀ have reductions τ_j with ι×ι block s_j and ι-columns (at M), ι-rows (at Q) zero
> outside that block. On y of the pair's level and character, π(k)y is ∏_j ψ_j⁻¹(det s_j)
> times `AuxPair.chosenGLRep` of (s_j)_{j∈M} applied to y.

**Lemma**

For any parameter $V$, parameter of type $\mathord{\text{Representation}}\left(\mathbb{C}, \mathord{\text{\_}}, V\right)$ $\pi$, parameter $y$, parameter $k$, $\tau$, parameter of type $\forall\, \mathord{\text{\_}},\quad \mathord{\text{GL}}\left(r, \mathord{\text{\_}}\right)$ $s$, assuming an instance of $\mathord{\text{AddCommGroup}}\left(V\right)$ is available and an instance of $\mathord{\text{Module}}\left(\mathbb{C}, V\right)$ is available and $\mathord{\text{reduceFamily}}\left(\mathord{\text{O.placeAt}}, k\right)$ equals $\tau$ (denoted by $e$) and For any parameter $j$, $\mathord{\text{cond}}\left(\mathord{\text{j.isLeft}}, \tau\left(j\right).1, \tau\left(j\right).1, \mathord{\text{ᵀ}}\right) \cdot \mathord{\text{inclMatrix}}\left(\mathord{\text{\_}}, \mathord{\text{O.incl}}\right)$ equals $\mathord{\text{inclMatrix}}\left(\mathord{\text{\_}}, \mathord{\text{O.incl}}\right) \cdot \mathord{\text{cond}}\left(\mathord{\text{j.isLeft}}, s\left(j\right).1, s\left(j\right).1, \mathord{\text{ᵀ}}\right)$ (denoted by $H$), $\left(\prod_{j} \mathord{\text{O.ψ}}\left(\mathord{\text{\_}}\right)^{-1}\left(s\left(j\right).1.\mathord{\text{det}}\right)\right) \cdot \left(\mathord{\text{O.chosenGLRep}}\left(\pi, \left(s \mathbin{<\!|} \mathord{\text{.inl}}\left(\mathord{\cdot}\right)\right), y\right)\right).1$ equals $\pi\left(k, y\right)$.

$$
\begin{gathered}
\forall\, V,\; \left[\mathord{\text{AddCommGroup}}\left(V\right)\right],\; \left[\mathord{\text{Module}}\left(\mathbb{C}, V\right)\right],\; \pi : \mathord{\text{Representation}}\left(\mathbb{C}, \mathord{\text{\_}}, V\right),\; y,\; k, \tau,\; s : \forall\, \mathord{\text{\_}},\quad \mathord{\text{GL}}\left(r, \mathord{\text{\_}}\right),\; e : \mathord{\text{reduceFamily}}\left(\mathord{\text{O.placeAt}}, k\right) = \tau,\; H : \forall\, j,\quad \mathord{\text{cond}}\left(\mathord{\text{j.isLeft}}, \tau\left(j\right).1, \tau\left(j\right).1, \mathord{\text{ᵀ}}\right) \cdot \mathord{\text{inclMatrix}}\left(\mathord{\text{\_}}, \mathord{\text{O.incl}}\right) = \mathord{\text{inclMatrix}}\left(\mathord{\text{\_}}, \mathord{\text{O.incl}}\right) \cdot \mathord{\text{cond}}\left(\mathord{\text{j.isLeft}}, s\left(j\right).1, s\left(j\right).1, \mathord{\text{ᵀ}}\right), \\
\left(\prod_{j} \mathord{\text{O.ψ}}\left(\mathord{\text{\_}}\right)^{-1}\left(s\left(j\right).1.\mathord{\text{det}}\right)\right) \cdot \left(\mathord{\text{O.chosenGLRep}}\left(\pi, \left(s \mathbin{<\!|} \mathord{\text{.inl}}\left(\mathord{\cdot}\right)\right), y\right)\right).1 = \pi\left(k, y\right)
\end{gathered}
$$

**Lean declaration (line 37)**

```lean
lemma AuxPair.smul_chosenGLRep_eq {V} [AddCommGroup V] [Module ℂ V] {π :
  Representation ℂ _ V} y {k τ} (s : ∀ _, GL r _) (e : reduceFamily O.placeAt k = τ) (H : ∀ j,
  cond j.isLeft (τ j).1 (τ j).1ᵀ * inclMatrix _ O.incl = inclMatrix _ O.incl * cond
  j.isLeft (s j).1 (s j).1ᵀ) : (∏ j, (O.ψ _)⁻¹ (s j).1.det) • (O.chosenGLRep π (s <| .inl ·) y).1 =
  π k y
```

## `AuxPair.isAutomorphic_star_algFormCoeff`

**Lemma**

For any parameter $u$, parameter of type $\mathord{\text{O.FormV}}$ $y$, $\mathord{\text{stdSpace}}\,\ldots.\mathord{\text{IsAutomorphic}}\left(\mathord{\text{star}}\left(\mathord{\text{algFormCoeff}}\left(1, u, \mathord{\text{y.1}}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, u,\; y : \mathord{\text{O.FormV}}, \\
\mathord{\text{stdSpace}}\,\ldots.\mathord{\text{IsAutomorphic}}\left(\mathord{\text{star}}\left(\mathord{\text{algFormCoeff}}\left(1, u, \mathord{\text{y.1}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 51)**

```lean
lemma AuxPair.isAutomorphic_star_algFormCoeff u (y : O.FormV) :
  (stdSpace ..).IsAutomorphic (star (algFormCoeff 1 u y.1))
```

## `AuxPair.descentsVanish_of_reflectionSum`

> Suppose ψ ≠ 1 at each place of Q, the reflection sums of all nonzero rows at M kill y, and
> the conjugate u-coordinate of y has zero descent to W for all data P ⊗ Υ. Then its descents
> vanish for all data vacuum off M, Q and conjugates.

**Lemma**

For any parameter $y$, parameter $u$, assuming an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available and For any parameter $i$, $\mathord{\text{O.ψ}}\left(\mathord{\text{O.twistPlace}}\left(i\right)\right)$ does not equal $1$ (denoted by $\mathord{\text{hQ}}$) and For any parameter $i$, parameter of type $\forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}}$ $v$, if $v\left(i\right)$ does not equal $0$, then $\mathord{\text{O.formAction.asAlgebraHom}}\left(\mathord{\text{piTensorElem}}\left(i \mapsto \mathord{\text{reflectionSum}}\left(\mathord{\text{O.ψ}}\left(\mathord{\text{\_}}\right), v\left(i\right)\right)\right), y\right)$ equals $0$ (denoted by $\mathord{\text{hM}}$) and For any parameter $P$, $\mathord{\text{lift}}\left(\mathord{\text{pairThetaKer}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{O.a}}, 1\right).\mathord{\text{swap}}, \mathord{\text{integrated}}\left(\mathord{\text{\_}}, \mathord{\text{polyVector}}\left(\mathord{\text{\_}}, P\right), \mathord{\text{O.auxDatum.1}}\right), \mathord{\text{star}}\left(\mathord{\text{algFormCoeff}}\left(1, u, \mathord{\text{y.1}}\right)\right)\right)$ equals $0$ (denoted by $\mathord{\text{h0}}$), $\mathord{\text{DescentsVanish}}\left(\mathord{\text{O.W}}, \mathord{\text{stdSpace}}\left(E, n\right), \mathord{\text{O.a}}, \mathord{\text{O.places.conjClosureᶜ}}, \mathord{\text{star}}\left(\mathord{\text{algFormCoeff}}\left(1, u, \mathord{\text{y.1}}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{WeilData}}\left(E\right)\right],\; y,\; u,\; \mathord{\text{hQ}} : \forall\, i,\quad \mathord{\text{O.ψ}}\left(\mathord{\text{O.twistPlace}}\left(i\right)\right) \ne 1,\; \mathord{\text{hM}} : \forall\, i,\;v : \forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}},\quad v\left(i\right) \ne 0 \Longrightarrow \mathord{\text{O.formAction.asAlgebraHom}}\left(\mathord{\text{piTensorElem}}\left(i \mapsto \mathord{\text{reflectionSum}}\left(\mathord{\text{O.ψ}}\left(\mathord{\text{\_}}\right), v\left(i\right)\right)\right), y\right) = 0,\; \mathord{\text{h0}} : \forall\, P,\quad \mathord{\text{lift}}\left(\mathord{\text{pairThetaKer}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{O.a}}, 1\right).\mathord{\text{swap}}, \mathord{\text{integrated}}\left(\mathord{\text{\_}}, \mathord{\text{polyVector}}\left(\mathord{\text{\_}}, P\right), \mathord{\text{O.auxDatum.1}}\right), \mathord{\text{star}}\left(\mathord{\text{algFormCoeff}}\left(1, u, \mathord{\text{y.1}}\right)\right)\right) = 0, \\
\mathord{\text{DescentsVanish}}\left(\mathord{\text{O.W}}, \mathord{\text{stdSpace}}\left(E, n\right), \mathord{\text{O.a}}, \mathord{\text{O.places.conjClosureᶜ}}, \mathord{\text{star}}\left(\mathord{\text{algFormCoeff}}\left(1, u, \mathord{\text{y.1}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 59)**

```lean
lemma AuxPair.descentsVanish_of_reflectionSum [WeilData E]
    {y} u (hQ : ∀ i, O.ψ (O.twistPlace i) ≠ 1)
    (hM : ∀ i (v : ∀ _, _), v i ≠ 0 → O.formAction.asAlgebraHom (piTensorElem fun i ↦
  reflectionSum (O.ψ _) (v i)) y = 0) (h0 : ∀ P, lift (pairThetaKer _ _ O.a 1).swap (integrated _
  (polyVector _ P) O.auxDatum.1) (star (algFormCoeff 1 u y.1)) = 0) : DescentsVanish O.W (stdSpace E
  n) O.a O.places.conjClosureᶜ (star (algFormCoeff 1 u y.1))
```

## Lean context

```lean
open Classical Finset Fint Gf IsLocalRing Kf MatMul Matrix Space Valued

variable {E r n} [Field E] [CMType E] [Fintype r] [Fintype n] {O : AuxPair E r n}

attribute [local simp] prod_eq_zero_iff vecMulVec_apply MulChar.star_apply' AuxPair.resDetDatum
  AuxPair.auxLevelChar add_mul residueDatum inclMatrix mul_assoc starRingEnd_apply matToVec v_inv

attribute [-simp] Sum.elim_inl Sum.elim_inr map_sub submatrix_id_mul
```
