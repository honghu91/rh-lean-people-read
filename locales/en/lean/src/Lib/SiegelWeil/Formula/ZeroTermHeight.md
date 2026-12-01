# Mathematical notes on `ZeroTermHeight.lean`

Source file `src/Lib/SiegelWeil/Formula/ZeroTermHeight.lean`

Declarations identified: 23.
Declarations shown in the original Lean: 8.

See the Lean context at the end for file-level parameters and notation.

> Part of: Siegel–Weil formula in the convergent range (known result; see
> Lib.SiegelWeil.Formula.SiegelWeilFormula).
> 
> This file: Lagrangians, their zero terms, torus action and integrable bound for the theta integral.
> Height bounds for zero terms under the parabolic and along the torus.

## `CompleteSplitting`

> The type of splittings of the space T (its explicit argument) into p hyperbolic planes with
> zero-dimensional complement, i.e. decompositions T = lE^p ⊕ kE^p.

**Abbreviation**

Given type $p$, $p$ is a finite type, define $\mathord{\text{CompleteSplitting}}\left(p\right)$ as $\mathord{\text{T.Splitting}}\left(\mathord{\text{stdSpace}}\left(E, \mathord{\text{Empty}}\right), p\right)$.

$$
\mathord{\text{CompleteSplitting}}\left(p\right) = \mathord{\text{T.Splitting}}\left(\mathord{\text{stdSpace}}\left(E, \mathord{\text{Empty}}\right), p\right)
$$

**Lean declaration (line 19)**

```lean
abbrev CompleteSplitting (p : Type) [Fintype p] := T.Splitting (stdSpace E Empty) p
```

## `splitWeil`

> The Weil representation of the pair (S,T) on Hom(S,T) with characters υ^{⌊n/2⌋} and 1, where
> n is the rank of S.

**Abbreviation**

define $\mathord{\text{splitWeil}}$ as $\mathord{\text{pairWeil}}\left(S', T', 1 \cdot \mathord{\text{WeilData.upsilonU1}}^{\frac{\mathord{\text{card}}\left(n\right)}{2}}, 1\right)$.

$$
\mathord{\text{splitWeil}} = \mathord{\text{pairWeil}}\left(S', T', 1 \cdot \mathord{\text{WeilData.upsilonU1}}^{\frac{\mathord{\text{card}}\left(n\right)}{2}}, 1\right)
$$

**Lean declaration (line 23)**

```lean
noncomputable abbrev splitWeil := pairWeil S' T' (1 * WeilData.upsilonU1 ^ (card n / 2)) 1
```

## `Lagrangian`

> The type of E-subspaces L of E^n equal to their own orthogonal complement for the form x*Jy
> of S.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 27)**

```lean
abbrev Lagrangian := {L : Submodule E _ // ∀ y, y ∈ L ↔ ∀ x ∈ L, star x ⬝ᵥ S'.J *ᵥ y = 0}
```

## `sourceTerm_zero`

**Lemma**

$\mathord{\text{D₁.sourceTerm}}\left(T, 0\right)$ equals $\mathord{\text{D₁.homSource}}\left(T\right).\mathord{\text{zeroTerm}}$.

$$
\mathord{\text{D₁.sourceTerm}}\left(T, 0\right) = \mathord{\text{D₁.homSource}}\left(T\right).\mathord{\text{zeroTerm}}
$$

**Lean declaration (line 29)**

```lean
lemma sourceTerm_zero : D₁.sourceTerm T 0 = (D₁.homSource T).zeroTerm
```

## `forall_colSpan_dot_eq_zero_iff`

This declaration is shown in the original Lean. Expected ), found ⬝.

**Lean declaration (line 42)**

```lean
@[local simp↓] lemma forall_colSpan_dot_eq_zero_iff {y} : (∀ x ∈ colSpan A, star x ⬝ᵥ y = 0) ↔
  Aᴴ *ᵥ y = 0 := ⟨fun h ↦ funext (h _ ⟨_, A.mulVec_single_one ·⟩), by aesop⟩
```

## `exists_decomp_of_orth`

**Lemma**

For any parameter $y$, if $\mathord{\text{D₁.kᴴ}} \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{S.J}}\right) \cdot \mathord{\text{ᵥ}}\left(y\right)$ equals $0$, then There exists parameter $a$, $w$ such that $\mathord{\text{D₁.k}} \cdot \mathord{\text{ᵥ}}\left(a\right) + \mathord{\text{D₁.i}} \cdot \mathord{\text{ᵥ}}\left(w\right)$ equals $y$.

$$
\begin{gathered}
\forall\, y, \\
\mathord{\text{D₁.kᴴ}} \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{S.J}}\right) \cdot \mathord{\text{ᵥ}}\left(y\right) = 0\;\Longrightarrow \\
\exists\, a, w,\quad \mathord{\text{D₁.k}} \cdot \mathord{\text{ᵥ}}\left(a\right) + \mathord{\text{D₁.i}} \cdot \mathord{\text{ᵥ}}\left(w\right) = y
\end{gathered}
$$

**Lean declaration (line 45)**

```lean
lemma exists_decomp_of_orth : ∀ y, D₁.kᴴ *ᵥ S.J *ᵥ y = 0 → ∃ a w, D₁.k *ᵥ a + D₁.i *ᵥ w = y
```

## `mixedValue`

> For a complete splitting P of S and an adelic matrix x, the continuous functional φ ↦ φ[x], the
> value at x in the Schrödinger model attached to P.

**Definition**

Given parameter $x$, define $\mathord{\text{mixedValue}}\left(x\right)$ as $\theta\left(\mathord{\text{\_}}\right) \circ L\left(\mathord{\text{P.sourceTerm}}, T, x\right)$.

$$
\mathord{\text{mixedValue}}\left(x\right) = \theta\left(\mathord{\text{\_}}\right) \circ L\left(\mathord{\text{P.sourceTerm}}, T, x\right)
$$

**Lean declaration (line 52)**

```lean
noncomputable def mixedValue x := θ _ ∘L P.sourceTerm T x
```

## `CompleteSplitting.lagrangian`

> For a complete splitting P of S, the Lagrangian kE^p spanned by the columns of its matrix k.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 55)**

```lean
def CompleteSplitting.lagrangian : Lagrangian S :=
  ⟨colSpan P.k, by simpa [iff_def, forall_and, eq_zero P.i] using exists_decomp_of_orth P⟩
```

## `Lagrangian.eq_of_le`

**Lemma**

For any parameter of type $\mathord{\text{Lagrangian}}\left(S\right)$ $L$, $L'$, if $\mathord{\text{L.1}}$ is less than or equal to $L'$, then $L$ equals $L'$.

$$
\begin{gathered}
\forall\, L, L' : \mathord{\text{Lagrangian}}\left(S\right), \\
\mathord{\text{L.1}} \le L'\;\Longrightarrow \\
L = L'
\end{gathered}
$$

**Lean declaration (line 59)**

```lean
lemma Lagrangian.eq_of_le {L L' : Lagrangian S} : L.1 ≤ L' → L =
  L'
```

## `Lagrangian.completeSplitting`

> For a Lagrangian L of S, a chosen rank r and splitting S = lE^r ⊕ kE^r into dual isotropic
> frames l, k such that kE^r = L.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 64)**

```lean
noncomputable def Lagrangian.completeSplitting :
  {P : Σ r, CompleteSplitting S (Fin r) // P.2.lagrangian = L} := Nonempty.some (by
  have ⟨k, i, h⟩ := exists_basis_matrix L.1
  have o {y} := h ▸ L.2 y; simp at o
  obtain ⟨_ | _, _, V, P, rfl⟩ := S.exists_splitting i (ext_col (o.1 ⟨_, k.mulVec_single_one ·⟩))
  use ⟨_, by use P.k, P.l, 0 <;> simp [P.card_eq]⟩, eq_of_le h.le
  simpa [IsUnit.ne_zero] using congr(P.iᴴ *
    S.J * $((exists_mul_eq_of_col_mem_range (o.2 congr(col $P.gram_ki ·))).choose_spec.symm)))
```

## `Lagrangian.zeroTerm`

> The zero term ev_L along a Lagrangian L: the value at 0 in the Schrödinger model of a chosen
> complete splitting with kE^r = L.

**Definition**

define $\mathord{\text{Lagrangian.zeroTerm}}$ as $\mathord{\text{mixedValue}}\left(T, \mathord{\text{L.completeSplitting.1.2}}, 0\right)$.

$$
\mathord{\text{Lagrangian.zeroTerm}} = \mathord{\text{mixedValue}}\left(T, \mathord{\text{L.completeSplitting.1.2}}, 0\right)
$$

**Lean declaration (line 75)**

```lean
noncomputable def Lagrangian.zeroTerm := mixedValue T L.completeSplitting.1.2 0
```

## `zeroTerm_lagrangian_eq_theta`

> For every complete splitting S = lE^p ⊕ kE^p and datum f on Hom(S,T), the zero term of f
> along the Lagrangian kE^p is f[0] in the Schrödinger model of this splitting: the zero term
> does not depend on the chosen splitting.

**Lemma**

For any parameter $f$, $\mathord{\text{P.lagrangian.zeroTerm}}\left(T, f\right)$ equals $\theta\left(\mathord{\text{\_}}, \mathord{\text{P.homSource}}\left(T\right).\mathord{\text{zeroTerm}}\left(f\right)\right)$.

$$
\begin{gathered}
\forall\, f, \\
\mathord{\text{P.lagrangian.zeroTerm}}\left(T, f\right) = \theta\left(\mathord{\text{\_}}, \mathord{\text{P.homSource}}\left(T\right).\mathord{\text{zeroTerm}}\left(f\right)\right)
\end{gathered}
$$

**Lean declaration (line 80)**

```lean
lemma zeroTerm_lagrangian_eq_theta f : P.lagrangian.zeroTerm T f = θ _ ((P.homSource T).zeroTerm
  f)
```

## `isometrySplitting`

> For a rational isometry γ of S, the splitting of S with no hyperbolic planes whose
> complement is S itself, mapped in by γ.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 86)**

```lean
def isometrySplitting : S.Splitting S Empty := by use 0, 0, γ <;> simp [↓← mem_U]
```

## `zeroTerm_isometrySplitting`

**Lemma**

For any parameter $f$, $\mathord{\text{isometrySplitting}}\left(\gamma\right).\mathord{\text{homSource}}\left(T\right).\mathord{\text{zeroTerm}}\left(f\right)$ equals $\mathord{\text{splitWeil}}\left(S, T, \left(\mathord{\text{S.ratEmbed}}\left(\gamma^{-1}\right), 1\right), f\right)$.

$$
\begin{gathered}
\forall\, f, \\
\mathord{\text{isometrySplitting}}\left(\gamma\right).\mathord{\text{homSource}}\left(T\right).\mathord{\text{zeroTerm}}\left(f\right) = \mathord{\text{splitWeil}}\left(S, T, \left(\mathord{\text{S.ratEmbed}}\left(\gamma^{-1}\right), 1\right), f\right)
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
lemma zeroTerm_isometrySplitting f : ((isometrySplitting γ).homSource T).zeroTerm f = splitWeil S T
  (S.ratEmbed γ⁻¹, 1) f
```

## `exists_isometry_orthogonal`

**Lemma**

For any parameter of type $\mathord{\text{HasLeftInv}}\left(A\right)$ $l$, assuming $\mathord{\text{Aᴴ}} \cdot \mathord{\text{S.J}} \cdot A$ equals $0$ (denoted by $h$), There exists parameter of type $U\left(\mathord{\text{S.J}}\right)$ $\gamma$ such that $\mathord{\text{Aᴴ}} \cdot \mathord{\text{S.J}} \cdot \left(\mathord{\text{γ.1.1}} \cdot \mathord{\text{P.k}}\right)$ equals $0$.

$$
\begin{gathered}
\forall\, l : \mathord{\text{HasLeftInv}}\left(A\right),\; h : \mathord{\text{Aᴴ}} \cdot \mathord{\text{S.J}} \cdot A = 0, \\
\exists\, \gamma : U\left(\mathord{\text{S.J}}\right),\quad \mathord{\text{Aᴴ}} \cdot \mathord{\text{S.J}} \cdot \left(\mathord{\text{γ.1.1}} \cdot \mathord{\text{P.k}}\right) = 0
\end{gathered}
$$

**Lean declaration (line 92)**

```lean
lemma exists_isometry_orthogonal (l : HasLeftInv A) (h : Aᴴ * S.J * A = 0) : ∃ γ : U S.J,
  Aᴴ * S.J * (γ.1.1 * P.k) = 0
```

## `exists_lagrangian_equiv_containing`

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 98)**

```lean
lemma exists_lagrangian_equiv_containing : ∃ σ : _ ≃ {L : Lagrangian S // colSpan D₁.k ≤ L}, ∀ L f,
  Lagrangian.zeroTerm T (σ L) f = Lagrangian.zeroTerm T L ((D₁.homSource T).zeroTerm f) := by
  use ⟨(⟨CompleteSplitting.lagrangian <| D₁.comp ·.completeSplitting.1.2, ?_⟩), fun L ↦
    ⟨.comap D₁.i.mulVecLin L, fun _ ↦ by
    erw [L.1.2, iff_comm]; constructor <;> intro h x hx
    obtain ⟨a, w, rfl⟩ :=
      exists_decomp_of_orth _ x (forall_colSpan_dot_eq_zero_iff.1 ((L.1.2 x).1 hx · <| L.2 ·))
    erw [add_mem_cancel_left (L.2 ⟨_, rfl⟩)] at hx
    all_goals simp [← h _ hx]⟩, ((Lagrangian.eq_of_le ?_).symm.trans ·.completeSplitting.2), fun L ↦
    Subtype.ext (Lagrangian.eq_of_le ?_)⟩, fun _ _ ↦ (zeroTerm_lagrangian_eq_theta ..).trans
    (by simp [Lagrangian.zeroTerm, mixedValue, ↓zeroTerm_homSource_comp]) <;> rintro _ ⟨x, rfl⟩
  exacts [⟨x ⊕ᵥ 0, by simp⟩, ⟨0 ⊕ᵥ x, by simp⟩,
    by simpa using add_mem (L.2 ⟨_, rfl⟩) ((Lagrangian.completeSplitting _).2.le ⟨x ∘ .inr, rfl⟩ :)]
```

## `mixedValue_splitWeil`

**Lemma**

For any parameter $h$, $x$, $f$, $\mathord{\text{mixedValue}}\left(T, P, x, \mathord{\text{splitWeil}}\left(S, T, \left(1, h\right), f\right)\right)$ equals $\mathord{\text{mixedValue}}\left(T, P, h^{-1}.\mathord{\text{mat}} \cdot x, f\right)$.

$$
\begin{gathered}
\forall\, h, x, f, \\
\mathord{\text{mixedValue}}\left(T, P, x, \mathord{\text{splitWeil}}\left(S, T, \left(1, h\right), f\right)\right) = \mathord{\text{mixedValue}}\left(T, P, h^{-1}.\mathord{\text{mat}} \cdot x, f\right)
\end{gathered}
$$

**Lean declaration (line 112)**

```lean
lemma mixedValue_splitWeil h x f : mixedValue T P x (splitWeil S T (1, h) f) =
  mixedValue T P (h⁻¹.mat * x) f
```

## `normalisedTorus`

> For x ∈ ℕ^p, the operator 2^{−f·rk T·∑x_i} ω(levi(diag 2^{x_i})), with 2 the archimedean
> idele and f the number of infinite places.

**Definition**

Given parameter of type $p \to \mathbb{N}$ $x$, define $\mathord{\text{normalisedTorus}}\left(x\right)$ as $\left(\left(\left(2^{\mathord{\text{numInfPlaces}}\left(E\right)}\right)^{\sum_{i} x\left(i\right)}\right)^{\mathord{\text{card}}\left(m\right)} : \mathbb{C}\right)^{-1} \cdot \mathord{\text{splitWeil}}\left(S, T, \left(\mathord{\text{P.levi}}\left(\left(\mathord{\text{dyadicDiag}}\left(\left(x\left(\mathord{\cdot}\right)\right)\right), 1\right)\right), 1\right)\right)$.

$$
\mathord{\text{normalisedTorus}}\left(x\right) = \left(\left(\left(2^{\mathord{\text{numInfPlaces}}\left(E\right)}\right)^{\sum_{i} x\left(i\right)}\right)^{\mathord{\text{card}}\left(m\right)} : \mathbb{C}\right)^{-1} \cdot \mathord{\text{splitWeil}}\left(S, T, \left(\mathord{\text{P.levi}}\left(\left(\mathord{\text{dyadicDiag}}\left(\left(x\left(\mathord{\cdot}\right)\right)\right), 1\right)\right), 1\right)\right)
$$

**Lean declaration (line 118)**

```lean
noncomputable def normalisedTorus (x : p → ℕ) := (((2 ^ numInfPlaces E) ^ ∑ i,
  x i) ^ card m : ℂ)⁻¹ • splitWeil S T (P.levi (dyadicDiag (x ·), 1), 1)
```

## `normalisedTorus_zero`

**Lemma**

$\mathord{\text{normalisedTorus}}\left(T, P, 0\right)$ equals $1$.

$$
\mathord{\text{normalisedTorus}}\left(T, P, 0\right) = 1
$$

**Lean declaration (line 121)**

```lean
@[simp] lemma normalisedTorus_zero : normalisedTorus T P 0 = 1
```

## `theta_normalisedTorus_le`

> If rk T > 2p, there is a measurable N ≥ 0 with finite integral over [U(T)] such that |θ(ω(1,h)
> A_x f)| ≤ N(h)‖f‖ for all h, f and x ∈ ℕ^p, where A_x = `normalisedTorus` T P x.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 126)**

```lean
lemma theta_normalisedTorus_le (hm : 2 * card p < card m) : ∃ N, Measurable N ∧ ∫⁻ h,
  N h ∂T.quotMeasure ≠ ⊤ ∧ ∀ h x f, ‖θ _
  (splitWeil S T (1, h) (normalisedTorus T P x f))‖ₑ ≤ N h * ‖f‖ₑ := by
  choose B k M hM using (P.homSource T).exists_tsum_mixedTerm_le
  have hB := (k.prod (isCompact_closedBall_prod_integral (E := E)).matrix).image_auto (fun (a,
    (c : Matrix p p (𝔸 E))) ↦ vecToMat a * c) (by fun_prop [vecToMat])
  refine ⟨_, .mul_const ?N (‖θ ((stdSpace E Empty).hom T)‖ₑ * M), MeasureTheory.lintegral_mul_const
    _ ?N ▸ mul_ne_top (T.lintegral_encard_ne_top hB (by lia)) coe_ne_top, fun h x f ↦ ?_⟩
  use .comp .of_discrete (measurable_encard.comp (measurable_pi_iff.2 fun _ ↦
    hB.isClosed.preimage_of_continuous (f := fun x ↦ _ * (G.mat x⁻¹ * _) * _).measurableSet.mem))
  grw [← (P.hasSum_theta_sourceTerm ..).tsum_eq, enorm_tsum_le_tsum_enorm, mul_left_comm, mul_assoc,
    ← Set.encard_mono ?_, ← hM (.mk' (fun ξ ↦ matToVec ((T.toRatCoords h).1⁻¹.1 * ξ.map toAdele *
    (dyadicDiag (E := E) (x ·)).1)) (by open MatMul in simp [Matrix.map_add])),
    ← ENNReal.tsum_mul_left, ← (θ _).le_opENorm]; gcongr; erw [mixedValue_splitWeil]
  simpa [← sourceTerm_eq_mixedTerm, normalisedTorus, P.card_eq, ← ofReal_norm, field, toRatCoords,
    G.mat] using! congr(‖$(P.sourceTerm_levi T 1 1 (dyadicDiag (x ·)) 1 1 ..) 0‖).le
  use fun ξ k ↦ ⟨(_, _), ⟨k, dyadicDiag_inv_mem x⟩, by simp⟩
```

## `norm_zeroTerm_parabolic_mul`

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 150)**

```lean
lemma norm_zeroTerm_parabolic_mul {E n m p} [Field E] [CMType E] [WeilData E] [Fintype n]
  [Fintype m] [Fintype p] {s t} {S : Space E n s} {T : Space E m t} {P : CompleteSplitting S p} {g}
  {a : GL p _} (hk : P.ActsOnFrame g a.1) g' f : ‖P.lagrangian.zeroTerm T (splitWeil S T (g * g', 1)
  f)‖ = √(ideleAbs a.det) ^ card m * ‖P.lagrangian.zeroTerm T (splitWeil S T (g', 1) f)‖ := by
  rw [← Prod.mk_one_mul_mk_one, ← rep_apply_apply]
  simp [zeroTerm_lagrangian_eq_theta, splitWeil, P.card_eq, -one_mul,
    homSource_zeroTerm_pairWeil (g₀ := 1) (hk := hk)]
```

## `norm_zeroTerm_vacElem_pos`

**Lemma**

For any parameter $g$, $0$ is less than $\left\lVert \mathord{\text{P.lagrangian.zeroTerm}}\left(T, \mathord{\text{splitWeil}}\left(S, T, \left(g, 1\right), \mathord{\text{vacElem}}\left(\mathord{\text{\_}}\right)\right)\right) \right\rVert$.

$$
\begin{gathered}
\forall\, g, \\
0 < \left\lVert \mathord{\text{P.lagrangian.zeroTerm}}\left(T, \mathord{\text{splitWeil}}\left(S, T, \left(g, 1\right), \mathord{\text{vacElem}}\left(\mathord{\text{\_}}\right)\right)\right) \right\rVert
\end{gathered}
$$

**Lean declaration (line 158)**

```lean
lemma norm_zeroTerm_vacElem_pos g : 0 < ‖P.lagrangian.zeroTerm T
  (splitWeil S T (g, 1) (vacElem _))‖
```

## `exists_zeroTerm_normalisedTorus_le`

> P, P′ split S completely with frames k, k′; Zk′=1; K compact. For some R: if g∈K, x,u∈ℕ^p,
> Zgk·diag(2^x) = Zgk·diag(2^u) (2 archimedean), the P′-value at 0 of ω(g,1)(`normalisedTorus` T P x
> f) has modulus ≤ R‖f‖·2^{d(∑u−∑x)rk T}, d the number of infinite places.

**Lemma**

For any parameter of type $\mathord{\text{CompleteSplitting}}\left(S, r\right)$ $P'$, parameter $K$, parameter of type $\mathord{\text{Matrix}}\left(r, n, \mathord{\text{𝔸}}\left(E\right)\right)$ $Z$, parameter of type $\mathord{\text{IsCompact}}\left(K\right)$ $\mathord{\text{hK}}$, assuming $Z \cdot \mathord{\text{P'.kAdelic}}$ equals $1$ (denoted by $h$), There exists parameter of type $\mathord{\text{NNReal}}$ $R$ such that For any parameter $g$, if $g$ belongs to $K$, then For any parameter of type $p \to \mathbb{N}$ $x$, $u$, if $Z \cdot \mathord{\text{g.mat}} \cdot \mathord{\text{P.kAdelic}} \cdot \left(\mathord{\text{dyadicDiag}}\left(\left(x\left(\mathord{\cdot}\right)\right)\right)\right).1$ equals $Z \cdot \mathord{\text{g.mat}} \cdot \mathord{\text{P.kAdelic}} \cdot \left(\mathord{\text{dyadicDiag}}\left(\left(u\left(\mathord{\cdot}\right)\right)\right)\right).1$, then For any parameter $f$, $\left\lVert \mathord{\text{P'.lagrangian.zeroTerm}}\left(T, \mathord{\text{splitWeil}}\left(S, T, \left(g, 1\right), \mathord{\text{normalisedTorus}}\left(T, P, x, f\right)\right)\right) \right\rVert$ is less than or equal to $R \cdot \left\lVert f \right\rVert \cdot \left(\left(2^{\mathord{\text{numInfPlaces}}\left(E\right)}\right)^{\left(\sum_{i} u\left(i\right) - \sum_{i} x\left(i\right) : \mathbb{Z}\right)}\right)^{\mathord{\text{card}}\left(m\right)}$.

$$
\begin{gathered}
\forall\, P' : \mathord{\text{CompleteSplitting}}\left(S, r\right),\; K,\; Z : \mathord{\text{Matrix}}\left(r, n, \mathord{\text{𝔸}}\left(E\right)\right),\; h : Z \cdot \mathord{\text{P'.kAdelic}} = 1,\; \mathord{\text{hK}} : \mathord{\text{IsCompact}}\left(K\right), \\
\exists\, R : \mathord{\text{NNReal}},\quad \forall\, g,\quad g \in K \Longrightarrow \left(\forall\, x, u : p \to \mathbb{N},\quad Z \cdot \mathord{\text{g.mat}} \cdot \mathord{\text{P.kAdelic}} \cdot \left(\mathord{\text{dyadicDiag}}\left(\left(x\left(\mathord{\cdot}\right)\right)\right)\right).1 = Z \cdot \mathord{\text{g.mat}} \cdot \mathord{\text{P.kAdelic}} \cdot \left(\mathord{\text{dyadicDiag}}\left(\left(u\left(\mathord{\cdot}\right)\right)\right)\right).1 \Longrightarrow \left(\forall\, f,\quad \left\lVert \mathord{\text{P'.lagrangian.zeroTerm}}\left(T, \mathord{\text{splitWeil}}\left(S, T, \left(g, 1\right), \mathord{\text{normalisedTorus}}\left(T, P, x, f\right)\right)\right) \right\rVert \le R \cdot \left\lVert f \right\rVert \cdot \left(\left(2^{\mathord{\text{numInfPlaces}}\left(E\right)}\right)^{\left(\sum_{i} u\left(i\right) - \sum_{i} x\left(i\right) : \mathbb{Z}\right)}\right)^{\mathord{\text{card}}\left(m\right)}\right)\right)
\end{gathered}
$$

**Lean declaration (line 174)**

```lean
lemma exists_zeroTerm_normalisedTorus_le (P' : CompleteSplitting S r) {K} (Z : Matrix r n (𝔸 E))
  (h : Z * P'.kAdelic = 1) (hK : IsCompact K) : ∃ R : NNReal, ∀ g ∈ K, ∀ x u : p → ℕ,
  Z * g.mat * P.kAdelic * (dyadicDiag (x ·)).1 = Z * g.mat * P.kAdelic * (dyadicDiag (u ·)).1 →
  ∀ f, ‖P'.lagrangian.zeroTerm T (splitWeil S T (g, 1) (normalisedTorus T P x f))‖ ≤ R * ‖f‖ *
  ((2 ^ numInfPlaces E) ^ (∑ i, u i - ∑ i, x i : ℤ)) ^ card m
```

## Lean context

```lean
open ContinuousLinearMap ENNReal Filling Fintype Matrix Real Space Subsingleton Splitting

attribute [-simp] map_zero

variable {E n m n₁ r : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype m] [Fintype n₁]
  [Fintype r] {s t s₁} {S : Space E n s} {S₁ : Space E n₁ s₁} (T : Space E m t) {p : Type}
  [Fintype p] (D₁ : S.Splitting S₁ r) {A : Matrix n r E} (S' : Space E n s) (T' : Space E m t)

variable (P : CompleteSplitting S p) (L : Lagrangian S) (γ : U S.J)

section

attribute [local simp] Splitting.comp splitWeil star_mulVec_dotProduct

attribute [simp] sourceTerm_zero ideleAbs_det_dyadicDiag_natCast sqrt_sq_eq_abs abs_of_nonneg

attribute [local simp ←] ext_iff Matrix.mul_assoc

omit [WeilData E] in

omit [WeilData E] in

end

seal CStarMatrix

attribute [local simp ←] ext_iff Matrix.mul_assoc map_mul
```
