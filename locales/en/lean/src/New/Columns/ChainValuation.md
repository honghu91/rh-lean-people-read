# Mathematical notes on `ChainValuation.lean`

Source file `src/New/Columns/ChainValuation.lean`

Declarations identified: 33.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> Also holds known results stated on this proof's data: Integral group-ring elements interpolating
> twisted Hecke L-values, with norm relations (known result; see New.Selmer.ValueFamilies).
> 
> Part of: Short columns span; size of all conjugates of the chain (see New.Columns.LocalStatement).
> 
> This file: Determinant theta class sum: twist-free expansion and norm relation on adding a place.
> Short integral algebraic forms span; ramified columns have nearly full dimension. Record of a good
> finite datum: support, integrality, invariance, shape at N. The chain as a sum over classes;
> good data are standard at p. Valuation gains of single lifts add along the chain with modified
> data.

## `detKernel`

> The function h ↦ θ_{α,α}[Ψ, ∏_τ det^{c_τ}](1,h) of finite adelic h, for the pair (I_n, I_n)
> and a function Ψ on matrices modulo 𝔪.

**Definition**

Given parameter $\Psi$, define $\mathord{\text{detKernel}}\left(\Psi\right)$ as $\left(\mathord{\text{modKernelI}}\left(\mathord{\text{stdSpace}}\left(E, n\right), \alpha, \alpha, \mathord{\text{𝔪}}, \Psi, \prod_{\tau} \mathord{\text{letterMinor}}\left(\tau, \mathord{\text{id}}, \mathord{\text{id}}\right)^{c\left(\tau\right)}, 1, \mathord{\cdot}\right)\right)$.

$$
\mathord{\text{detKernel}}\left(\Psi\right) = \left(\mathord{\text{modKernelI}}\left(\mathord{\text{stdSpace}}\left(E, n\right), \alpha, \alpha, \mathord{\text{𝔪}}, \Psi, \prod_{\tau} \mathord{\text{letterMinor}}\left(\tau, \mathord{\text{id}}, \mathord{\text{id}}\right)^{c\left(\tau\right)}, 1, \mathord{\cdot}\right)\right)
$$

**Lean declaration (line 24)**

```lean
noncomputable def detKernel Ψ :=
  (modKernelI (stdSpace E n) α α 𝔪 Ψ (∏ τ, letterMinor τ id id ^ c τ) 1 ·)
```

## `detPeriod`

> The class sum at level K₀ of `detKernel` for Ψ = χ∘det, χ the character modulo 𝔪 with
> local components ψ.

**Definition**

define $\mathord{\text{detPeriod}}$ as $\mathord{\text{stdClassSum}}\left(\mathord{\text{Kf}}\,\ldots, \left(\mathord{\text{detKernel}}\left(n, \alpha, c, \mathord{\text{𝔪}}, \left(\mathord{\text{𝔪.charOfTamePart}}\left(\psi, \mathord{\cdot}.\mathord{\text{det}}\right)\right)\right)\right)\right)$.

$$
\mathord{\text{detPeriod}} = \mathord{\text{stdClassSum}}\left(\mathord{\text{Kf}}\,\ldots, \left(\mathord{\text{detKernel}}\left(n, \alpha, c, \mathord{\text{𝔪}}, \left(\mathord{\text{𝔪.charOfTamePart}}\left(\psi, \mathord{\cdot}.\mathord{\text{det}}\right)\right)\right)\right)\right)
$$

**Lean declaration (line 29)**

```lean
noncomputable def detPeriod := stdClassSum (Kf ..) (detKernel n α c 𝔪 (𝔪.charOfTamePart ψ ·.det))
```

## `detKernel_embFin_mul`

> For a character α of weight −c, the function `detKernel` attached to α, c, 𝔪 and Ψ on the
> finite adelic points of U(I_n) is invariant under left multiplication by rational points.

**Lemma**

For any parameter $\Psi$, $\gamma$, $g$, assuming an instance of $\mathord{\text{α.HasWeight}}\left(\left(-c\left(\mathord{\cdot}\right)\right), \psi\right)$ is available, $\mathord{\text{detKernel}}\left(n, \alpha, c, \mathord{\text{𝔪}}, \Psi, \mathord{\text{stdEmbFin}}\left(\gamma\right) \cdot g\right)$ equals $\mathord{\text{detKernel}}\left(n, \alpha, c, \mathord{\text{𝔪}}, \Psi, g\right)$.

$$
\begin{gathered}
\forall\, \left[h : \mathord{\text{α.HasWeight}}\left(\left(-c\left(\mathord{\cdot}\right)\right), \psi\right)\right],\; \Psi, \gamma, g, \\
\mathord{\text{detKernel}}\left(n, \alpha, c, \mathord{\text{𝔪}}, \Psi, \mathord{\text{stdEmbFin}}\left(\gamma\right) \cdot g\right) = \mathord{\text{detKernel}}\left(n, \alpha, c, \mathord{\text{𝔪}}, \Psi, g\right)
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma detKernel_embFin_mul [h : α.HasWeight (-c ·) ψ] Ψ γ g : detKernel n α c 𝔪 Ψ (stdEmbFin γ * g)
  = detKernel n α c 𝔪 Ψ g
```

## `detPeriod_eq_stdClassSum_sum`

> If α has tame part ψ trivial off 𝔪, then `detPeriod` is the class sum at level K₀ of g ↦
> Σ_y `detKernel`(1₁)(gỹ), over y in GL_n(O_E/𝔪), with ỹ the lift `liftMod` and 1₁ the
> indicator of the unit matrix.

**Lemma**

assuming an instance of $\mathord{\text{α.HasWeight}}\left(\left(-c\left(\mathord{\cdot}\right)\right), \psi\right)$ is available and For any parameter $w$, if $w$ does not belong to $\mathord{\text{𝔪.places}}$, then $\psi\left(w\right)$ equals $1$ (denoted by $\mathord{\text{hψ}}$), $\mathord{\text{detPeriod}}\left(n, \alpha, c, \mathord{\text{𝔪}}, \psi\right)$ equals $\mathord{\text{stdClassSum}}\left(\mathord{\text{Kf}}\left(E, n\right), g \mapsto \sum_{y : \mathord{\text{GL}}\left(n, \mathord{\text{𝔪.ResRing}}\right)} \mathord{\text{detKernel}}\left(n, \alpha, c, \mathord{\text{𝔪}}, \mathord{\text{Pi.single}}\left(1, 1\right), g \cdot \mathord{\text{liftMod}}\left(y\right)\right)\right)$.

$$
\begin{gathered}
\forall\, \left[h : \mathord{\text{α.HasWeight}}\left(\left(-c\left(\mathord{\cdot}\right)\right), \psi\right)\right],\; \mathord{\text{hψ}} : \forall\, w,\quad w \notin \mathord{\text{𝔪.places}} \Longrightarrow \psi\left(w\right) = 1, \\
\mathord{\text{detPeriod}}\left(n, \alpha, c, \mathord{\text{𝔪}}, \psi\right) = \mathord{\text{stdClassSum}}\left(\mathord{\text{Kf}}\left(E, n\right), g \mapsto \sum_{y : \mathord{\text{GL}}\left(n, \mathord{\text{𝔪.ResRing}}\right)} \mathord{\text{detKernel}}\left(n, \alpha, c, \mathord{\text{𝔪}}, \mathord{\text{Pi.single}}\left(1, 1\right), g \cdot \mathord{\text{liftMod}}\left(y\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
lemma detPeriod_eq_stdClassSum_sum [h : α.HasWeight (-c ·) ψ] (hψ : ∀ w ∉ 𝔪.places, ψ w = 1) :
    detPeriod n α c 𝔪 ψ = stdClassSum (Kf E n) fun g ↦ ∑ y : GL n 𝔪.ResRing,
  detKernel n α c 𝔪 (Pi.single 1 1) (g * liftMod y)
```

## `detPeriod_insert`

> Let α have weight −c and tame part ψ trivial off 𝔪, and let 𝔪' have exactly one more prime
> v. If X is the inverse of `AutChar.frobValue` α n v, then `detPeriod` for 𝔪' is ∏_{l<n}(1 −
> q_v^l X) times that for 𝔪.

**Lemma**

For any parameter of type $\mathord{\text{Modulus}}\left(E\right)$ $\mathord{\text{𝔪'}}$, parameter $v$, assuming an instance of $\mathord{\text{α.HasWeight}}\left(\left(-c\left(\mathord{\cdot}\right)\right), \psi\right)$ is available and For any parameter $w$, if $w$ does not belong to $\mathord{\text{𝔪.places}}$, then $\psi\left(w\right)$ equals $1$ (denoted by $\mathord{\text{hψ}}$) and $v$ does not belong to $\mathord{\text{𝔪.places}}$ (denoted by $\mathord{\text{hv}}$) and $\mathord{\text{𝔪'.places}}$ equals $\mathord{\text{insert}}\left(v, \mathord{\text{𝔪.places}}\right)$ (denoted by $\mathord{\text{hS}}$), $\mathord{\text{detPeriod}}\left(n, \alpha, c, \mathord{\text{𝔪'}}, \psi\right)$ equals $\mathord{\text{trivialHecke}}\left(\mathord{\text{v.q}}, \mathord{\text{card}}\left(n\right), \mathord{\text{α.frobValue}}\left(n, v\right)^{-1}\right) \cdot \mathord{\text{detPeriod}}\left(n, \alpha, c, \mathord{\text{𝔪}}, \psi\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{𝔪'}} : \mathord{\text{Modulus}}\left(E\right),\; \left[h : \mathord{\text{α.HasWeight}}\left(\left(-c\left(\mathord{\cdot}\right)\right), \psi\right)\right],\; \mathord{\text{hψ}} : \forall\, w,\quad w \notin \mathord{\text{𝔪.places}} \Longrightarrow \psi\left(w\right) = 1,\; v,\; \mathord{\text{hv}} : v \notin \mathord{\text{𝔪.places}},\; \mathord{\text{hS}} : \mathord{\text{𝔪'.places}} = \mathord{\text{insert}}\left(v, \mathord{\text{𝔪.places}}\right), \\
\mathord{\text{detPeriod}}\left(n, \alpha, c, \mathord{\text{𝔪'}}, \psi\right) = \mathord{\text{trivialHecke}}\left(\mathord{\text{v.q}}, \mathord{\text{card}}\left(n\right), \mathord{\text{α.frobValue}}\left(n, v\right)^{-1}\right) \cdot \mathord{\text{detPeriod}}\left(n, \alpha, c, \mathord{\text{𝔪}}, \psi\right)
\end{gathered}
$$

**Lean declaration (line 55)**

```lean
lemma detPeriod_insert {𝔪' : Modulus E} [h : α.HasWeight (-c ·) ψ] (hψ : ∀ w ∉ 𝔪.places, ψ w = 1) v
  (hv : v ∉ 𝔪.places) (hS : 𝔪'.places = insert v 𝔪.places) : detPeriod n α c 𝔪' ψ = trivialHecke v.q
  (card n) (α.frobValue n v)⁻¹ * detPeriod n α c 𝔪 ψ
```

## `IsShort`

> All values φ(g) are integral for Weyl's lattice at g at every p-adic embedding, and all
> their conjugates under Aut(ℂ) have squared norm at most B.

**Definition of the proposition**

For any parameter $B$, parameter of type $\mathord{\text{AlgForm}}\left(n, \kappa, e\right)$ $\varphi$, (For any parameter $p$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)$ is available and an instance of $\mathord{\text{PadicPlace}}\left(p\right)$ is available, $\mathord{\text{GaugeLe}}\left(1, 1, \varphi\right)$ holds) and (For any parameter of type $\mathbb{C} \mathbin{\text{≃+*}} \mathbb{C}$ $\sigma$, parameter $g$, $\mathord{\text{weylNormSq}}\left(\sigma \circ \mathord{\text{φ.1}}\left(g\right)\right)$ is less than or equal to $B$).

$$
\begin{gathered}
\forall\, B,\; \varphi : \mathord{\text{AlgForm}}\left(n, \kappa, e\right), \\
\left(\forall\, p,\;\left[\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)\right],\;\left[\mathord{\text{PadicPlace}}\left(p\right)\right],\quad \mathord{\text{GaugeLe}}\left(1, 1, \varphi\right)\right) \land \left(\forall\, \sigma : \mathbb{C} \mathbin{\text{≃+*}} \mathbb{C},\;g,\quad \mathord{\text{weylNormSq}}\left(\sigma \circ \mathord{\text{φ.1}}\left(g\right)\right) \le B\right)
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
def IsShort B (φ : AlgForm n κ e) := (∀ p [Fact p.Prime] [PadicPlace p], GaugeLe 1 1 φ) ∧
  ∀ (σ : ℂ ≃+* ℂ) g, weylNormSq (σ ∘ φ.1 g) ≤ B
```

## `IsShort.sub_translate`

**Lemma**

For any parameter $B$, $k$, parameter of type $\mathord{\text{AlgForm}}\left(n, \kappa, e\right)$ $\varphi$, parameter of type $\mathord{\text{IsShort}}\left(B, \varphi\right)$ $h$, assuming $k$ belongs to $\mathord{\text{Kf}}\,\ldots$ (denoted by $\mathord{\text{hk}}$), $\mathord{\text{IsShort}}\left(4 \cdot B, \varphi - \mathord{\text{algFormRep}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, k, \varphi\right)\right)$ holds.

$$
\begin{gathered}
\forall\, B, k,\; \varphi : \mathord{\text{AlgForm}}\left(n, \kappa, e\right),\; h : \mathord{\text{IsShort}}\left(B, \varphi\right),\; \mathord{\text{hk}} : k \in \mathord{\text{Kf}}\,\ldots, \\
\mathord{\text{IsShort}}\left(4 \cdot B, \varphi - \mathord{\text{algFormRep}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, k, \varphi\right)\right)
\end{gathered}
$$

**Lean declaration (line 94)**

```lean
lemma IsShort.sub_translate {B k} {φ : AlgForm n κ e} (h : IsShort B φ) (hk : k ∈ Kf ..) : IsShort
  (4 * B) (φ - algFormRep _ _ k φ)
```

## `span_isShort_eq_top`

> Let K be a level with trivial stabilisers, n ≥ 1, N ≥ 1 in the different of E, nf +
> `boxes` κ n ≤ M, (6N(fn)²)^{6M} ≤ B (f infinite places). Then B-short forms span those
> of weight (κ, e), level K.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 105)**

```lean
lemma span_isShort_eq_top [Nonempty n] (free : ∀ g, classAut stdRatPoints K g = ⊥) {N M} [NeZero N]
  (h : ↑N ∈ differentIdeal ℤ (𝓞 E)) (hM : Fintype.card n * Fintype.card (InfinitePlace E) + boxes κ
  (Fintype.card n) ≤ M) {B} (hB : (shortBasisConst E n N : ℝ) ^ (6 * M) ≤ B) :
  span ℂ {φ : levelSpace (algFormRep κ e) K | IsShort B φ.1} =
  ⊤ := top_unique fun φ _ ↦ (freeLevelEquiv _ _ 1 free).3 φ ▸ sum_mem fun c _ ↦ by
  choose Y b hZ using exists_short_basis_stdSpace (n := n) h
  let A {R} [NormedField R] (f : ℂ →+* R) := (∏ τ, ((Y (c.out ^ e τ)).map
    (weightEmbedding f τ)).det) • weylRep κ 0 ((Y c.out).map <| weightEmbedding f ·)
  use (ker_mkQ _).le ((A (.id _)).mulVecLin.range_le_ker_iff (g := mkQ _ ∘ₗ deltaForm ..).2
    (PolyRep.ext_weylEval 0 (fun y o _ ↦ (ker_mkQ _).ge (subset_span ?_))
    ((Set.Ioi_infinite 0).preimage (⟨_, Complex.isPrimitiveRoot_exp · ·.ne' |>.eq_orderOf.symm⟩)))
    (mulVec_surjective_iff_isUnit.2 (((Group.isUnit _).map _).smul _) _))
  have m {R} [NormedField R] (f : ℂ →+* R) : f ∘ (A (.id _) *ᵥ weylEval n κ y) =
    A f *ᵥ weylEval n κ (f ∘ y)
    ∧ ∀ x, ‖f _‖ ≤ 1 := ⟨by simp [funext_iff, A, Units.smul_def, f.map_det, weylRep_map, weylEval,
    mulVec_apply_eq_sum, map_eval], fun x ↦ (f.isOfFinOrder (by simpa using o x)).norm_eq_one.le⟩
  use fun p _ _ g ↦ ?_, fun σ g ↦ ?_
  grw [mul_one, weylGauge_deltaForm_le (by simp)]; erw [weylGauge, (m _).1]; simp [weylRep,
    Units.smul_def, A,
    -map_inv, norm_smul, ← mul_assoc, ← prod_mul_distrib, ← map_zpow, -coe_units_zpow]
  grw [Finset.prod_le_one₀ (by bound) fun τ ↦ ?_, norm_schur_mulVec_le .refl fun τ ↦ by
    simpa [mul_apply] using (norm_adeleExtension_le_one (weightEmbedding ιₚ τ) <| b c.out · ·)]
  simpa [pi_norm_le_iff_of_nonneg, weylEval, ← map_nablaBasis (Int.castRingHom ℂ_[p]),
    -map_nablaBasis] using! fun _ ↦ eval₂_mem (s := NormedField.valuation.integer) (by simp) (m _).2
  simpa [mul_comm, ↓RingHom.map_det, Function.comp_def, -coe_units_zpow] using!
    norm_adeleExtension_le_one (weightEmbedding ιₚ τ) (b _).det_mem
  set R := (shortBasisConst E n N : ℝ)
  have r : Fintype.card n ≤ R :=
    Nat.mono_cast (Nat.le_of_dvd Fin.pos' (by simp [sq, Dvd.dvd.mul_left]))
  have : 1 ≤ R := Nat.one_le_cast.2 Fin.pos'
  choose ρ hρ H using weylNormSq_schur_le (κ := κ) .refl (PolyRep.squarePart (PolyRep.rowPos n) _)
  grw [weylNormSq_deltaForm_le (by simp)]; erw [free, (m σ.toRingHom).1, smul_mulVec,
    weylNormSq_smul]; simp [weylRep]
  grw [schur_mulVec_weylEval_of_detExp_zero .refl (by simp), ← PolyRep.schur_squarePart_mulVec, H,
    PolyRep.weylNormSq_weylEval_permArray, ← hB, ← hM]
  simp [pow_add, ← FitsRanks.refl.sum_diagramWeight_eq_boxes, ← prod_pow_eq_pow_sum, pow_mul,
    ← prod_pow, prod_prod_type, prod_range]
  erw [← prod_const]; gcongr
  grw [norm_det_le_norm_pow, l2_opNorm_le_of_apply (by apply hZ _ (weightEmbedding σ _)), ← sq,
    r]; linear_combination
  grw (transparency := default) [(NNReal.coe_mono (single_le_sum_of_canonicallyOrdered (by
    simp))).trans (hρ _), norm_sum_le, norm_mul_le, hZ _ (weightEmbedding σ _), (m σ.toRingHom).2]
  simp [field]; bound
```

## `algFormCentralRep`

> The representation of the norm-one finite adeles, acting by translation by scalar matrices,
> on algebraic forms of weight (κ, e) on which J acts through χ.

**Definition**

Given parameter $J$, $\chi$, define $\mathord{\text{algFormCentralRep}}\left(J, \chi\right)$ as $\mathord{\text{subrepresentation}}\left(\mathord{\text{algFormRep}}\,\ldots.\mathord{\text{comp}}\left(\mathord{\text{scalarFin}}\left(n\right)\right), \mathord{\text{levelSpace}}\left(\mathord{\text{algFormRep}}\left(\kappa, e\right), J, \chi\right), \mathord{\text{\_}}, \mathord{\text{\_}} \mapsto \left(\mathord{\text{map\_mem\_levelSpace\_of\_commute}}\left(\mathord{\cdot}, \mathord{\text{\_}} \mapsto \mathord{\text{commute\_scalarFin}}\left(\mathord{\text{\_}}\right).\mathord{\text{symm.map}}\left(\mathord{\text{\_}}\right)\right)\right)\right)$.

$$
\mathord{\text{algFormCentralRep}}\left(J, \chi\right) = \mathord{\text{subrepresentation}}\left(\mathord{\text{algFormRep}}\,\ldots.\mathord{\text{comp}}\left(\mathord{\text{scalarFin}}\left(n\right)\right), \mathord{\text{levelSpace}}\left(\mathord{\text{algFormRep}}\left(\kappa, e\right), J, \chi\right), \mathord{\text{\_}}, \mathord{\text{\_}} \mapsto \left(\mathord{\text{map\_mem\_levelSpace\_of\_commute}}\left(\mathord{\cdot}, \mathord{\text{\_}} \mapsto \mathord{\text{commute\_scalarFin}}\left(\mathord{\text{\_}}\right).\mathord{\text{symm.map}}\left(\mathord{\text{\_}}\right)\right)\right)\right)
$$

**Lean declaration (line 151)**

```lean
noncomputable def algFormCentralRep {J χ} := subrepresentation ((algFormRep ..).comp (scalarFin n))
    (levelSpace (algFormRep κ e) J χ) fun _ _ ↦
  (map_mem_levelSpace_of_commute · fun _ ↦ (commute_scalarFin _).symm.map _)
```

## `not_isChosen_of_N_mem`

**Lemma**

For any parameter $w$, if $\uparrow \mathord{\text{D.N}}$ belongs to $\mathord{\text{w.1}}$, then it is not the case that $\mathord{\text{D.IsChosen}}\left(w\right)$ holds and it is not the case that $\mathord{\text{D.IsChosen}}\left(\mathord{\text{star}}\left(w\right)\right)$ holds.

$$
\begin{gathered}
\forall\, w, \\
\uparrow \mathord{\text{D.N}} \in \mathord{\text{w.1}}\;\Longrightarrow \\
\neg \mathord{\text{D.IsChosen}}\left(w\right) \land \neg \mathord{\text{D.IsChosen}}\left(\mathord{\text{star}}\left(w\right)\right)
\end{gathered}
$$

**Lean declaration (line 157)**

```lean
lemma not_isChosen_of_N_mem {w} : ↑D.N ∈ w.1 → ¬D.IsChosen w ∧ ¬D.IsChosen (star w)
```

## `mem_columnLevel`

**Lemma**

For any parameter $k$, $k$ belongs to $\mathord{\text{D.columnLevel}}\left(j\right)$ if and only if ($k$ belongs to $\mathord{\text{chosenLevel}}$ and (For any parameter $w$, if $w$ belongs to $\mathord{\text{D.piPlaces}}$, then For any parameter $b$, $v\left(\left(\mathord{\text{k.atPlace}}\left(w\right).1 - 1\right)\left(\mathord{\text{.inr}}\left(\left(\right)\right), b\right)\right)$ is less than or equal to $\mathord{\text{.exp}}\left(-1\right)$)).

$$
\begin{gathered}
\forall\, k, \\
k \in \mathord{\text{D.columnLevel}}\left(j\right) \iff k \in \mathord{\text{chosenLevel}} \land \left(\forall\, w,\quad w \in \mathord{\text{D.piPlaces}} \Longrightarrow \left(\forall\, b,\quad v\left(\left(\mathord{\text{k.atPlace}}\left(w\right).1 - 1\right)\left(\mathord{\text{.inr}}\left(\left(\right)\right), b\right)\right) \le \mathord{\text{.exp}}\left(-1\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 161)**

```lean
lemma mem_columnLevel {k} : k ∈ D.columnLevel j ↔ k ∈ chosenLevel ∧ ∀ w ∈ D.piPlaces, ∀ b,
  v (((k.atPlace w).1 - 1) (.inr ()) b) ≤ .exp
  (-1)
```

## `mem_chosenLevel_of_supportedOn`

**Lemma**

For any parameter $S$, assuming For any parameter $w$, if $w$ belongs to $S$, then $\uparrow \mathord{\text{D.N}}$ belongs to $\mathord{\text{w.1}}$ (denoted by $h$), $\mathord{\text{Kf}}\,\ldots \sqcap \mathord{\text{Gf.supportedOn}}\left(\mathord{\text{D.X}}\left(j\right), S\right)$ is less than or equal to $\mathord{\text{D.chosenLevel}}$.

$$
\begin{gathered}
\forall\, S,\; h : \forall\, w,\quad w \in S \Longrightarrow \uparrow \mathord{\text{D.N}} \in \mathord{\text{w.1}}, \\
\mathord{\text{Kf}}\,\ldots \sqcap \mathord{\text{Gf.supportedOn}}\left(\mathord{\text{D.X}}\left(j\right), S\right) \le \mathord{\text{D.chosenLevel}}
\end{gathered}
$$

**Lean declaration (line 166)**

```lean
lemma mem_chosenLevel_of_supportedOn {S} (h : ∀ w ∈ S, ↑D.N ∈ w.1) :
    Kf .. ⊓ Gf.supportedOn (D.X j) S ≤ D.chosenLevel
```

## `exists_centralGen`

> For a prime w dividing π there is an integral norm-one finite adele ν, equal to 1 at all
> places other than w and w̄, such that every i with ν_w^i ≡ 1 modulo w is divisible by N −
> 1.

**Lemma**

There exists parameter of type $\mathord{\text{unitary}}\left(\mathord{\text{\_}}\right)$ $\nu$ such that ($\mathord{\text{ν.1}}$ belongs to $\mathord{\text{Ô}}\left(\mathord{\text{\_}}\right)$ and (For any parameter $u$, if $u$ does not equal $\mathord{\text{w.1}}$ and $\mathord{\text{star}}\left(u\right)$ does not equal $w$, then $\mathord{\text{ν.1}}\left(u\right)$ equals $1$)) and (For any parameter $i$, if $v\left(\mathord{\text{ν.1}}\left(w\right)^{i} - 1\right)$ is less than $1$, then $\mathord{\text{D.N}} - 1$ divides $i$).

$$
\exists\, \nu : \mathord{\text{unitary}}\left(\mathord{\text{\_}}\right),\quad \left(\mathord{\text{ν.1}} \in \mathord{\text{Ô}}\left(\mathord{\text{\_}}\right) \land \left(\forall\, u,\quad u \ne \mathord{\text{w.1}} \Longrightarrow \mathord{\text{star}}\left(u\right) \ne w \Longrightarrow \mathord{\text{ν.1}}\left(u\right) = 1\right)\right) \land \left(\forall\, i,\quad v\left(\mathord{\text{ν.1}}\left(w\right)^{i} - 1\right) < 1 \Longrightarrow \mathord{\text{D.N}} - 1 \mid i\right)
$$

**Lean declaration (line 173)**

```lean
lemma exists_centralGen : ∃ ν : unitary _, (ν.1 ∈ Ô _ ∧ ∀ u ≠ w.1, star u ≠ w → ν.1 u = 1) ∧ ∀ i,
  v (ν.1 w ^ i - 1) < 1 → D.N - 1 ∣ i
```

## `centralGen`

> A chosen integral norm-one finite adele, equal to 1 away from w and w̄, whose w-component
> has order divisible by N − 1 (so generates the units) modulo w (`Data.exists_centralGen`).

**Definition**

define $\mathord{\text{centralGen}}$ as $\mathord{\text{D.exists\_centralGen}}\left(w\right).\mathord{\text{choose}}$.

$$
\mathord{\text{centralGen}} = \mathord{\text{D.exists\_centralGen}}\left(w\right).\mathord{\text{choose}}
$$

**Lean declaration (line 185)**

```lean
noncomputable def centralGen := (D.exists_centralGen w).choose
```

## `scalarFin_centralGen_mem`

**Lemma**

For any parameter $n$, assuming $n$ is a finite type, $\mathord{\text{scalarFin}}\left(n, \mathord{\text{D.centralGen}}\left(w\right)\right)$ belongs to $\mathord{\text{maxCompactAt}}\left(n, w\right)$.

$$
\begin{gathered}
\forall\, n,\; \left[\mathord{\text{Fintype}}\left(n\right)\right], \\
\mathord{\text{scalarFin}}\left(n, \mathord{\text{D.centralGen}}\left(w\right)\right) \in \mathord{\text{maxCompactAt}}\left(n, w\right)
\end{gathered}
$$

**Lean declaration (line 187)**

```lean
lemma scalarFin_centralGen_mem n [Fintype n] : scalarFin n (D.centralGen w) ∈ maxCompactAt n w
```

## `centralRep`

> The representation of the norm-one finite adeles U(1)(𝔸_f) on columns, by right translation
> by scalar matrices.

**Definition**

define $\mathord{\text{centralRep}}$ as $\mathord{\text{algFormCentralRep}}$ with values of type $\mathord{\text{Representation}}\left(\mathbb{C}, \mathord{\text{unitary}}\left(\mathord{\text{𝔸f}}\left(\mathord{\text{D.E}}\right)\right), \mathord{\text{D.Column}}\right)$.

$$
\mathord{\text{centralRep}} = \mathord{\text{algFormCentralRep}}
$$

**Lean declaration (line 193)**

```lean
noncomputable def centralRep : Representation ℂ (unitary (𝔸f D.E)) D.Column := algFormCentralRep
```

## `ramifyingOp`

> For a set s of primes dividing π, the operator ∏_{w∈s}(1 − z_w) on columns, z_w the
> translation by the scalar `Data.centralGen` at w.

**Definition**

Given parameter $s$, define $\mathord{\text{ramifyingOp}}\left(s\right)$ as $\mathord{\text{D.centralRep.asAlgebraHom}}\left(\prod_{w \in s} \left(1 - \mathord{\text{.of}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{D.centralGen}}\left(w\right)\right)\right)\right)$.

$$
\mathord{\text{ramifyingOp}}\left(s\right) = \mathord{\text{D.centralRep.asAlgebraHom}}\left(\prod_{w \in s} \left(1 - \mathord{\text{.of}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{D.centralGen}}\left(w\right)\right)\right)\right)
$$

**Lean declaration (line 197)**

```lean
noncomputable def ramifyingOp s :=
  D.centralRep.asAlgebraHom (∏ w ∈ s, (1 - .of _ _ (D.centralGen w)))
```

## `ramifiedColumns`

> The ramified columns: the image on columns of ∏_{w∣π}(1 − z_w), z_w the translation by the
> scalar `Data.centralGen` at w.

**Definition**

define $\mathord{\text{ramifiedColumns}}$ as $\mathord{\text{D.ramifyingOp}}\left(\mathord{\text{univ}}\right).\mathord{\text{range}}$.

$$
\mathord{\text{ramifiedColumns}} = \mathord{\text{D.ramifyingOp}}\left(\mathord{\text{univ}}\right).\mathord{\text{range}}
$$

**Lean declaration (line 202)**

```lean
noncomputable def ramifiedColumns := (D.ramifyingOp univ).range
```

## `exists_eq_sub_centralGen`

> For each prime w dividing π, every ramified column φ has the form ψ − z_wψ for some column
> ψ, where z_w acts by right translation by the scalar matrix of the central unit
> `Data.centralGen` at w.

**Lemma**

For any parameter $\varphi$, if $\varphi$ belongs to $\mathord{\text{D.ramifiedColumns}}$, then There exists parameter of type $\mathord{\text{D.Column}}$ $\psi$ such that $\mathord{\text{φ.1}}$ equals $\mathord{\text{ψ.1}} - \mathord{\text{algFormRep}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{scalarFin}}\left(\mathord{\text{\_}}, \mathord{\text{D.centralGen}}\left(w\right)\right), \psi\right)$.

$$
\begin{gathered}
\forall\, \varphi, \\
\varphi \in \mathord{\text{D.ramifiedColumns}}\;\Longrightarrow \\
\exists\, \psi : \mathord{\text{D.Column}},\quad \mathord{\text{φ.1}} = \mathord{\text{ψ.1}} - \mathord{\text{algFormRep}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{scalarFin}}\left(\mathord{\text{\_}}, \mathord{\text{D.centralGen}}\left(w\right)\right), \psi\right)
\end{gathered}
$$

**Lean declaration (line 207)**

```lean
lemma exists_eq_sub_centralGen {φ} : φ ∈ D.ramifiedColumns → ∃ ψ : D.Column, φ.1 =
  ψ.1 - algFormRep _ _ (scalarFin _ (D.centralGen w)) ψ
```

## `sum_height_mul_kappa_le`

**Lemma**

For any parameter $\tau$, $\sum_{h \in \mathord{\text{range}}\left(\mathord{\text{Fintype.card}}\left(\mathord{\text{D.X}}\left(0\right)\right)\right)} h \cdot \mathord{\text{D.κ}}\left(\tau, h\right)$ is less than or equal to $\mathord{\text{D.a}}$.

$$
\begin{gathered}
\forall\, \tau, \\
\sum_{h \in \mathord{\text{range}}\left(\mathord{\text{Fintype.card}}\left(\mathord{\text{D.X}}\left(0\right)\right)\right)} h \cdot \mathord{\text{D.κ}}\left(\tau, h\right) \le \mathord{\text{D.a}}
\end{gathered}
$$

**Lean declaration (line 211)**

```lean
lemma sum_height_mul_kappa_le τ : ∑ h ∈ range (Fintype.card (D.X 0)), h * D.κ τ h ≤ D.a
```

## `finrank_ker_one_sub_centralGen_le`

**Lemma**

$\mathord{\text{finrank}}\left(\mathbb{C}, \left(1 - \mathord{\text{D.centralRep}}\left(\mathord{\text{D.centralGen}}\left(w\right)\right)\right).\mathord{\text{ker}}\right)$ is less than or equal to $\left(\mathord{\text{D.N}} - 1 : \mathbb{R}\right)^{-1} \cdot \mathord{\text{finrank}}\left(\mathbb{C}, \mathord{\text{D.Column}}\right)$.

$$
\mathord{\text{finrank}}\left(\mathbb{C}, \left(1 - \mathord{\text{D.centralRep}}\left(\mathord{\text{D.centralGen}}\left(w\right)\right)\right).\mathord{\text{ker}}\right) \le \left(\mathord{\text{D.N}} - 1 : \mathbb{R}\right)^{-1} \cdot \mathord{\text{finrank}}\left(\mathbb{C}, \mathord{\text{D.Column}}\right)
$$

**Lean declaration (line 214)**

```lean
lemma finrank_ker_one_sub_centralGen_le : finrank ℂ (1 - D.centralRep (D.centralGen w)).ker ≤
  (D.N - 1 : ℝ)⁻¹ * finrank ℂ D.Column
```

## `ramifyingOp_finrank_comap_and_short`

> Let T = ∏_{w∈s}(1 − z_w) (`Data.ramifyingOp`), s a set of primes dividing π. For a subspace p of
> columns, dim T⁻¹p ≤ dim p + |s|·dim(columns)/(N − 1), and T makes B-short columns 4^{|s|}B-short.

**Lemma**

For any parameter $s$, $p$, $\mathord{\text{finrank}}\left(\mathbb{C}, \mathord{\text{Submodule.comap}}\left(\mathord{\text{D.ramifyingOp}}\left(s\right), p\right)\right)$ is less than or equal to $\mathord{\text{finrank}}\left(\mathbb{C}, p\right) + \#s \cdot \left(\mathord{\text{D.N}} - 1 : \mathbb{R}\right)^{-1} \cdot \mathord{\text{finrank}}\left(\mathbb{C}, \mathord{\text{D.Column}}\right)$ and (For any parameter $B$, $\varphi$, if $\mathord{\text{IsShort}}\left(B, \mathord{\text{φ.1}}\right)$ holds, then $\mathord{\text{IsShort}}\left(4^{\#s} \cdot B, \mathord{\text{D.ramifyingOp}}\left(s, \varphi\right).1\right)$ holds).

$$
\begin{gathered}
\forall\, s, p, \\
\mathord{\text{finrank}}\left(\mathbb{C}, \mathord{\text{Submodule.comap}}\left(\mathord{\text{D.ramifyingOp}}\left(s\right), p\right)\right) \le \mathord{\text{finrank}}\left(\mathbb{C}, p\right) + \#s \cdot \left(\mathord{\text{D.N}} - 1 : \mathbb{R}\right)^{-1} \cdot \mathord{\text{finrank}}\left(\mathbb{C}, \mathord{\text{D.Column}}\right) \land \left(\forall\, B, \varphi,\quad \mathord{\text{IsShort}}\left(B, \mathord{\text{φ.1}}\right) \Longrightarrow \mathord{\text{IsShort}}\left(4^{\#s} \cdot B, \mathord{\text{D.ramifyingOp}}\left(s, \varphi\right).1\right)\right)
\end{gathered}
$$

**Lean declaration (line 236)**

```lean
lemma ramifyingOp_finrank_comap_and_short s p : finrank ℂ (Submodule.comap (D.ramifyingOp s) p) ≤
  finrank ℂ p + #s * (D.N - 1 : ℝ)⁻¹ *
  finrank ℂ D.Column ∧ ∀ B φ, IsShort B φ.1 → IsShort (4 ^ #s * B) (D.ramifyingOp s φ).1
```

## `span_short_ramifiedColumns`

> The ramified columns (`Data.ramifiedColumns`) are spanned over ℂ by those that are exp(fa(log
> b)³)-short (`IsShort`): integral at every p-adic place, with all conjugates of all values of squared
> norm at most that bound.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 251)**

```lean
lemma span_short_ramifiedColumns : span ℂ {φ : D.ramifiedColumns | IsShort D.budget.exp φ.1.1} =
  ⊤ := comap_injective_of_surjective (D.ramifyingOp _).surjective_rangeRestrict (eq_top_mono
  (span_le.2 fun φ h ↦ subset_span (by simpa [card_piPlaces, mul_div_cancel₀] using!
  (D.ramifyingOp_finrank_comap_and_short univ ⊥).2 _ φ h))
  (span_isShort_eq_top D.classAut_columnLevel_eq_bot P.cycloConductor_mem_different (by grw [boxes,
  sum_height_mul_kappa_le]) (B := _ / 4 ^ D.f)
  (by simpa [le_div_iff₀', ↓card_X, n] using Real.le_exp_of_log_le D.le_of_hasLogBound)))
```

## `pairTranslates`

> The sum over y mod N at the places dividing π of v_{2i} translated by last column −y/N, tensored
> with v_{2i+1} translated by last row −conj(y/N) (`translateSum`).

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 264)**

```lean
noncomputable def pairTranslates (v : ∀ j, (homX j).finitePart) i :=
  translateSum _ _ D.piPlaces D.N _ (v (2 * i) ⊗ₜ v _)
```

## `admissibleTranslations`

> The tuples t such that, at each place w not dividing q, all entries of `piG`·t_k are integral,
> so t_k itself is integral at w unless w or w̄ divides `Data.piGBar`.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 269)**

```lean
def admissibleTranslations q := {t : D.Translations | ∀ k, t k ∈ translations _ q (star D.piGBar)}
```

## `IsGoodDatum`

> Ψ is a finite combination of tuples in `Data.admissibleTranslations` for q = N∏_{w∈Q} Nw, with
> coefficients integral away from ∏ Nw, of total size at most exp(x^60) if Q is empty, jointly
> invariant, whose chain of 2(ϱ+1) lifts equals the paired chain with data `Data.pairTranslates` of
> the projections `Space.projOnFinPart`.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 275)**

```lean
structure IsGoodDatum (ϑ : D.Twist) (Ψ) extends IsAdmissibleCoeffs
  (admissibleTranslations (ϑ.levelNorm * D.N)) ϑ.levelNorm 1 (ϑ.Q = ∅) (.exp (D.x ^ 60)) Ψ where
  joint_invariant : IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support (Ψ · • .id) translateDatum
  chain_at_N φ : chainComb ϑ Ψ translateDatum _ φ = Ψ.sum fun x ↦ (· • chain₂ (D.liftKernel ϑ)
    (D.pairTranslates (projOnFinPart _ D.piPlaces <| D.translateDatum x ·)) (D.ϱ + 1) φ)
```

## `notMem_piPlaces_of_ne`

**Lemma**

For any parameter $w$, assuming $j$ does not equal $\mathord{\text{D'.N}}$ (denoted by $\mathord{\text{hp}}$) and $\uparrow j$ belongs to $\mathord{\text{w.1}}$ (denoted by $\mathord{\text{hw}}$), $\uparrow \mathord{\text{D'.N}}$ does not belong to $\mathord{\text{w.1}}$ and $\mathord{\text{star}}\left(w\right)$ does not belong to $\mathord{\text{D'.piPlaces}}$.

$$
\begin{gathered}
\forall\, \mathord{\text{hp}} : j \ne \mathord{\text{D'.N}},\; w,\; \mathord{\text{hw}} : \uparrow j \in \mathord{\text{w.1}}, \\
\uparrow \mathord{\text{D'.N}} \notin \mathord{\text{w.1}} \land \mathord{\text{star}}\left(w\right) \notin \mathord{\text{D'.piPlaces}}
\end{gathered}
$$

**Lean declaration (line 281)**

```lean
lemma notMem_piPlaces_of_ne (hp : j ≠ D'.N) {w} (hw : ↑j ∈ w.1) : ↑D'.N ∉ w.1 ∧
  star w ∉ D'.piPlaces
```

## `mem_integralAfter`

> Let x be a tuple of translations admissible away from q, and δ an integer of K. Then δx_j is
> integral on any set S of places w prime to q where δ = `Data.piG` or the conjugate of w is not
> chosen.

**Lemma**

For any parameter $q$, $x$, $j$, $\delta$, $S$, assuming $x$ belongs to $\mathord{\text{admissibleTranslations}}\left(q\right)$ (denoted by $\mathord{\text{hx}}$) and For any parameter $w$, if $S\left(w\right)$ holds, then $\uparrow q$ does not belong to $\mathord{\text{w.1}}$ and ($\delta$ equals $\mathord{\text{D'.piG}}$ or it is not the case that $\mathord{\text{D'.IsChosen}}\left(\mathord{\text{star}}\left(w\right)\right)$ holds) (denoted by $h$), $x\left(j\right)$ belongs to $\mathord{\text{Parameters.integralAfter}}\left(\delta, S\right)$.

$$
\begin{gathered}
\forall\, q, x, j, \delta, S,\; \mathord{\text{hx}} : x \in \mathord{\text{admissibleTranslations}}\left(q\right),\; h : \forall\, w,\quad S\left(w\right) \Longrightarrow \uparrow q \notin \mathord{\text{w.1}} \land \left(\delta = \mathord{\text{D'.piG}} \lor \neg \mathord{\text{D'.IsChosen}}\left(\mathord{\text{star}}\left(w\right)\right)\right), \\
x\left(j\right) \in \mathord{\text{Parameters.integralAfter}}\left(\delta, S\right)
\end{gathered}
$$

**Lean declaration (line 288)**

```lean
lemma mem_integralAfter {q x j δ S} (hx : x ∈ admissibleTranslations q) (h : ∀ w, S w → ↑q ∉ w.1 ∧
  (δ = D'.piG ∨ ¬D'.IsChosen
  (star w))) : x j ∈ Parameters.integralAfter δ S
```

## `projOn_translateDatum`

**Lemma**

For any parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, parameter $x$, $j$, $S$, assuming $x\left(j\right)$ belongs to $\mathord{\text{Parameters.integralAfter}}\left(1, \left(\mathord{\cdot} \in \mathord{\text{Set.conjClosure}}\left(S\right)\right)\right)$ (denoted by $h$), $\mathord{\text{projOn}}\left(\mathord{\text{\_}}, S, \mathord{\text{translateDatum}}\left(x, j\right).1\right)$ equals $\mathord{\text{D.translateDatum}}\left(x, j\right).1$.

$$
\begin{gathered}
\forall\, D : \mathord{\text{Data}}\left(P\right),\; x, j, S,\; h : x\left(j\right) \in \mathord{\text{Parameters.integralAfter}}\left(1, \left(\mathord{\cdot} \in \mathord{\text{Set.conjClosure}}\left(S\right)\right)\right), \\
\mathord{\text{projOn}}\left(\mathord{\text{\_}}, S, \mathord{\text{translateDatum}}\left(x, j\right).1\right) = \mathord{\text{D.translateDatum}}\left(x, j\right).1
\end{gathered}
$$

**Lean declaration (line 294)**

```lean
lemma projOn_translateDatum (D : Data P) {x j S} (h :
  x j ∈ Parameters.integralAfter 1 (· ∈ Set.conjClosure S)) : projOn _ S (translateDatum x
  j).1 = (D.translateDatum x j).1
```

## `exists_chain_eq_sum`

> The chain is a plain sum. Let ∑Ψ(x)⊗Φ_x be jointly invariant, each kernel multiply sizes N_j
> by at most r_j ≥ 0, N_0(φ) ≤ B. Then ∑Ψ(x)·chain(Φ_x)φ(g) = ∑_i∑_x Ψ(x)β_i(⊗Φ_x), β_i
> linear, one per tuple of classes, N_m(β_i(⊗Φ_x)) ≤ B∏r_j.

**Lemma**

For any parameter $\Phi$, parameter of type $\mathord{\text{IsJointlyInvariant}}\left(\mathord{\text{D.liftKernel}}\left(\mathord{\text{ϑ}}\right), \mathord{\text{D.m}}, \mathord{\text{Ψ.support}}, \left(\Psi\left(\mathord{\cdot}\right) \cdot \mathord{\text{.id}}\right), \Phi\right)$ $H$, parameter of type $\forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}} \Longrightarrow \mathord{\text{\_}} \Longrightarrow \mathbb{R}$ $N$, parameter $r$, parameter of type $\mathord{\text{D.Column}}$ $\varphi$, parameter $B$, parameter $g$, assuming For any parameter $j$, $0$ is less than or equal to $r\left(j\right)$ (denoted by $\mathord{\text{hr}}$) and For any parameter $x$, if $x$ belongs to $\mathord{\text{Ψ.support}}$, then For any parameter $j$, if $j$ is less than $\mathord{\text{D.m}}$, then For any parameter $g$, $h$, $v$, $N\left(\mathord{\text{\_}}, h, \mathord{\text{D.liftKernel}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{jetMatrix}}\left(\mathord{\text{D.liftKernel}}\left(\mathord{\text{ϑ}}, j\right).\omega\left(\left(g, h\right), \Phi\left(x, j\right)\right), v\right)\right)$ is less than or equal to $r\left(j\right) \cdot N\left(j, g, v\right)$ (denoted by $\mathord{\text{hs}}$) and For any parameter $g$, $N\left(0, g, \mathord{\text{φ.1.1}}\left(g\right)\right)$ is less than or equal to $B$ (denoted by $\mathord{\text{hB}}$), There exists parameter of type $\mathord{\text{Fin}}\left(\prod_{j \in \mathord{\text{range}}\left(\mathord{\text{D.m}}\right)} \mathord{\text{.card}}\left(\mathord{\text{StdClasses}}\left(\mathord{\text{D.columnLevel}}\left(j\right)\right)\right)\right) \to \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{\_}}$ $\beta$ such that (For any parameter $i$, For any parameter $x$, if $x$ belongs to $\mathord{\text{Ψ.support}}$, then $N\left(\mathord{\text{\_}}, g, \beta\left(i, \mathord{\text{TensorChain.pure}}\left(\Phi\left(x\right), \mathord{\text{\_}}\right)\right)\right)$ is less than or equal to $\mathord{\text{range}}\left(\mathord{\text{D.m}}\right).\mathord{\text{prod}}\left(r\right) \cdot B$) and $\sum_{i} \sum_{x \in \mathord{\text{Ψ.support}}} \Psi\left(x\right) \cdot \beta\left(i, \mathord{\text{TensorChain.pure}}\left(\Phi\left(x\right), \mathord{\text{D.m}}\right)\right)$ equals $\mathord{\text{chainComb}}\left(\mathord{\text{ϑ}}, \Psi, \Phi, \mathord{\text{D.m}}, \varphi\right).1\left(g\right)$.

$$
\begin{gathered}
\forall\, \Phi,\; H : \mathord{\text{IsJointlyInvariant}}\left(\mathord{\text{D.liftKernel}}\left(\mathord{\text{ϑ}}\right), \mathord{\text{D.m}}, \mathord{\text{Ψ.support}}, \left(\Psi\left(\mathord{\cdot}\right) \cdot \mathord{\text{.id}}\right), \Phi\right),\; N : \forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}} \Longrightarrow \mathord{\text{\_}} \Longrightarrow \mathbb{R},\; r,\; \mathord{\text{hr}} : \forall\, j,\quad 0 \le r\left(j\right),\; \mathord{\text{hs}} : \forall\, x,\quad x \in \mathord{\text{Ψ.support}} \Longrightarrow \left(\forall\, j,\quad j < \mathord{\text{D.m}} \Longrightarrow \left(\forall\, g, h, v,\quad N\left(\mathord{\text{\_}}, h, \mathord{\text{D.liftKernel}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{jetMatrix}}\left(\mathord{\text{D.liftKernel}}\left(\mathord{\text{ϑ}}, j\right).\omega\left(\left(g, h\right), \Phi\left(x, j\right)\right), v\right)\right) \le r\left(j\right) \cdot N\left(j, g, v\right)\right)\right),\; \varphi : \mathord{\text{D.Column}},\; B,\; \mathord{\text{hB}} : \forall\, g,\quad N\left(0, g, \mathord{\text{φ.1.1}}\left(g\right)\right) \le B,\; g, \\
\exists\, \beta : \mathord{\text{Fin}}\left(\prod_{j \in \mathord{\text{range}}\left(\mathord{\text{D.m}}\right)} \mathord{\text{.card}}\left(\mathord{\text{StdClasses}}\left(\mathord{\text{D.columnLevel}}\left(j\right)\right)\right)\right) \to \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{\_}},\quad \left(\forall\, i,\quad \forall\, x,\quad x \in \mathord{\text{Ψ.support}} \Longrightarrow N\left(\mathord{\text{\_}}, g, \beta\left(i, \mathord{\text{TensorChain.pure}}\left(\Phi\left(x\right), \mathord{\text{\_}}\right)\right)\right) \le \mathord{\text{range}}\left(\mathord{\text{D.m}}\right).\mathord{\text{prod}}\left(r\right) \cdot B\right) \land \sum_{i} \sum_{x \in \mathord{\text{Ψ.support}}} \Psi\left(x\right) \cdot \beta\left(i, \mathord{\text{TensorChain.pure}}\left(\Phi\left(x\right), \mathord{\text{D.m}}\right)\right) = \mathord{\text{chainComb}}\left(\mathord{\text{ϑ}}, \Psi, \Phi, \mathord{\text{D.m}}, \varphi\right).1\left(g\right)
\end{gathered}
$$

**Lean declaration (line 302)**

```lean
lemma exists_chain_eq_sum {Φ} (H : IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support (Ψ · • .id) Φ)
  (N : ∀ _, _ → _ → ℝ) {r} (hr : ∀ j, 0 ≤ r j) (hs : ∀ x ∈ Ψ.support, ∀ j < D.m, ∀ g h v,
  N _ h ((D.liftKernel ϑ j).jetMatrix ((D.liftKernel ϑ j).ω (g, h) (Φ x j)) v) ≤ r j * N j g v) {φ :
  D.Column} {B} (hB : ∀ g, N 0 g (φ.1.1 g) ≤ B) g : ∃ β : Fin (∏ j ∈ range D.m, .card (StdClasses
  (D.columnLevel j))) → _ →ₗ[ℂ] _, (∀ i, ∀ x ∈ Ψ.support, N _ g (β i (TensorChain.pure (Φ x) _)) ≤
  (range D.m).prod r * B) ∧ ∑ i, ∑ x ∈ Ψ.support, Ψ x • β i (TensorChain.pure (Φ x) D.m) =
  (chainComb ϑ Ψ Φ D.m φ).1 g
```

## `IsGoodDatum.translateDatum_mem_standardData`

**Lemma**

For any parameter of type $\mathord{\text{IsGoodDatum}}\left(\mathord{\text{ϑ}}, \Psi\right)$ $H$, parameter of type $\mathord{\text{p.Coprime}}\left(\mathord{\text{ϑ.levelNorm}}\right)$ $\mathord{\text{hQ}}$, parameter $x$, parameter $j$, parameter $\delta$, assuming $p$ does not equal $\mathord{\text{D.N}}$ (denoted by $\mathord{\text{hp}}$) and $x$ belongs to $\mathord{\text{Ψ.support}}$ (denoted by $\mathord{\text{hx}}$) and $\delta$ equals $\mathord{\text{D.piG}}$ or it is not the case that $p$ divides $\mathord{\text{D.gProd}}$ (denoted by $h$), $\mathord{\text{translateDatum}}\left(x, j\right).1$ belongs to $\mathord{\text{Parameters.standardData}}\left(\mathord{\text{\_}}, \delta\right)$.

$$
\begin{gathered}
\forall\, H : \mathord{\text{IsGoodDatum}}\left(\mathord{\text{ϑ}}, \Psi\right),\; \mathord{\text{hQ}} : \mathord{\text{p.Coprime}}\left(\mathord{\text{ϑ.levelNorm}}\right),\; \mathord{\text{hp}} : p \ne \mathord{\text{D.N}},\; x,\; \mathord{\text{hx}} : x \in \mathord{\text{Ψ.support}},\; j,\; \delta,\; h : \delta = \mathord{\text{D.piG}} \lor \neg p \mid \mathord{\text{D.gProd}}, \\
\mathord{\text{translateDatum}}\left(x, j\right).1 \in \mathord{\text{Parameters.standardData}}\left(\mathord{\text{\_}}, \delta\right)
\end{gathered}
$$

**Lean declaration (line 314)**

```lean
lemma IsGoodDatum.translateDatum_mem_standardData (H : IsGoodDatum ϑ Ψ) (hQ : p.Coprime ϑ.levelNorm)
  (hp : p ≠ D.N) {x} (hx : x ∈ Ψ.support) j {δ} (h : δ = D.piG ∨ ¬p ∣ D.gProd) :
  (translateDatum x j).1 ∈ Parameters.standardData _ δ
```

## `IsGoodDatum.gaugeLe_chain`

> Let Ψ be good, twist primes prime to p, and t_j operators commuting with the levels on the
> data. If each modified datum multiplies gauges by at most p^{r_j} from d_j to d_{j+1}, the
> modified chain sends columns integral at d_0 to forms of gauge ≤ p^{∑r_j} at d_m.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 324)**

```lean
lemma IsGoodDatum.gaugeLe_chain (H : IsGoodDatum ϑ Ψ) (hQ : p.Coprime ϑ.levelNorm) (t : ∀ _,
  End ℂ _) (ht : ∀ᵉ (j) (x ∈ Ψ.support) (a : D.columnLevel j) (b ∈ D.columnLevel _),
  (D.liftKernel ϑ j).ω (a, b) (t j (translateDatum x j)) = t j ((D.liftKernel ϑ j).ω (a,
  b) (translateDatum x j))) (d : ∀ _, _) {r : ℕ → ℝ} (h : ∀ᵉ (x ∈ Ψ.support) (j < D.m),
  t j (translateDatum x j) ∈ (D.liftKernel ϑ j).raises (d j) (d _) (p ^ r j)) {φ : D.Column} (hφ :
  GaugeLe (d 0) 1 φ.1) : GaugeLe (d _) (p ^ ∑ j ∈ .range D.m,
  r j) (chainComb ϑ Ψ (fun x j ↦ t j (translateDatum x j)) D.m φ) := (exists_chain_eq_sum
  (by simpa +contextual [*] using H.joint_invariant · · <| · ∘ₗ TensorChain.map ..)
  (fun j g ↦ weylGauge _ (D.lastEntry j) (g * d j)) (by simp) h hφ · |>.rec fun _ b ↦ b.2 ▸ by
    repeat grw [weylGauge_sum_le]; bound; intros
    grw [weylGauge_smul, b.1, ← one_nsmul (Ψ _), nsmul_eq_mul, H.integral _ _ hQ] <;>
      simp [Real.rpow_nonneg, Real.rpow_sum_of_pos, NeZero.pos, *])
```

## `norm_star_piG_le_one`

**Lemma**

$\left\lVert \mathord{\text{ιₚ}}\left(\mathord{\text{star}}\left(\mathord{\text{D.piG}}\right)\right) \right\rVert$ is less than or equal to $1$.

$$
\left\lVert \mathord{\text{ιₚ}}\left(\mathord{\text{star}}\left(\mathord{\text{D.piG}}\right)\right) \right\rVert \le 1
$$

**Lean declaration (line 337)**

```lean
lemma norm_star_piG_le_one :
    ‖ιₚ (star D.piG)‖ ≤ 1
```

## Lean context

```lean
open Module Finset Fintype Matrix MvPolynomial NumberField Representation Space Submodule Valued

variable {E : Type} (n : Type) [Field E] [CMType E] [WeilData E] [Fintype n] (α : AutChar E) (c :
  NumberField.InfinitePlace E → ℕ) (𝔪 : Modulus E) (ψ : (w : FinPlace E) → MulChar (ResField w) ℂ)

variable {n α c 𝔪 ψ}

open Fint in

variable {E n : Type} [Field E] [CMType E] [Fintype n] {κ} {e :
  InfinitePlace E → ℤ} {P} (D : Data P) {j : ℕ} (w :
  D.piPlaces) {K} [IsLevel (E := E) (n := n) K] (ϑ)

open Norms.L2Operator in

namespace Data

variable [Fact j.Prime] {Ψ : Data.Translations (P := P) (D := D) →₀ ℂ} (D' : Data P) {D : Data P}
  {p : ℕ} [Fact p.Prime] [PadicPlace p] {ϑ : D.Twist} {Ψ : Data.Translations (P := P) (D := D) →₀ ℂ}
```
