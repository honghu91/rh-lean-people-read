# Mathematical notes on `TwistedHeckeType.lean`

Source file `src/New/Columns/TwistedHeckeType.lean`

Declarations identified: 5.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> A Frobenius-twisted Hecke operator has small elementary divisors. An integrally scaled Hecke
> operator above p, on forms at tops linked in a circle by Frobenius and conjugation, has elementary
> divisors of small mean exponent outside a small share, so using it once per theta lift to keep
> divisibility when the partner of a top is a top costs little index. Integral scalings of Hecke
> operators and, for GL(2) over Q and regular p, slopes of T_p of at most about k/(p+1) are known.
> Related work: Arsovski, Limiting measures of supersingularities, 2019; Liu–Truong–Xiao–Zhao, Slopes
> of modular forms and geometry of eigencurves, 2023; Fakhruddin–Pilloni, Hecke operators and the
> coherent cohomology of Shimura varieties, 2021.
> 
> Trading denominators at the level prime for a column operator. On columns ramified at the level
> prime N, a chain of lifts whose data have denominator N equals a scalar of controlled denominator
> times a chain with data given mod N, applied after a power of a Gauss-sum-weighted Hecke operator at
> N, so the chain loses little divisibility at N on a submodule of small index. Hecke-type operators
> passing through a theta lift, for data with ramified characters at a split prime, are known. Related
> work: Z. Liu, Test Schwartz functions at p for theta lifts of Hida families, 2025; Rallis,
> Langlands' functoriality and the Weil representation, 1982.
> 
> This file: Valuation at N of character factors and of data given modulo N. Chain with denominators N
> equals scalar times chain mod N after Gauss-sum operator. Valuation of the restricted chain at the
> level prime N on a submodule. Scaled Hecke operator on algebraic forms has elementary divisors of
> small mean exponent.

## `Data.norm_detCharAt_diagN_le`

**Lemma**

For any parameter $i$, parameter $k$, $j$, $S$, assuming $i$ is less than or equal to $2 \cdot \mathord{\text{D.m}}$ (denoted by $\mathord{\text{hi}}$), $\left\lVert \mathord{\text{ιₚ}}\left(\mathord{\text{detCharAt}}\left(\mathord{\text{D.chainChar}}\left(\mathord{\text{ϑ}}, i\right).\mathord{\text{baseChange}}, k, \mathord{\text{l.diagN}}\left(\mathord{\text{D.InitIndex}}\left(j\right), S\right)\right)\right) \right\rVert$ is less than or equal to $\mathord{\text{D.N}}^{2 \cdot \mathord{\text{D.f}} \cdot \mathord{\text{D.b}}}$.

$$
\begin{gathered}
\forall\, i,\; \mathord{\text{hi}} : i \le 2 \cdot \mathord{\text{D.m}},\; k, j, S, \\
\left\lVert \mathord{\text{ιₚ}}\left(\mathord{\text{detCharAt}}\left(\mathord{\text{D.chainChar}}\left(\mathord{\text{ϑ}}, i\right).\mathord{\text{baseChange}}, k, \mathord{\text{l.diagN}}\left(\mathord{\text{D.InitIndex}}\left(j\right), S\right)\right)\right) \right\rVert \le \mathord{\text{D.N}}^{2 \cdot \mathord{\text{D.f}} \cdot \mathord{\text{D.b}}}
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
lemma Data.norm_detCharAt_diagN_le {i} (hi : i ≤ 2 * D.m) k j S : ‖ιₚ (detCharAt
  (D.chainChar ϑ i).baseChange k (l.diagN (D.InitIndex j) S))‖ ≤ D.N ^ (2 * D.f * D.b)
```

## `Data.name_lastColDatum_mem_raises`

> For ι : ℂ → ℂ_N and j < m, cut the j-th datum of x by the indicator of integral matrices
> with last column ≡ the last basis vector at the primes `Data.nonInducedPlaces`. Its kernel
> multiplies ι-gauges by at most N^{fb}.

**Lemma**

For any parameter $x$, parameter $j$, assuming $j$ is less than $\mathord{\text{D.m}}$ (denoted by $\mathord{\text{hj}}$), $\mathord{\text{l.name}}\left(\mathord{\text{lastColDatum}}\left(\mathord{\text{lastBasisVector}}\right), \mathord{\text{translateDatum}}\left(x, j\right)\right)$ belongs to $\mathord{\text{liftKernel}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{raises}}\left(1, 1, \mathord{\text{D.N}}^{\mathord{\text{D.f}} \cdot \mathord{\text{D.b}}}\right)$.

$$
\begin{gathered}
\forall\, x,\; j,\; \mathord{\text{hj}} : j < \mathord{\text{D.m}}, \\
\mathord{\text{l.name}}\left(\mathord{\text{lastColDatum}}\left(\mathord{\text{lastBasisVector}}\right), \mathord{\text{translateDatum}}\left(x, j\right)\right) \in \mathord{\text{liftKernel}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{raises}}\left(1, 1, \mathord{\text{D.N}}^{\mathord{\text{D.f}} \cdot \mathord{\text{D.b}}}\right)
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma Data.name_lastColDatum_mem_raises x {j} (hj : j < D.m) :
  l.name (lastColDatum lastBasisVector) (translateDatum x j) ∈ (liftKernel ϑ j).raises 1 1
  (D.N ^ (D.f * D.b))
```

## `Data.chain₂_pairTranslates_eq_smul_chain`

> Some t with ‖ι t‖ ≤ N^{4fb(ϱ+1)} serves all data v_j and ramified columns φ: the chain of ϱ+1
> pairs `Data.pairTranslates` of projected v_j at φ is t times the chain with data ω(d_j,
> d_{j+1})(𝐛 ⊗ v_j) at F^{ϱ+1}φ (`IsSplitLevel.lastColDatum` of the last basis vector,
> `Data.diagPointN`, `IsSplitLevel.fourierOp`).

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 82)**

```lean
lemma Data.chain₂_pairTranslates_eq_smul_chain {P} (D : Data P) [PadicPlace _] ϑ (l :=
  D.isSplitLevel_nonInducedPlaces) : ∃ t, ‖ιₚ t‖ ≤ D.N ^
  (2 * D.m * D.f * D.b) ∧ ∀ᵉ (v : ∀ _, _) (φ ∈ D.ramifiedColumns),
  chain₂ (D.liftKernel ϑ) (D.pairTranslates (projOnFinPart _ D.piPlaces <| v ·)) (D.ϱ + 1) φ = t •
  chain (D.liftKernel ϑ) (fun j ↦ (D.liftKernel ϑ j).ω (D.diagPointN j, D.diagPointN _) <| l.name
  (lastColDatum lastBasisVector) (v j)) _ ((fourierOp (D.nonInducedRep 0) ^ (D.ϱ + 1)) φ) := by
  refine ⟨_, ?_, fun v φ a ↦ have o j f g k := eq_inv_smul_iff.2 (congr($(D.liftKernel_ω ϑ j) _ _
    ).trans (l.pairWeilFinite_name g f _ _ k (v j))).symm
    have w j a b Φ φ := by simpa using
      (D.liftKernel ϑ j).lift_equivariant a b Φ (smoothFormRep _ _ a⁻¹ φ)
    .trans (congrArg (compUpTo · _ _) (by ext; simp [TensorChain.liftInPairs,
      l.translateSum_eq_sum_name D.isSplitLevel_piPlaces, conjEmbedGL, diagN_eq_sdiff_mul
      D.piPlaces, pairTranslates, lastColDatum, charDatum, smul_sum, smul_smul, w,
      by simpa [↓spaceChar_rankTwist] using And.intro (o · · · 1) (o · · 1 ·⁻¹)]; rfl))
      (compUpTo_pairs_eq_smul D.nonInducedRep (L := fun j ↦ (D.liftKernel ϑ j).lift ∘ₗ _ ∘ₗ .applyₗ
      _ ∘ₗ name) (fun j ↦ ⟨fun b c f ↦ by simp [↓← funext (liftIntegralFn_mul (M := ·) l.reduction f
      b c), w, conjEmbedGL, by simpa [detCharAt_inclGL _ (D.charUnramifiedAt_rankTwist_of_N_mem _ _
      _ · <| l.natCast_mem _ ·)] using o j f (inclGL b) (inclGL c)⁻¹], fun φ ↦ by
    simp [← funext lastRowDatum_conj_u₀, lastRowDatum, w,
      conjEmbedGL, by simpa [↓spaceChar_rankTwist, ↓card_X] using (o j · l.diagNInv l.diagNInv)]
    exact (inv_smul_smul (_ : ℂˣ) _).symm⟩) (mem_ramified_of_mem_ramifiedColumns _ a) _)⟩
  simp; grw [norm_detCharAt_diagN_le, norm_detCharAt_diagN_le,
    IsUltrametricDist.norm_natCast_le_one, mul_inv_le_one_of_le₀] <;>
    (try gcongr) <;> simp [← rpow_mul_natCast, ← sq, m_eq_two_mul_varrho_add_two, prod_nonneg,
    norm_detCharAt_diagN_anti, D.n_mono _] <;> grind
```

## `Data.gaugeLe_Bmu_at_N`

> For ι : ℂ → ℂ_N, Ψ good for ϑ, and a ramified column φ with F^{ϱ+1}φ a column integral at
> `Data.diagPointN` (F = `IsSplitLevel.fourierOp` of `Data.nonInducedRep`), B_μφ has ι-gauge at most
> N^{3mfb} everywhere.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 113)**

```lean
lemma Data.gaugeLe_Bmu_at_N {P} (D : Data P) [PadicPlace D.N] (l := D.isSplitLevel_nonInducedPlaces)
  {ϑ Ψ} (H : IsGoodDatum ϑ Ψ) {φ} (r : φ ∈ D.ramifiedColumns) (hφ : (fourierOp (D.nonInducedRep 0) ^
  (D.ϱ + 1)) φ ∈ integralFormsAt D.Column (D.diagPointN 0)) : GaugeLe 1 (D.N ^ (3 * D.m
  * D.f * D.b)) (Bμ ϑ Ψ φ) := (D.chain₂_pairTranslates_eq_smul_chain ϑ).rec fun t h ↦
  GaugeLe.restrictToY_of_diag D (D.adeleExtension_map_diagN _ _) fun g ↦ by
  have b := H.gaugeLe_chain ϑ.1.7.coprime_mul_left (fun j ↦ (D.liftKernel ϑ j).ω (_,
    _) ∘ₗ l.name (lastColDatum lastBasisVector)) (fun j x _ a b hb ↦ ?_) _ (φ := ⟨_, hφ.1⟩)
    (fun x _ _ h _ _ _ ↦ by simpa [Kernel.ω_ω] using name_lastColDatum_mem_raises _ _ x h ..) hφ.2 g
  · have := by simpa [*, smul_comm _ t, ← Ψ.smul_sum] using H.chain_at_N φ
    simp [weylGauge_smul, @id (_ = 2 * (_ + 1)) D.m_eq_two_mul_varrho_add_two ▸ this] at *
    grw [b, h.1]; simp [← rpow_add, NeZero.pos]; grind
  obtain ⟨⟨A, r, e⟩, B, s, f⟩ := D.atPlaces_conj_mem_mirabolic a,
    D.atPlaces_conj_mem_mirabolic ⟨b, hb⟩⁻¹; ext1
  simp [liftKernel_ω, lastColDatum,
    pairWeilFinite_name, -coe_units_inv]; congr 1; dsimp [IsSplitLevel.name, comp_def]
  rw [← atPlaces_embedGL (diagN ..), ← atPlaces_embedGL (diagN (InitIndex _ j) _),
    pairWeil_name_of_mem disjoint_star (hΨ := by
    simpa only [onHom_snd_inv_mulVec, vecToMat_matToVec, Matrix.map_mul, comp_def] using!
      (l.isSchwartzBruhat_liftFn _).comp_mulVec
      (G.onHom (s := 1) (s' := 1) ((1, _), 1, _)).2⁻¹.1) (levelOf_le_Kf a.2.1) (levelOf_le_Kf hb.1)]
  congr! 3; convert liftIntegralFn_mul l.reduction _ A B using 2 <;> simp [*, Matrix.mul_assoc,
    mul_apply_eq_vecMul, vecMul_transpose, -val_map_apply, show _ᵀ _ = _ from (mulVec_single_one ..
    ).symm.trans r, (mulVec_injective_of_isUnit (Units.isUnit _)).eq_iff' s] <;> norm_cast
```

## `Columns.hasType_markOperator`

> Let l lie in a marked set Λ, T be twisting data on the tops inducing l or l̄, and `HeckeSizes`
> hold. Then Y = `Data.IsMarked.markOperator` keeps the integral columns 𝒜, and [𝒜 : Y𝒜 + p^s𝒜] ∣ p^c,
> c ≤ (z + xs + y)·dim.
> 
> A Frobenius-twisted Hecke operator has small elementary divisors.

**Lemma**

For any parameter $P$, $p$, parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, parameter $\Lambda$, $l$, $N$, $W$, $\mathord{\text{ℓ}}$, $x$, $y$, $z$, $Q$, parameter of type $\mathord{\text{D.IsMarked}}\left(\Lambda\right)$ $L$, parameter of type $\mathord{\text{TwistingData}}\left(N, W, \mathord{\text{embValRing}}\right)$ $T$, parameter of type $\mathord{\text{\_}} \simeq \mathord{\text{Subtype}}\left(Q\right)$ $t$, parameter of type $\mathord{\text{HeckeSizes}}\left(\mathord{\text{T.P}}, \mathord{\text{T.o₀}}, N, \mathord{\text{D.k}}, \mathord{\text{D.a}}, \mathord{\text{D.ceilLogM}}\left(p\right), \mathord{\text{ℓ}}, x, y, z\right)$ $\mathord{\text{big}}$, parameter $s$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)$ is available and an instance of $\mathord{\text{PadicPlace}}\left(p\right)$ is available and $N$ is nonzero and $l$ belongs to $\Lambda$ (denoted by $a$) and $W$ equals $\mathord{\text{l.valuation}}\left(\mathord{\text{D.E}}\right).\mathord{\text{valuationSubring}}$ (denoted by $\mathord{\text{hW}}$) and it is not the case that $\mathord{\text{IsUnit}}\left(\left(\mathord{\text{T.p}} : \mathord{\text{embValRing}}\right)\right)$ holds (denoted by $\mathord{\text{hp}}$) and $\mathord{\text{T.p}}$ equals $p$ (denoted by $e$) and For any parameter $\sigma$, $Q\left(\sigma\right)$ holds if and only if ($\sigma$ belongs to $\mathord{\text{D.tops}}$ and ($\mathord{\text{inducedPlace}}\left(\sigma\right)$ equals $l$ or $\mathord{\text{inducedPlace}}\left(\sigma\right)$ equals $\mathord{\text{star}}\left(l\right)$)) (denoted by $\mathord{\text{hS}}$) and For any parameter $s$, $x$, $\mathord{\text{T.ι}}\left(s, x\right)$ equals $\mathord{\text{ite}}\left(\mathord{\text{T.isEven}}\left(s\right), \Phi\left(t\left(s\right).1\right), \Phi\left(t\left(s\right)\right).\mathord{\text{comp}}\left(\mathord{\text{conj}}\right), x\right)$ (denoted by $\mathord{\text{hc}}$) and $\mathord{\text{markExponent}}\left(l\right)$ equals $\mathord{\text{D.a}} \cdot \#\left\{ s \;\middle|\; \mathord{\text{T.isEven}}\left(s\right) \right\}$ (denoted by $\mathord{\text{hA}}$), $\mathord{\text{HasType}}\left(\uparrow \mathord{\text{T.p}}, \mathord{\text{D.integralColumns}}, s, \mathord{\text{L.markOperator}}\left(\left\langle l, a \right\rangle\right), \left(z + x \cdot s + y\right) \cdot \mathord{\text{Module.finrank}}\left(\mathbb{C}, \mathord{\text{D.Column}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, P, p,\; D : \mathord{\text{Data}}\left(P\right),\; \left[\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)\right],\; \left[\mathord{\text{PadicPlace}}\left(p\right)\right],\; \Lambda, l, N, W, \mathord{\text{ℓ}}, x, y, z, Q,\; \left[N\ne 0\right],\; L : \mathord{\text{D.IsMarked}}\left(\Lambda\right),\; a : l \in \Lambda,\; \mathord{\text{hW}} : W = \mathord{\text{l.valuation}}\left(\mathord{\text{D.E}}\right).\mathord{\text{valuationSubring}},\; T : \mathord{\text{TwistingData}}\left(N, W, \mathord{\text{embValRing}}\right),\; \mathord{\text{hp}} : \neg \mathord{\text{IsUnit}}\left(\left(\mathord{\text{T.p}} : \mathord{\text{embValRing}}\right)\right),\; e : \mathord{\text{T.p}} = p,\; t : \mathord{\text{\_}} \simeq \mathord{\text{Subtype}}\left(Q\right),\; \mathord{\text{hS}} : \forall\, \sigma,\quad Q\left(\sigma\right) \iff \sigma \in \mathord{\text{D.tops}} \land \left(\mathord{\text{inducedPlace}}\left(\sigma\right) = l \lor \mathord{\text{inducedPlace}}\left(\sigma\right) = \mathord{\text{star}}\left(l\right)\right),\; \mathord{\text{hc}} : \forall\, s, x,\quad \mathord{\text{T.ι}}\left(s, x\right) = \mathord{\text{ite}}\left(\mathord{\text{T.isEven}}\left(s\right), \Phi\left(t\left(s\right).1\right), \Phi\left(t\left(s\right)\right).\mathord{\text{comp}}\left(\mathord{\text{conj}}\right), x\right),\; \mathord{\text{hA}} : \mathord{\text{markExponent}}\left(l\right) = \mathord{\text{D.a}} \cdot \#\left\{ s \;\middle|\; \mathord{\text{T.isEven}}\left(s\right) \right\},\; \mathord{\text{big}} : \mathord{\text{HeckeSizes}}\left(\mathord{\text{T.P}}, \mathord{\text{T.o₀}}, N, \mathord{\text{D.k}}, \mathord{\text{D.a}}, \mathord{\text{D.ceilLogM}}\left(p\right), \mathord{\text{ℓ}}, x, y, z\right),\; s, \\
\mathord{\text{HasType}}\left(\uparrow \mathord{\text{T.p}}, \mathord{\text{D.integralColumns}}, s, \mathord{\text{L.markOperator}}\left(\left\langle l, a \right\rangle\right), \left(z + x \cdot s + y\right) \cdot \mathord{\text{Module.finrank}}\left(\mathbb{C}, \mathord{\text{D.Column}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 146)**

```lean
lemma Columns.hasType_markOperator {P p} {D : Data P} [Fact p.Prime] [PadicPlace p] {Λ l N W ℓ x y z
  Q} [NeZero N] (L : D.IsMarked Λ) (a : l ∈ Λ) (hW : W = (l.valuation D.E).valuationSubring)
  (T : TwistingData N W embValRing) (hp : ¬IsUnit (T.p : embValRing)) (e : T.p = p) (t : _ ≃ Subtype
  Q) (hS : ∀ σ, Q σ ↔ σ ∈ D.tops ∧ (inducedPlace σ = l ∨ inducedPlace σ = star l)) (hc : ∀ s x,
  T.ι s x = ite (T.isEven s) (Φ (t s).1) ((Φ (t s)).comp conj) x) (hA : markExponent l = D.a * #{s
  | T.isEven s}) (big : HeckeSizes T.P T.o₀ N D.k D.a (D.ceilLogM p) ℓ x y z) s : HasType ↑T.p
  D.integralColumns s (L.markOperator ⟨l, a⟩) ((z + x * s + y) * Module.finrank ℂ D.Column)
```

## Lean context

```lean
open Ideal IsSplitLevel QuadField Matrix NumberField Parameters Real Ideal.Quotient Data Finset
  Space

variable {P} (D : Data P) (ϑ) [PadicPlace D.N] [l : IsSplitLevel D.nonInducedPlaces D.N]

open GeneralLinearGroup Function TwistingData Gf ComplexConjugate WithZero Fintype

attribute [local simp] mul_assoc QuotientGroup.eq atPlace_atSplit_of_ne mul_sum mul_mem_cancel_right

attribute [-simp] MonoidHom.coe_range
```
