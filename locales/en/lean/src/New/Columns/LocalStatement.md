# Mathematical notes on `LocalStatement.lean`

Source file `src/New/Columns/LocalStatement.lean`

Declarations identified: 12.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Scaled Hecke operators repair divisibility at inert primes pairing tops. Each lift may lose
> divisibility at an inert prime p pairing two tops, but outside a sparse set of p the chain regains
> the predicted power of p, up to about one lift's loss, on the image of scaled Hecke operators above
> p applied once per lift, and this image has small index once enlarged by a p-power multiple of all
> columns. Hecke operators passing through theta lifts, p-power scaling by weight and p-adapted lifts
> at ordinary p are known. Related work: Rallis, Langlands' functoriality and the Weil representation,
> 1982; V. Lafforgue, Estimées pour les valuations p-adiques des valeurs propres des opérateurs de
> Hecke, 2011; Z. Liu, Test Schwartz functions at p for theta lifts of Hida families, arXiv
> 2510.21644, 2025.
> 
> Divisibility of the chain of theta lifts at each prime. For each prime p and twist of conductor
> prime to p, the chain is divisible by the predicted power of p, less an error, on a submodule of the
> ramified columns whose index has mean exponent at most that error, and the errors times log p have a
> small sum, which gives the divisibility side of the product formula. The p-integrality of single
> theta lifts is known. Related work: X. Zhang, Non-vanishing mod p of theta lifts for
> (O(2n+1),Mp(4n)), 2022; Berger, Arithmetic properties of similitude theta lifts, 2009; Prasanna,
> Integrality of a ratio of Petersson norms, 2006.
> 
> Short columns span, and the size of all conjugates of the chain. Columns ramified at the level prime
> N have nearly full dimension and are spanned by forms integral at all primes with all conjugates
> small, and the untwisted chain of lifts enlarges squared norms of all conjugates by at most an
> explicit factor, which gives the size side of the product formula. Algebraic modular forms as values
> on lattice classes and short lattice bases are known. Related work: Gross, Algebraic modular forms,
> 1999; Greenberg–Voight, Lattice methods for algebraic modular forms on classical groups, 2014;
> Minkowski, Mahler, short lattice bases (geometry of numbers).
> 
> This file: Scaled Hecke operator passes the chain; divisibility on its image at non-split primes.
> Explicit bound for all conjugates of the untwisted chain of lifts. Chain of lifts is divisible by
> predicted p-power on a submodule of small index.

## `Data.liftLoss`

> For a set Λ of primes of E and an index j, the real number 𝔯·∑_σ `Data.lowColumns` j σ −
> `Data.jetExponent` p j ev, the sum over the set ev of places inducing a prime in Λ.

**Definition**

Given parameter $\Lambda$, $j$, define $\mathord{\text{Data.liftLoss}}\left(\Lambda, j\right)$ as $\mathord{\text{D.ceilLogM}}\left(p\right) \cdot \left(\sum_{\sigma \in \mathord{\text{evenPlaces}}\left(\Lambda\right)} \mathord{\text{D.lowColumns}}\left(j, \sigma\right)\right) - \mathord{\text{D.jetExponent}}\left(p, j, \mathord{\text{evenPlaces}}\left(\Lambda\right)\right)$.

$$
\mathord{\text{Data.liftLoss}}\left(\Lambda, j\right) = \mathord{\text{D.ceilLogM}}\left(p\right) \cdot \left(\sum_{\sigma \in \mathord{\text{evenPlaces}}\left(\Lambda\right)} \mathord{\text{D.lowColumns}}\left(j, \sigma\right)\right) - \mathord{\text{D.jetExponent}}\left(p, j, \mathord{\text{evenPlaces}}\left(\Lambda\right)\right)
$$

**Lean declaration (line 42)**

```lean
noncomputable def Data.liftLoss Λ j := D.ceilLogM p * ∑ σ ∈ evenPlaces Λ,
  D.lowColumns j σ - D.jetExponent p j (evenPlaces Λ)
```

## `Data.IsGoodDatum.exists_hecke_transfer`

> Hecke transfer. For good Ψ, p prime to Q, l in a marked set, j < m, some c_i ∈ O_ι serve all
> terms of Ψ: datum j is target-spherical at l, and ∑_{i≤𝔯} c_iT_{l,i}Cφ = p^δ·CT_{l,𝔯}φ for
> l-spherical φ, C the chain of j+1 lifts, δ = `Data.deltaP` p.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 50)**

```lean
lemma Data.IsGoodDatum.exists_hecke_transfer (hΛ : D.IsMarked Λ) l (hl : l ∈ Λ) (hw : _ ≠ l) j :
  ∃ c : ℕ → ℂ, (j < D.m → ∀ i, c i ∈ embValRing) ∧ ∀ x ∈
  Ψ.support, let C := chain (D.liftKernel ϑ) (translateDatum x) (j + 1); (∀ b ∈ maxCompactAt _ l,
    (D.liftKernel ϑ j).ω (1, b) (translateDatum x j) = D.translateDatum x j) ∧ ∀ φ ∈ levelSpace
    (smoothFormRep ..) (maxCompactAt _ l), ∑ i ≤ D.ceilLogM p, c i • heckeSplit (smoothFormRep ..)
    hw i (C φ) = (p : ℂ) ^ D.deltaP p • C (heckeSplit (smoothFormRep ..) hw (D.ceilLogM p) φ) := by
  obtain ⟨_, N, m, h, o⟩ := hp.1.pos, hΛ.not_dvd_gProd_mul_N, hΛ.p_mem hl,
    D.m_even.two_dvd.trans (hΛ.2 ⟨l, hl⟩).m_dvd_orderOf
  have q : l.q = (p ^ h) ^ 2 := by simp_all [q_eq_inert m (hΛ.2 ⟨l, hl⟩).1, pow_mul']
  have Q := l.2.notMem_of_isCoprime_of_mem hQ.cast m
  simp [← l.natCast_mem_iff_dvd m, ← piGBar_mul_star, l.2.mul_mem_iff_mem_or_mem] at N
  have hu {j k} : CharUnramifiedAt (rankTwist (D.chainChar ϑ j) (D.X k)).baseChange.finPart l := by
    apply D.hasWeight_liftChar.hasWeight_rankTwist.charUnramifiedAt <;> simp_all [liftTamePart, ω,
      IsChosen, TameChar.pow, ϑ.1.5, mt (D.levelNorm_mem_and_notMem_of_mem_Q ϑ ∘ .inl)]
  let y e i : ℂ := ((p ^ h) ^ D.n (j + 1) / (p ^ h) ^ D.n e) ^ i * l.q ^ i.choose 2
  have I e : ‖ιₚ ((D.chainChar ϑ e).baseChange.atUnif l)‖ ≤ 1 := by
    erw [D.hasWeight_liftChar.norm_padic_eq_prod _ _ (unitary _).one_mem.2, ← rpow_zero p,
      hΛ.sum_inducedPlace_sub_star_eq_zero e fun c w ↦
      ite (w = l) (-c) 0, rpow_sum_of_pos (by simpa)]; gcongr with τ
    have f σ : ‖adeleExtension σ (locIdele l (uniformizer l)).1‖ = ‖adeleExtension (F := ℂ_[p]) σ
      (ite (placeOfEmb σ = l) p 1)‖ := by split <;> subst_vars <;> simp [*,
      ↓norm_adeleExtension_eq_iff, ← hΛ.valuation_p hl, ← v_algebraMap_eq_valuation]
    erw [map_mul, adeleExtension_star, inducedPlace, ← placeOfEmb_comp_star]
    simp [f]; split_ifs <;> simp_all [norm_p_eq_inv, NeZero.ne]
  refine ⟨_, fun hj i ↦ ?_,
    fun x i ↦ have z {j} := D.projOn_translateDatum (j := j) (S := {l}) (D.mem_integralAfter
    (H.support_subset x i) (by simp_all [star_eq_iff_star_eq, IsChosen,
      l.2.mul_mem_iff_mem_or_mem])); ⟨by simp_all [Subtype.ext_iff, liftKernel_ω, -Prod.mk_one_one,
      pairWeil_eq_smul_of_projOn_eq {l}, hu.det_maxCompactAt_eq_one], fun φ u ↦ by
    have S e : let F := chain (D.liftKernel ϑ) (D.translateDatum x) e; F φ ∈ levelSpace
        (smoothFormRep ..) (maxCompactAt _ l) ∧ ∀ U X, X = -U * y e 1 →
        heckePolyOp (smoothFormRep ..) hw X (F φ) = (∏ a ∈ range e, ∏ k ∈ range (D.t + 1),
      (1 + .X * l.q ^ k • (p ^ h) ^ D.n j • C ⟨_, I a.succ⟩) : embValRing[X]).aeval U •
      F (heckePolyOp (smoothFormRep ..) hw (-U * y 0 1) φ) := by
      induction' e with e ih; simp [chain, compUpTo, u]
      refine (hecke_transfer_of_pairing (k := D.t + 1) (by clear * -; grind [card_X, n]) hu hu hw z
        _ _ (⟨_, rfl, lift_equivariant _ · · _ · |>.symm⟩) ih.1).imp_right fun E U _ o ↦ (E _).trans
        (.trans (congrArg _ (congrArg _ (ih.2 U _ ?_))) ?_) <;> simp [*, AutChar.frobValue, y, n,
        ↓spaceChar_rankTwist, ↓card_X, mul_smul, HeckeChar.atUnif, prod_range_succ_comm _ e]
      swap; congr! 3; all_goals field [NeZero.ne]
    simp [heckePolyOp, heckePolyEval, mul_smul, mul_pow, -map_prod] at S
    have S := congr((p ^ D.deltaP p / y 0 (D.ceilLogM p)) • $(sum_coeff_invOfUnit_smul_eq (r :=
      D.ceilLogM p) (by simp [coeff_zero_prod]) ?_ (S j.succ).2))
    simp [smul_sum, smul_smul, y, q, NeZero.ne, PowerSeries.coeff_mul_X_pow', apply_ite,
      ← sum_filter] at S ⊢
    convert S; all_goals clear * -; grind [n, (D.nat_le_of_hasLogBound : D.ceilLogM p ≤ D.k)]⟩⟩
  show ‖ιₚ _‖ ≤ 1; simp [norm_p_eq_inv]; grw [fun x : embValRing ↦
      @id (‖ιₚ x‖ ≤ 1) x.2,
    ← log_nonpos_iff (by bound)]
  simp (disch := positivity) [log_mul, log_div, (D.ceilLogM p).cast_choose_two ℝ, deltaP]
  grw [← D.n_mono hj, f, numInfPlaces, ← orderOf_le_card_univ, o,
    ← sub_nonneg]; simp; ring_nf; bound
```

## `Data.IsGoodDatum.mem_raises`

> For good Ψ, p prime to the modulus of ϑ, marked Λ, x in the support of Ψ, and g_l in
> `basicDoubleCoset` l i for some i ≤ 𝔯: ω(1, g) of the j-th datum multiplies gauges by at most
> p^(∑_{l∈Λ} A_l + `Data.liftLoss` Λ j), A_l = `Data.markExponent` l.

**Lemma**

For any parameter $x$, parameter $j$, parameter $g$, assuming $x$ belongs to $\mathord{\text{Ψ.support}}$ (denoted by $h$) and For any parameter $l$, There exists parameter $i$ such that $i$ is less than or equal to $\mathord{\text{D.ceilLogM}}\left(p\right)$ and $g\left(l\right)$ belongs to $\mathord{\text{basicDoubleCoset}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, i\right)$ (denoted by $\mathord{\text{hc}}$), $\mathord{\text{D.liftKernel}}\left(\mathord{\text{ϑ}}, j\right).\omega\left(\left(1, \mathord{\text{atSplits}}\left(\mathord{\text{hΛ.1}}, g\right)\right), \mathord{\text{translateDatum}}\left(x, j\right)\right)$ belongs to $\mathord{\text{D.liftKernel}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{raises}}\left(1, 1, p^{\sum_{l \in \Lambda} \mathord{\text{markExponent}}\left(l\right) + \mathord{\text{liftLoss}}\left(\Lambda, j\right)}\right)$.

$$
\begin{gathered}
\forall\, x,\; h : x \in \mathord{\text{Ψ.support}},\; j,\; g,\; \mathord{\text{hc}} : \forall\, l,\quad \exists\, i,\quad i \le \mathord{\text{D.ceilLogM}}\left(p\right) \land g\left(l\right) \in \mathord{\text{basicDoubleCoset}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, i\right), \\
\mathord{\text{D.liftKernel}}\left(\mathord{\text{ϑ}}, j\right).\omega\left(\left(1, \mathord{\text{atSplits}}\left(\mathord{\text{hΛ.1}}, g\right)\right), \mathord{\text{translateDatum}}\left(x, j\right)\right) \in \mathord{\text{D.liftKernel}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{raises}}\left(1, 1, p^{\sum_{l \in \Lambda} \mathord{\text{markExponent}}\left(l\right) + \mathord{\text{liftLoss}}\left(\Lambda, j\right)}\right)
\end{gathered}
$$

**Lean declaration (line 106)**

```lean
lemma Data.IsGoodDatum.mem_raises {x} (h : x ∈ Ψ.support) j {g} (hc : ∀ l, ∃ i ≤ D.ceilLogM p,
  g l ∈ basicDoubleCoset _ _ i) : (D.liftKernel ϑ j).ω (1, atSplits hΛ.1 g) (translateDatum x j) ∈
  (D.liftKernel ϑ j).raises 1 1 (p ^ (∑ l ∈ Λ, markExponent l + liftLoss Λ j))
```

## `Data.IsGoodDatum.exists_move_markOperator`

> For L listing distinct primes of Λ, some linear t commutes on the j-th data with G_f × K_0; for
> j < m, lifting by t·datum equals lifting after ∏_L Y_l, and Hecke translates off L raise as in
> `Data.IsGoodDatum.mem_raises`, with ∑_L(δ_p − A_l) added to the exponent of p.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 148)**

```lean
lemma Data.IsGoodDatum.exists_move_markOperator j {L : List Λ} (hn : L.Nodup) : ∃ t : End ℂ _,
  ∀ x ∈ Ψ.support, let Φ := t (translateDatum x
    j); let k := D.liftKernel ϑ j; let C := chain (D.liftKernel ϑ) (translateDatum x)
      (∀ a, ∀ b ∈ Kf .., k.ω (a, b) Φ = t (k.ω (a, b) (translateDatum x j))) ∧
        (∀ y, k.lift Φ (C j y.1) = C _ ((L.map hΛ.markOperator).prod y)) ∧ ∀ g, j < D.m →
        (∀ l, ite (l ∈ L) (g l = 1) (∃ i ≤ D.ceilLogM p, g l ∈ basicDoubleCoset _ l.1 i)) →
        k.ω (1, atSplits hΛ.1 g) Φ ∈ k.raises 1 1 (p ^ ((L.map fun l ↦ (D.deltaP p -
        markExponent l.1 : ℝ)).sum + ∑ l ∈ Λ, markExponent l + liftLoss Λ j)) := by
  induction' hn with l L hl _ ih
  use 1, fun x h ↦ ⟨by simp, by tauto, fun _ _ ↦ by simpa using H.mem_raises hQ hΛ h j⟩
  choose t e f ih using ih; have z := hΛ.star_ne l.2
  choose a ha u k using H.exists_hecke_transfer hQ hΛ _ l.2 z j
  let ρ := (D.liftKernel ϑ j).ω.comp (.inr ..); let s : ℂ := p ^ markExponent l.1 / p ^ D.deltaP p
  use (∑ i ≤ D.ceilLogM p, (a i * s) • heckeSplit ρ z i) * t; intro x r
  have h :
    t (D.translateDatum x j) ∈ levelSpace ρ (maxCompactAt _ l.1) := by simp +contextual [ρ, *]
  use fun a b c ↦ ?_, fun y ↦ ?_, fun g hj hc ↦ ?_
  simp [← e x r, c, ρ, by simpa [Kernel.ω_ω] using
    (map_heckeSplit z · ((D.liftKernel ϑ j).ω (a, 1)) (π' := ρ) (by simp [Kernel.ω_ω]) |>.symm.trans
    (congrArg _ (heckeSplit_comm_of_atPlace_mem z _ h (mem_Kf_iff.1 c l))))]
  refine .trans ?_ ((k x r _ (levelSpace_anti (hΛ.maxCompactAt_le_columnLevel l.2)
    (s • (L.map hΛ.markOperator).prod y).2)).trans ?_) <;>
    simp [← f x r, smul_smul, s, NeZero.ne, mul_div_cancel₀, IsMarked.markOperator]
  congr!; exact map_heckeSplit _ _ ((D.liftKernel ϑ j).lift.flip _) (by simp [ρ,
    ← lift_equivariant _ 1])
  simp [heckeSplit, heckeGL, heckeFun_sum, smul_sum]; refine sum_mem fun i c ↦ sum_mem fun k h ↦ ?_
  simp at h; simp [h, Kernel.ω_ω, ρ, ← map_mul,
    ← @id (atSplits hΛ.1 _ = _) (MonoidHom.noncommPiCoprod_mulSingle ..)]
  refine smul_mem_raises _ (ih x r _ hj ?_) ?_
  simp [Pi.mulSingle, Function.update]; clear * - hc h hl c; grind
  simp [s, rpow_add, rpow_sub, NeZero.pos, norm_p_eq_inv]
  grw [@id (‖ιₚ (a i)‖ ≤ 1) (ha hj i)]; simp [field]
```

## `Data.IsGoodDatum.gaugeLe_markOperator_pow`

> For good Ψ, p prime to the modulus of ϑ, marked Λ, Y the product of the
> `Data.IsMarked.markOperator` l in a chosen order, and v an integral column, B_μ(Y^m v) has gauge at
> most p^c everywhere, c = ∑_{j<m} (#Λ·δ_p + `Data.liftLoss` Λ j).

**Lemma**

For any parameter $v$, assuming $v$ belongs to $\mathord{\text{integralColumns}}$ (denoted by $\mathord{\text{hv}}$), $\mathord{\text{GaugeLe}}\left(1, p^{\sum_{j \in \mathord{\text{range}}\left(\mathord{\text{D.m}}\right)} \left(\#\Lambda \cdot \mathord{\text{D.deltaP}}\left(p\right) + \mathord{\text{liftLoss}}\left(\Lambda, j\right)\right)}, \mathord{\text{Bμ}}\left(\mathord{\text{ϑ}}, \Psi, \left(\mathord{\text{Λ.attach.toList.map}}\left(\mathord{\text{hΛ.markOperator}}\right).\mathord{\text{prod}}^{\mathord{\text{D.m}}}\right)\left(v\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, v,\; \mathord{\text{hv}} : v \in \mathord{\text{integralColumns}}, \\
\mathord{\text{GaugeLe}}\left(1, p^{\sum_{j \in \mathord{\text{range}}\left(\mathord{\text{D.m}}\right)} \left(\#\Lambda \cdot \mathord{\text{D.deltaP}}\left(p\right) + \mathord{\text{liftLoss}}\left(\Lambda, j\right)\right)}, \mathord{\text{Bμ}}\left(\mathord{\text{ϑ}}, \Psi, \left(\mathord{\text{Λ.attach.toList.map}}\left(\mathord{\text{hΛ.markOperator}}\right).\mathord{\text{prod}}^{\mathord{\text{D.m}}}\right)\left(v\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 184)**

```lean
lemma Data.IsGoodDatum.gaugeLe_markOperator_pow {v} (hv : v ∈ integralColumns) :
  GaugeLe 1 (p ^ ∑ j ∈ range D.m, (#Λ * D.deltaP p + liftLoss Λ j))
  (Bμ ϑ Ψ (((Λ.attach.toList.map hΛ.markOperator).prod ^ D.m) v))
```

## `Data.weylNormSq_Bmu_le`

> Size bound. Let Ψ be good for the trivial twist, σ in Aut ℂ. If a column φ has ‖σφ‖² ≤ e^B
> everywhere, then ‖σB_μφ‖² ≤ exp(B + h₀ + 2∑_p gain(p) log p + fa(log b)³) everywhere, p < x₁
> non-split, h₀ = `Data.heightPerRow`.

**Lemma**

For any parameter of type $\mathord{\text{IsGoodDatum}}\left(1, \Psi\right)$ $H$, parameter of type $\mathbb{C} \mathbin{\text{≃+*}} \mathbb{C}$ $\sigma$, parameter $\varphi$, $B$, parameter $h$, assuming For any parameter $g$, $\mathord{\text{weylNormSq}}\left(\sigma \circ \mathord{\text{φ.1.1}}\left(g\right)\right)$ is less than or equal to $\mathord{\text{exp}}\left(B\right)$ (denoted by $\mathord{\text{hB}}$), $\mathord{\text{weylNormSq}}\left(\sigma \circ \mathord{\text{D.Bμ}}\left(\mathord{\text{.one}}, \Psi, \varphi\right).1\left(h\right)\right)$ is less than or equal to $\mathord{\text{exp}}\left(B + \mathord{\text{D.heightPerRow}} + 2 \cdot \left(\sum_{p \in \mathord{\text{D.nonsplitPrimes}}} \mathord{\text{D.gain}}\left(p\right) \cdot \mathord{\text{log}}\left(p\right)\right) + \mathord{\text{D.budget}}\right)$.

$$
\begin{gathered}
\forall\, H : \mathord{\text{IsGoodDatum}}\left(1, \Psi\right),\; \sigma : \mathbb{C} \mathbin{\text{≃+*}} \mathbb{C},\; \varphi, B,\; \mathord{\text{hB}} : \forall\, g,\quad \mathord{\text{weylNormSq}}\left(\sigma \circ \mathord{\text{φ.1.1}}\left(g\right)\right) \le \mathord{\text{exp}}\left(B\right),\; h, \\
\mathord{\text{weylNormSq}}\left(\sigma \circ \mathord{\text{D.Bμ}}\left(\mathord{\text{.one}}, \Psi, \varphi\right).1\left(h\right)\right) \le \mathord{\text{exp}}\left(B + \mathord{\text{D.heightPerRow}} + 2 \cdot \left(\sum_{p \in \mathord{\text{D.nonsplitPrimes}}} \mathord{\text{D.gain}}\left(p\right) \cdot \mathord{\text{log}}\left(p\right)\right) + \mathord{\text{D.budget}}\right)
\end{gathered}
$$

**Lean declaration (line 201)**

```lean
lemma Data.weylNormSq_Bmu_le (H : IsGoodDatum 1 Ψ) {σ : ℂ ≃+* ℂ} {φ B} (hB : ∀ g,
  weylNormSq (σ ∘ φ.1.1 g) ≤ exp B) h : weylNormSq (σ ∘ (D.Bμ .one Ψ φ).1 h) ≤
  exp (B + D.heightPerRow + 2 * ∑ p ∈ D.nonsplitPrimes, D.gain p * log p + D.budget)
```

## `Data.IsMarked.hasType_prod_markOperator_pow`

> For marked Λ, Y = ∏_{l∈Λ} `Data.IsMarked.markOperator` l and M the integral columns: Y^m keeps
> M, and [M : Y^m M + p^{j_p} M] divides p^c (`IndexDvd`) for some natural
> c ≤ 3·loss(p)·dim(columns).

**Lemma**

$\mathord{\text{HasType}}\left(\uparrow p, \mathord{\text{integralColumns}}, \mathord{\text{D.jetCeil}}\left(p\right), \mathord{\text{Λ.attach.toList.map}}\left(\mathord{\text{hΛ.markOperator}}\right).\mathord{\text{prod}}^{\mathord{\text{D.m}}}, 3 \cdot \mathord{\text{D.loss}}\left(p\right) \cdot \mathord{\text{finrank}}\left(\mathbb{C}, \mathord{\text{D.Column}}\right)\right)$ holds.

$$
\mathord{\text{HasType}}\left(\uparrow p, \mathord{\text{integralColumns}}, \mathord{\text{D.jetCeil}}\left(p\right), \mathord{\text{Λ.attach.toList.map}}\left(\mathord{\text{hΛ.markOperator}}\right).\mathord{\text{prod}}^{\mathord{\text{D.m}}}, 3 \cdot \mathord{\text{D.loss}}\left(p\right) \cdot \mathord{\text{finrank}}\left(\mathbb{C}, \mathord{\text{D.Column}}\right)\right)
$$

**Lean declaration (line 233)**

```lean
lemma Data.IsMarked.hasType_prod_markOperator_pow : HasType ↑p integralColumns (D.jetCeil p)
  ((Λ.attach.toList.map hΛ.markOperator).prod ^ D.m) (3 * D.loss p * finrank ℂ D.Column)
```

## `Data.IsGoodDatum.gaugeLe_one`

> Let Ψ be good for ϑ, and p a prime prime to the primes of ϑ, p ≠ N, p ≠ d. If the column v
> is integral at ιₚ, so is B_μ v.

**Lemma**

assuming $p$ does not equal $\mathord{\text{D.N}}$ (denoted by $\mathord{\text{hN}}$) and $p$ does not equal $\mathord{\text{P.d}}$ (denoted by $\mathord{\text{hd}}$), $\mathord{\text{GaugeLe}}\left(1, 1, \mathord{\text{Bμ}}\left(\mathord{\text{ϑ}}, \Psi, v\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hN}} : p \ne \mathord{\text{D.N}},\; \mathord{\text{hd}} : p \ne \mathord{\text{P.d}}, \\
\mathord{\text{GaugeLe}}\left(1, 1, \mathord{\text{Bμ}}\left(\mathord{\text{ϑ}}, \Psi, v\right)\right)
\end{gathered}
$$

**Lean declaration (line 246)**

```lean
lemma Data.IsGoodDatum.gaugeLe_one (hN : p ≠ D.N) (hd : p ≠ P.d) : GaugeLe 1 1 (Bμ ϑ Ψ v)
```

## `Data.IsGoodDatum.gaugeLe_Bmu_of_isMarked`

> For Ψ good, p prime to the twist, Λ full (`Data.IsFullMark`), Y the product of the
> `Data.IsMarked.markOperator` l, l ∈ Λ, and v an integral column, B_μ(Y^m v) has valuation at
> least gain(p) − 2·loss(p).

**Lemma**

For any parameter of type $\mathord{\text{D.IsFullMark}}\left(\Lambda\right)$ $\mathord{\text{hΛ}}$, $\mathord{\text{GaugeLe}}\left(1, p^{2 \cdot \mathord{\text{D.loss}}\left(p\right) - \mathord{\text{D.gain}}\left(p\right)}, \mathord{\text{Bμ}}\left(\mathord{\text{ϑ}}, \Psi, \left(\mathord{\text{Λ.attach.toList.map}}\left(\mathord{\text{hΛ.markOperator}}\right).\mathord{\text{prod}}^{\mathord{\text{D.m}}}\right)\left(v\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hΛ}} : \mathord{\text{D.IsFullMark}}\left(\Lambda\right), \\
\mathord{\text{GaugeLe}}\left(1, p^{2 \cdot \mathord{\text{D.loss}}\left(p\right) - \mathord{\text{D.gain}}\left(p\right)}, \mathord{\text{Bμ}}\left(\mathord{\text{ϑ}}, \Psi, \left(\mathord{\text{Λ.attach.toList.map}}\left(\mathord{\text{hΛ.markOperator}}\right).\mathord{\text{prod}}^{\mathord{\text{D.m}}}\right)\left(v\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 255)**

```lean
lemma Data.IsGoodDatum.gaugeLe_Bmu_of_isMarked (hΛ : D.IsFullMark Λ) : GaugeLe 1 (p ^ (2 * D.loss
  p - D.gain p)) (Bμ ϑ Ψ (((Λ.attach.toList.map hΛ.markOperator).prod ^ D.m) v))
```

## `Data.IsGoodDatum.gaugeLe_collisionSum`

> Let Ψ be good for ϑ, p < x₁ non-split and prime to the primes of ϑ. For a column v integral
> at ιₚ, B_μ v has valuation at least gain(p) − loss(p) − m·`Data.collisionSum` p ∅.

This declaration is shown in the original Lean. Expected ), found ∅.

**Lean declaration (line 264)**

```lean
lemma Data.IsGoodDatum.gaugeLe_collisionSum (h : D.IsSmallNonsplit p) :
  GaugeLe 1 (p ^ (D.m * D.collisionSum p ∅ + D.loss p - D.gain p)) (Bμ ϑ Ψ v) := fun g ↦ .trans
  (by simpa [liftLoss] using H.gaugeLe_markOperator_pow hQ (Λ := ∅) (by grind [IsMarked]) hv g) (by
  grw [← le_jetExponent (by aesop) h, ← le_loss] <;> simp [hp.1.one_lt, hp.1.one_le, field,
    evenPlaces, m_eq_two_mul_varrho_add_two])
```

## `Data.IsGoodDatum.gaugeLe_pow_jetCeil_smul`

> Let Ψ be good for ϑ, p < x₁ non-split and prime to the primes of ϑ. For a column v integral
> at ιₚ, B_μ(p^{j_p} v) has valuation at least gain(p) − loss(p), with j_p = `Data.jetCeil`.

**Lemma**

For any parameter of type $\mathord{\text{D.IsSmallNonsplit}}\left(p\right)$ $h$, $\mathord{\text{GaugeLe}}\left(1, p^{\mathord{\text{D.loss}}\left(p\right) - \mathord{\text{D.gain}}\left(p\right)}, \mathord{\text{Bμ}}\left(\mathord{\text{ϑ}}, \Psi, \left(p : \mathbb{C}\right)^{\mathord{\text{D.jetCeil}}\left(p\right)} \cdot v\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{D.IsSmallNonsplit}}\left(p\right), \\
\mathord{\text{GaugeLe}}\left(1, p^{\mathord{\text{D.loss}}\left(p\right) - \mathord{\text{D.gain}}\left(p\right)}, \mathord{\text{Bμ}}\left(\mathord{\text{ϑ}}, \Psi, \left(p : \mathbb{C}\right)^{\mathord{\text{D.jetCeil}}\left(p\right)} \cdot v\right)\right)
\end{gathered}
$$

**Lean declaration (line 272)**

```lean
lemma Data.IsGoodDatum.gaugeLe_pow_jetCeil_smul (h : D.IsSmallNonsplit p) :
    GaugeLe 1 (p ^ (D.loss p - D.gain p)) (Bμ ϑ Ψ ((p : ℂ) ^ D.jetCeil p • v))
```

## `Data.exists_indexDvd_Bmu_divisible`

> For an integer β < gain(p) − err(p) + 1 (err = `Data.allowedLoss`; gain omitted unless p < x₁ is
> non-split), some O_ι-module S of columns has index (`IndexDvd`) dividing p^l, l ≤ err(p)·dim, in the
> ι-integral columns, and v(B_μφ) ≥ β for ramified φ ∈ S, all twists with Q prime to p, all good Ψ.
> 
> Divisibility of the chain of theta lifts at each prime.

**Lemma**

For any integer $\beta$, assuming $\beta$ is less than $\mathord{\text{ite}}\left(p \in \mathord{\text{D.nonsplitPrimes}}, \mathord{\text{D.gain}}\left(p\right), 0\right) - \mathord{\text{D.allowedLoss}}\left(p\right) + 1$ (denoted by $\mathord{\text{hc}}$), There exists natural number $l$ such that $l$ is less than or equal to $\mathord{\text{D.allowedLoss}}\left(p\right) \cdot \mathord{\text{finrank}}\left(\mathbb{C}, \mathord{\text{D.Column}}\right)$ and (There exists parameter $S$ such that $\mathord{\text{IndexDvd}}\left(\mathord{\text{integralColumns}}, S, p^{l}\right)$ holds and (For any parameter $\mathord{\text{ϑ}}$, $\Psi$, if $\mathord{\text{IsGoodDatum}}\left(\mathord{\text{ϑ}}, \Psi\right)$ holds and $\mathord{\text{p.Coprime}}\left(\mathord{\text{ϑ.levelNorm}}\right)$ holds, then For any parameter $\varphi$, if $\varphi$ belongs to $S$ and $\varphi$ belongs to $\mathord{\text{D.ramifiedColumns}}$, then $\left(p : \mathbb{C}\right)^{-\beta} \cdot \mathord{\text{Bμ}}\left(\mathord{\text{ϑ}}, \Psi, \varphi\right)$ belongs to $\mathord{\text{integralFormsAt}}\left(\top, 1\right)$)).

$$
\begin{gathered}
\forall\, \beta\in \mathbb{Z},\; \mathord{\text{hc}} : \beta < \mathord{\text{ite}}\left(p \in \mathord{\text{D.nonsplitPrimes}}, \mathord{\text{D.gain}}\left(p\right), 0\right) - \mathord{\text{D.allowedLoss}}\left(p\right) + 1, \\
\exists\, l\in \mathbb{N},\quad l \le \mathord{\text{D.allowedLoss}}\left(p\right) \cdot \mathord{\text{finrank}}\left(\mathbb{C}, \mathord{\text{D.Column}}\right) \land \left(\exists\, S,\quad \mathord{\text{IndexDvd}}\left(\mathord{\text{integralColumns}}, S, p^{l}\right) \land \left(\forall\, \mathord{\text{ϑ}}, \Psi,\quad \mathord{\text{IsGoodDatum}}\left(\mathord{\text{ϑ}}, \Psi\right) \Longrightarrow \mathord{\text{p.Coprime}}\left(\mathord{\text{ϑ.levelNorm}}\right) \Longrightarrow \left(\forall\, \varphi,\quad \varphi \in S \Longrightarrow \varphi \in \mathord{\text{D.ramifiedColumns}} \Longrightarrow \left(p : \mathbb{C}\right)^{-\beta} \cdot \mathord{\text{Bμ}}\left(\mathord{\text{ϑ}}, \Psi, \varphi\right) \in \mathord{\text{integralFormsAt}}\left(\top, 1\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 285)**

```lean
lemma Data.exists_indexDvd_Bmu_divisible {β : ℤ} (hc : β < ite (p ∈ D.nonsplitPrimes) (D.gain p) 0 -
  D.allowedLoss p + 1) : ∃ l : ℕ, l ≤ D.allowedLoss p * finrank ℂ D.Column ∧ ∃ S,
  IndexDvd integralColumns S (p ^ l) ∧ ∀ ϑ Ψ, IsGoodDatum ϑ Ψ → p.Coprime ϑ.levelNorm → ∀ φ
  ∈ S, φ ∈ D.ramifiedColumns → (p : ℂ) ^ (-β) • Bμ ϑ Ψ φ ∈ integralFormsAt ⊤ 1
```

## Lean context

```lean
open Polynomial Finset Gf Kernel Module Parameters Real Submodule

variable {P} {D : Data P} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {Λ} {ϑ : D.Twist} {Ψ}
  (H : Data.IsGoodDatum ϑ Ψ) (hQ : p.Coprime ϑ.levelNorm) {v} (hv : v ∈ Data.integralColumns) (hΛ :
  D.IsMarked Λ)

include H hQ

omit H hQ

include H hQ hv

omit H hQ hv
```
