# Mathematical notes on `SparseThickLetters.lean`

Source file `src/New/Lift/SparseThickLetters.lean`

Declarations identified: 9.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Rank-free exponents for crystalline classes at large weights. For crystalline lattices with
> weights in short windows near 0 and near large weights (no small negative weight, two sizes, or
> sparse large weights), an explicit power of p (ℓ in the Selmer bound),
> independent of the rank, makes crystalline classes
> cup to zero with those of congruent dual lattices, which bounds the loss above ℓ in the Selmer
> bound. The question, the case of small weights and a rank-free factorial torsion bound by Sen
> operators are known. Related work: Gao–Liu, Integral filtered Sen theory and applications, 2024;
> Iovita–Marmora, Continuity of the finite Bloch–Kato cohomology, 2015; Y. Min, Congruences of first
> syntomic cohomology groups, 2026.
> 
> Part of: Tame types: exponent independent of the ramification index (see New.Lift.ExponentTheorems).
> 
> This file: Polynomial in tame generator kills cokernel of Kisin modules independently of
> ramification index. Kummer chart of a tame extension of Q_p with a generator of tame inertia.
> Rank-free exponents killing cup products for two sizes and sparse thick letters.

## `TameChart`

> A tame Kummer chart: Γ' is normal, p ∤ e, j(Γ') fixes some ϖ with ϖ^e = p, and some s in
> inertia has s^k z = ξ^k z, ξ ∈ Λ of order e modulo p.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 27)**

```lean
class TameChart extends KummerChart Γ where
  (zetaE : WittFq f) (tameGen : Γ) primitive : IsPrimitiveRoot (zetaE.coeff 0) e
  tameGen_pow_smul_z k : toGp (tameGen ^ k) • chart.z.1 = ↑(zetaE ^ k) * chart.z
  (isWeilPair_tameGen : IsWeilPair (toGp tameGen) 0) fixesLambda_tameGen_pow k :
    FixesLambda f (toGp (tameGen ^ k))
  (ϖ) apply_varpi (g : Γ') : toGp g.1 ϖ = ϖ
  (varpi_pow_eq : ϖ ^ e = p) (tame : ¬p ∣ e) [normal : Γ'.Normal]
```

## `exists_z_smul_eq_sum_tameGen`

> For a tame chart and q = ∑ a_k X^k in Z_p[X]: if q(β_{s,0}) = 0 on B ⊗ L (β = `linearFrob`,
> s = `tameGen`), then ∑ a_k s^k
> maps the Kisin module N into z·M, with M = `Lift.KummerChart.JumpLattice.kisinAinf`.

**Lemma**

For any parameter $x$, assuming $\mathord{\text{aeval}}\left(\mathord{\text{linearFrob}}\left(\mathord{\text{L.ρ}}, \mathord{\text{d.tameGen}}, 0\right), q\right)$ equals $0$ (denoted by $r$) and $x$ belongs to $\mathord{\text{L.kisinModule}}$ (denoted by $\mathord{\text{hx}}$), There exists parameter $y$ such that $y$ belongs to $\mathord{\text{L.kisinAinf}}$ and $\mathord{\text{d.z.1}} \cdot y$ equals $\sum_{k \in \mathord{\text{range}}\left(\mathord{\text{q.natDegree}} + 1\right)} \mathord{\text{q.coeff}}\left(k\right) \cdot \mathord{\text{inr}}\left(\mathord{\text{d.tameGen}}^{k}\right) \cdot x$.

$$
\begin{gathered}
\forall\, r : \mathord{\text{aeval}}\left(\mathord{\text{linearFrob}}\left(\mathord{\text{L.ρ}}, \mathord{\text{d.tameGen}}, 0\right), q\right) = 0,\; x,\; \mathord{\text{hx}} : x \in \mathord{\text{L.kisinModule}}, \\
\exists\, y,\quad y \in \mathord{\text{L.kisinAinf}} \land \mathord{\text{d.z.1}} \cdot y = \sum_{k \in \mathord{\text{range}}\left(\mathord{\text{q.natDegree}} + 1\right)} \mathord{\text{q.coeff}}\left(k\right) \cdot \mathord{\text{inr}}\left(\mathord{\text{d.tameGen}}^{k}\right) \cdot x
\end{gathered}
$$

**Lean declaration (line 43)**

```lean
lemma exists_z_smul_eq_sum_tameGen (r : aeval (linearFrob L.ρ d.tameGen 0) q = 0) {x} (hx : x ∈ L.kisinModule) :
    ∃ y ∈ L.kisinAinf, d.z.1 • y = ∑ k ∈ range (q.natDegree + 1), q.coeff k • inr (d.tameGen ^ k) • x
```

## `aeval_linearFrob_extLattice_eq_zero`

> Tame chart. If the polynomial q over Z_p kills (s, 0) on Y, then q·(X − 1) evaluated at
> β_{s,0} vanishes on B ⊗ Ỹ, for the extension Ỹ of the trivial lattice C by Y.

**Lemma**

$\mathord{\text{aeval}}\left(\mathord{\text{linearFrob}}\left(\mathord{\text{S.extLattice.ρ}}, \mathord{\text{d.tameGen}}, 0\right), q \cdot \left(X - 1\right)\right)$ equals $0$.

$$
\mathord{\text{aeval}}\left(\mathord{\text{linearFrob}}\left(\mathord{\text{S.extLattice.ρ}}, \mathord{\text{d.tameGen}}, 0\right), q \cdot \left(X - 1\right)\right) = 0
$$

**Lean declaration (line 67)**

```lean
lemma aeval_linearFrob_extLattice_eq_zero :
  aeval (linearFrob S.extLattice.ρ d.tameGen 0) (q * (X - 1)) = 0
```

## `killsCokernel_of_isKilledBy`

> Tame chart; S a side with jumps ≤ n, and a monic q over Z_p kills (s, 0) on Y. If e ≤ p^m, m(deg
> q + 1) ≤ κ and n + κ + 2 < p, then p^κ kills the cokernel
> (`Lift.KummerChart.PairingSide.KillsCokernel`) at every letter.

**Lemma**

For any parameter of type $\mathord{\text{q.Monic}}$ $\mathord{\text{hq}}$, parameter $\kappa$, $i$, assuming For any parameter $i$, For any parameter $u$, if $u$ belongs to $\mathord{\text{S.U}}\left(i\right)$, then $u$ is less than or equal to $n$ (denoted by $\mathord{\text{hn}}$) and $\mathord{\text{d.e}}$ is less than or equal to $p^{m}$ (denoted by $\mathord{\text{hm}}$) and $n + \kappa + 2$ is less than $p$ (denoted by $\mathord{\text{hp}}$) and $m \cdot \left(\mathord{\text{q.natDegree}} + 1\right)$ is less than or equal to $\kappa$ (denoted by $\mathord{\text{hc}}$), $\mathord{\text{S.KillsCokernel}}\left(i, \kappa, 0\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hn}} : \forall\, i,\quad \forall\, u,\quad u \in \mathord{\text{S.U}}\left(i\right) \Longrightarrow u \le n,\; \mathord{\text{hq}} : \mathord{\text{q.Monic}},\; \mathord{\text{hm}} : \mathord{\text{d.e}} \le p^{m},\; \kappa, i,\; \mathord{\text{hp}} : n + \kappa + 2 < p,\; \mathord{\text{hc}} : m \cdot \left(\mathord{\text{q.natDegree}} + 1\right) \le \kappa, \\
\mathord{\text{S.KillsCokernel}}\left(i, \kappa, 0\right)
\end{gathered}
$$

**Lean declaration (line 81)**

```lean
lemma killsCokernel_of_isKilledBy (hn : ∀ i, ∀ u ∈ S.U i, u ≤ n) (hq : q.Monic) (hm : d.e ≤
  p ^ m) {κ i} (hp : n + κ + 2 < p) (hc : m * (q.natDegree + 1) ≤ κ) : S.KillsCokernel i κ 0
```

## `Lift.exists_tameChart`

> If j: Γ → G_p is surjective, e divides p^f − 1 and p does not divide f, then there is a tame
> Kummer chart `Lift.TameChart` for j with ramification index e.

This declaration is shown in the original Lean. Missing expression.

**Lean declaration (line 124)**

```lean
lemma Lift.exists_tameChart {p e} [hp : ThePrime p] [Γ : GroupOverGp p] (hj : Function.Surjective
  Γ.overGp.toGp) (f : ℕ+) (hf : ¬p ∣ f) (he : e ∣ p ^ f.val - 1) : ∃ d : TameChart Γ, d.e = e := by
  obtain n := @not_dvd_pow_sub_one p _ f, NeZero.mk (ne_zero_of_dvd_ne_zero NeZero.out he)
  obtain ⟨⟨ϖ, hϖ⟩, a, Z⟩ := IsSepClosed.exists_pow_nat_eq (p : PadicAlgCl p) e,
    (HasEnoughRootsOfUnity.of_dvd (flatFq f) he).1
  obtain ⟨c, rfl, _, _, ⟨⟨⟩⟩⟩ := (@exists_chart_of_pow_mul_eq_neg p _ f ⟨ϖ, by
    simp [le_of_pow_le_pow_left₀ (NeZero.ne e), ← norm_pow, *, norm_p_lt_one.le]⟩ e (-1)
    (Subtype.ext (by simp [PadicComplex.coe_eq, ← map_pow, *]))).choose_spec.2 (-1) (by simp)
  set N := _ - 1
  obtain ⟨T, q, K⟩ := (hj.exists.1 <| exists_smul_teichmuller_eq _
    (isLocalGalois_padic.exists_inertia_smul_eq_of_pow_eq isUniformiser_ell) c.varpiFlat · c.e (by
    simp [PadicComplex.coe_eq, ← map_pow, *]) ·), (he.rec (by simp_all [pow_mul, div_pow,
    ← map_pow]) : ∀ g : Gp p, (g ϖ / ϖ) ^ N = 1), fun {g} ↦ by simpa using (@cycCharMod_eq_iff
    (Gp p) (PadicAlgCl p) _ _ _ N g _ _ _ 1), (fixes_roots_iff_fixesLambda · |>.1 <|
    apply_eq_self_of_mem_inertiaGroup n ·), ne_zero_pow NeZero.out (hϖ.trans_ne NeZero.out)
  let U : OpenSubgroup _ :=
    ⟨(cycCharMod _ N).ker, isOpen_ker_cycCharMod.1⟩ ⊓ ⟨_, isLocalGalois_padic.1.6 ϖ⟩
  have M {g} : g ∈ U ↔ c.FixesThetaZ g :=
    (K.trans (fixes_roots_iff_fixesLambda g)).and (by simp [*, c.z_eq_teichmuller, Subtype.ext_iff])
  have Pe {g} h : g ^ N ∈ U := ⟨pow_mem h _, by
    simp [*, @Function.Commute.iterate_eq_of_map_eq _ g (g ϖ / ϖ * ·) fun _ ↦ by aesop]⟩
  have : U.Normal := ⟨fun n c g ↦ by have := K.1 c.1 _ (q g⁻¹); simp_all [U, -K]⟩
  exact (T (a * c.varpiFlat) (by simp [mul_pow, ← map_pow, ← Subring.coe_pow, Z.1])).rec fun s i ↦
    ⟨@.mk _ _
    _ ⟨c, .comap toGp U, U.index_comap_of_surjective hj ▸ .of_dvd_left (IsPGroup.exists_card_dvd_pow
    (⟨1, ·.ind' fun g ↦ by simpa [← QuotientGroup.mk_pow, pow_mul] using Pe (K.2 fun
    _ e ↦ by simp [Function.Commute.iterate_eq_of_map_eq (map_pow g · _) _ (exists_apply_eq_pow n e
    g).choose_spec, pow_right_comm, pow_eq_pow_of_modEq ((Nat.modEq_sub NeZero.one_le).pow _)
    e])⟩)).choose_spec (.pow_left _ (hp.out.coprime_iff_not_dvd.2 (hp.out.not_dvd_mul hf n)).symm),
    by simp [M], hj.forall.2 (⟨⟨·, M.2 ·⟩, rfl⟩), by simpa using ⟨_, U.mem_nhds_one, .rfl⟩, fun l ↦
    by simpa using (T (epsTilt ^ l * c.varpiFlat) (by simp)).imp (by simp_all [↓← theta_smul,
    FixesLambda, c.z_eq_teichmuller, Chart.FixesThetaZ])⟩ _ s Z (by
    induction · <;> simp_all [pow_succ', mul_smul, c.z_eq_teichmuller]
    erw [WittVector.map_teichmuller]; ring!)
    (isWeilPair_zero_iff.2 i.1) (by simp [FixesLambda, *, pow_mem]) ϖ (·.2.2)
    hϖ (n ∘ (.trans · he)) (this.comap _), rfl⟩
```

## `killsCokernel_at_cut`

> Let the jump sets of S be bounded by β_i + W ≤ 2b − s_i. Under size inequalities, p^κE^{s_i}
> kills (`Lift.KummerChart.PairingSide.KillsCokernel`) at each cut letter i, where either s_i = 0 and
> β + W ≤ G at i^{p^t}, 1 ≤ t ≤ J, or the chart is unramified, p ≥ 5, s_i < β_i, s₀ ≤ κ + s_i.

**Lemma**

For any parameter $i$, parameter of type $\mathord{\text{cut}}\left(i\right)$ $c$, assuming For any parameter $i$, $n$, if $\beta\left(i\right) + W$ is less than or equal to $n$, then For any parameter $u$, if $u$ belongs to $\mathord{\text{S.U}}\left(i\right)$, then $u$ is less than or equal to $n$ (denoted by $w$), $\mathord{\text{S.KillsCokernel}}\left(i, \kappa, s\left(i\right)\right)$ holds.

$$
\begin{gathered}
\forall\, w : \forall\, i, n,\quad \beta\left(i\right) + W \le n \Longrightarrow \left(\forall\, u,\quad u \in \mathord{\text{S.U}}\left(i\right) \Longrightarrow u \le n\right),\; i,\; c : \mathord{\text{cut}}\left(i\right), \\
\mathord{\text{S.KillsCokernel}}\left(i, \kappa, s\left(i\right)\right)
\end{gathered}
$$

**Lean declaration (line 178)**

```lean
lemma killsCokernel_at_cut (w : ∀ i n, β i + W ≤ n → ∀ u ∈ S.U i, u ≤ n) i (c : cut i) :
  S.KillsCokernel i κ (s i)
```

## `SidePairing.scaledCupBounds_of_cut_windows`

**Lemma**

For any parameter $c$, $c'$, assuming For any parameter $i$, $s\left(i\right) + W$ is less than or equal to $p \cdot n$ (denoted by $\mathord{\text{hd}}$) and $51 \cdot \kappa$ is less than or equal to $e$ (denoted by $\mathord{\text{he}}$) and For any parameter of type $\mathord{\text{k.Letter}}$ $i$, There exists parameter $l$ such that $l$ belongs to $\mathord{\text{Set.Ioc}}\left(0, 2 \cdot J + 1\right)$ and $\mathord{\text{cut}}\left(\mathord{\text{i.stepBack}}\left(l\right)\right)$ holds (denoted by $\mathord{\text{hL}}$) and For any parameter $i$, $l$, if $\mathord{\text{cut}}\left(\mathord{\text{i.stepBack}}\left(l\right)\right)$ holds and (For any parameter $a$, if $a$ belongs to $\mathord{\text{Set.Ioo}}\left(0, l\right)$, then it is not the case that $\mathord{\text{cut}}\left(\mathord{\text{i.stepBack}}\left(a\right)\right)$ holds), then There exists parameter $t$ such that (For any parameter $a$, if $a$ is less than $l$, then $\varepsilon\left(\mathord{\text{i.stepBack}}\left(a\right)\right)$ equals $\varepsilon\left(\mathord{\text{i.stepBack}}\left(t\right)\right)$ or $\beta\left(\mathord{\text{i.stepBack}}\left(a\right)\right) + V$ is less than or equal to $\eta$) or ($\mathord{\text{k.IsUnramified}}$ holds and ($5$ is less than or equal to $p$ and ($s\left(\mathord{\text{i.stepBack}}\left(l\right)\right)$ equals $0$ and ($t + \left(J + 1\right)$ equals $l$ and (($s\left(i\right)$ equals $0$ or $t$ equals $0$) and ($\mathord{\text{s₀}} + G \cdot \left(\sum_{a \in \mathord{\text{range}}\left(J + 1\right)} p^{a}\right)$ is less than $\beta\left(\mathord{\text{i.stepBack}}\left(t\right)\right)$ and (For any parameter $a$, if $a$ is less than $l$ and $a$ does not equal $t$, then ($\varepsilon\left(\mathord{\text{i.stepBack}}\left(a\right)\right)$ does not equal $\varepsilon\left(\mathord{\text{i.stepBack}}\left(t\right)\right)$ or $\beta\left(\mathord{\text{i.stepBack}}\left(a\right)\right) + V$ is less than or equal to $\eta$) and (if $t$ is less than $a$, then $\beta\left(\mathord{\text{i.stepBack}}\left(a\right)\right) + W$ is less than or equal to $G$)))))))) (denoted by $H$), $\mathord{\text{h.ScaledCupBounds}}\left(e, c, c'\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hd}} : \forall\, i,\quad s\left(i\right) + W \le p \cdot n,\; \mathord{\text{he}} : 51 \cdot \kappa \le e,\; \mathord{\text{hL}} : \forall\, i : \mathord{\text{k.Letter}},\quad \exists\, l,\quad l \in \mathord{\text{Set.Ioc}}\left(0, 2 \cdot J + 1\right) \land \mathord{\text{cut}}\left(\mathord{\text{i.stepBack}}\left(l\right)\right),\; H : \forall\, i, l,\quad \mathord{\text{cut}}\left(\mathord{\text{i.stepBack}}\left(l\right)\right) \Longrightarrow \left(\forall\, a,\quad a \in \mathord{\text{Set.Ioo}}\left(0, l\right) \Longrightarrow \neg \mathord{\text{cut}}\left(\mathord{\text{i.stepBack}}\left(a\right)\right)\right) \Longrightarrow \left(\exists\, t,\quad \left(\forall\, a,\quad a < l \Longrightarrow \varepsilon\left(\mathord{\text{i.stepBack}}\left(a\right)\right) = \varepsilon\left(\mathord{\text{i.stepBack}}\left(t\right)\right) \lor \beta\left(\mathord{\text{i.stepBack}}\left(a\right)\right) + V \le \eta\right) \lor \mathord{\text{k.IsUnramified}} \land 5 \le p \land s\left(\mathord{\text{i.stepBack}}\left(l\right)\right) = 0 \land t + \left(J + 1\right) = l \land \left(s\left(i\right) = 0 \lor t = 0\right) \land \mathord{\text{s₀}} + G \cdot \left(\sum_{a \in \mathord{\text{range}}\left(J + 1\right)} p^{a}\right) < \beta\left(\mathord{\text{i.stepBack}}\left(t\right)\right) \land \left(\forall\, a,\quad a < l \Longrightarrow a \ne t \Longrightarrow \left(\varepsilon\left(\mathord{\text{i.stepBack}}\left(a\right)\right) \ne \varepsilon\left(\mathord{\text{i.stepBack}}\left(t\right)\right) \lor \beta\left(\mathord{\text{i.stepBack}}\left(a\right)\right) + V \le \eta\right) \land \left(t < a \Longrightarrow \beta\left(\mathord{\text{i.stepBack}}\left(a\right)\right) + W \le G\right)\right)\right),\; c, c', \\
\mathord{\text{h.ScaledCupBounds}}\left(e, c, c'\right)
\end{gathered}
$$

**Lean declaration (line 199)**

```lean
lemma SidePairing.scaledCupBounds_of_cut_windows (hd : ∀ i, s i + W ≤ p * n) (he : 51 * κ ≤ e) (hL :
  ∀ i : k.Letter, ∃ l ∈ Set.Ioc 0 (2 * J + 1), cut (i.stepBack l)) (H : ∀ i l, cut (i.stepBack l) →
  (∀ a ∈ Set.Ioo 0 l, ¬cut (i.stepBack a)) → ∃ t, (∀ a < l, ε (i.stepBack a) = ε (i.stepBack t) ∨
  β (i.stepBack a) + V ≤ η) ∨ k.IsUnramified ∧ 5 ≤ p ∧ s (i.stepBack l) = 0 ∧
  t + (J + 1) = l ∧ (s i = 0 ∨ t = 0) ∧ s₀ + G * ∑ a ∈ range (J + 1), p ^ a < β (i.stepBack t) ∧
  ∀ a < l, a ≠ t → (ε (i.stepBack a) ≠ ε (i.stepBack t) ∨ β (i.stepBack a) + V ≤ η) ∧
  (t < a → β (i.stepBack a) + W ≤ G)) c c' : h.ScaledCupBounds e c c'
```

## `SidePairing.scaledCupBounds_sparse_thick`

> Sparse thick letters. Paired sides have jump sets in opposite windows [−η, η] ∪ ±[β_i, β_i + V],
> β_i = b or G, G + V ≤ η, no three β = b at gaps in [1, J]; signs constant, or unramified with p ≥ 7.
> Under size inequalities `Lift.Pairing.ScaledCupBounds` holds with exponent 10⁴X(J + 1).
> 
> Rank-free exponents for crystalline classes at large weights.

**Lemma**

For any parameter $c$, $c'$, assuming ($\mathord{\text{IsUnramified}}$ holds and $7$ is less than or equal to $p$) or (For any parameter $i$, $i'$, $\varepsilon\left(i\right)$ equals $\varepsilon\left(i'\right)$) (denoted by $\mathord{\text{hε}}$) and $G + V$ is less than or equal to $\eta$ (denoted by $\mathord{\text{hG}}$) and $11 \cdot \left(p^{J} + 1\right) \cdot W$ is less than or equal to $b$ (denoted by $\mathord{\text{hb}}$) and For any parameter $i$, For any parameter $s$, if $s$ belongs to $\mathord{\text{Icc}}\left(1, J\right)$, then For any parameter $t$, if $t$ belongs to $\mathord{\text{Icc}}\left(1, J\right)$ and $T\left(i\right)$ holds and $T\left(\left(\mathord{\text{k.letterFrob}}^{s}\right)\left(i\right)\right)$ holds, then it is not the case that $T\left(\left(\mathord{\text{k.letterFrob}}^{s + t}\right)\left(i\right)\right)$ holds (denoted by $\mathord{\text{hth}}$) and $4 \cdot \left(J + 1 + \mathord{\text{k.differentExp}} + \mathord{\text{p.log}}\left(2 \cdot b\right)\right) \cdot W$ is less than or equal to $X$ (denoted by $\mathord{\text{he}}$), $\mathord{\text{h.ScaledCupBounds}}\left(10^{4} \cdot \left(X \cdot \left(J + 1\right)\right), c, c'\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hε}} : \mathord{\text{IsUnramified}} \land 7 \le p \lor \left(\forall\, i, i',\quad \varepsilon\left(i\right) = \varepsilon\left(i'\right)\right),\; \mathord{\text{hG}} : G + V \le \eta,\; \mathord{\text{hb}} : 11 \cdot \left(p^{J} + 1\right) \cdot W \le b,\; \mathord{\text{hth}} : \forall\, i,\quad \forall\, s,\quad s \in \mathord{\text{Icc}}\left(1, J\right) \Longrightarrow \left(\forall\, t,\quad t \in \mathord{\text{Icc}}\left(1, J\right) \Longrightarrow T\left(i\right) \Longrightarrow T\left(\left(\mathord{\text{k.letterFrob}}^{s}\right)\left(i\right)\right) \Longrightarrow \neg T\left(\left(\mathord{\text{k.letterFrob}}^{s + t}\right)\left(i\right)\right)\right),\; \mathord{\text{he}} : 4 \cdot \left(J + 1 + \mathord{\text{k.differentExp}} + \mathord{\text{p.log}}\left(2 \cdot b\right)\right) \cdot W \le X,\; c, c', \\
\mathord{\text{h.ScaledCupBounds}}\left(10^{4} \cdot \left(X \cdot \left(J + 1\right)\right), c, c'\right)
\end{gathered}
$$

**Lean declaration (line 253)**

```lean
lemma SidePairing.scaledCupBounds_sparse_thick (hε : IsUnramified ∧ 7 ≤ p ∨ ∀ i i', ε i = ε i')
  (hG : G + V ≤ η) (hb : 11 * (p ^ J + 1) * W ≤ b) (hth : ∀ i, ∀ s ∈ Icc 1 J, ∀ t ∈ Icc 1 J, T i →
  T ((k.letterFrob ^ s) i) → ¬T ((k.letterFrob ^ (s + t)) i)) (he : 4 * (J + 1 + k.differentExp +
  p.log (2 * b)) * W ≤ X) c c' : h.ScaledCupBounds (10 ^ 4 * (X * (J + 1))) c c'
```

## `SidePairing.scaledCupBounds_two_sizes`

**Lemma**

For any parameter of type $\mathord{\text{IsUnramified}}$ $\mathord{\text{hk}}$, parameter $c$, $c'$, assuming $7$ is less than or equal to $p$ (denoted by $\mathord{\text{hp}}$) and $5 \cdot W$ is less than or equal to $G$ (denoted by $\mathord{\text{h₀}}$) and $G$ is less than or equal to $b$ (denoted by $\mathord{\text{hG}}$) and $b$ is less than $K \cdot p^{2}$ and ($2 \cdot G$ is less than $K \cdot p$ and $W$ is less than or equal to $K$) (denoted by $\mathord{\text{hb}}$), $\mathord{\text{h.ScaledCupBounds}}\left(10^{4} \cdot \left(K \cdot \left(\mathord{\text{p.log}}\left(2 \cdot b\right) + 1\right)\right), c, c'\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hk}} : \mathord{\text{IsUnramified}},\; \mathord{\text{hp}} : 7 \le p,\; \mathord{\text{h₀}} : 5 \cdot W \le G,\; \mathord{\text{hG}} : G \le b,\; \mathord{\text{hb}} : b < K \cdot p^{2} \land 2 \cdot G < K \cdot p \land W \le K,\; c, c', \\
\mathord{\text{h.ScaledCupBounds}}\left(10^{4} \cdot \left(K \cdot \left(\mathord{\text{p.log}}\left(2 \cdot b\right) + 1\right)\right), c, c'\right)
\end{gathered}
$$

**Lean declaration (line 273)**

```lean
lemma SidePairing.scaledCupBounds_two_sizes (hk : IsUnramified) (hp : 7 ≤ p) (h₀ : 5 * W ≤ G) (hG :
  G ≤ b) (hb : b < K * p ^ 2 ∧
  2 * G < K * p ∧ W ≤ K) c c' : h.ScaledCupBounds (10 ^ 4 * (K * (p.log (2 * b) + 1))) c c'
```

## Lean context

```lean
namespace Lift

open KummerChart JumpLattice WittVector Submodule FrobGroup Module Finset Polynomial LinearMap
  PairingSide algebraMap

variable {p : outParam ℕ} [ThePrime p] (Γ : outParam (GroupOverGp p))

namespace TameChart

variable [Γ] {d : TameChart Γ} {O} {L : d.JumpLattice O} {n m : ℕ} {q : ℤ_[p][X]} {S :
  PairingSide O} (hK : IsKilledBy S.ρ d.tameGen 0 (q.map (algebraMap _ O)))

include hK

end TameChart

end Lift

namespace Lift.KummerChart.PairingSide

open Finset

variable {p} [j : ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} {S S' :
  PairingSide O} (h : S.SidePairing S') {cut T : Letter → Prop} [DecidablePred T] {ε :
  Letter → ℤˣ} {s β : Letter → ℕ} {η V W X κ b n J s₀ G e K : ℕ} (hW : V + 4 * η ≤ W) (hU : ∀ i,
  IsInJumpWindow η (-ε i) (β i) V (S.U i) ∧ IsInJumpWindow η (ε i) (β i) V (S'.U i)) (hX :
  (J + 1 + k.differentExp + p.log (2 * b)) * n + k.differentExp * G ≤ X) (hκ : 12 * (J + 1)
  * X < κ) (hδ : k.e * (2 * b) ≤ p ^ (J + 1) * X) (h₈ : 8 * k.e ≤ p ^ (J + 1)) (hη : 1 ≤ η) (hs : W
  ≤ n ∧ W ≤ G ∧ ∀ i, β i + s i + W ≤ 2 * b) (hy : G ≤ (p - 1) * n) (hK : ∀ i, cut i → s i = 0 ∧ (∀ t
  ∈ Icc 1 J, β ((k.letterFrob ^ t) i) + W ≤ G) ∨ s i < β i ∧ IsUnramified ∧ 5 ≤ p ∧ s₀ ≤
  κ + s i) (hz : 5 ≤ p → ∀ i, β i + W ≤ (p - 3) * s₀) (hβ : β = fun i ↦ ite (T i) b G)

include hs hz hy hδ h₈ hX hκ hK

include hW hη hU

variable (cut s b n J s₀ G) in

omit hs hz hy hX hκ hK

include hβ

omit hδ h₈ in
```
