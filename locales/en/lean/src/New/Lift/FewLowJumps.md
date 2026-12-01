# Mathematical notes on `FewLowJumps.lean`

Source file `src/New/Lift/FewLowJumps.lean`

Declarations identified: 4.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Length bound for crystalline classes with few low weights (see
> New.Lift.ExponentTheorems).
> 
> This file: Colength bound for constants lifting to deep points; cup products vanish on that
> submodule.

## `deepConstants`

> The images in W(C^♭) ⊗ C of the x in `Lift.KummerChart.PairingSide.deepElements` i c that lie at
> the letter i with exponents t − u at E and −u at φ^a E, a ≥ 1.

**Definition**

Given parameter $t$, $c$, define $\mathord{\text{deepConstants}}\left(t, c\right)$ as $\left(\mathord{\text{locKisinPart}}\left(\mathord{\text{withExponents}}\left(i, \mathord{\text{raisedAtE}}\left(t\right)\right)\right) \sqcap \mathord{\text{S.deepElements}}\left(i, c\right)\right).\mathord{\text{map}}\left(\mathord{\text{S.projTrivLoc}}\right)$.

$$
\mathord{\text{deepConstants}}\left(t, c\right) = \left(\mathord{\text{locKisinPart}}\left(\mathord{\text{withExponents}}\left(i, \mathord{\text{raisedAtE}}\left(t\right)\right)\right) \sqcap \mathord{\text{S.deepElements}}\left(i, c\right)\right).\mathord{\text{map}}\left(\mathord{\text{S.projTrivLoc}}\right)
$$

**Lean declaration (line 20)**

```lean
noncomputable def deepConstants t c :=
  (locKisinPart (withExponents i (raisedAtE t)) ⊓ S.deepElements i c).map S.projTrivLoc
```

## `relLength_deepConstants_le`

> Unramified chart: raising the depth from c ≥ −u to c' at φ^a E only (c'_a antitone, no
> multiple of p in any (c_0(v), c_0(v)+p^a), cost ≤ A per line, plus B if |u| ≤ η) shrinks
> `Lift.KummerChart.PairingSide.deepConstants` by length ≤ A·r + B·n.

**Lemma**

For any parameter $i'$, parameter $a$, $A$, $B$, parameter of type $\mathord{\text{AntitoneOn}}\left(c'\left(a\right), \mathord{\text{S.U}}\left(i'\right)\right)$ $\mathord{\text{ho}}$, assuming $\mathord{\text{i.stepBack}}\left(a\right)$ equals $i'$ (denoted by $f$) and For any parameter $v$, For any parameter $n$, if $n$ belongs to $\mathord{\text{Ioo}}\left(c\left(0, v\right), c\left(0, v\right) + p^{a}\right)$, then it is not the case that $\uparrow p$ divides $n$ (denoted by $\mathord{\text{ha}}$) and For any parameter $b$, For any parameter $u$, if $u$ belongs to $\mathord{\text{S.U}}\left(\mathord{\text{i.stepBack}}\left(b\right)\right)$, then $-u$ is less than or equal to $c\left(b, u\right)$ and (if $b$ does not equal $a$, then $c'\left(b, u\right)$ is less than or equal to $c\left(b, u\right)$) (denoted by $\mathord{\text{hc}}$) and For any parameter $u$, if $u$ belongs to $\mathord{\text{S.U}}\left(i'\right)$, then $\sum_{n \in \mathord{\text{Ico}}\left(c\left(a, u\right), c'\left(a, u\right)\right)} \mathord{\text{cost}}\left(a, n\right)$ is less than or equal to $A + \mathord{\text{ite}}\left(u \in \mathord{\text{Icc}}\left(-\uparrow \eta, \uparrow \eta\right), B, 0\right)$ (denoted by $\mathord{\text{hA}}$), $\mathord{\text{relLength}}\left(\mathord{\text{S.deepConstants}}\left(i, 0, c\right), \mathord{\text{S.deepConstants}}\left(i, 0, c'\right)\right)$ is less than or equal to $\uparrow \left(A \cdot r\left(i'\right) + B \cdot n\left(i'\right)\right)$.

$$
\begin{gathered}
\forall\, i',\; a, A, B,\; f : \mathord{\text{i.stepBack}}\left(a\right) = i',\; \mathord{\text{ha}} : \forall\, v,\quad \forall\, n,\quad n \in \mathord{\text{Ioo}}\left(c\left(0, v\right), c\left(0, v\right) + p^{a}\right) \Longrightarrow \neg \uparrow p \mid n,\; \mathord{\text{hc}} : \forall\, b,\quad \forall\, u,\quad u \in \mathord{\text{S.U}}\left(\mathord{\text{i.stepBack}}\left(b\right)\right) \Longrightarrow -u \le c\left(b, u\right) \land \left(b \ne a \Longrightarrow c'\left(b, u\right) \le c\left(b, u\right)\right),\; \mathord{\text{ho}} : \mathord{\text{AntitoneOn}}\left(c'\left(a\right), \mathord{\text{S.U}}\left(i'\right)\right),\; \mathord{\text{hA}} : \forall\, u,\quad u \in \mathord{\text{S.U}}\left(i'\right) \Longrightarrow \sum_{n \in \mathord{\text{Ico}}\left(c\left(a, u\right), c'\left(a, u\right)\right)} \mathord{\text{cost}}\left(a, n\right) \le A + \mathord{\text{ite}}\left(u \in \mathord{\text{Icc}}\left(-\uparrow \eta, \uparrow \eta\right), B, 0\right), \\
\mathord{\text{relLength}}\left(\mathord{\text{S.deepConstants}}\left(i, 0, c\right), \mathord{\text{S.deepConstants}}\left(i, 0, c'\right)\right) \le \uparrow \left(A \cdot r\left(i'\right) + B \cdot n\left(i'\right)\right)
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma relLength_deepConstants_le {i'} a A B (f : i.stepBack a = i') (ha : ∀ v, ∀ n ∈ Ioo (c 0 v) (c
  0 v + p ^ a), ¬↑p ∣ n) (hc : ∀ b, ∀ u ∈ S.U (i.stepBack b), -u ≤ c b u ∧ (b ≠ a → c' b u ≤ c b u))
  (ho : AntitoneOn (c' a) (S.U i')) (hA : ∀ u ∈ S.U i', ∑ n ∈ Ico (c a u) (c' a u), cost a n ≤ A +
  ite (u ∈ Icc (-↑η) ↑η) B 0) : relLength (S.deepConstants i 0 c) (S.deepConstants i 0 c') ≤
  ↑(A * r i' + B * n i')
```

## `exists_relLength_deepConstants_le`

> Unramified chart, p ≥ 5, jumps in the windows, p away from 0 and ±b_i: the constants at i
> lifting to points of `kisinLoc` of the stated sign-dependent depth have colength ≤ (2a+1)n_i +
> 3(W+1)r_{i−1} + 6a·n_{i−1}; n, r bound f times the low and total jump counts.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 101)**

```lean
lemma exists_relLength_deepConstants_le i : relLength (S.constantAt i).range
  (S.deepConstants i 0 (if ε i = 1 then raisedAtE (2 * a + η) else fun l u ↦
  if l = 1 then W + 1 - u + if |u| ≤ η then 2 * a else 0 else if l = 0 then b i + W + 2 * a else
  -u)) ≤ ↑((2 * a + 1) * n i + (3 * (W + 1) * r (i.stepBack 1) + 6 * a * n (i.stepBack 1))) := by
  have U (n : ℕ) : ∑ m ∈ Ico (0 : ℤ) (n + 1), cost 0 m = padicValNat p n.factorial := by
    induction n <;> simp_all [↓← insert_Ico_right_eq_Ico_add_one, add_nonneg, cost, IsUnramified,
      Nat.factorial, padicValNat.mul]; rfl
  have h₁ : ∀ t, -↑η ≤ t → t ≤ 0 → relLength (S.constantAt i).range (S.deepConstants i t
    (raisedAtE (2 * a + η))) ≤ ↑(a * ∑ u ∈ Ico (-↑η) t, k.f * S.jumpMultiplicity i u) := by
    have X s d m H : p ^ s • S.constantAt i d ∈ S.deepConstants i m (raisedAtE (2 * a + η)) :=
      (pointsOver_nonempty_of_noMultipleNear
      (pointsOver_nonempty_of_killsCokernel (killsCokernel_of_isUnramified
      s (a - s) (by grw [← le_add_tsub]; grind) hk hp) d) (hs i) _ (by grind)).rec fun x ⟨a, b, c,
      d⟩ ↦ ⟨⟨x, a⟩, ⟨mem_withExponents_of_le c H, by simp [b, nsmul_mem], d⟩, by simp [b, hk.2]⟩
    refine Int.leInduction (fun _ ↦ by simpa [IsConcreteLE.le_iff]
      using (X 0 · _ (by grind))) fun t ht ih h₀ ↦ ?_
    rw [← sum_Ico_add_eq_sum_Ico_add_one ht, mul_add]
    refine relLength_trans (ih (by lia))
      ((relLength_comap ..).ge.trans (relLength_le_of_relations _ (fun x ⟨_, ⟨d, e⟩, _⟩ ↦
      by simpa [e] using X a d _ (by clear * - h₀; simp; grind)) fun x l ↦ ?_))
    peel 3 exists_comb_of_jumpMultiplicity_le _ hk (sum_le_sum fun _ _ ↦
      jump_extension_le _ (by omega)) 0 i rfl (by simp [raisedAtE]) x (l · |>.1.1) with b m
    rw [sup_of_le_right fun _ e ↦ mem_withExponents_of_le e (by clear * -; grind)] at m
    exact ⟨_, (sum_smul_mem _ b fun j _ ↦ (l j).1.2).rec fun x s ↦
      ⟨mem_withExponents_of_le (mem_withExponents_of_deep m s) (by clear * - h₀; grind), x, s⟩, rfl⟩
  specialize h₁ 0 (by lia) le_rfl
  grw [Ico_subset_Icc_self, η.cast_nonneg, hn] at h₁
  split
  exact h₁.trans (mod_cast by lia)
  obtain ⟨q, h₀, -⟩ := existsUnique_add_zsmul_mem_Ico (natCast_pos.2 p.pos_of_neZero) 0
    (b i + W + 2 * a)
  simp [IsInJumpWindow] at hU h₀
  refine relLength_trans ((relLength_trans h₁ (relLength_deepConstants_le (fun l u ↦
    raisedAtE (q * p + u) l u) hk hn hr 0 0 (a + 1)
    rfl ?_ ?_ ?_ fun u hu ↦ ?_)).trans (mod_cast ?_)) (relLength_deepConstants_le _ hk hn hr _ _ _
    rfl (fun _ n x ↦ (not_dvd_iff_lt_mul_succ _ ?_).2 ⟨q, ?_⟩) ?_ ?_ fun u hu ↦ (sum_le_card_nsmul _
    _ _ fun y e ↦ cost_le_of_isUnramified hk (hs (i.stepBack 1) y ?_)).trans ?_) <;> clear h₁
  any_goals grind [card_Ico, AntitoneOn]
  split
  exact (sum_le_sum_of_subset (by grind)).trans ((U (q * p).toNat).trans_le
    (le_of_mul_le_mul_left (by rw [sub_one_mul_padicValNat_factorial]; grind [tsub_mul]) (by lia)))
  exact sum_nonpos fun y e ↦ cost_le_of_isUnramified hk fun d ↦ hs i y (by
    grind [le_of_dvd (by grind) ((dvd_mul_left _ q).sub d)]) d
```

## `exists_scaledCupBounds_few_low_jumps`

> Few low jumps (unramified chart, p ≥ 5, window and gap hypotheses; n_i, r_i bound f times
> the low, all jumps at i): on a ℤ_p-submodule of C of colength ≤ 11Σ_i(n_i(a+1) + r_i(W+1)),
> α(d) ∪-pairs to a coboundary with every α'(c) of paired sides with opposite windows.

**Lemma**

assuming $1$ is less than or equal to $\eta$ (denoted by $\mathord{\text{hη}}$), There exists parameter of type $\mathord{\text{Submodule}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{\_}}\right)$ $V$ such that $\mathord{\text{relLength}}\left(\top, V\right)$ is less than or equal to $\uparrow \left(11 \cdot \left(\sum_{i} \left(n\left(i\right) \cdot \left(a + 1\right) + r\left(i\right) \cdot \left(W + 1\right)\right)\right)\right)$ and (For any parameter $T$, parameter of type $\mathord{\text{SidePairing}}\left(T, S\right)$ $P$, parameter $c$, if (For any parameter $i$, $\mathord{\text{IsInJumpWindow}}\left(\eta, -\varepsilon\left(i\right), b\left(i\right), W, \mathord{\text{T.U}}\left(i\right)\right)$ holds), then For any parameter $d$, if $d$ belongs to $V$, then $\mathord{\text{P.ScaledCupBounds}}\left(0, c, d\right)$ holds).

$$
\begin{gathered}
\forall\, \mathord{\text{hη}} : 1 \le \eta, \\
\exists\, V : \mathord{\text{Submodule}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{\_}}\right),\quad \mathord{\text{relLength}}\left(\top, V\right) \le \uparrow \left(11 \cdot \left(\sum_{i} \left(n\left(i\right) \cdot \left(a + 1\right) + r\left(i\right) \cdot \left(W + 1\right)\right)\right)\right) \land \left(\forall\, T,\;P : \mathord{\text{SidePairing}}\left(T, S\right),\;c,\quad \left(\forall\, i,\quad \mathord{\text{IsInJumpWindow}}\left(\eta, -\varepsilon\left(i\right), b\left(i\right), W, \mathord{\text{T.U}}\left(i\right)\right)\right) \Longrightarrow \left(\forall\, d,\quad d \in V \Longrightarrow \mathord{\text{P.ScaledCupBounds}}\left(0, c, d\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 148)**

```lean
lemma exists_scaledCupBounds_few_low_jumps (hη : 1 ≤ η) : ∃ V : Submodule ℤ_[p] _, relLength ⊤ V ≤
  ↑(11 * ∑ i, (n i * (a + 1) + r i * (W + 1))) ∧ ∀ T (P : SidePairing T S) c, (∀ i,
  IsInJumpWindow η (-ε i) (b i) W (T.U i)) → ∀ d ∈ V, P.ScaledCupBounds 0 c d
```

## Lean context

```lean
open Int Finset Submodule Lift.KummerChart JumpLattice

namespace Lift.KummerChart.PairingSide

attribute [-instance] NormedAlgebra.toAlgebra

variable {p} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} (S : PairingSide O) (i :
  Letter)

attribute [local grind =] stepBack_zero

variable {S : PairingSide O} {i : Letter} {c : ℕ → ℤ → ℤ} (c' : ℕ → ℤ → ℤ) (hk : IsUnramified)
  (hp : 5 ≤ p) {a η W : ℕ} {b n r : _ → ℕ} {ε : _ → _} (ha : ∀ i, b i + W + η ≤ (p - 3) * a) (hb :
  ∀ i, 6 * (a + η + W) < b i) (hs : ∀ i, NoMultipleNear p (6 * (a + η + W)) (b i)) (hU : ∀ i,
  IsInJumpWindow η (ε i) (b i) W (S.U i)) (hn : ∀ i, ∑ u ∈ Icc (-↑η) ↑η,
  k.f * S.jumpMultiplicity i u ≤ n i) (hr : ∀ i, ∑ u ∈ S.U i, k.f * S.jumpMultiplicity i u ≤ r i)

include hk hn hr in

include hk hp ha hb hs hU hn hr
```
