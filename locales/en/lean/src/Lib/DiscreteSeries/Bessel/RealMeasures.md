# Mathematical notes on `RealMeasures.lean`

Source file `src/Lib/DiscreteSeries/Bessel/RealMeasures.lean`

Declarations identified: 16.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Known result: Bessel subgroup of a real unitary group, with coordinates, Haar measure and Bessel
> functions. No Bessel model is constructed in these files. They give only coordinates and
> Lebesgue–Haar measure on the unipotent radical, a measure on the Bessel subgroup that unfolds the
> quotient, and Bessel functions for a compact small group with the invariance of their norms. Source:
> for the setting, H. Xue, Bessel models for real unitary groups: the tempered case, Duke Math. J. 172
> (2023) 995-1031; R. Beuzart-Plessis, Astérisque 418 (2020).
> 
> This file: Haar measure on unipotent subgroups is Lebesgue in free entries, bi-invariant,
> conjugation-invariant. Haar measures on the real unitary group are σ-finite.

## `mem_besselU0_iff_apply`

**Lemma**

For any parameter of type $\mathord{\text{𝔰.G₁}}$ $u$, $u$ belongs to $\mathord{\text{besselU0}}$ if and only if (For any parameter $i$, $j$, if ($\mathord{\text{level}}\left(j\right)$ is less than or equal to $\mathord{\text{level}}\left(i\right)$ or $j$ belongs to $\mathord{\text{Set.range}}\left(\mathord{\text{𝔰.besselFrame}}\right)$), then $\mathord{\text{u.1.1}}\left(i, j\right)$ equals $\left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(i, j\right)$).

$$
\begin{gathered}
\forall\, u : \mathord{\text{𝔰.G₁}}, \\
u \in \mathord{\text{besselU0}} \iff \left(\forall\, i, j,\quad \mathord{\text{level}}\left(j\right) \le \mathord{\text{level}}\left(i\right) \lor j \in \mathord{\text{Set.range}}\left(\mathord{\text{𝔰.besselFrame}}\right) \Longrightarrow \mathord{\text{u.1.1}}\left(i, j\right) = \left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(i, j\right)\right)
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma mem_besselU0_iff_apply {u : 𝔰.G₁} : u ∈ besselU0 ↔ ∀ i j, level j ≤ level i ∨ j ∈ Set.range
  𝔰.besselFrame → u.1.1 i j = (1 : Matrix ..) i j
```

## `continuous_embedH`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{@}\mathord{\text{embedH}}\left(\mathord{\text{𝔰}}\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{@}\mathord{\text{embedH}}\left(\mathord{\text{𝔰}}\right)\right)
$$

**Lean declaration (line 26)**

```lean
@[fun_prop] lemma continuous_embedH :
  Continuous (@embedH 𝔰)
```

## `IsUnimodularHaar`

> The measure ν on the subgroup S of G₁ is a σ-finite Haar measure, right and inversion
> invariant, with a cutoff: a measurable weight on G₁ of integral 1 on each S-orbit.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 31)**

```lean
class IsUnimodularHaar (ν : Measure S) : Prop extends ν.IsHaarMeasure, ν.IsMulRightInvariant,
  ν.IsInvInvariant, SigmaFinite ν, HasCutoff ν 𝔰.G₁
```

## `exists_dilation`

> For T ≥ 1 some d in G₁ has ‖d‖ ≤ T^ϱ, conjugation u ↦ d⁻¹ud multiplies the entry (i, j) by
> T^{lev i − lev j}, and ‖d⁻¹ud‖ ≤ 1 + N²‖u‖/T for u in 𝖴, N the rank of G₁.

**Lemma**

assuming $1$ is less than or equal to $T$ (denoted by $\mathord{\text{hT}}$), There exists parameter of type $\mathord{\text{𝔰.G₁}}$ $d$ such that $\left\lVert \mathord{\text{d.1.1}} \right\rVert$ is less than or equal to $T^{\mathord{\text{𝔰.ϱ}}}$ and ((For any parameter $u$, $i$, $j$, $\left(d^{-1} \cdot u \cdot d\right).1.1\left(i, j\right)$ equals $T^{\left(\mathord{\text{level}}\left(i\right) - \mathord{\text{level}}\left(j\right) : \mathbb{Z}\right)} \cdot \mathord{\text{u.1.1}}\left(i, j\right)$) and (For any parameter $u$, if $u$ belongs to $\mathord{\text{besselU}}$, then $\left\lVert \left(d^{-1} \cdot u \cdot d\right).1.1 \right\rVert$ is less than or equal to $1 + \mathord{\text{𝔰.r}}^{2} \cdot \frac{\left\lVert \mathord{\text{u.1.1}} \right\rVert}{T}$)).

$$
\begin{gathered}
\forall\, \mathord{\text{hT}} : 1 \le T, \\
\exists\, d : \mathord{\text{𝔰.G₁}},\quad \left\lVert \mathord{\text{d.1.1}} \right\rVert \le T^{\mathord{\text{𝔰.ϱ}}} \land \left(\forall\, u, i, j,\quad \left(d^{-1} \cdot u \cdot d\right).1.1\left(i, j\right) = T^{\left(\mathord{\text{level}}\left(i\right) - \mathord{\text{level}}\left(j\right) : \mathbb{Z}\right)} \cdot \mathord{\text{u.1.1}}\left(i, j\right)\right) \land \left(\forall\, u,\quad u \in \mathord{\text{besselU}} \Longrightarrow \left\lVert \left(d^{-1} \cdot u \cdot d\right).1.1 \right\rVert \le 1 + \mathord{\text{𝔰.r}}^{2} \cdot \frac{\left\lVert \mathord{\text{u.1.1}} \right\rVert}{T}\right)
\end{gathered}
$$

**Lean declaration (line 36)**

```lean
lemma exists_dilation (hT : 1 ≤ T) : ∃ d : 𝔰.G₁, ‖d.1.1‖ ≤ T ^ 𝔰.ϱ ∧
  (∀ u i j, (d⁻¹ * u * d).1.1 i j = T ^ (level i - level j : ℤ) * u.1.1 i j)
  ∧ ∀ u ∈ besselU, ‖(d⁻¹ * u * d).1.1‖ ≤ 1 + 𝔰.r ^ 2 * (‖u.1.1‖ / T)
```

## `measurePreserving_conj_bessel`

> Let S be the subgroup of G₁ of elements that agree with the identity matrix at a given set
> of positions, normalised by the Bessel subgroup `besselS`. Then conjugation by any s in the
> Bessel subgroup preserves every Haar measure μ on S.

**Lemma**

For any parameter $\mu$, $s$, assuming an instance of $\mathord{\text{IsHaarMeasure}}\left(\mu\right)$ is available and $\mathord{\text{besselS}}$ is less than or equal to $\mathord{\text{normalizer}}\left(S\right)$ (denoted by $n$) and $s$ belongs to $\mathord{\text{besselS}}$ (denoted by $h$), $\mathord{\text{MeasurePreserving}}\left(u : S \mapsto \left\langle s \cdot \mathord{\text{u.1}} \cdot s^{-1}, n\left(h, u\right).1\left(\mathord{\text{u.2}}\right) \right\rangle, \mu, \mu\right)$ holds.

$$
\begin{gathered}
\forall\, \mu, s,\; \left[\mathord{\text{IsHaarMeasure}}\left(\mu\right)\right],\; n : \mathord{\text{besselS}} \le \mathord{\text{normalizer}}\left(S\right),\; h : s \in \mathord{\text{besselS}}, \\
\mathord{\text{MeasurePreserving}}\left(u : S \mapsto \left\langle s \cdot \mathord{\text{u.1}} \cdot s^{-1}, n\left(h, u\right).1\left(\mathord{\text{u.2}}\right) \right\rangle, \mu, \mu\right)
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
lemma measurePreserving_conj_bessel {μ s} [IsHaarMeasure μ] (n : besselS ≤ normalizer S) (h :
  s ∈ besselS) : MeasurePreserving (fun u : S ↦ ⟨s * u.1 * s⁻¹, (n h u).1 u.2⟩) μ μ
```

## `exists_measurePreserving_freeEntries`

**Lemma**

For any parameter of type $\mathord{\text{𝔰.G₁}}$ $g$, assuming For any parameter $a$, $i$, $p\left(\left(a, i\right)\right)$ holds if and only if (it is not the case that $P\left(\mathord{\text{.inl}}\left(a\right), i\right)$ holds and $\mathord{\text{level}}\left(i\right)$ is less than $2 \cdot \mathord{\text{𝔰.ϱ}} - a$) (denoted by $\mathord{\text{hp}}$) and $g$ belongs to $\mathord{\text{besselU}}$ (denoted by $\mathord{\text{hg}}$), There exists parameter $T$ such that $\mathord{\text{MeasurePreserving}}\left(T\right)$ holds and (For any parameter $u$, if $u$ belongs to $S$, then $\mathord{\text{freeEntries}}\left(p, u \cdot g\right)$ equals $T\left(\mathord{\text{freeEntries}}\left(p, u\right)\right)$).

$$
\begin{gathered}
\forall\, \mathord{\text{hp}} : \forall\, a, i,\quad p\left(\left(a, i\right)\right) \iff \neg P\left(\mathord{\text{.inl}}\left(a\right), i\right) \land \mathord{\text{level}}\left(i\right) < 2 \cdot \mathord{\text{𝔰.ϱ}} - a,\; g : \mathord{\text{𝔰.G₁}},\; \mathord{\text{hg}} : g \in \mathord{\text{besselU}}, \\
\exists\, T,\quad \mathord{\text{MeasurePreserving}}\left(T\right) \land \left(\forall\, u,\quad u \in S \Longrightarrow \mathord{\text{freeEntries}}\left(p, u \cdot g\right) = T\left(\mathord{\text{freeEntries}}\left(p, u\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 75)**

```lean
lemma exists_measurePreserving_freeEntries (hp : ∀ a i, p (a, i) ↔ ¬P (.inl a) i ∧ level i < 2 *
  𝔰.ϱ - a) {g : 𝔰.G₁} (hg : g ∈ besselU) : ∃ T, MeasurePreserving T ∧ ∀ u ∈ S, freeEntries p (u *
  g) = T (freeEntries p u)
```

## `IsUnimodularHaar.of_freeEntries`

> Let S ≤ 𝖴 be defined by prescribing entries of the identity matrix and be normalised by the
> Bessel subgroup. If the remaining free entries are injective on S and carry ν to Lebesgue
> measure, ν is a σ-finite Haar measure, bi-invariant and inversion invariant.

**Lemma**

For any parameter of type $\mathord{\text{Measure}}\left(S\right)$ $\nu$, parameter of type $\mathord{\text{Injective}}\left(u : S \mapsto \mathord{\text{freeEntries}}\left(p, u\right)\right)$ $\mathord{\text{hi}}$, parameter of type $\mathord{\text{MeasurePreserving}}\left(\left(\mathord{\text{freeEntries}}\left(p, \mathord{\cdot}.1\right)\right), \nu\right)$ $v$, assuming For any parameter $a$, $i$, $p\left(\left(a, i\right)\right)$ holds if and only if (it is not the case that $P\left(\mathord{\text{.inl}}\left(a\right), i\right)$ holds and $\mathord{\text{level}}\left(i\right)$ is less than $2 \cdot \mathord{\text{𝔰.ϱ}} - a$) (denoted by $\mathord{\text{hp}}$) and $\mathord{\text{besselS}}$ is less than or equal to $\mathord{\text{normalizer}}\left(\mathord{\text{S.carrier}}\right)$ (denoted by $n$) and $S$ is less than or equal to $\mathord{\text{besselU}}$ (denoted by $l$), $\mathord{\text{IsUnimodularHaar}}\left(\nu\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hp}} : \forall\, a, i,\quad p\left(\left(a, i\right)\right) \iff \neg P\left(\mathord{\text{.inl}}\left(a\right), i\right) \land \mathord{\text{level}}\left(i\right) < 2 \cdot \mathord{\text{𝔰.ϱ}} - a,\; n : \mathord{\text{besselS}} \le \mathord{\text{normalizer}}\left(\mathord{\text{S.carrier}}\right),\; l : S \le \mathord{\text{besselU}},\; \nu : \mathord{\text{Measure}}\left(S\right),\; \mathord{\text{hi}} : \mathord{\text{Injective}}\left(u : S \mapsto \mathord{\text{freeEntries}}\left(p, u\right)\right),\; v : \mathord{\text{MeasurePreserving}}\left(\left(\mathord{\text{freeEntries}}\left(p, \mathord{\cdot}.1\right)\right), \nu\right), \\
\mathord{\text{IsUnimodularHaar}}\left(\nu\right)
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
lemma IsUnimodularHaar.of_freeEntries (hp : ∀ a i, p (a, i) ↔ ¬P (.inl a) i ∧ level i < 2 * 𝔰.ϱ - a)
    (n : besselS ≤ normalizer S.carrier) (l : S ≤ besselU) {ν : Measure S} (hi : Injective fun u :
  S ↦ freeEntries p u) (v : MeasurePreserving (freeEntries p ·.1) ν) : IsUnimodularHaar ν
```

## `continuous_unipotentOf`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{@}\mathord{\text{unipotentOf}}\left(\mathord{\text{𝔰}}\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{@}\mathord{\text{unipotentOf}}\left(\mathord{\text{𝔰}}\right)\right)
$$

**Lean declaration (line 108)**

```lean
@[fun_prop] lemma continuous_unipotentOf :
  Continuous (@unipotentOf 𝔰)
```

## `continuous_liftUnitri`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{@}\mathord{\text{liftUnitri}}\left(\mathord{\text{𝔰}}\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{@}\mathord{\text{liftUnitri}}\left(\mathord{\text{𝔰}}\right)\right)
$$

**Lean declaration (line 111)**

```lean
@[fun_prop] lemma continuous_liftUnitri :
  Continuous (@liftUnitri 𝔰)
```

## `besselHaar₀_spec`

> The free entries (`freeEntries` at `IsFreeEntry₀`) determine an element of 𝖴⁰, and they carry
> the measure `Shape.besselHaar₀` on 𝖴⁰ to Lebesgue measure.
> 
> Known result: Bessel subgroup of a real unitary group: coordinates, Haar measure, Bessel
> functions.

**Lemma**

$\mathord{\text{Injective}}\left(u : \mathord{\text{𝔰.middleGram}}\left(1\right).\mathord{\text{besselU0}} \mapsto \mathord{\text{freeEntries}}\left(\mathord{\text{IsFreeEntry₀}}, \mathord{\text{u.1.1.1}}\right)\right)$ holds and $\mathord{\text{MeasurePreserving}}\left(\left(\mathord{\text{freeEntries}}\left(\mathord{\text{IsFreeEntry₀}}, \mathord{\cdot}.1.1.1\right)\right), \mathord{\text{𝔰.besselHaar₀}}\right)$ holds.

$$
\mathord{\text{Injective}}\left(u : \mathord{\text{𝔰.middleGram}}\left(1\right).\mathord{\text{besselU0}} \mapsto \mathord{\text{freeEntries}}\left(\mathord{\text{IsFreeEntry₀}}, \mathord{\text{u.1.1.1}}\right)\right) \land \mathord{\text{MeasurePreserving}}\left(\left(\mathord{\text{freeEntries}}\left(\mathord{\text{IsFreeEntry₀}}, \mathord{\cdot}.1.1.1\right)\right), \mathord{\text{𝔰.besselHaar₀}}\right)
$$

**Lean declaration (line 121)**

```lean
lemma besselHaar₀_spec : (Injective fun u : (𝔰.middleGram 1).besselU0 ↦
  freeEntries IsFreeEntry₀ u.1.1.1) ∧ MeasurePreserving (freeEntries IsFreeEntry₀ ·.1.1.1)
  𝔰.besselHaar₀
```

## `isUnimodularHaar_besselHaar₀`

**Typeclass instance**

provide an instance of $\mathord{\text{IsUnimodularHaar}}\left(\mathord{\text{𝔰.besselHaar₀}}\right)$.

$$
\mathord{\text{IsUnimodularHaar}}\left(\mathord{\text{𝔰.besselHaar₀}}\right)
$$

**Lean declaration (line 145)**

```lean
instance isUnimodularHaar_besselHaar₀ : IsUnimodularHaar 𝔰.besselHaar₀
```

## `injective_freeEntries_besselU`

> The free-entry coordinates for `IsFreeEntry` are injective on the unipotent group U
> (`besselU`) of G₁.

**Lemma**

$\mathord{\text{Injective}}\left(u : \mathord{\text{𝔰.middleGram}}\left(1\right).\mathord{\text{besselU}} \mapsto \mathord{\text{freeEntries}}\left(\mathord{\text{IsFreeEntry}}, \mathord{\text{u.1.1.1}}\right)\right)$ holds.

$$
\mathord{\text{Injective}}\left(u : \mathord{\text{𝔰.middleGram}}\left(1\right).\mathord{\text{besselU}} \mapsto \mathord{\text{freeEntries}}\left(\mathord{\text{IsFreeEntry}}, \mathord{\text{u.1.1.1}}\right)\right)
$$

**Lean declaration (line 151)**

```lean
lemma injective_freeEntries_besselU : Injective fun u : (𝔰.middleGram 1).besselU ↦
  freeEntries IsFreeEntry u.1.1.1
```

## `exists_tube`

> For T ≥ 8r, r the rank, there are a compact B ⊂ {‖y‖ ≤ T^{20(ϱ+1)}} in G₁ and a measurable
> Ω ⊂ 𝖴⁰ with 0 < ν(Ω) < ∞, Ω·{‖y‖ ≤ T} ⊂ B, and ν{u : uy ∈ B} ≤ T·ν(Ω) for all y;
> ν = `Shape.besselHaar₀`.

This declaration is shown in the original Lean. Unsupported term ∞.

**Lean declaration (line 162)**

```lean
lemma exists_tube (hM : 8 * 𝔰.r ≤ T) : ∃ B Ω, IsCompact B ∧ MeasurableSet Ω ∧ 𝔰.besselHaar₀ Ω ≠ 0 ∧
  𝔰.besselHaar₀ Ω ≠ ∞ ∧ (∀ y ∈ B, ‖y.1.1‖ ≤ (T ^ 𝔰.n) ^ 20) ∧
  (∀ u ∈ Ω, ∀ y, ‖y.1.1‖ ≤ T → u.1 * y ∈ B) ∧ ∀ y, ∫⁻ u, B.indicator 1 (u * y) ∂𝔰.besselHaar₀ ≤
  .ofReal T * 𝔰.besselHaar₀ Ω := have m : 8 ≤ T := by simp at hM; bound
  (@exists_dilation 𝔰 (T ^ 6) (by bound)).elim fun d ⟨hd, _, e⟩ ↦ by
    let N := 5 * (2 * 𝔰.r ^ 2)
    have r : N + 2 ≤ T ^ 2 := by push_cast [N]; nlinarith
    let j := (MulAut.conj d⁻¹).toMonoidHom.domRestrict besselU0
    let A (i : ℕ) := {u | ‖(j u).1.1‖ ≤ i + 2}
    obtain ⟨i, n, h⟩ := by simpa using (mul_right_mono (a := .ofReal T).seq_pos_lt_seq_of_le_of_lt
      (n := N) (x := (.ofReal T ^ · * 𝔰.besselHaar₀ (A 0))) (y :=
      (𝔰.besselHaar₀ <| A ·)) (by bound) (by simp) (by simp [pow_succ']) · |>.not_ge
      (.trans (by simpa [← pow_mul, -card_sum, m.trans'] using
      measure_ball_le_covering _ j 1 le_rfl (by bound) (by grw [r]; nlinarith : _ ≤ T ^ 5)) (by
      gcongr; exact fun u h ↦ (norm_le_insert' _ 1).trans (by simp at h ⊢; grind))))
    grw [← n] at r; have k : IsCompact (A i) := ((isCompact_U_norm_le _).preimage_smul
      (ConjAct.toConjAct d⁻¹)).preimage_val (isClosed_of_entries_eq_one mem_besselU0_iff_apply)
    refine ⟨_, _, k.smul_set (isCompact_U_norm_le T), k.measurableSet,
      measure_sublevel_ne_zero _ (by simp; bound) (by
      simp [j]; fun_prop), k.measure_ne_top, fun y ⟨u, h, z, c, f⟩ ↦ f ▸ (norm_mul_le ..).trans (by
      grw [(by simp [j] : u.1.1.1 = d * j u * d⁻¹), norm_mul₃_le, U.norm_inv, hd, hd, h.out, r,
        c.out]
      ring_nf; bound), fun u a ↦ (⟨u, a, ·, ·, rfl⟩), fun y ↦ (lintegral_indicator_one_le _).trans
      (h.trans' (measure_le_of_div_mem fun u ⟨s, _, z, c, f⟩ ↦
      ⟨s⁻¹ * u, fun v ⟨q, h, w, k, l⟩ ↦ le_trans
      (by simp [j, division_def]) ((norm_mul_le_of_le h (e _ (q⁻¹ * v * u⁻¹ * s).2.1)).trans ?_)⟩))⟩
    grw [(le_div_iff₀' _).2 hM, (_ : Units.val _ = w.1.1 * z⁻¹), norm_mul_le, U.norm_inv,
      c.out, k.out] <;> simp [field, eq_inv_mul_of_mul_eq f, eq_inv_mul_of_mul_eq l]
    nlinarith
```

## `measurePreserving_freeEntries_besselHaar`

> The free entries (`freeEntries` at `IsFreeEntry`) carry the measure `Shape.besselHaar` on 𝖴 to
> Lebesgue measure.
> 
> Known result: Bessel subgroup of a real unitary group: coordinates, Haar measure, Bessel
> functions.

**Lemma**

$\mathord{\text{MeasurePreserving}}\left(\left(\mathord{\text{freeEntries}}\left(\mathord{\text{IsFreeEntry}}, \mathord{\cdot}.1.1.1\right)\right), \mathord{\text{𝔰.besselHaar}}\right)$ holds.

$$
\mathord{\text{MeasurePreserving}}\left(\left(\mathord{\text{freeEntries}}\left(\mathord{\text{IsFreeEntry}}, \mathord{\cdot}.1.1.1\right)\right), \mathord{\text{𝔰.besselHaar}}\right)
$$

**Lean declaration (line 197)**

```lean
lemma measurePreserving_freeEntries_besselHaar : MeasurePreserving (freeEntries IsFreeEntry ·.1.1.1)
  𝔰.besselHaar
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{IsUnimodularHaar}}\left(\mathord{\text{𝔰.besselHaar}}\right)$.

$$
\mathord{\text{IsUnimodularHaar}}\left(\mathord{\text{𝔰.besselHaar}}\right)
$$

**Lean declaration (line 209)**

```lean
instance : IsUnimodularHaar 𝔰.besselHaar
```

## `sigmaFinite_G₁`

**Typeclass instance**

Given parameter of type $\mathord{\text{Shape}}$ $\mathord{\text{𝔰}}$, parameter of type $\mathord{\text{MeasureTheory.Measure}}\left(\mathord{\text{𝔰.G₁}}\right)$ $\mu$, an instance of $\mathord{\text{μ.IsHaarMeasure}}$ is available, provide an instance of $\mathord{\text{MeasureTheory.SigmaFinite}}\left(\mu\right)$.

$$
\mathord{\text{MeasureTheory.SigmaFinite}}\left(\mu\right)
$$

**Lean declaration (line 213)**

```lean
instance sigmaFinite_G₁ {𝔰 : Shape} {μ : MeasureTheory.Measure 𝔰.G₁} [μ.IsHaarMeasure] :
    MeasureTheory.SigmaFinite μ
```

## Lean context

```lean
open Subgroup ENNReal FI Finset Fintype Function Matrix MeasureTheory MeasureTheory.Measure
  Norms.L2Operator

attribute [local simp] Fin.exists_fin_succ' Fin.forall_fin_succ' continuous_U_iff_matrix funext_iff
  mul_assoc

variable {𝔰 : Shape} {S : Subgroup 𝔰.G₁} {P : _ → _ → Prop} {T : ℝ} (hS : ∀ {u}, u ∈ S ↔ ∀ i j,
  P i j → u.1.1 i j = (1 : Matrix ..) i j) {p : Fin 𝔰.ϱ × 𝔰.BesselIndex → Prop}

include hS

omit hS

attribute [local simp] level Injective Prod.ext_iff inclMatrix
```
