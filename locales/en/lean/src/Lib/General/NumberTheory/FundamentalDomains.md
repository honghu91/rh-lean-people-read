# Mathematical notes on `FundamentalDomains.lean`

Source file `src/Lib/General/NumberTheory/FundamentalDomains.lean`

Declarations identified: 3.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic number theory (textbook or folklore).
> 
> Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus (known
> result; see Lib.Adelic.Adeles.IdeleHilbert90).
> 
> This file: Fundamental domains and covolumes of adelic lattices; box domain for filtered discrete
> subgroups.

## `exists_fundamental_domain_classLattice`

> Let t ∈ (E ⊗ ℝ)ⁿ and the finite adelic matrix m be invertible. The group of vectors
> (t_{j,v}Φ_v(x_j)), x ∈ Eⁿ with mx integral, has a measurable strict fundamental domain of
> volume |(∏_j t_j, det m)|_𝔸 divided by the n-th power of `volÔ`.

**Lemma**

For any parameter of type $\mathord{\text{RealVectors}}\left(E, n\right)$ $t$, parameter of type $\mathord{\text{IsUnit}}\left(t\right)$ $\mathord{\text{ht}}$, parameter of type $\mathord{\text{GL}}\left(n, \mathord{\text{𝔸f}}\left(E\right)\right)$ $m$, There exists parameter $F$ such that $\mathord{\text{MeasurableSet}}\left(F\right)$ holds and ($\mathord{\text{volume.real}}\left(F\right)$ equals $\frac{\frac{\prod_{w} \left\lVert \prod_{j} t\left(j, w\right) \right\rVert^{2}}{\mathord{\text{genIndex}}\left(\mathord{\text{m.1.det}}\right)}}{\mathord{\text{volÔ}}\left(E\right)^{\mathord{\text{Fintype.card}}\left(n\right)}}$ and (For any parameter $x$, There is a unique parameter of type $\mathord{\text{classLattice}}\left(m^{-1}, \bot, \mathord{\text{.smulLeft}}\left(\mathord{\text{ht.unit}}\right)\right)$ $l$ such that $\mathord{\text{l.1}} + x$ belongs to $F$)).

$$
\begin{gathered}
\forall\, t : \mathord{\text{RealVectors}}\left(E, n\right),\; \mathord{\text{ht}} : \mathord{\text{IsUnit}}\left(t\right),\; m : \mathord{\text{GL}}\left(n, \mathord{\text{𝔸f}}\left(E\right)\right), \\
\exists\, F,\quad \mathord{\text{MeasurableSet}}\left(F\right) \land \mathord{\text{volume.real}}\left(F\right) = \frac{\frac{\prod_{w} \left\lVert \prod_{j} t\left(j, w\right) \right\rVert^{2}}{\mathord{\text{genIndex}}\left(\mathord{\text{m.1.det}}\right)}}{\mathord{\text{volÔ}}\left(E\right)^{\mathord{\text{Fintype.card}}\left(n\right)}} \land \left(\forall\, x,\quad \exists!\, l : \mathord{\text{classLattice}}\left(m^{-1}, \bot, \mathord{\text{.smulLeft}}\left(\mathord{\text{ht.unit}}\right)\right),\quad \mathord{\text{l.1}} + x \in F\right)
\end{gathered}
$$

**Lean declaration (line 18)**

```lean
lemma exists_fundamental_domain_classLattice (t : RealVectors E n) (ht :
  IsUnit t) (m : GL n (𝔸f E)) : ∃ F, MeasurableSet F ∧ volume.real F =
  (∏ w, ‖∏ j, t j w‖ ^ 2) / genIndex m.1.det / volÔ E ^ Fintype.card n ∧ ∀ x, ∃! l :
  classLattice m⁻¹ ⊥ (.smulLeft ht.unit), l.1 + x ∈ F
```

## `Filling.existsUnique_mul_mem_box`

> Injective graded coordinates c on G: suppose each γ ∈ Γ vanishing below deg i shifts c_i by
> c(γ)_i ∈ L_i, and all of L_i arises with the other coordinates of degree ≤ deg i zero. For
> fundamental domains F_i of L_i, each x has a unique γ ∈ Γ with c(xγ) ∈ ∏F_i.

**Lemma**

For any parameter $G$, $\iota$, parameter of type $\iota \to \mathord{\text{AddGrpCat}}$ $V$, parameter of type $\iota \to \mathbb{N}$ $\mathord{\text{deg}}$, parameter of type $G \to \left(\forall\, i,\quad V\left(i\right)\right)$ $c$, parameter of type $\mathord{\text{c.Injective}}$ $\mathord{\text{inj}}$, parameter of type $\mathord{\text{Subgroup}}\left(G\right)$ $\Gamma$, parameter of type $\forall\, \mathord{\text{\_}},\quad \mathord{\text{AddSubmonoid}}\left(\mathord{\text{\_}}\right)$ $L$, parameter $F$, parameter $x$, assuming $G$ is a group and $\iota$ is a finite type and For any parameter $i$, $v$, There is a unique parameter of type $L\left(i\right)$ $l$ such that $\mathord{\text{l.1}} + v$ belongs to $F\left(i\right)$ (denoted by $\mathord{\text{hF}}$) and For any parameter $i$, For any parameter $l$, if $l$ belongs to $L\left(i\right)$, then There exists parameter of type $\Gamma$ $\gamma$ such that $c\left(\gamma, i\right)$ equals $l$ and (For any parameter $j$, if $j$ does not equal $i$ and $\mathord{\text{deg}}\left(j\right)$ is less than or equal to $\mathord{\text{deg}}\left(i\right)$, then $c\left(\gamma, j\right)$ equals $c\left(1, j\right)$) (denoted by $\mathord{\text{hL'}}$) and For any parameter of type $\Gamma$ $\gamma$, parameter $i$, if (For any parameter $j$, if $\mathord{\text{deg}}\left(j\right)$ is less than $\mathord{\text{deg}}\left(i\right)$, then $c\left(\gamma, j\right)$ equals $c\left(1, j\right)$), then $c\left(\gamma, i\right)$ belongs to $L\left(i\right)$ and (For any parameter $x$, $c\left(x \cdot \gamma, i\right)$ equals $c\left(\gamma, i\right) + c\left(x, i\right)$) (denoted by $\mathord{\text{hL}}$), There is a unique parameter of type $\Gamma$ $\gamma$ such that $c\left(x \cdot \gamma\right)$ belongs to $\mathord{\text{Set.univ.pi}}\left(F\right)$.

$$
\begin{gathered}
\forall\, G, \iota,\; \left[\mathord{\text{Group}}\left(G\right)\right],\; \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; V : \iota \to \mathord{\text{AddGrpCat}},\; \mathord{\text{deg}} : \iota \to \mathbb{N},\; c : G \to \left(\forall\, i,\quad V\left(i\right)\right),\; \mathord{\text{inj}} : \mathord{\text{c.Injective}},\; \Gamma : \mathord{\text{Subgroup}}\left(G\right),\; L : \forall\, \mathord{\text{\_}},\quad \mathord{\text{AddSubmonoid}}\left(\mathord{\text{\_}}\right),\; F,\; \mathord{\text{hF}} : \forall\, i, v,\quad \exists!\, l : L\left(i\right),\quad \mathord{\text{l.1}} + v \in F\left(i\right),\; \mathord{\text{hL'}} : \forall\, i,\quad \forall\, l,\quad l \in L\left(i\right) \Longrightarrow \left(\exists\, \gamma : \Gamma,\quad c\left(\gamma, i\right) = l \land \left(\forall\, j,\quad j \ne i \Longrightarrow \mathord{\text{deg}}\left(j\right) \le \mathord{\text{deg}}\left(i\right) \Longrightarrow c\left(\gamma, j\right) = c\left(1, j\right)\right)\right),\; \mathord{\text{hL}} : \forall\, \gamma : \Gamma,\;i,\quad \left(\forall\, j,\quad \mathord{\text{deg}}\left(j\right) < \mathord{\text{deg}}\left(i\right) \Longrightarrow c\left(\gamma, j\right) = c\left(1, j\right)\right) \Longrightarrow c\left(\gamma, i\right) \in L\left(i\right) \land \left(\forall\, x,\quad c\left(x \cdot \gamma, i\right) = c\left(\gamma, i\right) + c\left(x, i\right)\right),\; x, \\
\exists!\, \gamma : \Gamma,\quad c\left(x \cdot \gamma\right) \in \mathord{\text{Set.univ.pi}}\left(F\right)
\end{gathered}
$$

**Lean declaration (line 42)**

```lean
lemma Filling.existsUnique_mul_mem_box {G ι} [Group G] [Fintype ι] {V : ι → AddGrpCat} (deg : ι → ℕ)
    (c : G → ∀ i, V i) (inj : c.Injective) (Γ : Subgroup G) (L : ∀ _, AddSubmonoid _) F (hF : ∀ i
  v, ∃! l : L i, l.1 + v ∈ F i) (hL' : ∀ i, ∀ l ∈ L i, ∃ γ : Γ, c γ i = l ∧ ∀ j ≠ i, deg j ≤ deg i →
  c γ j = c 1 j) (hL : ∀ (γ : Γ) i, (∀ j, deg j < deg i → c γ j = c 1 j) → c γ i ∈ L i ∧ ∀ x, c
  (x * γ) i = c γ i + c x i) x : ∃! γ : Γ, c (x * γ) ∈ Set.univ.pi F
```

## `Filling.exists_fundamental_domain_im_skew`

> For E stably unramified and nonzero reals t_v, the group of vectors (t_v Im Φ_v(s))_v, s an
> integer of E with s̄ = −s, has a measurable fundamental domain in ℝ^(infinite places) of
> volume ∏|t_v|·√|disc E⁺|.

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 56)**

```lean
lemma Filling.exists_fundamental_domain_im_skew [StablyUnram E] (t : _ → ℝ) (ht : ∀ v, t v ≠ 0) :
  ∃ F, MeasurableSet F ∧
  volume.real F = (∏ v, |t v|) * √√|NumberField.discr E| ∧ ∀ x, ∃! l : (skewAdjoint (𝓞 E)).map
  (.mk' (fun s v ↦ t v * (Φ v s.val).im) (by simp [funext_iff, mul_add])), l.1 + x ∈ F := by
  obtain ⟨⟨ι, _, h⟩, f, hf, _⟩ := ‹StablyUnram E›.exists_i_c₀,
    exists_mixedEquiv_maximalReal (E := E)
  have {v} : (Φ v ι.val).re = 0 ∧ |(Φ v ι).im| = 1 := by
    cases mul_self_eq_mul_self_iff.1 (by simp [h, ← map_mul] : Φ v ι * _ = _ * .I) <;> aesop
  have k := isUnit_of_mul_isUnit_left (h.1 ▸ isUnit_neg_one)
  refine ⟨_, ?_, ?_, ((Equiv.subtypeEquivRight fun l ↦ .trans ?_ k.unit.mulLeft.exists_congr_right
    ).existsUnique_congr_right.1 <| exist_unique_vadd_mem_fundamentalDomain (((latticeBasis _).map
    f).map ((diagonal fun v ↦ t v * (Φ v ι).im).toLin'.equivOfDetNeZero
    (by simp_all [prod_eq_zero_iff, ← abs_pos]))) ·)⟩
  repeat (try erw [← map_fundamentalDomain, Measure.real, volume.addHaar_image_linearMap, ←
    hf.measure_preimage, ← map_fundamentalDomain, f.preimage_image]) <;> simp [← Int.cast_abs,
    abs_discr_eq_discr_sq, Real.sqrt_sq_eq_abs, norm, k.ne_zero, *, abs_prod, prod_nonneg,
    fundamentalDomain_measurableSet, volume_fundamentalDomain_latticeBasis, ← ZSpan.map,
    mem_span_latticeBasis, funext_iff, mul_assoc, skewAdjoint.mem_iff]
  simp [star, IsCMField.ringOfIntegersComplexConj_eq_self_iff, ← funext_iff]; rfl
```

## Lean context

```lean
open NumberField MeasureTheory Matrix Finset ZSpan MeasurableEquiv mixedEmbedding

variable {E n} [Field E] [CMType E] [Fintype n]
```
