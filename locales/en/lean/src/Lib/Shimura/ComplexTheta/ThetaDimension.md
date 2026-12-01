# Mathematical notes on `ThetaDimension.lean`

Source file `src/Lib/Shimura/ComplexTheta/ThetaDimension.lean`

Declarations identified: 16.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Known result: Frobenius' dimension formula and irreducibility of the theta group. The form here
> is basis-free and says that the square of the dimension is the index of the lattice in its dual. It
> is proved together with irreducibility from a theta kernel on the torus, with no symplectic basis,
> and the orthogonality relation and absence of base points follow. Source: G. Frobenius, Über die
> Grundlagen der Theorie der Jacobischen Functionen, Crelle 97 (1884); Birkenhake–Lange, Complex
> Abelian Varieties, 3.2.7, 4.1.5, 6.4; survey of proofs in D. Bump, A. Pekker, Proc. AMS 130 (2002)
> 3473–3481.
> 
> This file: Theta series converge; Frobenius dimension formula, irreducibility and Schur's lemma for
> the theta group.

## `exists_factor_of_automorphy`

> Let f have no zero and f(l + z)/f(z) have constant logarithmic derivative for each l in the
> lattice L. Then f(z + l) = f(z)·exp(B(l,z))·f(l)/f(0) for some real-bilinear B, complex-linear in z,
> with Re B symmetric.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 28)**

```lean
lemma exists_factor_of_automorphy (h0 : ∀ z, f z ≠ 0) (D : ∀ l : L, let g := (f <| l + ·) / f
  ∃ a : V →L[ℂ] ℂ, ∀ z, HasFDerivAt g (g z • a) z) : ∃ B : RealComplexForm V, (∀ᵉ (l ∈ L) (z),
    f (z + l) = f z * (B l z).exp * f l / f 0) ∧ ∀ u v, (B u v).re = (B v u).re := by
  choose a D using D
  obtain ⟨B, rfl⟩ : ∃ B : V →L[ℝ] _, (B ·.1) = a := let F := AddMonoidHom.mk' a (fun l m ↦
   (smul_right_inj (by aesop)).1 ((D _ 0).unique (by convert (D m 0).mul ((hasFDerivAt_comp_add_left
      ↑m).2 (D l _)) <;> ext <;> simp <;> grind))); ⟨((finBasis ..).ofZLatticeBasis
    ..).constrL (F ∘ finBasis ..), by simp [Int.cast_smul_eq_zsmul, ← map_sum]; tauto⟩
  exact (⟨B, ·, fun u v ↦ have t := eq_top_iff'.1 ‹IsFullRankLattice L›.2.1
    by induction t u, t v using span_induction₂ <;> simp_all; grind⟩)
    (by simpa [exp_neg,
    add_comm, field, *] using fun l ↦ have k z := (D l z).mul (-B l).hasFDerivAt.cexp
    (is_const_of_fderiv_eq_zero (⟨_, k ·⟩) (k · |>.fderiv.trans (by module)) · 0))
```

## `Instance 1`

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 42)**

```lean
instance : CompactSpace (V ⧸ L.toAddSubgroup) :=
  ⟨range_mk.subst (isCompact_range_of_periodic L _ continuous_mk (by simp))⟩
```

## `IsPosRiemann.nondegenerate`

**Lemma**

$\mathord{\text{B.riemannForm.Nondegenerate}}$ holds.

$$
\mathord{\text{B.riemannForm.Nondegenerate}}
$$

**Lean declaration (line 46)**

```lean
lemma IsPosRiemann.nondegenerate : B.riemannForm.Nondegenerate
```

## `IsPosRiemann.eventually_add_neg`

> Positivity of the Riemann form is an open condition on B: if `IsPosRiemann` holds for B, it
> holds for every B' near B.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 52)**

```lean
lemma IsPosRiemann.eventually_add_neg : ∀ᶠ A in nhds 0, IsPosRiemann (B + -A) :=
  ((isCompact_sphere 0 1).eventually_forall_mem (fun A u ↦ (B - A).riemannForm u (I • u)) _
  (by aesop (add safe Ioi_mem_nhds)) (by simp [riemannForm]; fun_prop)).mono fun A H ↦ ⟨fun
  u ↦ (by simpa [smul_comm I, ·] using H (‖u‖⁻¹ • u))⟩
```

## `IsAppellHumbert.isFullRankLattice_dualLattice`

**Typeclass instance**

provide an instance of $\mathord{\text{IsFullRankLattice}}\left(\mathord{\text{B.dualLattice}}\right)$.

$$
\mathord{\text{IsFullRankLattice}}\left(\mathord{\text{B.dualLattice}}\right)
$$

**Lean declaration (line 57)**

```lean
scoped instance IsAppellHumbert.isFullRankLattice_dualLattice :
  IsFullRankLattice B.dualLattice
```

## `IsPosRiemann.isDualFamily`

**Lemma**

$\mathord{\text{IsDualFamily}}\left(\mathord{\text{L.toAddSubgroup}}, a : \mathord{\text{B.dualLattice}},\;x \mapsto \mathord{\text{𝐞}}\left(\mathord{\text{B.riemannForm}}\left(x, a\right)\right)\right)$ holds.

$$
\mathord{\text{IsDualFamily}}\left(\mathord{\text{L.toAddSubgroup}}, a : \mathord{\text{B.dualLattice}},\;x \mapsto \mathord{\text{𝐞}}\left(\mathord{\text{B.riemannForm}}\left(x, a\right)\right)\right)
$$

**Lean declaration (line 61)**

```lean
lemma IsPosRiemann.isDualFamily :
  IsDualFamily L.toAddSubgroup fun (a : B.dualLattice) x ↦ 𝐞 (B.riemannForm x a)
```

## `IsAppellHumbert.isCompact_range_norm_thetaShift`

> For a theta function f of Appell–Humbert data (B, χ), the set of the absolute values
> |exp(−B(a, a)/2)·f(a)|, a in V, is compact.

**Lemma**

$\mathord{\text{IsCompact}}\left(\left(\mathord{\text{.range}}\left(\left(\left\lVert \mathord{\text{B.thetaShift}}\left(\mathord{\cdot}, f, 0\right) \right\rVert\right)\right)\right)\right)$ holds.

$$
\mathord{\text{IsCompact}}\left(\left(\mathord{\text{.range}}\left(\left(\left\lVert \mathord{\text{B.thetaShift}}\left(\mathord{\cdot}, f, 0\right) \right\rVert\right)\right)\right)\right)
$$

**Lean declaration (line 75)**

```lean
lemma IsAppellHumbert.isCompact_range_norm_thetaShift : IsCompact (.range (‖B.thetaShift · f 0‖))
```

## `IsAppellHumbert.apply_smul_of_nonpos`

> Let f be a theta function for Appell–Humbert data (B, χ) on a lattice L in V, with Riemann
> form E. If E(u, iu) ≤ 0, then f(tu) = exp(t²B(u, u)/2)·f(0) for all complex t.

**Lemma**

For any parameter $u$, parameter $t$, assuming $\mathord{\text{B.riemannForm}}\left(u, I \cdot u\right)$ is less than or equal to $0$ (denoted by $h$), $f\left(t \cdot u\right)$ equals $\frac{t \cdot t \cdot B\left(u, u\right)}{2}.\mathord{\text{exp}} \cdot f\left(0\right)$.

$$
\begin{gathered}
\forall\, u,\; h : \mathord{\text{B.riemannForm}}\left(u, I \cdot u\right) \le 0,\; t, \\
f\left(t \cdot u\right) = \frac{t \cdot t \cdot B\left(u, u\right)}{2}.\mathord{\text{exp}} \cdot f\left(0\right)
\end{gathered}
$$

**Lean declaration (line 81)**

```lean
lemma IsAppellHumbert.apply_smul_of_nonpos u (h : B.riemannForm u (I • u) ≤ 0) t : f (t • u) =
  (t * t * B u u / 2).exp * f 0
```

## `IsAppellHumbert.eq_exp_of_ne_zero`

> If a theta function f for Appell–Humbert data (B, χ) on a lattice L in V vanishes nowhere,
> then the Riemann form of B is zero, χ = 1 on L, and f(z) = exp(B(z, z)/2)·f(0) for all z.

**Lemma**

assuming For any parameter $z$, $f\left(z\right)$ does not equal $0$ (denoted by $\mathord{\text{h0}}$), $\mathord{\text{B.riemannForm}}$ equals $0$ and ((For any parameter $l$, if $l$ belongs to $L$, then $\chi\left(l\right)$ equals $1$) and (For any parameter $z$, $f\left(z\right)$ equals $\frac{B\left(z, z\right)}{2}.\mathord{\text{exp}} \cdot f\left(0\right)$)).

$$
\begin{gathered}
\forall\, \mathord{\text{h0}} : \forall\, z,\quad f\left(z\right) \ne 0, \\
\mathord{\text{B.riemannForm}} = 0 \land \left(\forall\, l,\quad l \in L \Longrightarrow \chi\left(l\right) = 1\right) \land \left(\forall\, z,\quad f\left(z\right) = \frac{B\left(z, z\right)}{2}.\mathord{\text{exp}} \cdot f\left(0\right)\right)
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
lemma IsAppellHumbert.eq_exp_of_ne_zero (h0 : ∀ z, f z ≠ 0) : B.riemannForm = 0 ∧
  (∀ l ∈ L, χ l = 1) ∧ ∀ z, f z = (B z z / 2).exp * f 0
```

## `IsAppellHumbert.summable_and_analyticAt_tsum`

> For Appell–Humbert data (B, χ) on the lattice L, real-linear T_c analytic near c = b, and Re
> B(x, T_b x) > 0 for x ≠ 0, the series ∑_{l ∈ L} exp(ξ(u + T_c l) − B(l,z) − B(l,T_c
> l)/2)/χ(l) converges and is analytic in (c, ξ, u, z) at c = b.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 105)**

```lean
lemma IsAppellHumbert.summable_and_analyticAt_tsum {P b} [FinComplexSpace P] {T : P → V →L[ℝ] V}
  (h : ∀ᶠ b in nhds b, ∀ x, AnalyticAt ℂ (T · x) b) (k : ∀ x ≠ 0, 0 < (B x (T b x)).re) p :
  let X := fun (c, (ξ : StrongDual ℂ V), u, z) l ↦ ξ (u + T c l) - B l z - B l (T c l) / 2
  let t q (l : L) := (X q l).exp / χ l
  Summable (t (b, p)) ∧ AnalyticAt ℂ (tsum <| t ·) (b, p) := by
  intro X t; borelize V; have := continuousAt_clm_apply.2 (h.self_of_nhds · |>.continuousAt)
  have ⟨c, k, G⟩ := ((isCompact_sphere (0 : ℝ × _) 1).eventually_forall_of_forall_eventually (x₀ :=
    (0, b, p)) (P := fun (c, q) (s, l) ↦ (X (q.1, (s * c) • q.2) l).re + s * c * ‖l‖ < s ^ 2)
    fun (s, x) m ↦ ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by
      simp_all [X]; grind [sq_nonneg, norm_zero, sq_abs, zero_re])).curry_nhds.exists_gt
  have s := (summable_of_isBigO (ZLattice.summable_norm_rpow _ _ (sub_one_lt _)) (.comp_tendsto
    (isLittleO_exp_neg_mul_rpow_atTop one_pos _).isBigO (tendsto_norm_cocompact_atTop.comp
    (L.toAddSubgroup.tendsto_coe_cofinite_of_isDiscrete ⟨‹IsFullRankLattice _›.1⟩)))).mul_left
    (c⁻¹ ^ 2).exp
  exact (fun n ↦ ⟨s.of_norm_bounded (n.self_of_nhds · |>.2), funext (integral_count_eq_tsum <| t ·)
    ▸ analyticAt_of_eventually_differentiable (eventually_differentiableAt_integral
    (integrable_count_iff.2 s.abs) (by fun_prop) n)⟩) (G.mp ((h.prod_inl_nhds p).mono fun q _ G l ↦
    ⟨by fun_prop, by simpa [t, hB.2, X, -Prod.norm_mk, k.ne'] using
    (G (NormedSpace.normalize (c⁻¹, l)) (by aesop)).le⟩))
```

## `IsAppellHumbert.poincareSeries_spec`

> If Re B(x,x) > 0 for x ≠ 0, the Poincaré series K(x, y) converges, is continuous, and is a
> theta function of type (B, χ) in y; K(x, x) has mean χ(0)⁻¹ over V/L and is not identically
> zero.

This declaration is shown in the original Lean. Unsupported symbol ↿.

**Lean declaration (line 128)**

```lean
lemma IsAppellHumbert.poincareSeries_spec (h : ∀ x ≠ 0, 0 < (B x x).re) : (∀ x y, Summable
  (hB.poincareTerm x y)) ∧ Continuous ↿hB.poincareSeries ∧ (∀ x, hB.poincareSeries x ∈ B.thetaSpace
  χ) ∧ (quotMean L.toAddSubgroup fun x ↦ hB.poincareSeries x x) = (χ 0)⁻¹ ∧ ∃ w, hB.poincareSeries w
  w ≠ 0 := have A := summable_and_analyticAt_tsum (T := 1) (by simp [analyticAt_const]) h
  (fun k ↦ ⟨fun _ _ ↦ (A (_, _, _)).1, .of_at fun _ ↦ (A _
    ).2.continuousAt.comp (f := (I, _, _, Prod.snd ·)) (by fun_prop), fun x ↦ ⟨(.comp (f :=
              (I, _, _, ·)) · (A _).2.differentiableAt (by fun_prop)), fun m hm z ↦ (tsum_congr (by
    have := @hB.ne_zero; simp [poincareTerm, hB.3, *, field]; grind [sub_eq_riemannForm])).trans
    (((Equiv.addLeft ⟨m, hm⟩).tsum_eq _).trans tsum_mul_left)⟩, k, by contrapose! k; simp [k,
    hB.ne_zero, eq_comm]⟩) (by delta poincareSeries; convert ((isPosRiemann_of_re_pos
    h).isDualFamily.tsum_coeff_eq_quotMean (⟨_, hB.le_dualLattice ·.2⟩) (S :=
    {0}) (by simp) (A 0).1).symm <;> simp [poincareTerm, exp_sub, ← hB.sub_eq_riemannForm, field])
```

## `IsAppellHumbert.finrank_sq_eq_relIndex`

> For Appell–Humbert data with positive Riemann form, the twisted translations by the dual
> lattice span the endomorphisms of the space of theta functions, whose dimension is positive
> and has square the index of L in the dual lattice.
> 
> Known result: Frobenius' dimension formula and irreducibility of the theta group.

**Lemma**

$\mathord{\text{span}}\left(\mathbb{C}, \mathord{\text{Set.range}}\left(\mathord{\text{hB.thetaShiftEnd}}\right)\right)$ equals $\top$ and ($\mathord{\text{finrank}}\left(\mathbb{C}, \mathord{\text{B.thetaSpace}}\left(\chi\right)\right)^{2}$ equals $\mathord{\text{L.toAddSubgroup.relIndex}}\left(\mathord{\text{B.dualLattice.toAddSubgroup}}\right)$ and $0$ is less than $\mathord{\text{finrank}}\left(\mathbb{C}, \mathord{\text{B.thetaSpace}}\left(\chi\right)\right)$).

$$
\mathord{\text{span}}\left(\mathbb{C}, \mathord{\text{Set.range}}\left(\mathord{\text{hB.thetaShiftEnd}}\right)\right) = \top \land \mathord{\text{finrank}}\left(\mathbb{C}, \mathord{\text{B.thetaSpace}}\left(\chi\right)\right)^{2} = \mathord{\text{L.toAddSubgroup.relIndex}}\left(\mathord{\text{B.dualLattice.toAddSubgroup}}\right) \land 0 < \mathord{\text{finrank}}\left(\mathbb{C}, \mathord{\text{B.thetaSpace}}\left(\chi\right)\right)
$$

**Lean declaration (line 148)**

```lean
lemma IsAppellHumbert.finrank_sq_eq_relIndex : span ℂ (Set.range hB.thetaShiftEnd) = ⊤ ∧
  finrank ℂ (B.thetaSpace χ) ^ 2 = L.toAddSubgroup.relIndex B.dualLattice.toAddSubgroup ∧ 0 <
  finrank ℂ (B.thetaSpace χ)
```

## `IsAppellHumbert.thetaSpace_le_of_thetaShift_mem`

> Irreducibility: for Appell–Humbert data with positive Riemann form, a complex space of
> functions that contains all twisted translates, by the dual lattice, of one non-zero theta
> function contains every theta function.
> 
> Known result: Frobenius' dimension formula and irreducibility of the theta group.

**Lemma**

For any parameter $S$, assuming $f$ belongs to $\mathord{\text{B.thetaSpace}}\left(\chi\right)$ (denoted by $\mathord{\text{hf}}$) and $f$ does not equal $0$ (denoted by $h$) and For any parameter $a$, if $a$ belongs to $\mathord{\text{B.dualLattice}}$, then $\mathord{\text{B.thetaShift}}\left(a, f\right)$ belongs to $S$ (denoted by $H$), $\mathord{\text{B.thetaSpace}}\left(\chi\right)$ is less than or equal to $S$.

$$
\begin{gathered}
\forall\, \mathord{\text{hf}} : f \in \mathord{\text{B.thetaSpace}}\left(\chi\right),\; h : f \ne 0,\; S,\; H : \forall\, a,\quad a \in \mathord{\text{B.dualLattice}} \Longrightarrow \mathord{\text{B.thetaShift}}\left(a, f\right) \in S, \\
\mathord{\text{B.thetaSpace}}\left(\chi\right) \le S
\end{gathered}
$$

**Lean declaration (line 204)**

```lean
lemma IsAppellHumbert.thetaSpace_le_of_thetaShift_mem (hf : f ∈ B.thetaSpace χ) (h : f ≠ 0) S (H :
  ∀ a ∈ B.dualLattice, B.thetaShift a f ∈ S) : B.thetaSpace χ ≤ S
```

## `IsAppellHumbert.schur_lemma`

> Schur's lemma: for Appell–Humbert data with positive Riemann form, an endomorphism of the
> space of theta functions that commutes with the twisted translations by the dual lattice is
> a scalar.

**Lemma**

For any parameter of type $\mathord{\text{End}}\left(\mathbb{C}, \mathord{\text{B.thetaSpace}}\left(\chi\right)\right)$ $Q$, parameter of type $\forall\, a,\quad \mathord{\text{Commute}}\left(\mathord{\text{thetaShiftEnd}}\left(a\right), Q\right)$ $h$, There exists complex number $c$ such that $Q$ equals $c \cdot 1$.

$$
\begin{gathered}
\forall\, Q : \mathord{\text{End}}\left(\mathbb{C}, \mathord{\text{B.thetaSpace}}\left(\chi\right)\right),\; h : \forall\, a,\quad \mathord{\text{Commute}}\left(\mathord{\text{thetaShiftEnd}}\left(a\right), Q\right), \\
\exists\, c\in \mathbb{C},\quad Q = c \cdot 1
\end{gathered}
$$

**Lean declaration (line 212)**

```lean
lemma IsAppellHumbert.schur_lemma {Q : End ℂ (B.thetaSpace χ)} (h : ∀ a,
  Commute (thetaShiftEnd a) Q) : ∃ c : ℂ, Q = c • 1
```

## `IsAppellHumbert.exists_theta_ne_zero`

**Lemma**

There exists parameter $f$ such that $f$ belongs to $\mathord{\text{B.thetaSpace}}\left(\chi\right)$ and $f$ does not equal $0$.

$$
\exists\, f,\quad f \in \mathord{\text{B.thetaSpace}}\left(\chi\right) \land f \ne 0
$$

**Lean declaration (line 216)**

```lean
lemma IsAppellHumbert.exists_theta_ne_zero : ∃ f ∈ B.thetaSpace χ, f ≠ 0
```

## `IsAppellHumbert.exists_nsmul_mem_of_mem_dualLattice`

**Lemma**

There exists parameter $N$ such that $N$ does not equal $0$ and (For any parameter $a$, if $a$ belongs to $\mathord{\text{B.dualLattice}}$, then $N \cdot a$ belongs to $L$).

$$
\exists\, N,\quad N \ne 0 \land \left(\forall\, a,\quad a \in \mathord{\text{B.dualLattice}} \Longrightarrow N \cdot a \in L\right)
$$

**Lean declaration (line 219)**

```lean
lemma IsAppellHumbert.exists_nsmul_mem_of_mem_dualLattice : ∃ N ≠ 0, ∀ a ∈ B.dualLattice, N • a ∈
  L
```

## Lean context

```lean
open FourierTransform Complex Module MeasureTheory QuotientAddGroup Fintype Quotient
  LinearMap.BilinForm Submodule Finset ComplexConjugate IsZLattice

variable {V : Type} [FinComplexSpace V] {L : Submodule ℤ V} [IsFullRankLattice L] {B :
  LatticeForm L} {χ f} [hB : IsAppellHumbert B χ] [hp : IsPosRiemann B] (hf : f ∈ B.thetaSpace χ)

attribute [local simp] funext_iff neg_div fieldLe mul_add Real.pi_pos pr_iff isAppellHumbert_iff
  finrank_linearMap sq conj_mul' norm_smul conj_ofNat add_smul mk_eq_add_mul_I

attribute [local simp ←] exp_add mul_sum integral_conj Real.exp_add zsmul_eq_mul' map_zsmul

omit [IsFullRankLattice L] in

omit [IsFullRankLattice L] in

include hB hf

omit hp

omit hf

include hp
```
