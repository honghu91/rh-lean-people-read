# Mathematical notes on `UniversalFamily.lean`

Source file `src/Lib/Shimura/ThetaModuli/UniversalFamily.lean`

Declarations identified: 7.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Known result: Moduli of abelian varieties by theta values (theta-null embedding, universal
> family). Here the base is the closure of theta values at level points of PEL tori rather than being
> cut out by quartic relations, the theta group is odd, and residue characteristic 2 is allowed.
> Flatness comes from constant Hilbert ranks, and the group law and action come from an r-fold Riemann
> theta relation. Source: D. Mumford, On the equations defining abelian varieties II, Invent. Math. 3
> (1967) 75-135, section 6; theta groups in part I, Invent. Math. 1 (1966).
> 
> Part of: Integral Kuga–Sato models for GU(1,n−1) with level covers and congruence relation (known
> result; see Lib.Shimura.IntegralModel.ModelExistence).
> 
> This file: Analytic families immerse, finitely many meet every point; covers have only the expected
> points. Universal theta family over a smooth projective base, uniformised by balls.

## `AnalyticFamily.holomorphic_immersive`

> Balls immerse. Let objects x_b of X be modelled with the period maps of the analytic family
> f. If b lies in f.U and the uniformisation (b', z) ↦ ψ(b', z) is holomorphic at every (b,
> z), then b' ↦ x_b' is a holomorphic immersion at b.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 27)**

```lean
lemma AnalyticFamily.holomorphic_immersive {Z τ} {X : ThetaFamily D Z τ} {x : _ →
  ThetaObject X _} (m : ∀ b, (x b).TorusModel (f.torus b).toPeriodMap) {b}
  (h₀ : b ∈ f.U) : let ψ q := atGeneric (m _).uniformisation.expMap q.2 ≫ (x q.1).toFamily.left
  (∀ z, HolomorphicAt ψ (b, z)) → IsHolImmersionAt x b := by
  intro ψ H
  use by simpa [ψ] using ((H 0).comp (g := (·, _)) (by fun_prop)).comp_hom (hom _), fun v hv ↦
    f.eq_zero_of_linear _ h₀ _ fun _ ↦ sub_eq_zero.1
    (((m _).uniformisation.immersive_of_isPullback (x _).isGroupBaseChange.1 0).2 _ ((isJet_comp_iff
    (by fun_prop) (H _)).2 (isFirstOrderConst_iff.2 fun U r k ↦ ?_)))
  obtain ⟨d, a, L, c⟩ := f.analyticAt _ h₀,
    (H 0 (PointFn.isRegularOn_ofSection r) k).imp_right (·.fderiv.neg.differentiableAt)
  set i : _ →L[ℂ] BallBase D.Index × BallFibre E D.Index := .inr ..
  have R w : fderiv ℂ (PointFn.ofSection r _ <| ψ ·) (b, 0)
      (i (fderiv ℂ (f.torus · |>.Q ((f.torus b).Q.symm w)) b v)) = L (i w) (v, 0) := by
    induction eq_top_iff'.1 (m b).uniformisation.3.2.1 w using span_induction
    any_goals simp (disch := fun_prop) [fderiv_fun_add, fderiv_fun_const_smul, *]
    by_contra
    apply (tendsto_natCast_atTop_cobounded.eventually (tendsto_inv₀_cobounded' (((c.hasLineDerivAt
      _).clm_apply ((hasFDerivAt_id _).hasLineDerivAt _)).neg.eventually_ne
      (by simpa [add_neg_eq_zero])))).frequently
    filter_upwards [tendsto_const_nhds.prodMk_nhds (tendsto_inv_atTop_nhds_zero_nat
      (𝕜 := ℂ).zero_smul_const _) a, eventually_ne_atTop 0] with n u hn
    simpa [i] using isFirstOrderConst_iff.1 ((H _).isFirstOrderConst_of_nsmul X.relative_dim hn
      ((isJet_comp_iff (.prodMk (hasFDerivAt_id _)
      ((d ((f.torus b).Q.symm _)).differentiableAt.hasFDerivAt.const_smul (_ : ℂ)))
      ((H _).comp_hom _)).1 (cast (by simp_all [← (x _).isGroupBaseChange.nsmul_id_comp,
      ← comp_left_assoc, ← map_nsmul, (Uniformisation.eq_zero_iff ..).1, ← Nat.cast_smul_eq_nsmul ℂ,
      (f.torus _).Q.eq_symm_apply, TorusModel.lattice_eq, ψ, mem_classLattice,
      ← (x _).isGroupBaseChange.pullSection_comp]) (hv.comp_hom (X.η 0).1)))) U r u
  simp [*]
```

## `ModuliPoint.exists_finite_reps`

> For 𝔪 ≠ 0 there are finitely many analytic families f_k of theta tori such that every point
> is isomorphic at level K(𝔪) to a point of some f_k lying over the domain of f_k.

**Lemma**

For any parameter $D$, $\nu$, parameter $\mathord{\text{𝔪}}$, assuming $\mathord{\text{𝔪}}$ does not equal $0$ (denoted by $h$), There exists type $\kappa$, parameter of type $\kappa \to \mathord{\text{AnalyticFamily}}\left(D\right)$ $f$ such that $\mathord{\text{Finite}}\left(\kappa\right)$ holds and (For any parameter of type $\mathord{\text{ModuliPoint}}\left(E, \mathord{\text{\_}}, \nu\right)$ $a$, There exists parameter $k$ such that There exists parameter $p$ such that $p$ belongs to $f\left(k\right).\mathord{\text{U.1}} \times \mathord{\text{ˢ}}\left(\mathord{\text{.univ}}\right)$ and (There exists parameter $z$ such that $\mathord{\text{a.IsLevelIso}}\left(\mathord{\text{levelGU}}\left(\mathord{\text{\_}}, \mathord{\text{𝔪}}\right), z, f\left(k\right).\mathord{\text{ballPoint}}\left(0, p\right)\right)$ holds)).

$$
\begin{gathered}
\forall\, D, \nu,\; \mathord{\text{𝔪}},\; h : \mathord{\text{𝔪}} \ne 0, \\
\exists\, \kappa : \mathord{\text{Type}},\;f : \kappa \to \mathord{\text{AnalyticFamily}}\left(D\right),\quad \mathord{\text{Finite}}\left(\kappa\right) \land \left(\forall\, a : \mathord{\text{ModuliPoint}}\left(E, \mathord{\text{\_}}, \nu\right),\quad \exists\, k,\quad \exists\, p,\quad p \in \left(f\left(k\right).\mathord{\text{U.1}} \times \mathord{\text{ˢ}}\left(\mathord{\text{.univ}}\right)\right) \land \left(\exists\, z,\quad \mathord{\text{a.IsLevelIso}}\left(\mathord{\text{levelGU}}\left(\mathord{\text{\_}}, \mathord{\text{𝔪}}\right), z, f\left(k\right).\mathord{\text{ballPoint}}\left(0, p\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 60)**

```lean
lemma ModuliPoint.exists_finite_reps D ν {𝔪} (h : 𝔪 ≠ 0) : ∃ (κ : Type) (f : κ → AnalyticFamily D),
  Finite κ ∧ ∀ a : ModuliPoint E _ ν, ∃ k, ∃ p ∈ (f k).U.1 ×ˢ .univ, ∃ z,
  a.IsLevelIso (levelGU _ 𝔪) z ((f k).ballPoint 0 p)
```

## `UniversalFamily.isHolImmersionAt_datumPoint`

> For an analytic family f of theta tori, the map sending p = (b, periods) to the complex
> point, with its 𝔪-torsion, of the Kuga–Sato variety (fibre power of the universal abelian
> scheme) is a holomorphic immersion at every p with b in the domain of f.

**Lemma**

For any parameter of type $\mathord{\text{Fin}}\left(\nu\right) \to \mathord{\text{\_}}$ $P$, parameter $\mathord{\text{𝔪}}$, parameter $p$, assuming $\mathord{\text{p.1}}$ belongs to $\mathord{\text{f.U}}$ (denoted by $\mathord{\text{hp}}$), $\mathord{\text{IsHolImmersionAt}}\left(\left(\mathord{\text{f.ballPoint}}\left(P, \mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{U.datumPoint}}\left(\mathord{\text{𝔪}}\right) \mathbin{|\!>} \mathord{\text{.left}}\right), p\right)$ holds.

$$
\begin{gathered}
\forall\, P : \mathord{\text{Fin}}\left(\nu\right) \to \mathord{\text{\_}},\; \mathord{\text{𝔪}},\; p,\; \mathord{\text{hp}} : \mathord{\text{p.1}} \in \mathord{\text{f.U}}, \\
\mathord{\text{IsHolImmersionAt}}\left(\left(\mathord{\text{f.ballPoint}}\left(P, \mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{U.datumPoint}}\left(\mathord{\text{𝔪}}\right) \mathbin{|\!>} \mathord{\text{.left}}\right), p\right)
\end{gathered}
$$

**Lean declaration (line 75)**

```lean
lemma UniversalFamily.isHolImmersionAt_datumPoint {P : Fin ν → _} {𝔪} p (hp : p.1 ∈ f.U) :
  IsHolImmersionAt (f.ballPoint P · |> U.datumPoint 𝔪 |>.left) p
```

## `UniversalFamily.GraphClosure.holomorphicAt_point`

> For an analytic family f and vectors P, the map sending p to the complex point of the cover
> C attached to the point of f with parameter p relative to P is holomorphic at every p over
> the domain of f.

**Lemma**

For any parameter $P$, $p$, assuming $\mathord{\text{p.1}}$ belongs to $\mathord{\text{f.U}}$ (denoted by $\mathord{\text{hp}}$), $\mathord{\text{HolomorphicAt}}\left(\left(\mathord{\text{f.ballPoint}}\left(P, \mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{C.point}} \mathbin{|\!>} \mathord{\text{.left}}\right), p\right)$ holds.

$$
\begin{gathered}
\forall\, P, p,\; \mathord{\text{hp}} : \mathord{\text{p.1}} \in \mathord{\text{f.U}}, \\
\mathord{\text{HolomorphicAt}}\left(\left(\mathord{\text{f.ballPoint}}\left(P, \mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{C.point}} \mathbin{|\!>} \mathord{\text{.left}}\right), p\right)
\end{gathered}
$$

**Lean declaration (line 95)**

```lean
lemma UniversalFamily.GraphClosure.holomorphicAt_point P p (hp : p.1 ∈ f.U) :
  HolomorphicAt (f.ballPoint P · |> C.point |>.left) p
```

## `UniversalFamily.GraphClosure.exists_arc`

> Every point z of the cover W is the image of the closed point under some α: Spec V → W, V a
> valuation subring of ℂ, with a point b such that: whenever a morphism u sends the complex
> point of b to that of a with its 𝔪-torsion, u∘α is the V-point of a (`ThetaFamily.IsPointOf`).

**Lemma**

For any parameter $z$, There exists parameter $\mathord{\text{ᵉ}}$, parameter of type $\mathord{\text{ValuationSubring}}\left(\mathbb{C}\right)$ $V$, parameter $\alpha$, parameter $b$, parameter of type $\mathord{\text{C.W.left.residueField}}\left(z\right) \mathbin{\text{→+*}} \mathord{\text{\_}}$ $\rho$ such that $\mathord{\text{specMap}}\left(\rho\right) \gg \mathord{\text{C.W.left.fromSpecResidueField}}\left(z\right)$ equals $\mathord{\text{specMap}}\left(\mathord{\text{residue}}\left(V\right)\right) \gg \alpha$ and (For any parameter $\mathord{\text{𝔪}}$, $u$, parameter of type $\mathord{\text{ModuliPoint}}\left(E, \mathord{\text{\_}}, \nu\right)$ $a$, if $\mathord{\text{C.point}}\left(b\right) \gg u$ equals $\mathord{\text{U.datumPoint}}\left(\mathord{\text{𝔪}}, a\right)$, then $\mathord{\text{U.family.IsPointOf}}\left(\mathord{\text{𝔪}}, a, \alpha \gg \mathord{\text{u.1}}\right)$ holds).

$$
\begin{gathered}
\forall\, z, \\
\exists\, \mathord{\text{ᵉ}},\;V : \mathord{\text{ValuationSubring}}\left(\mathbb{C}\right),\;\alpha,\;b,\;\rho : \mathord{\text{C.W.left.residueField}}\left(z\right) \mathbin{\text{→+*}} \mathord{\text{\_}},\quad \mathord{\text{specMap}}\left(\rho\right) \gg \mathord{\text{C.W.left.fromSpecResidueField}}\left(z\right) = \mathord{\text{specMap}}\left(\mathord{\text{residue}}\left(V\right)\right) \gg \alpha \land \left(\forall\, \mathord{\text{𝔪}}, u,\;a : \mathord{\text{ModuliPoint}}\left(E, \mathord{\text{\_}}, \nu\right),\quad \mathord{\text{C.point}}\left(b\right) \gg u = \mathord{\text{U.datumPoint}}\left(\mathord{\text{𝔪}}, a\right) \Longrightarrow \mathord{\text{U.family.IsPointOf}}\left(\mathord{\text{𝔪}}, a, \alpha \gg \mathord{\text{u.1}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 103)**

```lean
lemma UniversalFamily.GraphClosure.exists_arc z : ∃ᵉ (V : ValuationSubring ℂ) (α) (b) (ρ :
  C.W.left.residueField z →+* _), specMap ρ ≫ C.W.left.fromSpecResidueField z =
  specMap (residue V) ≫ α ∧ ∀ {𝔪 u} {a : ModuliPoint E _ ν}, C.point b ≫ u = U.datumPoint 𝔪 a →
  U.family.IsPointOf 𝔪 a (α ≫ u.1)
```

## `UniversalFamily.GraphClosure.point_surjective`

> Let W be the closure `UniversalFamily.GraphClosure` for a finite family γ, with ν ≥ 1. If a
> morphism c from W sends each point [a] to `UniversalFamily.datumPoint` of a for 𝔪 = 1, every complex
> point of W over R is some [a].

**Lemma**

For any parameter $c$, assuming For any parameter $a$, $\mathord{\text{C.point}}\left(a\right) \gg c$ equals $\mathord{\text{U.datumPoint}}\left(1, a\right)$ (denoted by $\mathord{\text{hc}}$), $\mathord{\text{C.point.Surjective}}$ holds.

$$
\begin{gathered}
\forall\, c,\; \mathord{\text{hc}} : \forall\, a,\quad \mathord{\text{C.point}}\left(a\right) \gg c = \mathord{\text{U.datumPoint}}\left(1, a\right), \\
\mathord{\text{C.point.Surjective}}
\end{gathered}
$$

**Lean declaration (line 119)**

```lean
lemma UniversalFamily.GraphClosure.point_surjective {c} (hc : ∀ a, C.point a ≫ c =
  U.datumPoint 1 a) : C.point.Surjective
```

## `nonempty_universalFamily`

> Let D be PEL data and R ⊂ E a localisation of O_E whose maximal ideals lie over primes good
> for D (`PEL.IsGoodAt`). Then a universal theta family `UniversalFamily` exists: its base is
> projective and smooth over R, with dense, holomorphically modelled complex objects.
> 
> Known result: Moduli of abelian varieties by theta values (theta-null embedding, universal
> family).

**Lemma**

For any parameter $E$, parameter $D$, $M$, parameter of type $\mathord{\text{Subalgebra}}\left(\mathord{\text{\_}}, E\right)$ $R$, parameter of type $\forall\, m,\quad \mathord{\text{m.IsMaximal}} \Longrightarrow \mathord{\text{D.IsGoodAt}}\left(\mathord{\text{.comap}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, R\right), m\right)\right)$ $\mathord{\text{hR}}$, assuming $E$ is a field and an instance of $\mathord{\text{CMBase}}\left(E\right)$ is available and an instance of $\mathord{\text{IsLocalization}}\left(M, R\right)$ is available and $M$ is less than or equal to $\mathord{\text{nonZeroDivisors}}\left(\mathord{\text{𝓞}}\left(E\right)\right)$ (denoted by $\mathord{\text{hM}}$), $\mathord{\text{Nonempty}}\left(\mathord{\text{UniversalFamily}}\left(D, R\right)\right)$ holds.

$$
\begin{gathered}
\forall\, E,\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMBase}}\left(E\right)\right],\; D, M,\; R : \mathord{\text{Subalgebra}}\left(\mathord{\text{\_}}, E\right),\; \left[\mathord{\text{IsLocalization}}\left(M, R\right)\right],\; \mathord{\text{hM}} : M \le \mathord{\text{nonZeroDivisors}}\left(\mathord{\text{𝓞}}\left(E\right)\right),\; \mathord{\text{hR}} : \forall\, m,\quad \mathord{\text{m.IsMaximal}} \Longrightarrow \mathord{\text{D.IsGoodAt}}\left(\mathord{\text{.comap}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, R\right), m\right)\right), \\
\mathord{\text{Nonempty}}\left(\mathord{\text{UniversalFamily}}\left(D, R\right)\right)
\end{gathered}
$$

**Lean declaration (line 158)**

```lean
lemma nonempty_universalFamily {E} [Field E] [CMBase E] {D M} {R :
  Subalgebra _ E} [IsLocalization M R] (hM : M ≤ nonZeroDivisors (𝓞 E)) (hR : ∀ m, m.IsMaximal →
  D.IsGoodAt (.comap (algebraMap _ R) m)) : Nonempty (UniversalFamily D R)
```

## Lean context

```lean
open ThetaObject Set AlgebraicGeometry Cardinal CategoryTheory Classical Filter IsLocalRing
  NumberField ModuliPoint Submodule LocallyOfFiniteType Over TorusModel

variable {E} [Field E] [CMBase E] {D : PEL E} {R ν} [NeZero ν] {U :
  UniversalFamily D R} {J} [Finite J] {γ : J → _} (C : U.GraphClosure γ ν) {f : AnalyticFamily D}

attribute [local simp] act ratConj

open And LineBundle PeriodMap ProjSpace Ideal.IsPrime
```
