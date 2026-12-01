# Mathematical notes on `ThetaFunctional.lean`

Source file `src/Lib/Weil/Construction/ThetaFunctional.lean`

Declarations identified: 27.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
> result; see Lib.Weil.DualPair.PairSplitting).
> 
> This file: The finite-adelic cocycle of the Weil operators written as a finite Gauss sum. Finite
> cocycle is trivial: metaplectic cover splits over the finite-adelic unitary group. Adelic
> multiplier, vacuum measure; the cocycle is trivial on the adelic unitary group. Existence and
> uniqueness of the invariant theta functional; Poisson-type sum over rational points.

## `stdLattice.finProjAction`

> The action of G_f on finite adelic vectors by matrix multiplication, as a
> `Heisenberg.MultiplierAction` for the finite vacuum, with multiplier Δ_f and cocycle
> `stdLattice.finProjAction.1`.

This declaration is shown in the original Lean. Unsupported symbol ,.

**Lean declaration (line 21)**

```lean
def stdLattice.finProjAction : Σ c,
  (finHeis E ι).MultiplierAction (latticeMeasure ..) finVac (Gf E ι) c := ⟨_, by simp [finHeis,
  HSMul.hSMul, SMul.smul], fun g ↦ ⟨by fun_prop, (map_mulVec_haar_finAdele ..).trans (by
  obtain := congr(‖$(finMultiplier_inv g)‖), finMultiplier_ne_zero g; simp_all [finMultiplier,
    glMultiplier_inv, chiFin, chiAdelic, finIdeleAbs, Circle.norm_coe, abs_of_nonneg])⟩, _,
  (isLocallyConstant_of_eventually_mul ((isOpen_Kf.eventually_mem (by simp)).mono fun _ h g ↦ by
  simpa using! glMultiplier_mul_of_mem g (one_mem _) h)).continuous,
  finMultiplier_eq_one_of_mem (by simp), finMultiplier_inv, by tauto⟩
```

## `stdLattice.exists_gauss_sum_finProjAction`

> The finite cocycle as a Gauss sum: c(g,s)Δ_f(s⁻¹)Δ_f(gs) = Δ_f(g)∑_{q∈Q} χ(γ(q)) for some finite
> Ô-module Q and function γ with χ(γ(tq)) = χ(t̄tγ(q)) for t in Ô, where t kills Q whenever ts⁻¹ is
> integral; χ is `stdLattice.psi₀`.

**Lemma**

For any parameter of type $\mathord{\text{Gf}}\left(E, \iota\right)$ $g$, $s$, There exists parameter of type $\mathord{\text{ModuleCat}}.\{\text{max u\_1 u\_2}\}\left(\mathord{\text{Ô}}\left(E\right)\right)$ $Q$, parameter of type $\mathord{\text{Fintype}}\left(Q\right)$ $\mathord{\text{\_}}$, parameter of type $Q \to \mathord{\text{\_}}$ $\gamma$ such that $\mathord{\text{finProjAction.1}}\left(g, s\right) \cdot \mathord{\text{finMultiplier}}\left(s^{-1}\right) \cdot \mathord{\text{finMultiplier}}\left(g \cdot s\right)$ equals $\left(\sum_{q} \mathord{\text{psi₀}}\left(E, \gamma\left(q\right)\right)\right) \cdot \mathord{\text{finMultiplier}}\left(g\right)$ and (For any parameter of type $\mathord{\text{Ô}}\left(E\right)$ $t$, parameter $q$, $\mathord{\text{psi₀}}\left(E, \gamma\left(t \cdot q\right)\right)$ equals $\mathord{\text{psi₀}}\left(E, \mathord{\text{Star.star}}\left(\uparrow t\right) \cdot t \cdot \gamma\left(q\right)\right)$ and (if $\mathord{\text{t.1}} \cdot s^{-1}.1.1$ belongs to $\mathord{\text{Ô}}\left(E\right).\mathord{\text{matrix}}$, then $t \cdot q$ equals $0$)).

$$
\begin{gathered}
\forall\, g, s : \mathord{\text{Gf}}\left(E, \iota\right), \\
\exists\, Q : \mathord{\text{ModuleCat}}.\{\text{max u\_1 u\_2}\}\left(\mathord{\text{Ô}}\left(E\right)\right),\;\mathord{\text{\_}} : \mathord{\text{Fintype}}\left(Q\right),\;\gamma : Q \to \mathord{\text{\_}},\quad \mathord{\text{finProjAction.1}}\left(g, s\right) \cdot \mathord{\text{finMultiplier}}\left(s^{-1}\right) \cdot \mathord{\text{finMultiplier}}\left(g \cdot s\right) = \left(\sum_{q} \mathord{\text{psi₀}}\left(E, \gamma\left(q\right)\right)\right) \cdot \mathord{\text{finMultiplier}}\left(g\right) \land \left(\forall\, t : \mathord{\text{Ô}}\left(E\right),\;q,\quad \mathord{\text{psi₀}}\left(E, \gamma\left(t \cdot q\right)\right) = \mathord{\text{psi₀}}\left(E, \mathord{\text{Star.star}}\left(\uparrow t\right) \cdot t \cdot \gamma\left(q\right)\right) \land \left(\mathord{\text{t.1}} \cdot s^{-1}.1.1 \in \mathord{\text{Ô}}\left(E\right).\mathord{\text{matrix}} \Longrightarrow t \cdot q = 0\right)\right)
\end{gathered}
$$

**Lean declaration (line 33)**

```lean
lemma stdLattice.exists_gauss_sum_finProjAction (g s : Gf E ι) : ∃ (Q : ModuleCat.{max u_1 u_2} (Ô
  E)) (_ : Fintype Q) (γ : Q → _), finProjAction.1 g s * finMultiplier s⁻¹ * finMultiplier (g * s) =
  (∑ q, psi₀ E (γ q)) * finMultiplier g ∧ ∀ (t : Ô E) q, psi₀ E
  (γ (t • q)) = psi₀ E (Star.star ↑t * t * γ q) ∧ (t.1 • s⁻¹.1.1 ∈ (Ô E).matrix → t • q = 0)
```

## `stdLattice.finProjAction_cocycle_eq_one_of_mem`

**Lemma**

For any parameter $g$, assuming $s$ belongs to $\mathord{\text{Kf}}\left(E, \iota\right)$ (denoted by $\mathord{\text{hs}}$), $\mathord{\text{finProjAction.1}}\left(g, s\right)$ equals $1$.

$$
\begin{gathered}
\forall\, \mathord{\text{hs}} : s \in \mathord{\text{Kf}}\left(E, \iota\right),\; g, \\
\mathord{\text{finProjAction.1}}\left(g, s\right) = 1
\end{gathered}
$$

**Lean declaration (line 69)**

```lean
lemma stdLattice.finProjAction_cocycle_eq_one_of_mem (hs : s ∈ Kf E ι) g :
  finProjAction.1 g s = 1
```

## `stdLattice.mem_cocycleRadical`

> Triviality of the finite cocycle: every s in G_f lies in the subgroup
> `Heisenberg.IsVacuum.cocycleRadical` for the action `stdLattice.finProjAction` on the finite vacuum,
> that is, c(g,s) = 1 for all g in G_f.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 80)**

```lean
lemma stdLattice.mem_cocycleRadical :
  s ∈ cocycleRadical finProjAction.2 (finProjAction_cocycle_eq_one_of_mem (by simp)) :=
  s.mem_of_Kf_le_of_supportedOn_le finProjAction_cocycle_eq_one_of_mem fun w s hs ↦ by
  wlog! h : w.IsSplit → (s⁻¹.atPlace w).1 ∈ (LocInt w).matrix generalizing s
  exact (mul_mem_cancel_left (this _ (atSplit_mem_supportedOn h.1 _⁻¹)
    (by simp_all; exact ((saturatingElem s⁻¹.1).2.map_evalAt w).1))).1 (this _
    (mul_mem (by simp) hs) (by simpa [h] using! ((saturatingElem s⁻¹.1).2.map_evalAt _).2.1))
  intro g; obtain ⟨⟨M, _, γ, e, c⟩, N, a, _, R, hb, rfl, -⟩ :=
    exists_gauss_sum_finProjAction g s, congr((fun v ↦ √‖modelInner v v‖) ($(weilOp_triple
    finProjAction.2 g s) isVacuum_finVac.vacElem)).symm, g.exists_supportedOn_mul_trivialOn {w}
  have := @finMultiplier_ne_zero E ι
  simp [← (commute_supportedOn_trivialOn hs hb).right_comm, *, mul_mem, field,
    finProjAction_cocycle_eq_one_of_mem, -weilOp,
    isVacuum_finVac.2, show finMultiplier (_ * R) =
    finMultiplier _ * finMultiplier _ from glMultiplier_mul (atPlace_eq_one_or _ hb)] at e N
  let t := Subtype.mk _ (idem_mem_Ô (star {w})ᶜ)
  have k q := (c t q).2 (idem_mul_mem_Ô.2 fun u n ↦ (by
    clear c; by_cases u = w <;> aesop : (s⁻¹.atPlace u).1 ∈ (LocInt u).matrix) · ·)
  by_cases! hw : w.IsSplit
  apply N ▸ eq_coe_norm_of_nonneg
  simp [by simpa [sub_smul, k, (by ext1; simp [t, idem_apply]; grind : (1 - star t.1) *
    (1 - t) = 0)] using c (1 - t), finMultiplier_eq_of_supportedOn (S := {w}), mul_mem, *, chiFin,
    chiAdelic, field, by simpa [← eq_div_iff, finMultiplier_ne_zero] using e]; bound
  obtain ⟨⟨r, e', _⟩, i, _, _⟩ := StablyUnram.exists_sq_eq_q_of_inert hw, ‹WeilData E›.exists_i_c₀
  have d t (m : t ∈ supportedOn ι {w}) := by simpa [WeilData.υ_inert, hw, ← e',
    ← finMultiplier.eq_1] using (glMultiplier_eq_pow_of_local
    (mem_supportedOn.1 m · · (by grind [star_star])) ((saturatingElem _).2.map_evalAt _))
  apply eq_one_of_orbits (algebraMap _ (Ô E) i • ·) (psi₀ E ∘ γ) (-r) (by grind [Int.ModEq])
    (by simpa using c 0) (fun q ↦ ⟨isOfFinOrder_ψf _, ?_⟩) N (by
    simpa [*, IsSelfAdjoint, AddChar.map_neg_eq_inv, inv_eq_conj] using
      Weil.normNegOne (E := E).isUnit
      |>.smul_bijective.sum_comp (psi₀ E ∘ γ)) (by simpa [*, mul_mem, mul_assoc, ← pow_add] using e)
  simpa [*, ← map_mul, ← coe_star_ringOfIntegers, smul_smul, sub_smul] using (isUnit_Ô.2 fun u ↦ by
    by_cases u = w <;> norm_num [t, star_injective.eq_iff' hw, *]
    simpa [map_ofNat] using
      v_algebraMap_eq_one (u.2.notMem_of_isCoprime_of_mem (Odd.coprime_two_right (by
    grind)).cast u.1.absNorm_mem) : IsUnit (t - 1 - 1)).smul_eq_zero (x := q)
```

## `finAction`

> The matrix action of the finite adelic unitary group on the finite Heisenberg datum with
> multiplier Δ_f, packaged with the fact that its cocycle is identically 1.

This declaration is shown in the original Lean. Expected ,, found with.

**Lean declaration (line 120)**

```lean
def finAction : (stdLattice.finHeis E ι).MultiplierAction (latticeMeasure ..) stdLattice.finVac
  (Gf E ι) := {stdLattice.finProjAction.2 with cocycle g _ := stdLattice.mem_cocycleRadical g}
```

## `weilMultiplier`

> The multiplier Δ(g) = Δ_f(g_f) ∏_τ conj(det d_τ) for g in G, d_τ the block of g_τ on the
> negative coordinates.

**Definition**

define $\mathord{\text{weilMultiplier}}$ as $\left(\prod_{w} \mathord{\text{realMultiplier}}\left(\mathord{\text{g.1}}\left(w\right)\right)\right) \cdot \mathord{\text{finMultiplier}}\left(\mathord{\text{g.2}}\right)$.

$$
\mathord{\text{weilMultiplier}} = \left(\prod_{w} \mathord{\text{realMultiplier}}\left(\mathord{\text{g.1}}\left(w\right)\right)\right) \cdot \mathord{\text{finMultiplier}}\left(\mathord{\text{g.2}}\right)
$$

**Lean declaration (line 129)**

```lean
def weilMultiplier := (∏ w, realMultiplier (g.1 w)) * finMultiplier g.2
```

## `vacuumMeasure`

> The Haar measure on 𝔸^n that is the image of the product of `realMeasure` and `latticeMeasure`
> under the isomorphism `adelicSum` from real and finite coordinates.

**Definition**

define $\mathord{\text{vacuumMeasure}}$ as $\mathord{\text{realMeasure}}\left(\mathord{\text{\_}}\right).\mathord{\text{prod}}\left(\mathord{\text{latticeMeasure}}\left(E, n\right)\right).\mathord{\text{map}}\left(\mathord{\text{adelicSum}}\left(E, 1\right).\mathord{\text{equiv}}, \mathord{\text{deriving}}, \mathord{\text{IsAddHaarMeasure}}\right)$.

$$
\mathord{\text{vacuumMeasure}} = \mathord{\text{realMeasure}}\left(\mathord{\text{\_}}\right).\mathord{\text{prod}}\left(\mathord{\text{latticeMeasure}}\left(E, n\right)\right).\mathord{\text{map}}\left(\mathord{\text{adelicSum}}\left(E, 1\right).\mathord{\text{equiv}}, \mathord{\text{deriving}}, \mathord{\text{IsAddHaarMeasure}}\right)
$$

**Lean declaration (line 135)**

```lean
def vacuumMeasure :=
  ((realMeasure _).prod (latticeMeasure E n)).map (adelicSum E 1).equiv deriving IsAddHaarMeasure
```

## `isVacuum_vacuumFn`

**Typeclass instance**

provide an instance of $\mathord{\text{adelicHeis}}\left(E, s\right).\mathord{\text{IsVacuum}}\left(\mathord{\text{vacuumMeasure}}, \mathord{\text{vacuumFn}}\right)$.

$$
\mathord{\text{adelicHeis}}\left(E, s\right).\mathord{\text{IsVacuum}}\left(\mathord{\text{vacuumMeasure}}, \mathord{\text{vacuumFn}}\right)
$$

**Lean declaration (line 138)**

```lean
instance isVacuum_vacuumFn : (adelicHeis E s).IsVacuum vacuumMeasure vacuumFn
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{DistribMulAction}}\left(G\left(E, s\right), n \to \mathord{\text{𝔸}}\left(E\right)\right)$.

$$
\mathord{\text{DistribMulAction}}\left(G\left(E, s\right), n \to \mathord{\text{𝔸}}\left(E\right)\right)
$$

**Lean declaration (line 146)**

```lean
instance : DistribMulAction (G E s) (n → 𝔸 E)
```

## `smul_eq_mat_mulVec`

**Lemma**

For any parameter $x$, $g \cdot x$ equals $\mathord{\text{g.mat}} \cdot \mathord{\text{ᵥ}}\left(x\right)$.

$$
\begin{gathered}
\forall\, x, \\
g \cdot x = \mathord{\text{g.mat}} \cdot \mathord{\text{ᵥ}}\left(x\right)
\end{gathered}
$$

**Lean declaration (line 148)**

```lean
@[simp] lemma smul_eq_mat_mulVec x : g • x = g.mat *ᵥ x
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{ContinuousSMul}}\left(G\left(E, s\right), n \to \mathord{\text{𝔸}}\left(E\right)\right)$.

$$
\mathord{\text{ContinuousSMul}}\left(G\left(E, s\right), n \to \mathord{\text{𝔸}}\left(E\right)\right)
$$

**Lean declaration (line 150)**

```lean
instance : ContinuousSMul (G E s) (n → 𝔸 E)
```

## `adelicAction`

> The continuous, β- and measure-preserving action of the adelic unitary group on 𝔸^n by matrices,
> with multiplier Δ and trivial cocycle: Δ(g)Δ(h)·conj Δ(gh) times the vacuum integral is 1.
> 
> Known result: Adelic Weil representation of a unitary group and the invariant theta functional.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 158)**

```lean
@[simps Δ] def adelicAction : (adelicHeis E s).MultiplierAction vacuumMeasure vacuumFn (G E s) := by
  use ?_, fun g ↦ .of_semiconj ⟨by fun_prop, rfl⟩ (.prod ((realAction _).2 _) (finAction.2 _))
    (mat_mulVec_adelicSum g · |>.symm) (by fun_prop), weilMultiplier,
    .mul (by fun_prop [realMultiplier]) finAction.4.snd', ?_, ?_, fun g h ↦ (by
    simpa only [weilMultiplier, ← realMultiplier_blockU, ← map_mul, ← map_inv, smul_eq_mat_mulVec,
      ← map_add, OrthogonalSum.beta_equiv, realAction, (adelicSum E s).integral_eq_integral_prod,
      mat_mulVec_adelicSum, OrthogonalSum.vac_equiv, ← integral_prod_mul, mul_mul_mul_comm _ _
      (_ * _), mul_mul_mul_comm _ (realVac _), mul_mul_mul_comm _ (realMultiplier _)] using!
      Submonoid.mul_mem ⊥ ((realAction _).7 (blockU g.1) (blockU h.1)) (finAction.7 g.2 _)) <;>
    simp [adelicHeis, mat, ↓form_mulVec_mulVec, weilMultiplier, realMultiplier,
    finMultiplier_eq_one_of_mem, finMultiplier_inv, ← principalMinor_coe_inv]
```

## `ratVectors`

> The rational points of V: the additive subgroup of 𝔸^n of vectors x⁻¹y, y in E^n, with x the
> adelic frame of V.

**Definition**

define $\mathord{\text{ratVectors}}$ as $\mathord{\text{V.vecAtPoint.toAddMonoidHom.range}}$.

$$
\mathord{\text{ratVectors}} = \mathord{\text{V.vecAtPoint.toAddMonoidHom.range}}
$$

**Lean declaration (line 177)**

```lean
def ratVectors := V.vecAtPoint.toAddMonoidHom.range
```

## `mem_ratVectors_iff`

**Lemma**

For any parameter $y$, $y$ belongs to $\mathord{\text{V.ratVectors}}$ if and only if $\mathord{\text{V.x}} \cdot \mathord{\text{ᵥ}}\left(y\right)$ belongs to $\mathord{\text{\_root\_.ratVectors}}\left(E, n\right)$.

$$
\begin{gathered}
\forall\, y, \\
y \in \mathord{\text{V.ratVectors}} \iff \mathord{\text{V.x}} \cdot \mathord{\text{ᵥ}}\left(y\right) \in \mathord{\text{\_root\_.ratVectors}}\left(E, n\right)
\end{gathered}
$$

**Lean declaration (line 180)**

```lean
lemma mem_ratVectors_iff {y} : y ∈ V.ratVectors ↔ V.x *ᵥ y ∈ _root_.ratVectors E n
```

## `Instance 3`

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 183)**

```lean
instance : CompactSpace (_ ⧸ V.ratVectors) := (Homeomorph.Quotient.congr (.smul V.x⁻¹) (by simp
  [QuotientAddGroup.leftRel_eq, mem_ratVectors_iff, mulVec_neg, Units.smul_def])).compactSpace (X :=
  _ ⧸ _root_.ratVectors ..)
```

## `beta_vecAtPoint_eq_one`

**Lemma**

For any parameter $x$, $y$, $\mathord{\text{adelicHeis}}\left(E, s\right).\beta\left(\mathord{\text{V.vecAtPoint}}\left(x\right), \mathord{\text{V.vecAtPoint}}\left(y\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, x, y, \\
\mathord{\text{adelicHeis}}\left(E, s\right).\beta\left(\mathord{\text{V.vecAtPoint}}\left(x\right), \mathord{\text{V.vecAtPoint}}\left(y\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 189)**

```lean
lemma beta_vecAtPoint_eq_one x y : (adelicHeis E s).β (V.vecAtPoint x)
  (V.vecAtPoint y) = 1
```

## `IsRatInvariant`

> A bounded functional ℓ on 𝒮(V) is invariant under the rational Heisenberg operators:
> ℓ(ϱ(γ)v) = ℓ(v) for all v and all γ in `Space.ratVectors`.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 194)**

```lean
def IsRatInvariant := ∀ᵉ (γ ∈ V.ratVectors) (v), ℓ (heisOp γ v) = ℓ v
```

## `IsThetaFunctional`

> A theta functional of V: a bounded θ on 𝒮(V), invariant under the rational Heisenberg
> operators, with |θ(ϱ(x)vac)|² of mean 1 over 𝔸^n modulo rational points.

**Definition of the proposition**

$\mathord{\text{V.IsRatInvariant}}\left(\theta\right)$ holds and $\mathord{\text{quotMean}}\left(\mathord{\text{V.ratVectors}}, x \mapsto \theta\left(\mathord{\text{heisOp}}\left(x, \mathord{\text{vacElem}}\right)\right) \cdot \mathord{\text{conj}}\left(\theta\left(\mathord{\text{heisOp}}\left(x, \mathord{\text{vacElem}}\right)\right)\right)\right)$ equals $1$.

$$
\mathord{\text{V.IsRatInvariant}}\left(\theta\right) \land \mathord{\text{quotMean}}\left(\mathord{\text{V.ratVectors}}, x \mapsto \theta\left(\mathord{\text{heisOp}}\left(x, \mathord{\text{vacElem}}\right)\right) \cdot \mathord{\text{conj}}\left(\theta\left(\mathord{\text{heisOp}}\left(x, \mathord{\text{vacElem}}\right)\right)\right)\right) = 1
$$

**Lean declaration (line 198)**

```lean
def IsThetaFunctional := V.IsRatInvariant θ ∧
  quotMean V.ratVectors (fun x ↦ θ (heisOp x vacElem) * conj (θ (heisOp x vacElem))) = 1
```

## `isDualFamily_beta_sq`

**Lemma**

$\mathord{\text{IsDualFamily}}\left(\mathord{\text{V.ratVectors}}, \gamma, x \mapsto \mathord{\text{adelicHeis}}\left(E, s\right).\beta\left(x, \mathord{\text{V.vecAtPoint}}\left(\gamma\right)\right)^{2}\right)$ holds.

$$
\mathord{\text{IsDualFamily}}\left(\mathord{\text{V.ratVectors}}, \gamma, x \mapsto \mathord{\text{adelicHeis}}\left(E, s\right).\beta\left(x, \mathord{\text{V.vecAtPoint}}\left(\gamma\right)\right)^{2}\right)
$$

**Lean declaration (line 206)**

```lean
lemma isDualFamily_beta_sq : IsDualFamily V.ratVectors fun γ x ↦
  (adelicHeis E s).β x (V.vecAtPoint γ) ^ 2
```

## `summable_modelInner`

**Lemma**

$\mathord{\text{Summable}}\left(\gamma \mapsto \mathord{\text{modelInner}}\left(f', \mathord{\text{heisOp}}\left(\mathord{\text{V.vecAtPoint}}\left(\gamma\right), f\right)\right)\right)$ holds.

$$
\mathord{\text{Summable}}\left(\gamma \mapsto \mathord{\text{modelInner}}\left(f', \mathord{\text{heisOp}}\left(\mathord{\text{V.vecAtPoint}}\left(\gamma\right), f\right)\right)\right)
$$

**Lean declaration (line 219)**

```lean
lemma summable_modelInner : Summable fun γ ↦ modelInner f' (heisOp (V.vecAtPoint γ) f)
```

## `isContPeriodic`

**Lemma**

$\mathord{\text{IsContPeriodic}}\left(\mathord{\text{V.ratVectors}}, x \mapsto \mathord{\text{ℓ}}\left(\mathord{\text{heisOp}}\left(x, f\right)\right) \cdot \mathord{\text{conj}}\left(\mathord{\text{ℓ'}}\left(\mathord{\text{heisOp}}\left(x, f'\right)\right)\right)\right)$ holds.

$$
\mathord{\text{IsContPeriodic}}\left(\mathord{\text{V.ratVectors}}, x \mapsto \mathord{\text{ℓ}}\left(\mathord{\text{heisOp}}\left(x, f\right)\right) \cdot \mathord{\text{conj}}\left(\mathord{\text{ℓ'}}\left(\mathord{\text{heisOp}}\left(x, f'\right)\right)\right)\right)
$$

**Lean declaration (line 229)**

```lean
lemma isContPeriodic : IsContPeriodic V.ratVectors fun x ↦
  ℓ (heisOp x f) * conj (ℓ' (heisOp x f'))
```

## `quotMean_eq`

**Lemma**

$\mathord{\text{quotMean}}\left(\mathord{\text{V.ratVectors}}, x \mapsto \mathord{\text{ℓ}}\left(\mathord{\text{heisOp}}\left(x, f\right)\right) \cdot \mathord{\text{conj}}\left(\mathord{\text{ℓ'}}\left(\mathord{\text{heisOp}}\left(x, f'\right)\right)\right)\right)$ equals $c \cdot \mathord{\text{modelInner}}\left(f', f\right)$.

$$
\mathord{\text{quotMean}}\left(\mathord{\text{V.ratVectors}}, x \mapsto \mathord{\text{ℓ}}\left(\mathord{\text{heisOp}}\left(x, f\right)\right) \cdot \mathord{\text{conj}}\left(\mathord{\text{ℓ'}}\left(\mathord{\text{heisOp}}\left(x, f'\right)\right)\right)\right) = c \cdot \mathord{\text{modelInner}}\left(f', f\right)
$$

**Lean declaration (line 235)**

```lean
lemma quotMean_eq : quotMean V.ratVectors (fun x ↦ ℓ (heisOp x f) * conj (ℓ' (heisOp x f'))) =
  c * modelInner f' f
```

## `hasSum_modelInner`

**Lemma**

$\mathord{\text{HasSum}}\left(\gamma \mapsto c \cdot \mathord{\text{modelInner}}\left(f', \mathord{\text{heisOp}}\left(\mathord{\text{V.vecAtPoint}}\left(\gamma\right), f\right)\right), \mathord{\text{ℓ}}\left(f\right) \cdot \mathord{\text{conj}}\left(\mathord{\text{ℓ'}}\left(f'\right)\right)\right)$ holds.

$$
\mathord{\text{HasSum}}\left(\gamma \mapsto c \cdot \mathord{\text{modelInner}}\left(f', \mathord{\text{heisOp}}\left(\mathord{\text{V.vecAtPoint}}\left(\gamma\right), f\right)\right), \mathord{\text{ℓ}}\left(f\right) \cdot \mathord{\text{conj}}\left(\mathord{\text{ℓ'}}\left(f'\right)\right)\right)
$$

**Lean declaration (line 240)**

```lean
lemma hasSum_modelInner : HasSum (fun γ ↦ c * modelInner f' (heisOp (V.vecAtPoint γ) f)) (ℓ f * conj
  (ℓ' f'))
```

## `exists_isThetaFunctional`

> Every space V has a theta functional: a bounded functional θ on 𝒮(V), invariant under the
> rational Heisenberg operators, with |θ(ϱ(x)vac)|² of mean 1 over 𝔸^n modulo the rational
> points.
> 
> Known result: Adelic Weil representation of a unitary group and the invariant theta functional.

**Lemma**

There exists parameter $\theta$ such that $\mathord{\text{V.IsThetaFunctional}}\left(\theta\right)$ holds.

$$
\exists\, \theta,\quad \mathord{\text{V.IsThetaFunctional}}\left(\theta\right)
$$

**Lean declaration (line 253)**

```lean
lemma exists_isThetaFunctional : ∃ θ, V.IsThetaFunctional θ
```

## `exists_eq_apply_smul`

**Lemma**

There exists parameter $u$ such that For any parameter $\mathord{\text{ℓ}}$, if $\mathord{\text{V.IsRatInvariant}}\left(\mathord{\text{ℓ}}\right)$ holds, then $\mathord{\text{ℓ}}$ equals $\mathord{\text{ℓ}}\left(u\right) \cdot \theta$.

$$
\exists\, u,\quad \forall\, \mathord{\text{ℓ}},\quad \mathord{\text{V.IsRatInvariant}}\left(\mathord{\text{ℓ}}\right) \Longrightarrow \mathord{\text{ℓ}} = \mathord{\text{ℓ}}\left(u\right) \cdot \theta
$$

**Lean declaration (line 270)**

```lean
lemma exists_eq_apply_smul : ∃ u, ∀ ℓ, V.IsRatInvariant ℓ → ℓ = ℓ u • θ
```

## `eq_smul`

> If θ is a theta functional of V, every bounded functional ℓ on 𝒮(V) invariant under the
> Heisenberg operators ϱ(γ), γ a rational point of V, is a complex multiple of θ.

**Lemma**

For any parameter of type $\mathord{\text{V.IsRatInvariant}}\left(\mathord{\text{ℓ}}\right)$ $\mathord{\text{hℓ}}$, There exists complex number $c$ such that $\mathord{\text{ℓ}}$ equals $c \cdot \theta$.

$$
\begin{gathered}
\forall\, \mathord{\text{hℓ}} : \mathord{\text{V.IsRatInvariant}}\left(\mathord{\text{ℓ}}\right), \\
\exists\, c\in \mathbb{C},\quad \mathord{\text{ℓ}} = c \cdot \theta
\end{gathered}
$$

**Lean declaration (line 277)**

```lean
lemma eq_smul (hℓ : V.IsRatInvariant ℓ) : ∃ c : ℂ, ℓ = c • θ
```

## `injective_apply_heisOp`

**Lemma**

$\mathord{\text{Injective}}\left(f, x \mapsto \theta\left(\mathord{\text{heisOp}}\left(x, f\right)\right)\right)$ holds.

$$
\mathord{\text{Injective}}\left(f, x \mapsto \theta\left(\mathord{\text{heisOp}}\left(x, f\right)\right)\right)
$$

**Lean declaration (line 280)**

```lean
lemma injective_apply_heisOp : Injective fun f x ↦ θ (heisOp x f)
```

## Lean context

```lean
noncomputable section

open Set Function MeasureTheory NumberField Submodule Complex ComplexOrder Gf Heisenberg.IsVacuum

variable {E ι : Type*} [Field E] [CMType E] [WeilData E] [Fintype ι]

variable {E ι : Type _} [Field E] [CMType E] [Fintype ι]
  [WeilData E] ⦃s : Gf E ι⦄

open Matrix Measure U Heisenberg G WeilData ComplexConjugate IsVacuum

variable {E : Type*} [Field E] [CMType E] [WeilData E] {n : Type*}
  [Fintype n] {s : n → _} (g : G E s)

set_option synthInstance.maxSize 999

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n] {s : n → _}
  (g : G E s)

end

namespace Space

variable {E : Type*} [Field E] [CMType E] [WeilData E] {n : Type _} [Fintype n] {s : n → ℤˣ}
  (V : Space E n s) (ℓ ℓ' θ : Model (adelicHeis E s) →L[ℂ] ℂ)

omit [WeilData E] in

attribute [local simp↓] add_left add_right modelInner_heisOp_vacElem

variable {V ℓ ℓ' θ} (h : V.IsThetaFunctional θ) (h' : V.IsRatInvariant ℓ') (hℓ : V.IsRatInvariant ℓ)
  {c : ℂ}
  (hc : quotMean V.ratVectors (fun x ↦ ℓ (heisOp x vacElem) * conj (ℓ' (heisOp x vacElem))) = c)
  (f' f : Model (adelicHeis E s))

namespace IsRatInvariant

include h' hℓ

include hc

end IsRatInvariant

namespace IsThetaFunctional

include h
```
