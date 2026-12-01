# Mathematical notes on `CharacterLiftNorm.lean`

Source file `src/New/Exchange/CharacterLiftNorm.lean`

Declarations identified: 13.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: general results applied to the objects of this proof.
> 
> How the norm of a theta lift depends on twists. For every tame twist, the theta lift from U(W_j) to
> a definite unitary group of much larger rank is injective, and its Gram form is a non-zero
> twist-free constant times an explicit count at the level and the twist's conductor times a sum of
> Hecke operators, which also enters the chain's norm and so cancels. The Rallis inner product in the
> convergent range, with small-support data giving injectivity at a level, is known. Related work:
> J.-S. Li, Non-vanishing theorems for the cohomology of certain arithmetic quotients, 1992;
> Cossutta–Marshall, Theta lifting and cohomology growth in p-adic towers, arXiv 1106.2765, 2011;
> Rallis, Injectivity properties of liftings associated to Weil representations, 1984; Rallis,
> L-functions and the oscillator representation, 1987.
> 
> Also holds known results stated on this proof's data: Critical Hecke L-values of CM fields as
> squared norms of theta lifts from U(1) (known result; see Lib.SiegelWeil.RallisInner.SharpData).
> 
> This file: Norm of the adjoint lift from W_j: twist-free constant, explicit count, Hecke sum.
> Squared norm of the theta lift from U(1) is a Hecke L-value.

## `AuxPair.adjoint_theta_eq_formLift`

> Let l fit O, W be nonzero and y a form on W. If ⟨z, Ξ⟩ = ⟨y, θΞ⟩ for all Ξ (θ = `AuxPair.θ`),
> then z is the algebraic form of the lift of y to I_n with datum `AuxPair.fockDatum` at
> `highestVector`.

**Lemma**

For any parameter $l$, parameter of type $\mathord{\text{O.FitsParams}}\left(l\right)$ $h$, parameter of type $\mathord{\text{O.W.Form}}\left(\mathord{\text{\_}}\right)$ $y$, parameter $z$, assuming an instance of $\mathord{\text{Nonempty}}\left(r\right)$ is available and For any parameter $\Xi$, $\mathord{\text{inner}}\left(\mathbb{C}, z, \Xi\right)$ equals $\mathord{\text{O.W.petersson}}\left(y, \mathord{\text{O.θ}}\left(\Xi\right)\right)$ (denoted by $a$), $\mathord{\text{z.1}}$ equals $\mathord{\text{stdSpace}}\,\ldots.\mathord{\text{toAlgForm}}\left(\mathord{\text{O.isHCParam\_paramV}}, \mathord{\text{formLift}}\left(\mathord{\text{O.pairThetaKernel}}, \mathord{\text{typeKernel}}\left(l, \mathord{\text{\_}}\right), \mathord{\text{\_}}, \mathord{\text{O.fockDatum}}\left(\mathord{\text{highestVector}}\left(\mathord{\text{\_}}, \mathord{\text{O.paramV}}\right)\right), y\right)\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Nonempty}}\left(r\right)\right],\; l,\; h : \mathord{\text{O.FitsParams}}\left(l\right),\; y : \mathord{\text{O.W.Form}}\left(\mathord{\text{\_}}\right),\; z,\; a : \forall\, \Xi,\quad \mathord{\text{inner}}\left(\mathbb{C}, z, \Xi\right) = \mathord{\text{O.W.petersson}}\left(y, \mathord{\text{O.θ}}\left(\Xi\right)\right), \\
\mathord{\text{z.1}} = \mathord{\text{stdSpace}}\,\ldots.\mathord{\text{toAlgForm}}\left(\mathord{\text{O.isHCParam\_paramV}}, \mathord{\text{formLift}}\left(\mathord{\text{O.pairThetaKernel}}, \mathord{\text{typeKernel}}\left(l, \mathord{\text{\_}}\right), \mathord{\text{\_}}, \mathord{\text{O.fockDatum}}\left(\mathord{\text{highestVector}}\left(\mathord{\text{\_}}, \mathord{\text{O.paramV}}\right)\right), y\right)\right)
\end{gathered}
$$

**Lean declaration (line 36)**

```lean
lemma AuxPair.adjoint_theta_eq_formLift [Nonempty r] {l} (h : O.FitsParams l) {y :
  O.W.Form _} {z} (a : ∀ Ξ, inner ℂ z Ξ = O.W.petersson y (O.θ Ξ)) : z.1 =
  (stdSpace ..).toAlgForm O.isHCParam_paramV (formLift O.pairThetaKernel (typeKernel l _) _
  (O.fockDatum (highestVector _ O.paramV)) y)
```

## `AuxPair.lift_auxDatum_eq_lift_modDatum`

> Let y be automorphic and rapidly decreasing on U(W), fixed by the principal level at the
> places M. Its theta lift by v ⊗ Υ is ∏_{w∈Q} #GL_r(k_w) times its lift by the datum
> `modDatum` with real part v and function `AuxPair.levelIndicator`; Υ = `AuxPair.auxDatum`.

**Lemma**

For any parameter $v$, parameter $y$, parameter of type $\mathord{\text{HasLevel}}\left(y, \mathord{\text{levelOf}}\left(\mathord{\text{O.chosenPlace}}, \bot\right)\right)$ $h$, assuming $y$ belongs to $\mathord{\text{O.W.rapidFunctions}}$ (denoted by $\mathord{\text{hy}}$), $\mathord{\text{lift}}\left(\mathord{\text{O.pairThetaKernel}}, \mathord{\text{integrated}}\left(\mathord{\text{\_}}, v, \mathord{\text{O.auxDatum}}\right), y\right)$ equals $\mathord{\text{lift}}\left(\mathord{\text{O.pairThetaKernel}}, \mathord{\text{modDatum}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \left(\mathord{\text{Nat.card}}\left(\mathord{\text{O.TwistGL}}\left(r\right)\right) : \mathbb{C}\right) \cdot \mathord{\text{O.levelIndicator}}, v\right), y\right)$.

$$
\begin{gathered}
\forall\, v,\; y,\; \mathord{\text{hy}} : y \in \mathord{\text{O.W.rapidFunctions}},\; h : \mathord{\text{HasLevel}}\left(y, \mathord{\text{levelOf}}\left(\mathord{\text{O.chosenPlace}}, \bot\right)\right), \\
\mathord{\text{lift}}\left(\mathord{\text{O.pairThetaKernel}}, \mathord{\text{integrated}}\left(\mathord{\text{\_}}, v, \mathord{\text{O.auxDatum}}\right), y\right) = \mathord{\text{lift}}\left(\mathord{\text{O.pairThetaKernel}}, \mathord{\text{modDatum}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \left(\mathord{\text{Nat.card}}\left(\mathord{\text{O.TwistGL}}\left(r\right)\right) : \mathbb{C}\right) \cdot \mathord{\text{O.levelIndicator}}, v\right), y\right)
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma AuxPair.lift_auxDatum_eq_lift_modDatum v {y} (hy : y ∈ O.W.rapidFunctions) (h : HasLevel y
  (levelOf O.chosenPlace ⊥)) : lift O.pairThetaKernel (integrated _ v O.auxDatum) y = lift
  O.pairThetaKernel (modDatum _ _ _ ((Nat.card (O.TwistGL r) : ℂ) • O.levelIndicator) v) y
```

## `AuxPair.levelIndicator_support_and_normSq`

> Let F be γ times `AuxPair.levelIndicator`, γ = ∏_{w∈Q} #GL_r(𝔽_w), on n × r matrices modulo the
> product of the places of M and Q. Where F(y) ≠ 0, the rows of y indexed by ι form the identity, and
> ∑|F(y)|² = γ²(∏_{w∈Q} Nw)^{tr}.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 62)**

```lean
lemma AuxPair.levelIndicator_support_and_normSq : let F :=
    (Nat.card (O.TwistGL r) : ℂ) • O.levelIndicator
  (∀ y, F y ≠ 0 → (inclMatrix (O.levelModulus 1).ResRing O.incl)ᵀ * y = 1) ∧ star F ⬝ᵥ F =
    Nat.card (O.TwistGL r) ^ 2 * (∏ i, (O.twistPlace i).q) ^ (O.rankDiff * card r) := by
  let e := Equiv.ofBijective (fun (y : Matrix n r _) i ↦ (y.map (levelResidueAt i) ·))
    (Injective.bijective_of_nat_card_le (fun _ _ ↦
    ((O.levelModulus 1).matrix_ext_modulusResidue O.apart.1).2 ∘ congrFun)
    (by simp [Matrix, ↓Nat.card_pi, O.card_levelModulus_resRing, ↓card_ResField, prod_pow]))
  use ?_, (?_ : O.levelIndicator = (if e · ∈ piFinset fun i ↦ piFinset fun a ↦ ite (i.isRight ∧ a ∈
    (univ.map O.incl)ᶜ) univ {inclMatrix _ O.incl a} then 1 else 0)) ▸ by simp [dotProduct,
    ← e.symm.sum_comp,
    prod_pow, apply_ite, ← card_ResField, card_compl, -mem_compl, -mem_piFinset]; ring!
  repeat simp_all [levelIndicator, (O.levelModulus 1).matrix_ext_modulusResidue O.apart.1, e,
    mem_ite, ← ext_iff, funext_iff, mul_apply, inclMatrix, -elim_inl, -elim_inr]
```

## `AuxPair.gramFactor`

> The number [K₀ : K′ ∩ K₀] γ² (∏_{w∈Q} Nw)^{tr} / #GL_r(R), with K′ = `AuxPair.levelGroup`, γ =
> ∏_{w∈Q} #GL_r(𝔽_w), R = O_E/MQ.

**Definition**

define $\mathord{\text{AuxPair.gramFactor}}$ as $\frac{\mathord{\text{stdLevelIndex}}\left(\mathord{\text{O.levelGroup}}\right) \cdot \mathord{\text{Nat.card}}\left(\mathord{\text{O.TwistGL}}\left(r\right)\right)^{2} \cdot \left(\prod_{w} \mathord{\text{O.twistPlace}}\left(w\right).q\right)^{\mathord{\text{O.rankDiff}} \cdot \mathord{\text{card}}\left(r\right)}}{\mathord{\text{card}}\left(\mathord{\text{GL}}\left(r, \mathord{\text{O.levelModulus}}\left(1\right).\mathord{\text{ResRing}}\right)\right)}$ with values of type $\mathbb{C}$.

$$
\mathord{\text{AuxPair.gramFactor}} = \frac{\mathord{\text{stdLevelIndex}}\left(\mathord{\text{O.levelGroup}}\right) \cdot \mathord{\text{Nat.card}}\left(\mathord{\text{O.TwistGL}}\left(r\right)\right)^{2} \cdot \left(\prod_{w} \mathord{\text{O.twistPlace}}\left(w\right).q\right)^{\mathord{\text{O.rankDiff}} \cdot \mathord{\text{card}}\left(r\right)}}{\mathord{\text{card}}\left(\mathord{\text{GL}}\left(r, \mathord{\text{O.levelModulus}}\left(1\right).\mathord{\text{ResRing}}\right)\right)}
$$

**Lean declaration (line 79)**

```lean
noncomputable def AuxPair.gramFactor : ℂ := stdLevelIndex O.levelGroup * Nat.card (O.TwistGL r) ^ 2
  * (∏ w, (O.twistPlace w).q) ^ (O.rankDiff * card r) / card (GL r (O.levelModulus 1).ResRing)
```

## `Data.rallisTerm`

> The term ρ(γ)⟨y', R(γ)y⟩ (`cosetTerm`, rank n' = r + t, character μ_j⁰ϑυ^{⌊n'/2⌋}, γ modulo
> elements integral off 𝔪𝔪̄) divided by #(O_E/𝔪)^{n'r}, for 𝔪 = MQ.

**Abbreviation**

Given parameter $j$, parameter of type $\mathord{\text{Space}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, s\right)$ $V$, parameter of type $\mathord{\text{D.principalForms}}\left(V\right)$ $y'$, $y$, parameter $\gamma$, define $\mathord{\text{Data.rallisTerm}}\left(j, V, y', y, \gamma\right)$ as $\frac{\mathord{\text{cosetTerm}}\left(\mathord{\text{card}}\left(\mathord{\text{D.Y}}\left(1\right)\right), \mathord{\text{D.auxPair}}\left(\mathord{\text{ϑ}}, j\right).b, \mathord{\text{D.𝔪}}\left(\mathord{\text{ϑ}}, 1\right).\mathord{\text{places.conjClosureᶜ}}, \mathord{\text{y'.1}}, y, \gamma\right)}{\mathord{\text{card}}\left(\mathord{\text{D.Y}}\left(1\right) \times \mathord{\text{D.RowIndex}} \to \mathord{\text{D.𝔪}}\left(\mathord{\text{ϑ}}, 1\right).\mathord{\text{ResRing}}\right)}$.

$$
\mathord{\text{Data.rallisTerm}}\left(j, V, y', y, \gamma\right) = \frac{\mathord{\text{cosetTerm}}\left(\mathord{\text{card}}\left(\mathord{\text{D.Y}}\left(1\right)\right), \mathord{\text{D.auxPair}}\left(\mathord{\text{ϑ}}, j\right).b, \mathord{\text{D.𝔪}}\left(\mathord{\text{ϑ}}, 1\right).\mathord{\text{places.conjClosureᶜ}}, \mathord{\text{y'.1}}, y, \gamma\right)}{\mathord{\text{card}}\left(\mathord{\text{D.Y}}\left(1\right) \times \mathord{\text{D.RowIndex}} \to \mathord{\text{D.𝔪}}\left(\mathord{\text{ϑ}}, 1\right).\mathord{\text{ResRing}}\right)}
$$

**Lean declaration (line 84)**

```lean
noncomputable abbrev Data.rallisTerm j (V : Space _ _ s) (y' y : D.principalForms V) γ :=
  cosetTerm (card (D.Y 1)) (D.auxPair ϑ j).b (D.𝔪 ϑ 1).places.conjClosureᶜ y'.1 y γ / card
  (D.Y 1 × D.RowIndex → (D.𝔪 ϑ 1).ResRing)
```

## `Data.exists_isSphericalWith_iota`

> For each eigensystem p there is a family F such that, for every form y on Y₀ of eigensystem
> p and every split w with w, w̄ not among the chosen places over g, the lift ιy for the
> trivial twist has eigensystem F_w at w.

**Lemma**

For any parameter $p$, There exists parameter of type $\mathord{\text{\_}} \to \mathord{\text{\_}}$ $F$ such that For any parameter $y$, if $y$ belongs to $\mathord{\text{D.eigenPart}}\left(\mathord{\text{\_}}, p\right)$, then For any parameter $w$, parameter of type $\mathord{\text{D.IsSplitOffLevel}}\left(w\right)$ $h$, $\mathord{\text{IsSphericalWith}}\left(\mathord{\text{rightRegular}}\,\ldots, \mathord{\text{h.1}}, F\left(w\right), \mathord{\text{D.ι}}\left(\mathord{\text{.one}}, y\right).1\right)$ holds.

$$
\begin{gathered}
\forall\, p, \\
\exists\, F : \mathord{\text{\_}} \to \mathord{\text{\_}},\quad \forall\, y,\quad y \in \mathord{\text{D.eigenPart}}\left(\mathord{\text{\_}}, p\right) \Longrightarrow \left(\forall\, w,\;h : \mathord{\text{D.IsSplitOffLevel}}\left(w\right),\quad \mathord{\text{IsSphericalWith}}\left(\mathord{\text{rightRegular}}\,\ldots, \mathord{\text{h.1}}, F\left(w\right), \mathord{\text{D.ι}}\left(\mathord{\text{.one}}, y\right).1\right)\right)
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
lemma Data.exists_isSphericalWith_iota p : ∃ F : _ → _, ∀ y ∈ D.eigenPart _ p,
  ∀ w (h : D.IsSplitOffLevel w), IsSphericalWith (rightRegular ..) h.1 (F w) (D.ι .one y).1
```

## `Data.inner_auxLift`

> Adjointness for 1 ≤ j ≤ m: the class sum inner product of θ_j^* y with a form Ξ on V_j
> equals the Petersson product on W_j of y with the theta lift θΞ for the pair (W_j, V_j).

**Lemma**

For any parameter $y$, $\Xi$, $\mathord{\text{inner}}\left(\mathbb{C}, \mathord{\text{D.auxLift}}\left(\mathord{\text{ϑ}}, j, y\right), \Xi\right)$ equals $\mathord{\text{D.spaceW}}\left(j\right).\mathord{\text{petersson}}\left(y, \mathord{\text{D.auxPair}}\left(\mathord{\text{ϑ}}, j\right).\theta\left(\Xi\right)\right)$.

$$
\begin{gathered}
\forall\, y, \Xi, \\
\mathord{\text{inner}}\left(\mathbb{C}, \mathord{\text{D.auxLift}}\left(\mathord{\text{ϑ}}, j, y\right), \Xi\right) = \mathord{\text{D.spaceW}}\left(j\right).\mathord{\text{petersson}}\left(y, \mathord{\text{D.auxPair}}\left(\mathord{\text{ϑ}}, j\right).\theta\left(\Xi\right)\right)
\end{gathered}
$$

**Lean declaration (line 105)**

```lean
lemma Data.inner_auxLift y Ξ : inner ℂ (D.auxLift ϑ j y) Ξ = (D.spaceW j).petersson y ((D.auxPair ϑ
  j).θ Ξ)
```

## `Data.auxLift_injective_and_hasSum_inner`

> For 1 ≤ j ≤ m there is A ≠ 0 such that, for every tame ϑ, θ_j^* is injective on forms of
> principal level g on W_j, and ⟨θ_j^* y', θ_j^* y⟩ = A·δ·∑_γ R_j(y', y, γ) for such forms,
> δ = `AuxPair.gramFactor`, R_j = `Data.rallisTerm`.
> 
> How the norm of a theta lift depends on twists.

**Lemma**

There exists parameter $A$ such that $A$ does not equal $0$ and (For any parameter $\mathord{\text{ϑ}}$, $\mathord{\text{Injective}}\left(\mathord{\text{D.auxLift}}\left(\mathord{\text{ϑ}}, j\right)\right)$ holds and (For any parameter $x$, $y$, $\mathord{\text{HasSum}}\left(\left(A \cdot \mathord{\text{D.auxPair}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{gramFactor}} \cdot \mathord{\text{D.rallisTerm}}\left(\mathord{\text{ϑ}}, j, \mathord{\text{\_}}, x, y, \mathord{\cdot}\right)\right), \mathord{\text{inner}}\left(\mathbb{C}, \mathord{\text{D.auxLift}}\left(\mathord{\text{ϑ}}, j, x\right), \mathord{\text{D.auxLift}}\left(\mathord{\text{ϑ}}, j, y\right)\right)\right)$ holds)).

$$
\exists\, A,\quad A \ne 0 \land \left(\forall\, \mathord{\text{ϑ}},\quad \mathord{\text{Injective}}\left(\mathord{\text{D.auxLift}}\left(\mathord{\text{ϑ}}, j\right)\right) \land \left(\forall\, x, y,\quad \mathord{\text{HasSum}}\left(\left(A \cdot \mathord{\text{D.auxPair}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{gramFactor}} \cdot \mathord{\text{D.rallisTerm}}\left(\mathord{\text{ϑ}}, j, \mathord{\text{\_}}, x, y, \mathord{\cdot}\right)\right), \mathord{\text{inner}}\left(\mathbb{C}, \mathord{\text{D.auxLift}}\left(\mathord{\text{ϑ}}, j, x\right), \mathord{\text{D.auxLift}}\left(\mathord{\text{ϑ}}, j, y\right)\right)\right)\right)\right)
$$

**Lean declaration (line 113)**

```lean
lemma Data.auxLift_injective_and_hasSum_inner : ∃ A ≠ 0, ∀ ϑ, Injective (D.auxLift ϑ j) ∧ ∀ x y,
  HasSum (A * (D.auxPair ϑ j).gramFactor * D.rallisTerm ϑ j _ x y ·)
  (inner ℂ (D.auxLift ϑ j x) (D.auxLift ϑ j y))
```

## `Data.lifts_auxLift`

> Let 1 ≤ j ≤ m, w split, w, w̄ off the chosen places above g and Q, y on W_j of eigensystem
> p, with Hecke polynomial P at w. Then θ_j^*y is spherical at w, eigenvalue ∏_{l<n−r}(1 −
> q^{l+r/2}χ_W(w)X)·P(q^{(n−r)/2}χ_Wχ_V⁻¹(w)X); r, n ranks of W_j, V_j.

**Lemma**

For any parameter $p$, $y$, assuming $y$ belongs to $\mathord{\text{D.eigenPart}}\left(\mathord{\text{\_}}, p\right)$ (denoted by $\mathord{\text{hy}}$), $\mathord{\text{D.auxPair}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{Lifts}}\left(\mathord{\text{D.auxLift}}\left(\mathord{\text{ϑ}}, j, y\right), \left(p\left(\left\langle \mathord{\cdot}, \mathord{\cdot} \right\rangle\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, p, y,\; \mathord{\text{hy}} : y \in \mathord{\text{D.eigenPart}}\left(\mathord{\text{\_}}, p\right), \\
\mathord{\text{D.auxPair}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{Lifts}}\left(\mathord{\text{D.auxLift}}\left(\mathord{\text{ϑ}}, j, y\right), \left(p\left(\left\langle \mathord{\cdot}, \mathord{\cdot} \right\rangle\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 137)**

```lean
lemma Data.lifts_auxLift {p y} (hy : y ∈ D.eigenPart _ p) : (D.auxPair ϑ j).Lifts (D.auxLift ϑ j y)
  (p ⟨·, ·⟩)
```

## `Data.auxLift_injective`

> For 1 ≤ j ≤ m, the lift θ_j^* from W_j to V_j is injective on forms of parameter ς and
> principal level g.

**Lemma**

$\mathord{\text{Injective}}\left(\mathord{\text{D.auxLift}}\left(\mathord{\text{ϑ}}, j\right)\right)$ holds.

$$
\mathord{\text{Injective}}\left(\mathord{\text{D.auxLift}}\left(\mathord{\text{ϑ}}, j\right)\right)
$$

**Lean declaration (line 147)**

```lean
lemma Data.auxLift_injective : Injective (D.auxLift ϑ j)
```

## `Data.auxLift_principalRep`

> For 1 ≤ j ≤ m, θ_j^* is equivariant for the product of the GL_r(𝔽_w) over the chosen w above
> g: it intertwines `Data.principalRep` on forms on W_j with `AuxPair.formAction` on forms on V_j.

**Lemma**

For any parameter $s$, $y$, $\mathord{\text{D.auxLift}}\left(\mathord{\text{ϑ}}, j, \mathord{\text{D.principalRep}}\left(\mathord{\text{\_}}, s, y\right)\right)$ equals $\mathord{\text{D.auxPair}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{formAction}}\left(s, \mathord{\text{D.auxLift}}\left(\mathord{\text{ϑ}}, j, y\right)\right)$.

$$
\begin{gathered}
\forall\, s, y, \\
\mathord{\text{D.auxLift}}\left(\mathord{\text{ϑ}}, j, \mathord{\text{D.principalRep}}\left(\mathord{\text{\_}}, s, y\right)\right) = \mathord{\text{D.auxPair}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{formAction}}\left(s, \mathord{\text{D.auxLift}}\left(\mathord{\text{ϑ}}, j, y\right)\right)
\end{gathered}
$$

**Lean declaration (line 152)**

```lean
lemma Data.auxLift_principalRep s y : D.auxLift ϑ j (D.principalRep _ s y) =
  (D.auxPair ϑ j).formAction s (D.auxLift ϑ j y)
```

## `LValueData.auxPair_lifts_trivialLift`

> Ξ lifts the constant system 1 (`AuxPair.Lifts`): at w ≠ w̄, both off M and Q, it is spherical
> with
> Hecke polynomial ∏_{l<|n|−1}(1 − q^lαT)·(1 − q^{|n|−1}αβ⁻¹T), where α, β are `AutChar.frobValue` of
> a, b against ranks 1, |n|.

**Lemma**

$\mathord{\text{X.auxPair.Lifts}}\left(\mathord{\text{X.trivialLift}}, 1\right)$ holds.

$$
\mathord{\text{X.auxPair.Lifts}}\left(\mathord{\text{X.trivialLift}}, 1\right)
$$

**Lean declaration (line 174)**

```lean
lemma LValueData.auxPair_lifts_trivialLift : X.auxPair.Lifts X.trivialLift 1
```

## `LValueData.inner_trivialLift_self_eq_L`

> For even rank n ≥ 4, ⟨Ξ, Ξ⟩ = C·`hookNumber`·d·L^S(n/2, μ⁻¹)·(∏_{w ∈ Q} Nw)^{n−1}, where d is
> the dimension of the weight, S the set of the places of M and Q, and C ≠ 0 depends on X only
> through the places of M.
> 
> Known result: Critical Hecke L-values of CM fields as squared norms of theta lifts from U(1).

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 191)**

```lean
lemma LValueData.inner_trivialLift_self_eq_L {k} (hM : 2 * k = card n) (hk : 1 < k) :
    let C := (stdSpace E n).quotMeasure.real ⊤ * (stdSpace E Unit).quotMeasure.real ⊤ / eulerProd
      (K := E) realZetaCoeff (card n / 2 :); C ≠ 0 ∧ inner ℂ X.trivialLift X.trivialLift =
      C * (∏ i, ((X.chosenPlace i).q - 1) :) * hookNumber X.auxPair.κ (rankAt n) * card (WeylIndex n
      X.auxPair.κ) * X.μ⁻¹.L X.places k * (∏ i, (X.twistPlace i).q :) ^ (card n - 1) := by
  let O := X.auxPair
  have G (w : FinPlace E) := And.intro
    ((index_rangeParabolic (R := ResField w) O.incl).trans (index_stabilizer_line (O.incl ())
    fun _ ↦ forall_congr' (by grind [lt_iff_le_not_ge, le_Prop_eq]))) ((congrArg _ (ext fun _ ↦
    funext_iff.trans Unique.forall_iff : stabilizer (GL n (ResField w)) (inclMatrix (ResField w)
    O.incl).col = _)).trans (index_stabilizer_GL_vector (by simp [inclMatrix, funext_iff])))
  obtain ⟨⟨f, c⟩, ⟨A, B⟩, ⟨⟩⟩ := O.levelIndicator_support_and_normSq, (by simpa [realZetaCoeff,
    apply_ite] : (∀ w : FinPlace E, ‖realZetaCoeff w‖ ≤ 1) ∧ 1 < (k : ℝ)), (by lia : k = card n / 2)
  let S := univ.map ⟨_ ∘ X.placeAt ⊕ᵥ X.placeAt,
    (star_injective.comp X.apart.1).sumElim X.apart.1 X.apart.2⟩
  let D := X.places.conjClosure
  have a w : w ∈ S ↔ w ∈ D := by simp [S, D]; grind [star_star]
  obtain ⟨o, U⟩ := ((stdSpace E Unit).isAutomorphic_const 1).mem_rapidFunctions,
    places_levelModulus (S := X.1) (c := 1) ▸ isSharp_modDatum (stdSpace
    ..) O.b (by simp) _ f (by simp_all [unramified, O]) (by simp [↓c, NeZero.ne])
  have p := by simpa [heckeCoeff, Set.indicator, cpow_neg, ← HeckeChar.atUnif.eq_1] using
    (hasProd_eulerProd (X.hasWeight.inv.isHeckeOfType.norm_heckeCoeff_le (S := D)) B).div₀
                 (hasProd_eulerProd A B) (by simp [eulerProd_eq_exp, *])
  obtain ⟨⟨i, P⟩, F⟩ := inner_product_formula (hM ▸ by simpa) O.a O.b (U.clean (O.harmonicPoly
    (highestVector _ O.paramV))) o o, (fockPairing_toPoly_toPoly (conj ∘ highestVector O.κ _)
    _).trans (congrArg _ (gramForm_highestVector_self (O.isHCParam_paramV ·|>.1)))
  let T R := S ∪ R.image star ∪ R
  have Q := tendsto_nhds_unique_of_frequently_eq (.mul p (tendsto_partialIntegral D i))
    tendsto_const_nhds (Filter.frequently_atTop.2 fun R ↦ ⟨T R, le_sup_right, R.induction (by
    simp [-prod_mul_distrib, T, a, partialIntegral, localLevel]; rw [prod_map, prod_sum_type]) fun w
    R _ ↦ .trans ?_⟩)
  by_cases e : w ∈ T R; rw [(?_ : T _ = T R)]; swap
  have ⟨_, t, ht, r⟩ :=
    exists_hasSum_vacuumCoeff_at_place X.hasWeight (X.unramified w ?_) (X.unramified _ ?_) hk
  rw [(?_ : T _ = T R ∪ {w, star w}), prod_union, mul_assoc]
  refine congrArg _ (.trans congr($(Finset.prod_congr rfl ?_) * _) (((hM ▸ r).mul_right _).unique
    (hasSum_partialIntegral_coset _ t (U.vacuum_off _ _ ?_) i (fun _ ↦ ?_) (SetLike.ext ?k) ht :)))
  case' k => simp [localLevel]
  any_goals clear * - e a; grind (gen := 9) [star_star, disjoint_left, mem_localLevel,
    Gf.mem_supportedOn, one_mem]
  erw [(U.partialIntegral_eq _ (y := 1) (by simp) O.detExp 1 1).2] at Q
  have Y := (eq_inv_smul_iff₀ (by simp)).1 ((O.lift_auxDatum_eq_lift_modDatum
    (O.harmonicPoly (highestVector _ O.paramV)) o (by simp)).symm.trans (funext fun _ ↦
    (integral_quotMeasure_eq_classSum (by simpa using! (pairThetaKer ..).theta_rat_mul) (by
    simp_intro _ [X.theta_pairWeil_fockDatum, O]; rfl) _ (X.kernelForm_invariant.2.trans fun _ ↦ by
    simp_intro ..)).trans (congrArg _ ?_) : _ = (_ : ℂ)⁻¹ • ofAlgForm O.paramV 1 X.trivialLift.1))
  erw [← map_toPoly, toPoly_eq_rename_harmonicPoly, MvPolynomial.map_rename, show _ = fockPairing ℂ
    _ _ from (congrArg _ (MvPowerSeries.rename_coe ..).symm).trans (jet_rename ⟨_, ?_⟩ rfl _)] at F
  simp +instances [↓← prod_mul_distrib, ↓X.trivialLift.inner_eq_petersson (stdSpace ..)
    O.isHCParam_paramV, mul_left_comm (conj _), ← Y, O, ↓c, AutChar.L, hM, ← Set.Sum.elim_range,
    realPairWeil_schurCoeffPoly X.isLiftWeight, D, X.card_GL_levelModulus Unit,
    X.card_levelModulus_resRing, Nat.card_pi, X.apart.2, petersson, mul_assoc, ← pow_mul',
    realInner_polyVector, ↓relIndex_levelOf,
    index_pi_univ, auxLevel, HeckeChar.atUnif, mul_pow, realZetaCoeff_factor_mul,
    harmonicPoly_eq_schurCoeffPoly, modDatum, heckeCoeff, G, Nat.card_units,
    Nat.card_congr (Units.mapEquiv (@uniqueRingEquiv Unit (ResField _) ..).toMulEquiv).1] at P Q F ⊢
  simp (disch := simp) only [F, P, ← geom_sum_mul, ← one_div, one_sub_div, prod_mul_distrib,
    eulerProd_eq_exp A B, prod_div_distrib, prod_pow] at Q ⊢
  use by simp [measureReal_univ_ne_zero]
  field_simp (disch := norm_cast; simp [ne_of_gt]) at Q ⊢; rw [Q]
  simp_intro _ [Prod.ext_iff]
  simp [O, algFormCoeff_apply, trivialLift, star_highestVector]
```

## Lean context

```lean
open Fin AutChar Finset Fint Fintype Function Matrix AuxPair LevelPlaces Space Sum

seal algFormCoeff

seal petersson

variable {E r n} [Field E] [CMType E] [Fintype n] [Fintype r] [WeilData E] (O : AuxPair E r n) {P}
  (D : Data P) (ϑ : D.TameChar) {s} {j : D.LiftIndex}

omit [WeilData E] in

open ComplexConjugate MeasureTheory Complex MulAction Subgroup

attribute [-simp] Nat.card_eq_fintype_card mem_classAut

variable {E n : _} [Field E] [CMType E] [WeilData E] [Fintype n] (X : LValueData E n)

attribute [local simp] prod_eq_zero_iff card_ResField places_levelModulus classSum apply_eq_evalForm
  AuxPair.rankDiff

unseal univ in
```
