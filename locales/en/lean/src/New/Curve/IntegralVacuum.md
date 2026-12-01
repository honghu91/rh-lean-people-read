# Mathematical notes on `IntegralVacuum.lean`

Source file `src/New/Curve/IntegralVacuum.lean`

Declarations identified: 11.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Tight frames and an integral standard theta function (see New.Curve.FrameSections).
> 
> Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).
> 
> This file: Function mod m names an admissible sum of vacuum translates, with explicit denominator.
> Integrally scaled vacuum and the module of standard data at p. Scaled vacuum has integral values
> with bounded conjugates; some value is non-zero.

## `isAdmissibleComb_name`

> Let gq ∈ 𝔪, dq ≡ 0 mod 𝔪, let Ψ mod 𝔪 have values integral away from q and, if the
> proposition p holds, all ∑|σΨ| ≤ B, and let v = P^𝔪 u (`Space.projOn`). Then Ψ ⊗ u is an
> admissible combination
> of the ϱ_f(x)v, d̄x integral away from q, of denominator N(g)^n and size B.

This declaration is shown in the original Lean. Unsupported term /.

**Lean declaration (line 19)**

```lean
lemma isAdmissibleComb_name {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] {s} (V :
  Space E n s) (𝔪 : Modulus E) {Ψ p B u v} {g : 𝓞 E} {q : ℕ} (hg : g * q ∈ 𝔪.ideal) (hΨ : ∀ x,
  Ψ x ∈ integralAway q) (hB : p → ∀ σ : ℂ ≃+* ℂ, ∑ x, ‖σ (Ψ x)‖ ≤ B) (hv : V.projOn 𝔪.places u =
  v) (d : {d // 𝔪.reduction (d * q) = 0} := ⟨algebraMap _ _ g, by
  simpa using Quotient.eq_zero_iff_mem.2 hg⟩) : IsAdmissibleComb (V.finHeisOp · v) (translations n q
  (star d.1.1)) q (absNorm (span {g}) ^ card n) p B (V.name 𝔪.places (𝔪.liftFn Ψ) u) := by
  rw [← (_ : ∑ a, Ψ a • ∑ b,
    (card (n → 𝔪.ResRing) : ℂ)⁻¹ • 𝔪.primAddChar (-a ⬝ᵥ b) • (𝔪.primAddChar <| · ⬝ᵥ b) = Ψ)]
  simp [-card_pi]
  refine .bind (.of_sum (d := 1) (by simpa) hB) _ 1 fun _ _ ↦
    .of_eq_isOfFinOrder_smul (.of_sum (fun _ _ ↦
    div_mem_integralAway (by simpa [natAbs_mul, Algebra.norm_natCast, mul_pow, ← pow_mul, absNorm,
    Submodule.cardQuot_apply] using (pow_dvd_pow_of_dvd (natCast_dvd.1 (absNorm_dvd_norm_of_mem hg))
    _))) (by simp)) (𝔪.reduction_surjective.comp_left.forall.2 fun z _ ↦ ⟨_, isOfFinOrder_ψf _, _,
    fun i w h ↦ ?_, by erw [← (𝔪.reduction_surjective (-_)).choose_spec, primAddChar_reduction,
    smul_smul, ← (stdLattice.psi₀ E).3, sub_add_cancel, name_char_eq_translate_projOn, hv]; rfl⟩)
  obtain := v_algebraMap_eq_one h,
    mem_Ô.1 (star_mem_Ô (mul_mem (by simpa [↓generator_spec] using d.2) (z i).2)) w
  simp [idem_apply]; ac_nf at *; aesop
  ext; simp [← Finset.mul_sum, ← AddChar.map_add_eq_mul, neg_add_eq_sub, ← sub_dotProduct,
    sum_addChar_dotProduct, isPrimitive_primAddChar]
```

## `Parameters.vacuumScale`

> The scaling factor κ₀ of the vacuum: the number c chosen from
> `Parameters.exists_isJetConjugate_generator` for s and the standard space of rank one.

**Definition**

Given parameter $P$, $s$, define $\mathord{\text{Parameters.vacuumScale}}\left(P, s\right)$ as $\mathord{\text{exists\_isJetConjugate\_generator}}\left(P\right).\mathord{\text{choose\_spec}}\left(s\right).\mathord{\text{choose\_spec}}\left(\mathord{\text{stdSpace}}\left(\mathord{\text{\_}}, \mathord{\text{Unit}}\right)\right).1.\mathord{\text{choose}}$.

$$
\mathord{\text{Parameters.vacuumScale}}\left(P, s\right) = \mathord{\text{exists\_isJetConjugate\_generator}}\left(P\right).\mathord{\text{choose\_spec}}\left(s\right).\mathord{\text{choose\_spec}}\left(\mathord{\text{stdSpace}}\left(\mathord{\text{\_}}, \mathord{\text{Unit}}\right)\right).1.\mathord{\text{choose}}
$$

**Lean declaration (line 43)**

```lean
noncomputable def Parameters.vacuumScale P s :=
  (((exists_isJetConjugate_generator P).choose_spec s).choose_spec (stdSpace _ Unit)).1.choose
```

## `Parameters.intVacuum`

> The scaled vacuum θ° = κ₀^n·vac of V, with n the rank of V.

**Definition**

define $\mathord{\text{Parameters.intVacuum}}$ as $\mathord{\text{P.vacuumScale}}\left(s\right)^{\mathord{\text{card}}\left(n\right)} \cdot \mathord{\text{V.vacElem}}$.

$$
\mathord{\text{Parameters.intVacuum}} = \mathord{\text{P.vacuumScale}}\left(s\right)^{\mathord{\text{card}}\left(n\right)} \cdot \mathord{\text{V.vacElem}}
$$

**Lean declaration (line 49)**

```lean
noncomputable def Parameters.intVacuum := P.vacuumScale s ^ card n • V.vacElem
```

## `Parameters.integralAfter`

> The additive subgroup of finite adelic vectors x over E with δx_i integral at every finite
> place w satisfying S, for all coordinates i.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 53)**

```lean
def Parameters.integralAfter (δ : 𝓞 P.K) (S : FinPlace (P.E s) → Prop) : AddSubgroup (n → 𝔸f (P.E
  s)) := by use! {x | ∀ i w, S w → Valued.v (evalAt w (algebraMap P.K (P.E s) δ * x i)) ≤ 1} <;>
  simp_all [-map_mul, mul_add, Valued.v.map_add_le]
```

## `Parameters.standardData`

> The standard data at p: the least ι⁻¹𝔬-submodule of 𝒮(V) containing θ° and stable under the
> translations ϱ(αx), x finite with δx integral above p.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 59)**

```lean
noncomputable def Parameters.standardData {p} [Fact p.Prime] [PadicPlace p] δ :=
  Submodule.span embValRing {V.finHeisOp x (intVacuum V) | x ∈ integralAfter δ (↑p ∈ ·.1)}
```

## `Parameters.kappa₀_ne_zero`

> The scaling factor κ₀ of the vacuum, attached to the parameters P and s, is nonzero.

**Lemma**

For any parameter $P$, $s$, $\mathord{\text{vacuumScale}}\left(P, s\right)$ does not equal $0$.

$$
\begin{gathered}
\forall\, P, s, \\
\mathord{\text{vacuumScale}}\left(P, s\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 63)**

```lean
@[simp] lemma Parameters.kappa₀_ne_zero P s : vacuumScale P s ≠ 0
```

## `Parameters.intVacuum_finVec_eq_prod`

> For a standard space V, the value of the scaled vacuum θ° at a finite adelic point is the
> product, over its coordinates, of κ₀ times the value of the rank-one vacuum.

**Lemma**

For any parameter $x$, $\mathord{\text{intVacuum}}\left(V, \mathord{\text{finVec}}\left(x\right)\right)$ equals $\prod_{i} \mathord{\text{P.vacuumScale}}\left(s\right) \cdot \mathord{\text{stdSpace}}\left(\mathord{\text{\_}}, \mathord{\text{Unit}}\right).\mathord{\text{vacElem}}\left(\mathord{\text{finVec}}\left(\mathord{\text{\_}} \mapsto x\left(i\right)\right)\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{intVacuum}}\left(V, \mathord{\text{finVec}}\left(x\right)\right) = \prod_{i} \mathord{\text{P.vacuumScale}}\left(s\right) \cdot \mathord{\text{stdSpace}}\left(\mathord{\text{\_}}, \mathord{\text{Unit}}\right).\mathord{\text{vacElem}}\left(\mathord{\text{finVec}}\left(\mathord{\text{\_}} \mapsto x\left(i\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 69)**

```lean
lemma Parameters.intVacuum_finVec_eq_prod {x} : intVacuum V (finVec x) = ∏ i,
  P.vacuumScale s * (stdSpace _ Unit).vacElem (finVec fun _ ↦ x i)
```

## `Parameters.norm_intVacuum_le`

> For a standard space V of rank |n|, a finite adelic vector x and σ ∈ Aut(ℂ/K):
> |σ(κ₀^{|n|}·vac(x))| (x read in V_𝔸 by `finVec`) ≤ exp(C·N₁²)^{|n|}, with C the constant chosen from
> `Parameters.exists_isJetConjugate_generator`.

**Lemma**

For any parameter $x$, parameter of type $\mathord{\text{Gal}}\left(\frac{\mathbb{C}}{K\left(P\right)}\right)$ $\sigma$, $\left\lVert \sigma\left(\mathord{\text{intVacuum}}\left(V, \mathord{\text{finVec}}\left(x\right)\right)\right) \right\rVert$ is less than or equal to $\mathord{\text{.exp}}\left(\mathord{\text{P.exists\_isJetConjugate\_generator.choose}} \cdot \mathord{\text{P.N₁}}\left(s\right)^{2}\right)^{\mathord{\text{card}}\left(n\right)}$.

$$
\begin{gathered}
\forall\, x,\; \sigma : \mathord{\text{Gal}}\left(\frac{\mathbb{C}}{K\left(P\right)}\right), \\
\left\lVert \sigma\left(\mathord{\text{intVacuum}}\left(V, \mathord{\text{finVec}}\left(x\right)\right)\right) \right\rVert \le \mathord{\text{.exp}}\left(\mathord{\text{P.exists\_isJetConjugate\_generator.choose}} \cdot \mathord{\text{P.N₁}}\left(s\right)^{2}\right)^{\mathord{\text{card}}\left(n\right)}
\end{gathered}
$$

**Lean declaration (line 77)**

```lean
lemma Parameters.norm_intVacuum_le {x} (σ : Gal(ℂ/K P)) : ‖σ (intVacuum V (finVec x))‖ ≤ .exp
    (P.exists_isJetConjugate_generator.choose * P.N₁ s ^ 2) ^ card
  n
```

## `Parameters.norm_intVacuum_le_one`

> For a standard space V of rank |n|, a finite adelic vector x and any ι: ℂ → ℂ_p, the number
> ι(κ₀^{|n|}·vac(x)), x read in V_𝔸 by `finVec`, has absolute value at most 1.

**Lemma**

For any parameter $x$, $p$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)$ is available and an instance of $\mathord{\text{PadicPlace}}\left(p\right)$ is available, $\left\lVert \mathord{\text{ιₚ}}\left(\mathord{\text{intVacuum}}\left(V, \mathord{\text{finVec}}\left(x\right)\right)\right) \right\rVert$ is less than or equal to $1$.

$$
\begin{gathered}
\forall\, x, p,\; \left[\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)\right],\; \left[\mathord{\text{PadicPlace}}\left(p\right)\right], \\
\left\lVert \mathord{\text{ιₚ}}\left(\mathord{\text{intVacuum}}\left(V, \mathord{\text{finVec}}\left(x\right)\right)\right) \right\rVert \le 1
\end{gathered}
$$

**Lean declaration (line 84)**

```lean
lemma Parameters.norm_intVacuum_le_one {x p} [Fact p.Prime] [PadicPlace p] : ‖ιₚ
  (intVacuum V (finVec x))‖ ≤ 1
```

## `Parameters.norm_dataInner_le`

**Lemma**

For any parameter $f$, $M$, assuming For any parameter $x$, $\left\lVert f\left(\mathord{\text{finVec}}\left(x\right)\right) \right\rVert$ is less than or equal to $M$ (denoted by $h$), $\left\lVert \mathord{\text{V.dataInner}}\left(f, f\right) \right\rVert$ is less than or equal to $M^{2}$.

$$
\begin{gathered}
\forall\, f, M,\; h : \forall\, x,\quad \left\lVert f\left(\mathord{\text{finVec}}\left(x\right)\right) \right\rVert \le M, \\
\left\lVert \mathord{\text{V.dataInner}}\left(f, f\right) \right\rVert \le M^{2}
\end{gathered}
$$

**Lean declaration (line 90)**

```lean
lemma Parameters.norm_dataInner_le {f M} (h : ∀ x, ‖f (finVec x)‖ ≤ M) : ‖V.dataInner f f‖ ≤
  M ^ 2
```

## `Parameters.exists_intVacuum_ne_zero`

**Lemma**

There exists parameter $x$ such that $\mathord{\text{intVacuum}}\left(V, \mathord{\text{finVec}}\left(x\right)\right)$ does not equal $0$.

$$
\exists\, x,\quad \mathord{\text{intVacuum}}\left(V, \mathord{\text{finVec}}\left(x\right)\right) \ne 0
$$

**Lean declaration (line 97)**

```lean
lemma Parameters.exists_intVacuum_ne_zero : ∃ x, intVacuum V (finVec x) ≠ 0
```

## Lean context

```lean
open Ideal Fintype Int Modulus NumberField

variable {P s n} [Fintype n] {ε} (V : Space (Parameters.E P s) n ε)

variable {n : Type} [Fintype n] {ε : n → ℤˣ} {V : Space (Parameters.E P s) n ε} [V.IsStd]

open algebraMap
```
