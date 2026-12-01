# Mathematical notes on `TorusMajorant.lean`

Source file `src/Lib/SiegelWeil/Mass/TorusMajorant.lean`

Declarations identified: 16.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of measure and integration (textbook or folklore).
> 
> Part of: Mass formula for unimodular hermitian lattices: ratio of consecutive masses (known result;
> see Lib.SiegelWeil.Mass.MassRatio).
> 
> This file: Scaled inverse different in self-adjoint finite adeles is a compact open subgroup.
> Hermitian Gauss sums integrable over characters, bounded by a zeta value. Integrable logarithmic
> majorant on a complex torus; principal ideles are discrete.

## `codifferent`

> The additive group of conjugation-invariant finite adeles z of E with ψ_f(Mzx) = 1 for all x
> in Ô, that is, with Mz in the inverse different.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 19)**

```lean
def codifferent : AddSubgroup (selfAdjoint (𝔸f E)) := by use! {z | ∀ x ∈ Ô E, ψf E (M * z * x) = 1}
       <;> simp_all [mul_add, add_mul, map_add_eq_mul, map_neg_eq_inv]
```

## `isOpen_codifferent`

> For a CM field E and a finite adele M, the group of conjugation-invariant finite adeles z
> with ψ_f(Mzx) = 1 for all x ∈ Ô is open in the conjugation-invariant finite adeles of E.

**Lemma**

$\mathord{\text{codifferent}}\left(E, M\right).\mathord{\text{IsOpen}}$ holds.

$$
\mathord{\text{codifferent}}\left(E, M\right).\mathord{\text{IsOpen}}
$$

**Lean declaration (line 24)**

```lean
lemma isOpen_codifferent : (codifferent E M).IsOpen
```

## `isCompact_codifferent`

> For a CM field E and an invertible finite adele M, the group of conjugation-invariant finite
> adeles z with ψ_f(Mzx) = 1 for all x in Ô is compact.

**Lemma**

For any parameter $M$, parameter of type $\mathord{\text{IsUnit}}\left(M\right)$ $\mathord{\text{hM}}$, $\mathord{\text{IsCompact}}\left(\mathord{\text{SetLike.coe}}\left(\mathord{\text{codifferent}}\left(E, M\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, M,\; \mathord{\text{hM}} : \mathord{\text{IsUnit}}\left(M\right), \\
\mathord{\text{IsCompact}}\left(\mathord{\text{SetLike.coe}}\left(\mathord{\text{codifferent}}\left(E, M\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
lemma isCompact_codifferent {M} (hM : IsUnit M) : IsCompact (SetLike.coe (codifferent E M))
```

## `Instance 1`

> The Haar measure that gives the inverse different mass one.

**Typeclass instance**

provide an instance of $\mathord{\text{MeasureSpace}}\left(\mathord{\text{selfAdjoint}}\left(\mathord{\text{𝔸f}}\left(E\right)\right)\right)$.

$$
\mathord{\text{MeasureSpace}}\left(\mathord{\text{selfAdjoint}}\left(\mathord{\text{𝔸f}}\left(E\right)\right)\right)
$$

**Lean declaration (line 35)**

```lean
noncomputable instance : MeasureSpace (selfAdjoint (𝔸f E))
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{IsAddHaarMeasure}}\left(\mathord{@}\mathord{\text{volume}}\left(\mathord{\text{selfAdjoint}}\left(\mathord{\text{𝔸f}}\left(E\right)\right), \mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{IsAddHaarMeasure}}\left(\mathord{@}\mathord{\text{volume}}\left(\mathord{\text{selfAdjoint}}\left(\mathord{\text{𝔸f}}\left(E\right)\right), \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 38)**

```lean
instance : IsAddHaarMeasure (@volume (selfAdjoint (𝔸f E)) _)
```

## `volume_codifferent`

**Lemma**

$\mathord{\text{volume}}\left(\mathord{\text{SetLike.coe}}\left(\mathord{\text{codifferent}}\left(E, 1\right)\right)\right)$ equals $1$.

$$
\mathord{\text{volume}}\left(\mathord{\text{SetLike.coe}}\left(\mathord{\text{codifferent}}\left(E, 1\right)\right)\right) = 1
$$

**Lean declaration (line 40)**

```lean
@[simp] lemma volume_codifferent : volume (SetLike.coe (codifferent E 1)) = 1
```

## `idealZeta`

> The ideal zeta sum ∑ [R : I]^(−s) over the ideals I of finite index in R, for a natural
> number s, with values in [0, ∞].

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 48)**

```lean
noncomputable def idealZeta s := ∑' I : {I : Ideal R // I.cardQuot ≠ 0}, (I.1.cardQuot : ℝ≥0∞)⁻¹ ^ s
```

## `le_two_of_pow_le_ofReal`

**Lemma**

For any parameter $x$, assuming $x^{\mu + 1}$ is less than or equal to $\mathord{\text{ENNReal.ofReal}}\left(1 + \left(2^{-1}\right)^{e}\right)$ (denoted by $h$), $x$ is less than or equal to $2$.

$$
\begin{gathered}
\forall\, x,\; h : x^{\mu + 1} \le \mathord{\text{ENNReal.ofReal}}\left(1 + \left(2^{-1}\right)^{e}\right), \\
x \le 2
\end{gathered}
$$

**Lean declaration (line 50)**

```lean
lemma le_two_of_pow_le_ofReal {x} (h : x ^ (μ + 1) ≤ ENNReal.ofReal (1 + 2⁻¹ ^ e)) : x ≤ 2
```

## `lintegral_le_idealZeta_mul`

> Summation over ideals: let ζ_R(μ) ≤ 2. If almost every x in s lies in a set S(I), I an ideal of
> finite index, with [R : I]^μ f(x) ρ(S(I)) ≤ V, then ∫_s f dρ ≤ ζ_R(μ) V.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 55)**

```lean
lemma lintegral_le_idealZeta_mul {R : Subring A} {μ} (hμ : idealZeta R μ ≤ 2) {α} [MeasurableSpace
  α] {ρ : Measure α} {f : α → _} {V s} (S : Ideal R → _) (h : ∀ᵐ x ∂ρ, x ∈ s → ∃ I, I.cardQuot ≠ 0 ∧
  x ∈ S I ∧ I.cardQuot ^ μ * (f x * ρ (S I)) ≤ V) : ∫⁻ x in s, f x ∂ρ ≤ idealZeta R μ * V := by
  have := countable_univ_iff.1 ((Summable.countable_support_ennreal
    (hμ.trans_lt (by simp)).ne).mono (by aesop))
  grw [idealZeta, ← ENNReal.tsum_mul_right, lintegral_mono_set' (s := s) (t := ofPred _) (h.mono
    fun _ ↦ (Subtype.exists'.1 ∘ bex_def.2 ∘ ·)), ofPred_exists, lintegral_iUnion_le]
  gcongr with ⟨⟩
  grw [setLIntegral_mono _ fun _ ↦ le_biSup f, ← ENNReal.inv_pow,
    ← mul_le_iff_le_inv, sep_subset] <;> simp_all [ENNReal.iSup_mul, ENNReal.mul_iSup]
```

## `coe_stdLattice`

**Lemma**

$\mathord{\text{SetLike.coe}}\left(\mathord{\text{stdLattice}}\left(E, n\right)\right)$ equals $\mathord{\text{univ.pi}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{Ô}}\left(E\right)\right)$.

$$
\mathord{\text{SetLike.coe}}\left(\mathord{\text{stdLattice}}\left(E, n\right)\right) = \mathord{\text{univ.pi}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{Ô}}\left(E\right)\right)
$$

**Lean declaration (line 66)**

```lean
lemma coe_stdLattice : SetLike.coe (stdLattice E n) = univ.pi fun _ ↦ Ô E
```

## `lintegral_gauss_sum_le_idealZeta`

> Gauss sums: if ζ_Ô(μ) ≤ 2 and |n| ≥ 2μ + 2, the integral of |∫_{Ô^n} ψ_f(½b(w*w − Γ)) dw|
> over self-conjugate finite adeles b is at most ζ_Ô(μ)·volÔ^|n|; the measure gives {b :
> ψ_f(bÔ) = 1} mass 1.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 73)**

```lean
lemma lintegral_gauss_sum_le_idealZeta {E : _} [Field E] [CMType E]
    [WeilData E] (hμ : idealZeta (Ô E) μ ≤ 2) [Fintype
  n] (hd : 2 * (μ + 1) ≤ card n) Γ : ∫⁻ b : selfAdjoint _, ‖∫ w in SetLike.coe (stdLattice E n), (ψf
  E ((2⁻¹ : E) * (b.1 * (star w ⬝ᵥ w - Γ))) : ℂ)‖ₑ ≤ idealZeta (Ô E) μ * volÔ E ^ card n := let ξ :=
    ((AddMonoidHom.mul.compr₂ (coeHom.compAddChar (ψf E)).toAddMonoidHom).compl₂ (Ô E).subtype)
  setLIntegral_univ _ ▸ lintegral_le_idealZeta_mul hμ (fun I ↦ ⋃ χ :
    AddChar (_ ⧸ I.toAddSubgroup) ℂ, (-(ξ ·.1
    ·).invFun (χ ·) + ·) ⁻¹' codifferent E 1) (.of_forall fun b _ ↦ let K := ξ.ker.comap (.mul b.1)
    have k := K.isOpen_of_zero_mem_interior ⟨_, ⟨isOpen_Ô.preimage (continuous_const_mul _),
      fun r h ↦ AddMonoidHom.ext (congr($(ψf_of_mem <| mul_mem h ·.2).1))⟩, by simp⟩
    have p := isCompact_Ô.relIndex_ne_zero_add k
    have := AddSubgroup.fintypeOfIndexNeZero p
    ⟨⟨(K.addSubgroupOf (Ô E).toAddSubgroup).1, fun c _ h ↦ AddMonoidHom.ext fun v ↦ by
      simpa [ξ, mul_assoc, mul_left_comm] using congr($h (c * v))⟩, p, mem_iUnion.2
      ⟨toAddMonoidHomEquiv.2 (QuotientAddGroup.lift _ (ξ b) fun _ h ↦ by
      simpa [ξ] using! congr($h 1)), by simpa [codifferent, add_mul, map_add_eq_mul, map_neg_eq_inv,
      inv_mul_eq_one₀, Circle.ext_iff, funext_iff] using! (ξ ·.1 ·).invFun_eq ⟨b, rfl⟩⟩, by
    grw [measure_iUnion_le]
    simp
    erw [card_eq_nat_card, mul_left_comm, ← pow_succ]
    grw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, ← pow_mul', hd, sq, mul_le_mul_left
      (RCLike.enorm_conj _).ge, ← enorm_mul, ← integral_conj, ← integral_mul_const,
      ← setIntegral_congr_fun isOpen_stdLattice.measurableSet fun _ h ↦ (setIntegral_add_mem _
      h).trans (integral_const_mul ..), integral_integral_swap (by rw [Measure.prod_restrict]; exact
      (isCompact_stdLattice.prod isCompact_stdLattice).integrableOn _),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := univ.pi fun _ ↦ K)]
    repeat grw [enorm_integral_le_lintegral_enorm]
    simp [sq, ← ofReal_norm, Circle.norm_coe, ← mul_pow, volume_pi, Measure.restrict_pi_pi,
      coe_stdLattice, Measure.pi_univ, k.measurableSet]
    erw [mul_right_comm, mul_assoc, relIndex_add_measure_inf isCompact_Ô k, volume_Ô]
    exact fun d ↦ Not.imp_symm fun n i _ ↦ AddMonoidHom.ext fun v ↦ congr($(ψf_half _).1).symm.trans
      ((mul_eq_right₀ n).1 (.trans (by simp [← integral_const_mul, ← coe_inv_eq_conj,
      ← Circle.coe_mul, ← map_neg_eq_inv, ← map_add_eq_mul]; congr!; ring) (setIntegral_add_mem _
      (smul_mem_stdLattice (star_mem_Ô v.2) (single_mem_intVectors i)))))
    bound [p.pos]⟩)
```

## `idealZeta_intAdeles_pow_le`

> If n·[E : ℚ] ≤ 2^v, then the n-th power of the ideal zeta sum `idealZeta` of Ô at the exponent
> u + v + 4 is at most 1 + 2^(−u).

**Lemma**

For any parameter $u$, parameter $v$, $n$, assuming $n \cdot \mathord{\text{Module.finrank}}\left(\mathbb{Q}, E\right)$ is less than or equal to $2^{v}$ (denoted by $h$), $\mathord{\text{idealZeta}}\left(\mathord{\text{Ô}}\left(E\right), u + v + 4\right)^{n}$ is less than or equal to $\mathord{\text{.ofReal}}\left(1 + \left(2^{-1}\right)^{u}\right)$.

$$
\begin{gathered}
\forall\, u,\; v, n,\; h : n \cdot \mathord{\text{Module.finrank}}\left(\mathbb{Q}, E\right) \le 2^{v}, \\
\mathord{\text{idealZeta}}\left(\mathord{\text{Ô}}\left(E\right), u + v + 4\right)^{n} \le \mathord{\text{.ofReal}}\left(1 + \left(2^{-1}\right)^{u}\right)
\end{gathered}
$$

**Lean declaration (line 111)**

```lean
lemma idealZeta_intAdeles_pow_le u {v n} (h : n * Module.finrank ℚ E ≤ 2 ^ v) :
    idealZeta (Ô E) (u + v + 4) ^ n ≤ .ofReal (1 + 2⁻¹ ^ u)
```

## `principalAdeleUnits`

> The principal ideles: the image of E^× in the unit group of the adeles.

**Definition**

define $\mathord{\text{principalAdeleUnits}}$ as $\mathord{\text{Units.map}}\left(\mathord{\text{toAdele}}\left(\left(E := E\right)\right).1\right).\mathord{\text{range}}$.

$$
\mathord{\text{principalAdeleUnits}} = \mathord{\text{Units.map}}\left(\mathord{\text{toAdele}}\left(\left(E := E\right)\right).1\right).\mathord{\text{range}}
$$

**Lean declaration (line 130)**

```lean
noncomputable def principalAdeleUnits := (Units.map (toAdele (E := E)).1).range
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{DiscreteTopology}}\left(\mathord{\text{principalAdeleUnits}}\left(E\right)\right)$.

$$
\mathord{\text{DiscreteTopology}}\left(\mathord{\text{principalAdeleUnits}}\left(E\right)\right)
$$

**Lean declaration (line 132)**

```lean
instance : DiscreteTopology (principalAdeleUnits E)
```

## `piUnits_val_apply_ne_zero`

**Lemma**

For any parameter of type $\left(\iota \to \mathbb{C}\right)\left(\mathord{\text{ˣ}}\right)$ $a$, parameter $x$, $\mathord{\text{a.1}}\left(x\right)$ does not equal $0$.

$$
\begin{gathered}
\forall\, a : \left(\iota \to \mathbb{C}\right)\left(\mathord{\text{ˣ}}\right),\; x, \\
\mathord{\text{a.1}}\left(x\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 136)**

```lean
@[simp] lemma piUnits_val_apply_ne_zero (a : (ι → ℂ)ˣ) x : a.1 x ≠ 0
```

## `integrable_prod_inv_one_add_log_sq`

> The function a ↦ ∏_x (1 + (log |a_x|)²)⁻¹ is integrable for Haar measure on (ℂ^×)^ι, ι
> finite.

**Lemma**

assuming $\iota$ is a finite type, $\mathord{\text{Integrable}}\left(a : \left(\iota \to \mathbb{C}\right)\left(\mathord{\text{ˣ}}\right) \mapsto \prod_{x} \left(1 + \left\lVert \mathord{\text{a.1}}\left(x\right) \right\rVert.\mathord{\text{log}}^{2}\right)^{-1}, \mathord{\text{haar}}\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Fintype}}\left(\iota\right)\right], \\
\mathord{\text{Integrable}}\left(a : \left(\iota \to \mathbb{C}\right)\left(\mathord{\text{ˣ}}\right) \mapsto \prod_{x} \left(1 + \left\lVert \mathord{\text{a.1}}\left(x\right) \right\rVert.\mathord{\text{log}}^{2}\right)^{-1}, \mathord{\text{haar}}\right)
\end{gathered}
$$

**Lean declaration (line 140)**

```lean
lemma integrable_prod_inv_one_add_log_sq [Fintype ι] :
  Integrable (fun a : (ι → ℂ)ˣ ↦ ∏ x, (1 + ‖a.1 x‖.log ^ 2)⁻¹) haar
```

## Lean context

```lean
open NumberField AddSubgroup AddChar MeasureTheory Measure Ideal

variable (E : Type _) [Field E] [NumberField E] [IsCMField E] (M : 𝔸f E)

open Set Circle Complex ENNReal Fintype stdLattice Real

variable {A : Type} [CommRing A] (R : Subring A) {μ : ℕ} {e : ℕ} {n : Type} {E : _} [Field E]
  [NumberField E]

variable (E : Type _) {ι : Type _} [Field E] [CMType E]
```
