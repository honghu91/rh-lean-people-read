# Mathematical notes on `BdRPlus.lean`

Source file `src/Lib/PadicHodge/PeriodRings/BdRPlus.lean`

Declarations identified: 31.
Declarations shown in the original Lean: 7.

See the Lean context at the end for file-level parameters and notation.

> Part of: Fontaine's period rings and the fundamental exact sequence (known result; see
> Lib.PadicHodge.PeriodRings.BdR).
> 
> This file: B_max^+ is a domain, kernel of theta; B_dR^+ is a discrete valuation ring.

## `injective_Amax_BPlus`

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 19)**

```lean
lemma injective_Amax_BPlus : Injective ((↑) : Amax → BPlus) :=
  IsLocalization.injective _ (Submonoid.powers_le.2 p_mem_nonZeroDivisors)
```

## `BPlus.exists_p_pow_mul_eq_amax`

**Lemma**

There exists parameter $m$, $b$ such that $p^{m} \cdot y$ equals $\left(b : \mathord{\text{Amax}}\right)$.

$$
\exists\, m, b,\quad p^{m} \cdot y = \left(b : \mathord{\text{Amax}}\right)
$$

**Lean declaration (line 22)**

```lean
lemma BPlus.exists_p_pow_mul_eq_amax : ∃ m b, p ^ m * y =
  (b : Amax)
```

## `tau_dvd_xi_sub_p`

**Lemma**

$\mathord{\text{tau}}$ divides $\mathord{\text{xi}} - p$.

$$
\mathord{\text{tau}} \mid \mathord{\text{xi}} - p
$$

**Lean declaration (line 25)**

```lean
lemma tau_dvd_xi_sub_p : tau ∣ xi - p
```

## `amaxImage.p_pow_mul_mem_of_dvd_mu`

> Let e in A_inf divide μ and let y be in B^+. If e^n y lies in the image of A, then so does
> p^(2n) y.

**Lemma**

For any parameter $e$, $n$, if $e$ divides $\mathord{\text{mu}}$ and $e^{n} \cdot y$ belongs to $\mathord{\text{amaxImage}}$, then $p^{2 \cdot n} \cdot y$ belongs to $\mathord{\text{amaxImage}}$.

$$
\begin{gathered}
\forall\, e, n, \\
e \mid \mathord{\text{mu}}\;\Longrightarrow \\
e^{n} \cdot y \in \mathord{\text{amaxImage}}\;\Longrightarrow \\
p^{2 \cdot n} \cdot y \in \mathord{\text{amaxImage}}
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma amaxImage.p_pow_mul_mem_of_dvd_mu {e n} : e ∣ mu → e ^ n • y ∈ amaxImage →
  p ^ (2 * n) * y ∈ amaxImage
```

## `BPlus.exists_Ainf_approx`

> For y in B^+ and natural numbers k, n there are m, an element a of A_inf and w in the image
> of A with p^m y = a + p^(m+k) μ^n w.

**Lemma**

For any parameter $y$, $k$, $n$, There exists parameter $m$, $a$ such that There exists parameter $w$ such that $w$ belongs to $\mathord{\text{amaxImage}}$ and $p^{m} \cdot y$ equals $\uparrow \left(a : \mathord{\text{Ainf}}\right) + p^{m + k} \cdot \mathord{\text{mu}}^{n} \cdot w$.

$$
\begin{gathered}
\forall\, y, k, n, \\
\exists\, m, a,\quad \exists\, w,\quad w \in \mathord{\text{amaxImage}} \land p^{m} \cdot y = \uparrow \left(a : \mathord{\text{Ainf}}\right) + p^{m + k} \cdot \mathord{\text{mu}}^{n} \cdot w
\end{gathered}
$$

**Lean declaration (line 41)**

```lean
lemma BPlus.exists_Ainf_approx y k n : ∃ m a, ∃ w ∈ amaxImage, p ^ m * y =
  ↑(a : Ainf) + p ^ (m + k) * mu ^ n * w
```

## `BPlus.iterate_frobEnd_algebraMap`

This declaration is shown in the original Lean. Unsupported term [.

**Lean declaration (line 49)**

```lean
@[simp] lemma BPlus.iterate_frobEnd_algebraMap j : frobEnd^[j] (a : BPlus) = frobEnd^[j] a :=
  j.rec (by simp) (by aesop) a
```

## `BPlus.dvd_of_thetaBPlus_frobEnd_eq_zero`

> Let ν be in A_inf and s: ℕ → ℕ, and suppose ν divides every a in A_inf with θ(φ^(s(j)) a) =
> 0 for all j. Then ν divides in B^+ every y with θ(φ^(s(j)) y) = 0 for all j.

This declaration is shown in the original Lean. Unsupported term [.

**Lean declaration (line 54)**

```lean
lemma BPlus.dvd_of_thetaBPlus_frobEnd_eq_zero y {ν} {s : ℕ → ℕ} (H : ∀ {a},
  (∀ j, theta (frobEnd^[s j] a) = 0) → ν ∣ a) (h : ∀ j, thetaBPlus (frobEnd^[s j] y) = 0) :
  ↑ν ∣ y := let ⟨n, a, z, _, e⟩ := y.exists_Ainf_approx 0 1
  by grw [← IsUnit.dvd_mul_left, e, dvd_add_right (map_dvd _ (H (by
            simpa [h] using congr(thetaBPlus <| frobEnd^[s ·] $e.symm)))), @H mu] <;> simp
```

## `thetaBPlus_eq_zero_iff`

> For y in B^+, θ(y) = 0 if and only if ξ divides y in B^+; that is, the kernel of θ: B^+ →
> C_p is ξB^+.

**Lemma**

$\mathord{\text{thetaBPlus}}\left(y\right)$ equals $0$ if and only if $\uparrow \mathord{\text{xi}}$ divides $y$.

$$
\mathord{\text{thetaBPlus}}\left(y\right) = 0 \iff \uparrow \mathord{\text{xi}} \mid y
$$

**Lean declaration (line 62)**

```lean
@[local simp ←] lemma thetaBPlus_eq_zero_iff : thetaBPlus y = 0 ↔ ↑xi ∣ y
```

## `BPlus.eq_zero_of_forall_pow_dvd`

> Let a be in A_inf. Then an element of B^+ divisible by (ξ − pa)^n for every n is zero.

**Lemma**

For any parameter $a$, assuming For any parameter $n$, $\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{xi}} - p \cdot a\right)^{n}$ divides $y$ (denoted by $h$), $y$ equals $0$.

$$
\begin{gathered}
\forall\, a,\; h : \forall\, n,\quad \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{xi}} - p \cdot a\right)^{n} \mid y, \\
y = 0
\end{gathered}
$$

**Lean declaration (line 66)**

```lean
lemma BPlus.eq_zero_of_forall_pow_dvd a (h : ∀ n, algebraMap _ _ (xi - p * a) ^ n ∣ y) : y = 0
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{FaithfulSMul}}\left(\mathord{\text{Ainf}}, \mathord{\text{BPlus}}\right)$.

$$
\mathord{\text{FaithfulSMul}}\left(\mathord{\text{Ainf}}, \mathord{\text{BPlus}}\right)
$$

**Lean declaration (line 77)**

```lean
instance : FaithfulSMul Ainf BPlus
```

## `BPlus.mu_ne_zero`

**Lemma**

$\left(\mathord{\text{mu}} : \mathord{\text{BPlus}}\right)$ does not equal $0$.

$$
\left(\mathord{\text{mu}} : \mathord{\text{BPlus}}\right) \ne 0
$$

**Lean declaration (line 81)**

```lean
lemma BPlus.mu_ne_zero : (mu : BPlus) ≠ 0
```

## `thetaEquiv`

> The isomorphism of Q_p-algebras from B^+/ξB^+ onto C_p induced by the surjective extension
> of θ to B^+, whose kernel is generated by ξ.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 85)**

```lean
def thetaEquiv := (quotientEquivAlgOfEq _ (by aesop : span {↑xi} = _)).trans
  (quotientKerAlgEquivOfSurjective thetaBPlus_surjective)
```

## `thetaBdR`

> The ring homomorphism θ from B_dR^+ to C_p: projection to B^+/ξB^+ followed by the
> isomorphism of that quotient with C_p.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 90)**

```lean
def thetaBdR : BdRPlus →ₐ[ℚ_[p]] ℂ_[p] := .comp thetaEquiv ⟨(AdicCompletion.evalOneₐ _).1, by tauto⟩
```

## `thetaBdR_algebraMap_BPlus`

> The map θ: B_dR^+ → C_p extends θ on B^+: for a in B^+, θ of the image of a in B_dR^+ equals
> θ(a).

**Lemma**

$\mathord{\text{thetaBdR}}\left(y\right)$ equals $\mathord{\text{thetaBPlus}}\left(y\right)$.

$$
\mathord{\text{thetaBdR}}\left(y\right) = \mathord{\text{thetaBPlus}}\left(y\right)
$$

**Lean declaration (line 94)**

```lean
@[simp] lemma thetaBdR_algebraMap_BPlus : thetaBdR y = thetaBPlus y
```

## `thetaBdR_ainf`

**Lemma**

$\mathord{\text{thetaBdR}}\left(a\right)$ equals $\mathord{\text{theta}}\left(a\right).1$.

$$
\mathord{\text{thetaBdR}}\left(a\right) = \mathord{\text{theta}}\left(a\right).1
$$

**Lean declaration (line 96)**

```lean
@[simp] lemma thetaBdR_ainf : thetaBdR a = (theta a).1
```

## `BdRPlus.xi_pow_dvd_iff`

> For y in B^+ and a natural number n, ξ^n divides the image of y in B_dR^+ if and only if ξ^n
> divides y in B^+.

**Lemma**

For any parameter $n$, $\left(\mathord{\text{xi}} : \mathord{\text{BdRPlus}}\right)^{n}$ divides $y$ if and only if $\left(\mathord{\text{xi}} : \mathord{\text{BPlus}}\right)^{n}$ divides $y$.

$$
\begin{gathered}
\forall\, n, \\
\left(\mathord{\text{xi}} : \mathord{\text{BdRPlus}}\right)^{n} \mid y \iff \left(\mathord{\text{xi}} : \mathord{\text{BPlus}}\right)^{n} \mid y
\end{gathered}
$$

**Lean declaration (line 100)**

```lean
lemma BdRPlus.xi_pow_dvd_iff {n} : (xi : BdRPlus) ^ n ∣ y ↔ (xi : BPlus) ^ n ∣ y
```

## `BdRPlus.exists_xi_pow_dvd_sub`

**Lemma**

For any parameter $x$, $n$, There exists parameter of type $\mathord{\text{BPlus}}$ $y$ such that $\left(\mathord{\text{xi}} : \mathord{\text{BdRPlus}}\right)^{n}$ divides $x - y$.

$$
\begin{gathered}
\forall\, x, n, \\
\exists\, y : \mathord{\text{BPlus}},\quad \left(\mathord{\text{xi}} : \mathord{\text{BdRPlus}}\right)^{n} \mid x - y
\end{gathered}
$$

**Lean declaration (line 105)**

```lean
lemma BdRPlus.exists_xi_pow_dvd_sub x n : ∃ y : BPlus, (xi : BdRPlus) ^ n ∣ x - y
```

## `BdRPlus.exists_Ainf_approx`

> For every x in B_dR^+ and every natural number n there are a natural number m and r in A_inf
> such that ξ^n divides p^m x − r in B_dR^+.

**Lemma**

For any parameter $x$, $n$, There exists parameter $m$ such that There exists parameter of type $\mathord{\text{Ainf}}$ $r$ such that $\left(\mathord{\text{xi}} : \mathord{\text{BdRPlus}}\right)^{n}$ divides $p^{m} \cdot x - r$.

$$
\begin{gathered}
\forall\, x, n, \\
\exists\, m,\quad \exists\, r : \mathord{\text{Ainf}},\quad \left(\mathord{\text{xi}} : \mathord{\text{BdRPlus}}\right)^{n} \mid p^{m} \cdot x - r
\end{gathered}
$$

**Lean declaration (line 110)**

```lean
lemma BdRPlus.exists_Ainf_approx x n : ∃ m, ∃ r : Ainf, (xi : BdRPlus) ^ n ∣ p ^ m * x - r
```

## `thetaBdR_eq_zero_iff`

> For x in B_dR^+, θ(x) = 0 if and only if ξ divides x.

**Lemma**

$\mathord{\text{thetaBdR}}\left(x\right)$ equals $0$ if and only if $\uparrow \mathord{\text{xi}}$ divides $x$.

$$
\mathord{\text{thetaBdR}}\left(x\right) = 0 \iff \uparrow \mathord{\text{xi}} \mid x
$$

**Lean declaration (line 117)**

```lean
@[local simp ←] lemma thetaBdR_eq_zero_iff : thetaBdR x = 0 ↔ ↑xi ∣ x
```

## `BdRPlus.isUnit_iff`

**Lemma**

$\mathord{\text{IsUnit}}\left(x\right)$ holds if and only if $\mathord{\text{thetaBdR}}\left(x\right)$ does not equal $0$.

$$
\mathord{\text{IsUnit}}\left(x\right) \iff \mathord{\text{thetaBdR}}\left(x\right) \ne 0
$$

**Lean declaration (line 121)**

```lean
@[simp] lemma BdRPlus.isUnit_iff : IsUnit x ↔ thetaBdR x ≠ 0
```

## `BdRPlus.exists_associated_xi_pow`

**Lemma**

assuming $x$ does not equal $0$ (denoted by $h$), There exists parameter $n$ such that $\mathord{\text{Associated}}\left(\left(\mathord{\text{xi}}^{n} : \mathord{\text{BdRPlus}}\right), x\right)$ holds.

$$
\begin{gathered}
\forall\, h : x \ne 0, \\
\exists\, n,\quad \mathord{\text{Associated}}\left(\left(\mathord{\text{xi}}^{n} : \mathord{\text{BdRPlus}}\right), x\right)
\end{gathered}
$$

**Lean declaration (line 125)**

```lean
lemma BdRPlus.exists_associated_xi_pow (h : x ≠ 0) : ∃ n, Associated (xi ^ n : BdRPlus) x
```

## `Instance 2`

**Typeclass instance**

Given an instance of $\mathord{\text{FaithfulSMul}}\left(R, \mathord{\text{BPlus}}\right)$ is available, provide an instance of $\mathord{\text{FaithfulSMul}}\left(R, \mathord{\text{BdRPlus}}\right)$.

$$
\mathord{\text{FaithfulSMul}}\left(R, \mathord{\text{BdRPlus}}\right)
$$

**Lean declaration (line 129)**

```lean
instance [FaithfulSMul R BPlus] : FaithfulSMul R BdRPlus
```

## `BdRPlus.prime_xi`

> The image of ξ in B_dR^+ is a prime element.

**Lemma**

$\mathord{\text{Prime}}\left(\left(\mathord{\text{xi}} : \mathord{\text{BdRPlus}}\right)\right)$ holds.

$$
\mathord{\text{Prime}}\left(\left(\mathord{\text{xi}} : \mathord{\text{BdRPlus}}\right)\right)
$$

**Lean declaration (line 133)**

```lean
lemma BdRPlus.prime_xi : Prime (xi : BdRPlus)
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{IsDomain}}\left(\mathord{\text{BdRPlus}}\right)$.

$$
\mathord{\text{IsDomain}}\left(\mathord{\text{BdRPlus}}\right)
$$

**Lean declaration (line 135)**

```lean
instance : IsDomain BdRPlus
```

## `Instance 4`

**Typeclass instance**

provide an instance of $\mathord{\text{IsDiscreteValuationRing}}\left(\mathord{\text{BdRPlus}}\right)$.

$$
\mathord{\text{IsDiscreteValuationRing}}\left(\mathord{\text{BdRPlus}}\right)
$$

**Lean declaration (line 139)**

```lean
instance : IsDiscreteValuationRing BdRPlus
```

## `Instance 5`

**Typeclass instance**

provide an instance of $\mathord{\text{IsDomain}}\left(\mathord{\text{BPlus}}\right)$.

$$
\mathord{\text{IsDomain}}\left(\mathord{\text{BPlus}}\right)
$$

**Lean declaration (line 142)**

```lean
instance : IsDomain BPlus
```

## `Instance 6`

**Typeclass instance**

provide an instance of $\mathord{\text{IsDomain}}\left(\mathord{\text{Amax}}\right)$.

$$
\mathord{\text{IsDomain}}\left(\mathord{\text{Amax}}\right)
$$

**Lean declaration (line 144)**

```lean
instance : IsDomain Amax
```

## `Instance 7`

**Typeclass instance**

provide an instance of $\mathord{\text{CharZero}}\left(\mathord{\text{Amax}}\right)$.

$$
\mathord{\text{CharZero}}\left(\mathord{\text{Amax}}\right)
$$

**Lean declaration (line 146)**

```lean
instance : CharZero Amax
```

## `Instance 8`

**Typeclass instance**

provide an instance of $\mathord{\text{IsDomain}}\left(\mathord{\text{Bcris}}\right)$.

$$
\mathord{\text{IsDomain}}\left(\mathord{\text{Bcris}}\right)
$$

**Lean declaration (line 148)**

```lean
instance : IsDomain Bcris
```

## `injective_BPlus_Bcris`

> The localisation map B^+ → B = B^+[1/μ] is injective.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 151)**

```lean
lemma injective_BPlus_Bcris : Injective ((↑) : BPlus → Bcris) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors mu_ne_zero)
```

## `Amax.nonempty_adicBasis`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 154)**

```lean
lemma Amax.nonempty_adicBasis (Λ : Type) [CommRing Λ] [Algebra Λ Amax] {I} (h : I = span {(p : Λ)})
    [I.IsMaximal] [IsAdicComplete I Λ] : Nonempty (Lift.AdicBasis I Amax) :=
  (Lift.exists_adicBasis (h ▸ span_insert_zero.symm) (by simp [NeZero.ne])).nonempty
```

## Lean context

```lean
noncomputable section

attribute [-simp] map_eq_zero isUnit_map_iff algebraMap.coe_inj IsUnit.dvd

open algebraMap Ideal Polynomial IsLocalization.Away IsScalarTower Algebra Amax Function BPlus

variable {p R} [ThePrime p] {y : BPlus} [CommRing R] [Algebra R BPlus] {x : BdRPlus} {a : Ainf}

attribute [local simp] IsUnit.pow smul_def theta_eq_zero_iff_xi_dvd sub_eq_iff_eq_add
  IsUnit.mul_right_inj IsUnit.mul_right_eq_zero mul_assoc mem_span_singleton mul_pow SModEq.sub_mem

attribute [local simp ←] IsScalarTower.algebraMap_apply mul_sub mul_sub_one

open BdRPlus
```
