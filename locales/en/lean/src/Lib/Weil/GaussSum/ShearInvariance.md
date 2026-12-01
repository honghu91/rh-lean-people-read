# Mathematical notes on `ShearInvariance.lean`

Source file `src/Lib/Weil/GaussSum/ShearInvariance.lean`

Declarations identified: 21.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Known result: Gauss sums of a character of the determinant over matrix rings. Only
> one-dimensional ramified characters are treated, and the exact value is not computed. Only the
> eigen-relation, the vanishing at singular index and the modulus are obtained, for matrices over a
> finite ring and for scalars over the integers of a product of local fields. Source: T. Kondo, On
> Gaussian sums attached to the general linear groups over finite fields, J. Math. Soc. Japan 15
> (1963) 244–255; for the scalar case over finite rings, E. Lamprecht, Math. Nachr. 9 (1953), see K.
> Conrad, Gauss and Jacobi sums on finite fields and Z/mZ, §4; for the local scalar case, Tate's
> thesis §2.5.
> 
> This file: Cut-off ramified character: periodic, of norm one on units, locally constant. The cut-off
> inverse character is multiplicative on integers. Standard ramified data given by determinants; they
> are partners and Schwartz-Bruhat. Local Gauss sum from the residue ring; three-block integral frames
> and standard data. Invariance under block translations implies invariance under shears of standard
> data.

## `TameLocalChar.invOnUnits_unif_mul_add`

**Lemma**

For any parameter $s$, parameter $x$, assuming $s$ belongs to $\mathord{\text{SemilocalField.O}}$ (denoted by $\mathord{\text{hs}}$), $\mathord{\text{invOnUnits}}\left(\chi, \mathord{\text{SemilocalField.ϖ.1}} \cdot s + x\right)$ equals $\mathord{\text{invOnUnits}}\left(\chi, x\right)$.

$$
\begin{gathered}
\forall\, s,\; \mathord{\text{hs}} : s \in \mathord{\text{SemilocalField.O}},\; x, \\
\mathord{\text{invOnUnits}}\left(\chi, \mathord{\text{SemilocalField.ϖ.1}} \cdot s + x\right) = \mathord{\text{invOnUnits}}\left(\chi, x\right)
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
lemma TameLocalChar.invOnUnits_unif_mul_add {s} (hs : s ∈ SemilocalField.O) x : invOnUnits χ
  (SemilocalField.ϖ.1 * s + x) = invOnUnits χ x
```

## `TameLocalChar.norm_eq_one`

**Lemma**

For any parameter $t$, parameter of type $\mathord{\text{IsIntegralUnit}}\left(t\right)$ $u$, $\left\lVert \chi\left(t\right) \right\rVert$ equals $1$.

$$
\begin{gathered}
\forall\, t,\; u : \mathord{\text{IsIntegralUnit}}\left(t\right), \\
\left\lVert \chi\left(t\right) \right\rVert = 1
\end{gathered}
$$

**Lean declaration (line 27)**

```lean
lemma TameLocalChar.norm_eq_one {t} (u : IsIntegralUnit t) : ‖χ
  t‖ = 1
```

## `TameLocalChar.isLocallyConstant_invOnUnits`

**Lemma**

$\mathord{\text{IsLocallyConstant}}\left(\mathord{\text{invOnUnits}}\left(\chi\right)\right)$ holds.

$$
\mathord{\text{IsLocallyConstant}}\left(\mathord{\text{invOnUnits}}\left(\chi\right)\right)
$$

**Lean declaration (line 31)**

```lean
lemma TameLocalChar.isLocallyConstant_invOnUnits : IsLocallyConstant (invOnUnits χ)
```

## `invOnUnits_mul`

**Lemma**

For any parameter $F$, parameter $\chi$, $x$, $y$, assuming an instance of $\mathord{\text{SemilocalField}}\left(F\right)$ is available and $x$ belongs to $\mathord{\text{V.O}}$ (denoted by $\mathord{\text{hx}}$) and $y$ belongs to $\mathord{\text{V.O}}$ (denoted by $\mathord{\text{hy}}$), $\mathord{\text{invOnUnits}}\left(\chi, x \cdot y\right)$ equals $\mathord{\text{invOnUnits}}\left(\chi, x\right) \cdot \mathord{\text{invOnUnits}}\left(\chi, y\right)$.

$$
\begin{gathered}
\forall\, F,\; \left[V : \mathord{\text{SemilocalField}}\left(F\right)\right],\; \chi, x, y,\; \mathord{\text{hx}} : x \in \mathord{\text{V.O}},\; \mathord{\text{hy}} : y \in \mathord{\text{V.O}}, \\
\mathord{\text{invOnUnits}}\left(\chi, x \cdot y\right) = \mathord{\text{invOnUnits}}\left(\chi, x\right) \cdot \mathord{\text{invOnUnits}}\left(\chi, y\right)
\end{gathered}
$$

**Lean declaration (line 36)**

```lean
lemma invOnUnits_mul {F} [V : SemilocalField F] {χ x y} (hx : x ∈ V.O) (hy : y ∈ V.O) :
    invOnUnits χ (x * y) = invOnUnits χ x * invOnUnits χ y
```

## `stdColDatum`

> The standard datum of s: y ↦ χ⁻¹(det sy) if y is integral and det sy is a unit of O, and 0
> otherwise.

**Definition**

Given parameter of type $\mathord{\text{Matrix}}\left(n, b, F\right)$ $y$, define $\mathord{\text{stdColDatum}}\left(y\right)$ as $\mathord{\text{ite}}\left(\mathord{\text{IsIntMatrix}}\left(O, y\right), \mathord{\text{invOnUnits}}\left(\chi, \left(s \cdot y\right).\mathord{\text{det}}\right), 0\right)$.

$$
\mathord{\text{stdColDatum}}\left(y\right) = \mathord{\text{ite}}\left(\mathord{\text{IsIntMatrix}}\left(O, y\right), \mathord{\text{invOnUnits}}\left(\chi, \left(s \cdot y\right).\mathord{\text{det}}\right), 0\right)
$$

**Lean declaration (line 46)**

```lean
def stdColDatum (y : Matrix n b F) := ite (IsIntMatrix O y) (invOnUnits χ (s * y).det) 0
```

## `stdRowDatum`

> The function x ↦ χ⁻¹(det) of the square matrix with rows those of s and x, ordered by e, if
> it lies in GL_n(O); 0 otherwise.

**Definition**

Given parameter $x$, define $\mathord{\text{stdRowDatum}}\left(x\right)$ as $\mathord{\text{stdColDatum}}\left(\chi, 1, \mathord{\text{s.fromRows}}\left(x\right).\mathord{\text{submatrix}}\left(\mathord{\text{e.symm}}, \mathord{\text{id}}\right)\right)$.

$$
\mathord{\text{stdRowDatum}}\left(x\right) = \mathord{\text{stdColDatum}}\left(\chi, 1, \mathord{\text{s.fromRows}}\left(x\right).\mathord{\text{submatrix}}\left(\mathord{\text{e.symm}}, \mathord{\text{id}}\right)\right)
$$

**Lean declaration (line 50)**

```lean
def stdRowDatum x := stdColDatum χ 1 ((s.fromRows x).submatrix e.symm id)
```

## `isPrimitiveMatrix_iff_isIntegralUnit_det`

> A square matrix is primitive (integral with an integral left inverse) if and only if it is
> integral and its determinant is a unit of O.

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(n, n, F\right)$ $A$, $\mathord{\text{IsPrimitiveMatrix}}\left(O, A\right)$ holds if and only if ($\mathord{\text{IsIntMatrix}}\left(O, A\right)$ holds and $\mathord{\text{IsIntegralUnit}}\left(\mathord{\text{A.det}}\right)$ holds).

$$
\begin{gathered}
\forall\, A : \mathord{\text{Matrix}}\left(n, n, F\right), \\
\mathord{\text{IsPrimitiveMatrix}}\left(O, A\right) \iff \mathord{\text{IsIntMatrix}}\left(O, A\right) \land \mathord{\text{IsIntegralUnit}}\left(\mathord{\text{A.det}}\right)
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
lemma isPrimitiveMatrix_iff_isIntegralUnit_det {A : Matrix n n F} : IsPrimitiveMatrix O A ↔
  IsIntMatrix O A ∧ IsIntegralUnit A.det
```

## `Membership.mem.transpose_mem_schwartzBruhat`

**Lemma**

if $\Psi$ belongs to $\mathord{\text{schwartzBruhat}}\left(\mathord{\text{HasLeftInv}}\right)$, then $\left(\Psi\left(\mathord{\cdot}, \mathord{\text{ᵀ}}\right)\right)$ belongs to $\mathord{\text{schwartzBruhat}}\left(\left(\mathord{\text{HasLeftInv}}\left(\mathord{\cdot}, \mathord{\text{ᵀ}}\right)\right)\right)$.

$$
\begin{gathered}
\Psi \in \mathord{\text{schwartzBruhat}}\left(\mathord{\text{HasLeftInv}}\right)\;\Longrightarrow \\
\left(\Psi\left(\mathord{\cdot}, \mathord{\text{ᵀ}}\right)\right) \in \mathord{\text{schwartzBruhat}}\left(\left(\mathord{\text{HasLeftInv}}\left(\mathord{\cdot}, \mathord{\text{ᵀ}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
lemma Membership.mem.transpose_mem_schwartzBruhat : Ψ ∈ schwartzBruhat HasLeftInv →
  (Ψ ·ᵀ) ∈ schwartzBruhat (HasLeftInv ·ᵀ)
```

## `schwartzBruhat.of_support_primitive`

**Lemma**

For any parameter of type $\mathord{\text{IsLocallyConstant}}\left(\Psi\right)$ $h$, parameter of type $\forall\, y,\quad \Psi\left(y\right) \ne 0 \Longrightarrow \mathord{\text{IsPrimitiveMatrix}}\left(O, y\right)$ $\mathord{\text{hs}}$, $\Psi$ belongs to $\mathord{\text{schwartzBruhat}}\left(\mathord{\text{HasLeftInv}}\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsLocallyConstant}}\left(\Psi\right),\; \mathord{\text{hs}} : \forall\, y,\quad \Psi\left(y\right) \ne 0 \Longrightarrow \mathord{\text{IsPrimitiveMatrix}}\left(O, y\right), \\
\Psi \in \mathord{\text{schwartzBruhat}}\left(\mathord{\text{HasLeftInv}}\right)
\end{gathered}
$$

**Lean declaration (line 65)**

```lean
lemma schwartzBruhat.of_support_primitive (h : IsLocallyConstant Ψ) (hs : ∀ y, Ψ y ≠ 0 →
  IsPrimitiveMatrix O y) : Ψ ∈ schwartzBruhat HasLeftInv
```

## `invOnUnits_eq_mul_of_unit`

**Lemma**

For any parameter $t$, $x$, parameter of type $\mathord{\text{IsIntegralUnit}}\left(t\right)$ $h$, $\mathord{\text{invOnUnits}}\left(\chi, x\right)$ equals $\chi\left(t\right) \cdot \mathord{\text{invOnUnits}}\left(\chi, x \cdot t\right)$.

$$
\begin{gathered}
\forall\, t, x,\; h : \mathord{\text{IsIntegralUnit}}\left(t\right), \\
\mathord{\text{invOnUnits}}\left(\chi, x\right) = \chi\left(t\right) \cdot \mathord{\text{invOnUnits}}\left(\chi, x \cdot t\right)
\end{gathered}
$$

**Lean declaration (line 69)**

```lean
lemma invOnUnits_eq_mul_of_unit {t x} (h : IsIntegralUnit t) : invOnUnits χ x = χ t * invOnUnits χ
  (x * t)
```

## `isIntMatrix_of_stdColDatum_ne_zero`

**Lemma**

For any parameter of type $\mathord{\text{IsIntMatrix}}\left(O, s\right)$ $\mathord{\text{hs}}$, parameter $y$, if $\mathord{\text{stdColDatum}}\left(\chi, s, y\right)$ does not equal $0$, then $\mathord{\text{IsIntMatrix}}\left(O, y\right)$ holds and $\mathord{\text{IsPrimitiveMatrix}}\left(O, s \cdot y\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hs}} : \mathord{\text{IsIntMatrix}}\left(O, s\right),\; y, \\
\mathord{\text{stdColDatum}}\left(\chi, s, y\right) \ne 0\;\Longrightarrow \\
\mathord{\text{IsIntMatrix}}\left(O, y\right) \land \mathord{\text{IsPrimitiveMatrix}}\left(O, s \cdot y\right)
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma isIntMatrix_of_stdColDatum_ne_zero (hs : IsIntMatrix O s) {y} : stdColDatum χ s y ≠ 0 →
  IsIntMatrix O y ∧ IsPrimitiveMatrix O (s * y)
```

## `isPrimitiveMatrix_of_stdColDatum_ne_zero`

**Lemma**

For any parameter of type $\mathord{\text{IsIntMatrix}}\left(O, s\right)$ $\mathord{\text{hs}}$, parameter $y$, if $\mathord{\text{stdColDatum}}\left(\chi, s, y\right)$ does not equal $0$, then $\mathord{\text{IsPrimitiveMatrix}}\left(O, y\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hs}} : \mathord{\text{IsIntMatrix}}\left(O, s\right),\; y, \\
\mathord{\text{stdColDatum}}\left(\chi, s, y\right) \ne 0\;\Longrightarrow \\
\mathord{\text{IsPrimitiveMatrix}}\left(O, y\right)
\end{gathered}
$$

**Lean declaration (line 76)**

```lean
lemma isPrimitiveMatrix_of_stdColDatum_ne_zero (hs : IsIntMatrix O s) y : stdColDatum χ s y ≠ 0 →
  IsPrimitiveMatrix O y
```

## `isPartner_stdRowDatum_stdColDatum`

**Lemma**

For any parameter of type $\mathord{\text{IsIntMatrix}}\left(O, s\right)$ $\mathord{\text{hs}}$, assuming $a$ is a finite type, $\mathord{\text{IsPartner}}\left(O, e, \chi, \mathord{\text{stdRowDatum}}\left(e, \chi, s\right), \mathord{\text{stdColDatum}}\left(\chi, s\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Fintype}}\left(a\right)\right],\; \mathord{\text{hs}} : \mathord{\text{IsIntMatrix}}\left(O, s\right), \\
\mathord{\text{IsPartner}}\left(O, e, \chi, \mathord{\text{stdRowDatum}}\left(e, \chi, s\right), \mathord{\text{stdColDatum}}\left(\chi, s\right)\right)
\end{gathered}
$$

**Lean declaration (line 80)**

```lean
lemma isPartner_stdRowDatum_stdColDatum [Fintype a]
    (hs : IsIntMatrix O s) : IsPartner O e χ (stdRowDatum e χ s)
  (stdColDatum χ s)
```

## `stdColDatum_mem_schwartzBruhat`

**Lemma**

For any parameter of type $\mathord{\text{IsIntMatrix}}\left(O, s\right)$ $\mathord{\text{hs}}$, $\mathord{\text{stdColDatum}}\left(\chi, s\right)$ belongs to $\mathord{\text{schwartzBruhat}}\left(\mathord{\text{HasLeftInv}}\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hs}} : \mathord{\text{IsIntMatrix}}\left(O, s\right), \\
\mathord{\text{stdColDatum}}\left(\chi, s\right) \in \mathord{\text{schwartzBruhat}}\left(\mathord{\text{HasLeftInv}}\right)
\end{gathered}
$$

**Lean declaration (line 90)**

```lean
lemma stdColDatum_mem_schwartzBruhat (hs : IsIntMatrix O s) :
  stdColDatum χ s ∈ schwartzBruhat HasLeftInv
```

## `stdRowDatum_mem`

> For tame χ, the function `stdRowDatum` e χ s is locally constant with compact support in the
> matrices that have a right inverse.

**Lemma**

$\mathord{\text{stdRowDatum}}\left(e, \chi, s\right)$ belongs to $\mathord{\text{schwartzBruhat}}\left(\left(\mathord{\text{HasLeftInv}}\left(\mathord{\cdot}, \mathord{\text{ᵀ}}\right)\right)\right)$.

$$
\mathord{\text{stdRowDatum}}\left(e, \chi, s\right) \in \mathord{\text{schwartzBruhat}}\left(\left(\mathord{\text{HasLeftInv}}\left(\mathord{\cdot}, \mathord{\text{ᵀ}}\right)\right)\right)
$$

**Lean declaration (line 98)**

```lean
lemma stdRowDatum_mem : stdRowDatum e χ s ∈ schwartzBruhat (HasLeftInv ·ᵀ)
```

## `IntegralFrame`

> An integral invertible matrix over F cut into column blocks (K I L), with its integral
> inverse cut into row blocks K′, I′, L′.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 107)**

```lean
structure IntegralFrame where
  (K L : Matrix m p F) (I : Matrix m n F) (K' L' : Matrix p m F) (I' : Matrix n m F)
  spec : let P := fromCols K (fromCols I L); let Q := fromRows K' (fromRows I' L')
    IsIntMatrix O P ∧ IsIntMatrix O Q ∧ P * Q = 1 ∧ Q * P = 1
```

## `submatrix_id_mul`

**Lemma**

For any parameter $c$, parameter of type $c \to a$ $f$, parameter of type $\mathord{\text{Matrix}}\left(a, n, F\right)$ $M$, parameter of type $\mathord{\text{Matrix}}\left(n, p, F\right)$ $N$, $\mathord{\text{M.submatrix}}\left(f, \mathord{\text{id}}\right) \cdot N$ equals $\left(M \cdot N\right).\mathord{\text{submatrix}}\left(f, \mathord{\text{id}}\right)$.

$$
\begin{gathered}
\forall\, c,\; f : c \to a,\; M : \mathord{\text{Matrix}}\left(a, n, F\right),\; N : \mathord{\text{Matrix}}\left(n, p, F\right), \\
\mathord{\text{M.submatrix}}\left(f, \mathord{\text{id}}\right) \cdot N = \left(M \cdot N\right).\mathord{\text{submatrix}}\left(f, \mathord{\text{id}}\right)
\end{gathered}
$$

**Lean declaration (line 115)**

```lean
@[simp] lemma submatrix_id_mul {c} (f : c → a) (M : Matrix a n F) (N : Matrix n p F) :
    M.submatrix f id * N = (M * N).submatrix f id
```

## `exists_local_gauss_sum`

> Gauss sums: for ψ continuous, unitary, of conductor O and χ tamely ramified at each factor,
> the integral of χ⁻¹(x)ψ(tx) over O^× is γχ(ϖt) if ϖt is a unit and 0 otherwise, with |γ|² =
> vol(ϖO).
> 
> Known result: Gauss sums of a character of the determinant over matrix rings.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 123)**

```lean
lemma exists_local_gauss_sum (hχ : TameLocalChar χ) {ψ} (hψ : HasIntegralConductor ψ) :
  ∃ γ, ‖γ‖ ^ 2 = (Nat.card hχ.ResidueRing : ℝ)⁻¹ ∧ ∀ t : F, ∫ x in ‹SemilocalField F›.O,
  invOnUnits χ x * ψ (t * x) = γ / invOnUnits χ (ϖ.1 * t) := by
  obtain ⟨⟨φ, p, e⟩, _, r, d⟩ := exists_primitive_residue_addChar hχ.reduction_spec hψ.2,
    hχ.isLocallyConstant_invOnUnits.continuous, hχ.resChar_spec
  obtain ⟨⟨E, N⟩, _, w⟩ :=
    matrix_gauss_sum (a := Unit) p r (hχ.resChar ·.det) (by simp [↓det_mul]), hψ
  use ?_ / card hχ.ResidueRing, by simpa [card_congr uniqueEquiv, field] using congr(‖$N‖),
    fun t ↦ ?_
  have T (s : O.toAddSubgroup) := setIntegral_add_mem (ν :=
    volume) (invOnUnits χ * (ψ <| t * ·)) s.2
  by_cases k : ϖ.1 * t ∈ O
  simpa [← d, hχ.resChar.inv_apply_eq_inv', field, volume_O, Measure.real, mul_comm] using
    ((integral_finsetSum _ fun r _ ↦ isCompact_O.integrableOn _).trans
    congr(∑ r, $(T (hχ.reduction_spec.1 r).choose))).symm.trans (setIntegral_congr_fun
    isCompact_O.measurableSet fun x hx ↦
    .trans (sum_equiv (.trans (.addRight (hχ.reduction ⟨x, hx⟩)) uniqueEquiv.symm) _ _ fun r ↦ by
    nth_rw 3 4 [← (hχ.reduction_spec.1 r).choose_spec]
    simp [trace, ← map_add, ← map_mul, e, ← d, mul_assoc]) (E (hχ.reduction ⟨_, k⟩ • 1)))
  refine (by_contra fun h ↦ k ((w _).1 fun s a ↦
    (mul_eq_right₀ h).1 ?_)).trans (by grind [invOnUnits])
  simpa [hχ.invOnUnits_unif_mul_add a, mul_add, ψ.map_add_eq_mul, ← integral_const_mul,
    mul_left_comm, mul_assoc] using T ⟨_, O.mul_mem ϖ_mem a⟩
```

## `IntegralFrame.blocks_spec`

**Lemma**

$\mathord{\text{IsIntMatrix}}\left(O, \mathord{\text{A.L'}}\right)$ holds and ($\mathord{\text{IsIntMatrix}}\left(O, \mathord{\text{A.I'}}\right)$ holds and ($\mathord{\text{IsIntMatrix}}\left(O, \mathord{\text{A.K}}\right)$ holds and ($\mathord{\text{IsIntMatrix}}\left(O, \mathord{\text{A.L}}\right)$ holds and ($\mathord{\text{IsIntMatrix}}\left(O, \mathord{\text{A.K'}}\right)$ holds and ($\mathord{\text{IsIntMatrix}}\left(O, \mathord{\text{A.I}}\right)$ holds and ($\mathord{\text{A.K'}} \cdot \mathord{\text{A.K}}$ equals $1$ and ($\mathord{\text{A.I'}} \cdot \mathord{\text{A.K}}$ equals $0$ and ($\mathord{\text{A.L'}} \cdot \mathord{\text{A.K}}$ equals $0$ and ($\mathord{\text{A.K'}} \cdot \mathord{\text{A.I}}$ equals $0$ and ($\mathord{\text{A.I'}} \cdot \mathord{\text{A.I}}$ equals $1$ and ($\mathord{\text{A.L'}} \cdot \mathord{\text{A.I}}$ equals $0$ and ($\mathord{\text{A.K'}} \cdot \mathord{\text{A.L}}$ equals $0$ and ($\mathord{\text{A.I'}} \cdot \mathord{\text{A.L}}$ equals $0$ and $\mathord{\text{A.L'}} \cdot \mathord{\text{A.L}}$ equals $1$))))))))))))).

$$
\mathord{\text{IsIntMatrix}}\left(O, \mathord{\text{A.L'}}\right) \land \mathord{\text{IsIntMatrix}}\left(O, \mathord{\text{A.I'}}\right) \land \mathord{\text{IsIntMatrix}}\left(O, \mathord{\text{A.K}}\right) \land \mathord{\text{IsIntMatrix}}\left(O, \mathord{\text{A.L}}\right) \land \mathord{\text{IsIntMatrix}}\left(O, \mathord{\text{A.K'}}\right) \land \mathord{\text{IsIntMatrix}}\left(O, \mathord{\text{A.I}}\right) \land \mathord{\text{A.K'}} \cdot \mathord{\text{A.K}} = 1 \land \mathord{\text{A.I'}} \cdot \mathord{\text{A.K}} = 0 \land \mathord{\text{A.L'}} \cdot \mathord{\text{A.K}} = 0 \land \mathord{\text{A.K'}} \cdot \mathord{\text{A.I}} = 0 \land \mathord{\text{A.I'}} \cdot \mathord{\text{A.I}} = 1 \land \mathord{\text{A.L'}} \cdot \mathord{\text{A.I}} = 0 \land \mathord{\text{A.K'}} \cdot \mathord{\text{A.L}} = 0 \land \mathord{\text{A.I'}} \cdot \mathord{\text{A.L}} = 0 \land \mathord{\text{A.L'}} \cdot \mathord{\text{A.L}} = 1
$$

**Lean declaration (line 147)**

```lean
lemma IntegralFrame.blocks_spec : IsIntMatrix O A.L' ∧ IsIntMatrix O A.I' ∧ IsIntMatrix O A.K ∧
  IsIntMatrix O A.L ∧ IsIntMatrix O A.K' ∧ IsIntMatrix O A.I ∧ A.K' * A.K = 1 ∧ A.I' * A.K = 0 ∧
  A.L' * A.K = 0 ∧ A.K' * A.I = 0 ∧ A.I' * A.I = 1 ∧ A.L' * A.I = 0 ∧ A.K' * A.L = 0 ∧
  A.I' * A.L = 0 ∧ A.L' * A.L = 1
```

## `IntegralFrame.stdDatum`

> The function of a matrix x equal to G(x·(K I)) if x is integral and 0 otherwise.

**Definition**

Given parameter of type $\mathord{\text{\_}} \to \mathbb{C}$ $G$, parameter of type $\mathord{\text{Matrix}}\left(a, m, F\right)$ $x$, define $\mathord{\text{IntegralFrame.stdDatum}}\left(G, x\right)$ as $\mathord{\text{ite}}\left(\mathord{\text{IsIntMatrix}}\left(O, x\right), G\left(x \cdot \mathord{\text{A.K.fromCols}}\left(\mathord{\text{A.I}}\right)\right), 0\right)$.

$$
\mathord{\text{IntegralFrame.stdDatum}}\left(G, x\right) = \mathord{\text{ite}}\left(\mathord{\text{IsIntMatrix}}\left(O, x\right), G\left(x \cdot \mathord{\text{A.K.fromCols}}\left(\mathord{\text{A.I}}\right)\right), 0\right)
$$

**Lean declaration (line 153)**

```lean
def IntegralFrame.stdDatum (G : _ → ℂ) (x : Matrix a m F) :=
  ite (IsIntMatrix O x) (G (x * A.K.fromCols A.I)) 0
```

## `shear_invariant`

> Let s be integral, u a column, r a row, su = 0, ru = 0. If the linear form Λ is invariant,
> on a space M of Schwartz–Bruhat functions, under all y ↦ y + u·z·s·y, it agrees on Ψ_s =
> `stdColDatum` and on Ψ_s(y + u·r·y) when both lie in M.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 159)**

```lean
lemma shear_invariant {F b n} [V : SemilocalField F] [Fintype b] [Fintype n] {χ M U} {s :
  Matrix b n F} (hs : IsIntMatrix O s) {u : Matrix n Unit F} {r : Matrix Unit n F} (h₁ : s * u = 0
  ∧ r * u = 0) {Λ : _ →ₗ[ℂ] ℂ} (hM : M ≤ schwartzBruhat U) (h : ∀ Ψ ∈ M, ∀ z : Matrix Unit b F,
  (Λ fun y ↦ Ψ (y + u * (z * (s * y)))) = Λ Ψ) : let Ψ y := stdColDatum χ s (y + u * (r * y))
  stdColDatum χ s ∈ M → Ψ ∈ M → Λ Ψ = Λ (stdColDatum χ s) := fun p q ↦ by
  let S := @V.O.toAddSubgroup.matrix n b
  let τ (t : S) (y : Matrix n b F) := y + u * (r * t.1 * (s * y))
  have : CompactSpace S := isCompact_O.matrix.compactSpace
  have K {Ψ} a : _ = Λ Ψ := (integral_mem_of_isLocallyConstant _
    ((schwartzBruhat.isLocallyConstant_curry (hM a) τ (τ <| -·) (by simp [τ, *,
    ← s.mul_assoc])).comp (Option.elim' _)) (P := (Λ ∘ₗ .funLeft _ _ some).eqLocus
    (.proj none)) (by bound)).trans (average_const .addHaar _)
  use K q ▸ K p ▸ congr(Λ fun y ↦ $((em' (∃ ρ : Matrix Unit b F,
    stdColDatum χ s (y + u * ρ) ≠ 0)).elim (by simp_all [τ, add_assoc, ← Matrix.mul_add]) fun ⟨ρ,
    k⟩ ↦ (isIntMatrix_of_stdColDatum_ne_zero hs k).elim fun i ⟨_, g, m, _⟩ ↦ .trans (by simp_all [τ,
    ← Matrix.mul_assoc _ u, add_assoc]) (integral_add_right_eq_self _ ⟨_, i.mul m⟩)))
```

## Lean context

```lean
noncomputable section

variable {F} [SemilocalField F] {χ : MulChar F ℂ} [h : TameLocalChar χ]

open Matrix SemilocalField schwartzBruhat MeasureTheory Fintype Fint MatMul

variable {F : _} [SemilocalField F] {a b n : Type} [Fintype b] [Fintype n] (e :
  b ⊕ a ≃ n) (χ : MulChar F ℂ) (s : Matrix b n F)

variable {χ s} {Ψ : Matrix n b F → ℂ}

omit [Fintype b] in

variable (χ) [hχ : TameLocalChar χ]

omit [Fintype b] in

variable (F : _) [SemilocalField F] (m n p a : Type) [Fintype m] [Fintype n] [Fintype p] {χ : _}

variable {F m n p a} (A : IntegralFrame F m n p)

omit [Fintype p] in
```
