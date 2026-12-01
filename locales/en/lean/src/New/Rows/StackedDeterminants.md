# Mathematical notes on `StackedDeterminants.lean`

Source file `src/New/Rows/StackedDeterminants.lean`

Declarations identified: 53.
Declarations shown in the original Lean: 15.

See the Lean context at the end for file-level parameters and notation.

> Records of the data and parameters used below, and names for their objects.
> 
> Dictionaries between two encodings of the same objects.
> 
> Set-up for this proof: Exchange of theta kernels with explicit determinant polynomials. A fixed
> multiple of a theta kernel summed over a definite unitary group equals a kernel integrated over a
> unitary group of no larger rank, with explicit determinant polynomials on both sides, times a
> non-zero factor sized by Hecke L-values and the conductor. A block form moves the twist onto a
> square block. Known: the first term identity between theta integrals of complementary
> spaces, and determinant harmonics. See Gan–Qiu–Takeda, The regularized Siegel–Weil
> formula, 2014 (after Kudla–Rallis, 1994; Ichino, 2004); Kashiwara–Vergne, On the Segal–Shale–Weil
> representations and harmonic polynomials, 1978; Böcherer–Schulze-Pillot, Siegel modular forms and
> theta series attached to quaternion algebras, 1991.
> 
> This file: Record of auxiliary dual pair: levels, characters, data, theta descent, Hecke test
> polynomial. Record of the splitting of V, residue rings modulo squared level, generator idele.
> Bordered determinant, trivial modulus, the carrier lift and the summing form. Products of bordered
> determinants, their substitution law, and coordinates in a Schur basis.

## `LevelPlaces.ChosenGL`

> The finite group given by the product over the M-places w of GL_r of the residue field at w.

**Abbreviation**

Given type $r$, $r$ is a finite type, define $\mathord{\text{LevelPlaces.ChosenGL}}\left(r\right)$ as $\forall\, i,\quad \mathord{\text{GL}}\left(r, \mathord{\text{ResField}}\left(\mathord{\text{S.chosenPlace}}\left(i\right)\right)\right)$.

$$
\mathord{\text{LevelPlaces.ChosenGL}}\left(r\right) = \forall\, i,\quad \mathord{\text{GL}}\left(r, \mathord{\text{ResField}}\left(\mathord{\text{S.chosenPlace}}\left(i\right)\right)\right)
$$

**Lean declaration (line 33)**

```lean
abbrev LevelPlaces.ChosenGL (r : Type) [Fintype r] := ∀ i, GL r (ResField (S.chosenPlace i))
```

## `firstBlockHom`

> The homomorphism sending (g_w) in ∏_M GL_r(k_w) to the family equal to diag(g_w, 1) at the
> places of M and 1 at those of Q.

**Definition**

define $\mathord{\text{firstBlockHom}}$ as $\mathord{\text{.pi}}\left(\left(\mathord{\text{rec}}\left(\left(\mathord{\text{extendGL}}\left(u\right).\mathord{\text{comp}} \mathbin{<\!|} \mathord{\text{Pi.evalMonoidHom}}\left(\mathord{\text{\_}}, \mathord{\cdot}\right)\right), \mathord{\text{\_}} \mapsto 1\right)\right)\right)$ with values of type $\mathord{\text{S.ChosenGL}}\left(r\right) \mathbin{\text{→*}} \left(\forall\, i,\quad \mathord{\text{GL}}\left(n, \mathord{\text{ResField}}\left(\mathord{\text{S.placeAt}}\left(i\right)\right)\right)\right)$.

$$
\mathord{\text{firstBlockHom}} = \mathord{\text{.pi}}\left(\left(\mathord{\text{rec}}\left(\left(\mathord{\text{extendGL}}\left(u\right).\mathord{\text{comp}} \mathbin{<\!|} \mathord{\text{Pi.evalMonoidHom}}\left(\mathord{\text{\_}}, \mathord{\cdot}\right)\right), \mathord{\text{\_}} \mapsto 1\right)\right)\right)
$$

**Lean declaration (line 40)**

```lean
def firstBlockHom : S.ChosenGL r →* ∀ i, GL n (ResField (S.placeAt i)) :=
  .pi (rec ((extendGL u).comp <| Pi.evalMonoidHom _ ·) fun _ ↦ 1)
```

## `auxLevel`

> The group of families in ∏ GL_n(k_w) that at places of M fix the basis vectors indexed by u,
> and at places of Q preserve the span of the other basis vectors.

**Definition**

define $\mathord{\text{auxLevel}}$ as $\mathord{\text{pi}}\left(\mathord{\text{.univ}}, \mathord{\text{rec}}\left(i \mapsto \mathord{\text{MulAction.stabilizer}}\left(\mathord{\text{\_}}, \mathord{\text{inclMatrix}}\left(\mathord{\text{ResField}}\left(\mathord{\text{S.placeAt}}\left(\mathord{\text{inl}}\left(i\right)\right)\right), u\right).\mathord{\text{col}}\right), \mathord{\text{\_}} \mapsto \mathord{\text{rangeParabolic}}\left(u\right)\right)\right)$ with values of type $\mathord{\text{Subgroup}}\left(\forall\, i,\quad \mathord{\text{GL}}\left(n, \mathord{\text{ResField}}\left(\mathord{\text{S.placeAt}}\left(i\right)\right)\right)\right)$.

$$
\mathord{\text{auxLevel}} = \mathord{\text{pi}}\left(\mathord{\text{.univ}}, \mathord{\text{rec}}\left(i \mapsto \mathord{\text{MulAction.stabilizer}}\left(\mathord{\text{\_}}, \mathord{\text{inclMatrix}}\left(\mathord{\text{ResField}}\left(\mathord{\text{S.placeAt}}\left(\mathord{\text{inl}}\left(i\right)\right)\right), u\right).\mathord{\text{col}}\right), \mathord{\text{\_}} \mapsto \mathord{\text{rangeParabolic}}\left(u\right)\right)\right)
$$

**Lean declaration (line 45)**

```lean
def auxLevel : Subgroup (∀ i, GL n (ResField (S.placeAt i))) := pi .univ (rec
  (fun i ↦ MulAction.stabilizer _ (inclMatrix (ResField (S.placeAt (inl i))) u).col) fun _ ↦
  rangeParabolic u)
```

## `AuxPair`

> An auxiliary pair: places M and Q, a space W of rank r with numbered basis vectors, an
> embedding of indices into n > r, weights k⁺, k⁻ given by the numbers `colsPlus`, `colsMinus` of
> columns of each height, and a character μ whose tame part is
> trivial off these places.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 58)**

```lean
structure AuxPair extends LevelPlaces E where
  signs : r → _
  W : Space E r signs
  incl : r ↪ n
  ord : r → ℕ
  (colsPlus colsMinus : InfinitePlace E → ℕ → ℕ) μ : AutChar E
  (weight ψ) hasWeight : μ.HasWeight weight ψ
  tame_eq_one : ∀ w ∉ toLevelPlaces.places, ψ w = 1
  rank_lt : card r < card n
```

## `levelGroup`

> The subgroup of K₀ of elements fixing the basis vectors indexed by `O.incl` modulo places of M
> and preserving the span of the others modulo places of Q.

**Abbreviation**

define $\mathord{\text{levelGroup}}$ as $\mathord{\text{levelOf}}\left(\mathord{\text{\_}}, \mathord{\text{auxLevel}}\left(\mathord{\text{O.1}}, \mathord{\text{O.incl}}\right)\right)$.

$$
\mathord{\text{levelGroup}} = \mathord{\text{levelOf}}\left(\mathord{\text{\_}}, \mathord{\text{auxLevel}}\left(\mathord{\text{O.1}}, \mathord{\text{O.incl}}\right)\right)
$$

**Lean declaration (line 76)**

```lean
abbrev levelGroup := levelOf _ (auxLevel O.1 O.incl)
```

## `resDetDatum`

> The function on families X of n×r residue matrices: ∏_{w∈Q} ψ_w(det of the `O.incl`-rows of X_w)
> if X_w is the inclusion matrix of `O.incl` at every w in M, else 0.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 80)**

```lean
def resDetDatum (X : ∀ i, Matrix n r (ResField (O.placeAt i))) := if ∀ i, X (inl i) =
  inclMatrix _ O.incl then ∏ i, O.ψ _ ((X (inr i)).submatrix O.incl id).det else 0
```

## `κ`

> The weight datum (τ, i) ↦ k⁺(τ, i) + k⁻(τ, n − i) of forms on V = I_n, with n the rank of V.

**Abbreviation**

define $\kappa$ as $\mathord{\text{mixedWeight}}\left(n, \mathord{\text{O.colsPlus}}, \mathord{\text{O.colsMinus}}\right)$.

$$
\kappa = \mathord{\text{mixedWeight}}\left(n, \mathord{\text{O.colsPlus}}, \mathord{\text{O.colsMinus}}\right)
$$

**Lean declaration (line 84)**

```lean
abbrev κ := mixedWeight n O.colsPlus O.colsMinus
```

## `detExp`

> For an infinite place τ, the integer minus the sum of k⁻(τ, i) over 1 ≤ i < n, completing
> the weight of forms on V.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 88)**

```lean
abbrev detExp τ := -((∑ i ∈ .Ico 1 (card n), O.colsMinus τ i :) : ℤ)
```

## `auxLevelChar`

> The character g ↦ ∏_{w∈Q} ψ_w⁻¹(det g_{w,00}) of `auxLevel`, with ψ the tame part of μ and
> g_{w,00} the block of g_w with rows and columns indexed by `O.incl`.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 92)**

```lean
def auxLevelChar : auxLevel O.1 O.incl →* ℂ :=
  ⟨⟨fun g ↦ ∏ i, O.ψ⁻¹ _ ((g.1 (inr i)).1.submatrix O.incl O.incl).det,
  by bound⟩, fun g ↦ by simp [submatrix_mul_of_mem_rangeParabolic _ (g.2 (.inr _) ⟨⟩), -elim_inr]⟩
```

## `levelChar`

> The character of the level subgroup of the auxiliary pair O obtained by reducing modulo the
> places of M and Q and applying `AuxPair.auxLevelChar`.

**Abbreviation**

define $\mathord{\text{levelChar}}$ as $\mathord{\text{O.auxLevelChar.comp}}\left(\mathord{\text{levelOf.reduction}}\,\ldots\right)$.

$$
\mathord{\text{levelChar}} = \mathord{\text{O.auxLevelChar.comp}}\left(\mathord{\text{levelOf.reduction}}\,\ldots\right)
$$

**Lean declaration (line 98)**

```lean
abbrev levelChar := O.auxLevelChar.comp (levelOf.reduction ..)
```

## `FormV`

> Algebraic forms on V = I_n of weight (κ, e), with level fixing the `O.incl`-basis vectors mod M
> and the span of the others mod Q, and character `AuxPair.auxLevelChar`.

**Abbreviation**

define $\mathord{\text{FormV}}$ as $\mathord{\text{O.LevelForm}}\left(\mathord{\text{\_}}, \mathord{\text{O.auxLevelChar}}, \mathord{\text{O.κ}}, \mathord{\text{O.detExp}}\right)$.

$$
\mathord{\text{FormV}} = \mathord{\text{O.LevelForm}}\left(\mathord{\text{\_}}, \mathord{\text{O.auxLevelChar}}, \mathord{\text{O.κ}}, \mathord{\text{O.detExp}}\right)
$$

**Lean declaration (line 102)**

```lean
abbrev FormV := O.LevelForm _ O.auxLevelChar O.κ O.detExp
```

## `chosenGLRep`

> The representation of ∏_{w∈M} GL_r(k_w) on the vectors of π of level `O.levelGroup` and
> character `O.levelChar`: g acts by ∏ ψ_w(det g_w) times π of a lift of diag(g, 1).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 106)**

```lean
def chosenGLRep {W} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ _ W) :
  Representation ℂ (O.ChosenGL r) (levelSpace π _ O.levelChar) :=
  ⟨⟨fun g ↦ (∏ i, O.ψ _ (g i).1.det) • levelRep π _ (firstBlockHom _ O.incl) (by
  delta auxLevelChar firstBlockHom auxLevel LevelPlaces.placeAt Sum.elim
  simp [mem_pi, ↓mem_stabilizer_col_iff, inv_mul_eq_iff_eq_mul_of_invertible]
  simp_all [← Matrix.mul_assoc]) g, by simp⟩, by simp [← smul_mul_smul]⟩
```

## `formAction`

> The representation of ∏_M GL_r(k_w) on the forms on V in which s acts by ∏ψ_w(det s_w) times
> translation by diag(s,1).

**Definition**

define $\mathord{\text{formAction}}$ as $\mathord{\text{chosenGLRep}}\,\ldots$ with values of type $\mathord{\text{Representation}}\left(\mathbb{C}, \mathord{\text{O.ChosenGL}}\left(r\right), \mathord{\text{O.FormV}}\right)$.

$$
\mathord{\text{formAction}} = \mathord{\text{chosenGLRep}}\,\ldots
$$

**Lean declaration (line 115)**

```lean
def formAction : Representation ℂ (O.ChosenGL r) O.FormV := chosenGLRep ..
```

## `tensorPoly`

> The linear map from V_{k⁺} ⊗ V_{k⁻} (functions on pairs of indices) to polynomials sending a
> ⊗ b to the product of their Fock polynomials in the positive, resp. negative, variables.

**Definition**

define $\mathord{\text{tensorPoly}}$ as $\mathord{\text{Fintype.linearCombination}}\left(\mathbb{C}, p : \mathord{\text{WeylIndex}}\left(n, \mathord{\text{\_}}\right) \times \mathord{\text{WeylIndex}}\left(n, \mathord{\text{\_}}\right) \mapsto \mathord{\text{letterPoly}}\left(\mathord{\text{O.signs}}, \mathord{\text{O.ord}}, 1, \mathord{\text{O.colsPlus}}, \mathord{\text{Pi.single}}\left(\mathord{\text{p.1}}, 1\right)\right) \cdot \mathord{\text{letterPoly}}\left(\mathord{\text{O.signs}}, \mathord{\text{O.ord}}, -1, \mathord{\text{O.colsMinus}}, \mathord{\text{Pi.single}}\left(\mathord{\text{p.2}}, 1\right)\right)\right)$.

$$
\mathord{\text{tensorPoly}} = \mathord{\text{Fintype.linearCombination}}\left(\mathbb{C}, p : \mathord{\text{WeylIndex}}\left(n, \mathord{\text{\_}}\right) \times \mathord{\text{WeylIndex}}\left(n, \mathord{\text{\_}}\right) \mapsto \mathord{\text{letterPoly}}\left(\mathord{\text{O.signs}}, \mathord{\text{O.ord}}, 1, \mathord{\text{O.colsPlus}}, \mathord{\text{Pi.single}}\left(\mathord{\text{p.1}}, 1\right)\right) \cdot \mathord{\text{letterPoly}}\left(\mathord{\text{O.signs}}, \mathord{\text{O.ord}}, -1, \mathord{\text{O.colsMinus}}, \mathord{\text{Pi.single}}\left(\mathord{\text{p.2}}, 1\right)\right)\right)
$$

**Lean declaration (line 119)**

```lean
def tensorPoly := Fintype.linearCombination ℂ fun p : WeylIndex n _ × WeylIndex n _ ↦
  letterPoly O.signs O.ord 1 O.colsPlus (Pi.single p.1 1) * letterPoly O.signs O.ord (-1)
  O.colsMinus (Pi.single p.2 1)
```

## `tensorPoly_vecMulVec`

**Lemma**

For any parameter $a$, $b$, $\mathord{\text{O.tensorPoly}}\left(\mathord{\text{vecMulVec}}\left(b, a\right).\mathord{\text{vec}}\right)$ equals $\mathord{\text{letterPoly}}\left(\mathord{\text{O.signs}}, \mathord{\text{O.ord}}, 1, \mathord{\text{\_}}, a\right) \cdot \mathord{\text{letterPoly}}\left(\mathord{\text{O.signs}}, \mathord{\text{O.ord}}, -1, \mathord{\text{\_}}, b\right)$.

$$
\begin{gathered}
\forall\, a, b, \\
\mathord{\text{O.tensorPoly}}\left(\mathord{\text{vecMulVec}}\left(b, a\right).\mathord{\text{vec}}\right) = \mathord{\text{letterPoly}}\left(\mathord{\text{O.signs}}, \mathord{\text{O.ord}}, 1, \mathord{\text{\_}}, a\right) \cdot \mathord{\text{letterPoly}}\left(\mathord{\text{O.signs}}, \mathord{\text{O.ord}}, -1, \mathord{\text{\_}}, b\right)
\end{gathered}
$$

**Lean declaration (line 124)**

```lean
@[simp] lemma tensorPoly_vecMulVec a b : O.tensorPoly (vecMulVec b a).vec =
  letterPoly O.signs O.ord 1 _ a * letterPoly O.signs O.ord (-1) _ b
```

## `harmonicPoly`

> The linear map ξ ↦ P_ξ: apply the matrix `mixedCartan`, read the result as a polynomial
> (`toPoly`), and substitute the Fock variables by `fockLetters`.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 131)**

```lean
def harmonicPoly := O.tensorPoly ∘ₗ ((mixedCartan ..).1.map (↑)).mulVecLin
```

## `a`

> The adelic character υ raised to the number r₋ of basis vectors of W with sign −1.

**Abbreviation**

define $a$ as $\mathord{\text{upsilonU1}}^{\mathord{\text{negCount}}\left(\mathord{\text{O.signs}}\right)}$ with values of type $\mathord{\text{AutChar}}\left(E\right)$.

$$
a = \mathord{\text{upsilonU1}}^{\mathord{\text{negCount}}\left(\mathord{\text{O.signs}}\right)}
$$

**Lean declaration (line 134)**

```lean
abbrev a : AutChar E := upsilonU1 ^ negCount O.signs
```

## `b`

> The adelic character μ·υ^{⌊n/2⌋}, for μ the character of the auxiliary pair and n the rank
> of V.

**Abbreviation**

define $b$ as $\mathord{\text{rankTwist}}\left(\mathord{\text{O.μ}}, n\right)$.

$$
b = \mathord{\text{rankTwist}}\left(\mathord{\text{O.μ}}, n\right)
$$

**Lean declaration (line 138)**

```lean
abbrev b := rankTwist O.μ n
```

## `pairThetaKernel`

> The theta kernel `pairThetaKer` of the pair (W, I_n) of the auxiliary pair O, with the
> characters `AuxPair.a` and `AuxPair.b`.

**Abbreviation**

define $\mathord{\text{pairThetaKernel}}$ as $\mathord{\text{pairThetaKer}}\left(\mathord{\text{O.W}}, \mathord{\text{stdSpace}}\left(E, n\right), \mathord{\text{O.a}}, \mathord{\text{O.b}}\right)$.

$$
\mathord{\text{pairThetaKernel}} = \mathord{\text{pairThetaKer}}\left(\mathord{\text{O.W}}, \mathord{\text{stdSpace}}\left(E, n\right), \mathord{\text{O.a}}, \mathord{\text{O.b}}\right)
$$

**Lean declaration (line 142)**

```lean
abbrev pairThetaKernel := pairThetaKer O.W (stdSpace E n) O.a O.b
```

## `auxDatum`

> The finite datum on Hom(W, I_n): the vector named from the vacuum by the function
> `AuxPair.resDetDatum` of reductions at the places of M and Q.

**Definition**

define $\mathord{\text{auxDatum}}$ as $\mathord{\text{delta}} \bmod \mathord{\text{vacuumDatum}}\left(\mathord{\text{O.W}}, \mathord{\text{stdSpace}}\,\ldots, \mathord{\text{O.levelModulus}}\left(2\right), \left(\mathord{\text{O.resDetDatum}}\left(i \mapsto \mathord{\cdot}.\mathord{\text{map}}\left(\mathord{\text{levelResidueAt}}\left(i\right)\right)\right)\right)\right)$.

$$
\mathord{\text{auxDatum}} = \mathord{\text{delta}} \bmod \mathord{\text{vacuumDatum}}\left(\mathord{\text{O.W}}, \mathord{\text{stdSpace}}\,\ldots, \mathord{\text{O.levelModulus}}\left(2\right), \left(\mathord{\text{O.resDetDatum}}\left(i \mapsto \mathord{\cdot}.\mathord{\text{map}}\left(\mathord{\text{levelResidueAt}}\left(i\right)\right)\right)\right)\right)
$$

**Lean declaration (line 146)**

```lean
def auxDatum := delta% vacuumDatum O.W (stdSpace ..) (O.levelModulus 2)
  (O.resDetDatum fun i ↦ ·.map (levelResidueAt i))
```

## `fockDatum`

> The datum v_{P_ξ} ⊗ Υ in 𝒮(Hom(W, V)): the Fock vector of the polynomial P_ξ =
> `AuxPair.harmonicPoly` ξ tensored with the finite datum `AuxPair.auxDatum`.

**Abbreviation**

Given parameter $\xi$, define $\mathord{\text{fockDatum}}\left(\xi\right)$ as $\mathord{\text{integrated}}\left(\mathord{\text{\_}}, \mathord{\text{O.harmonicPoly}}\left(\xi\right), \mathord{\text{O.auxDatum.1}}\right)$.

$$
\mathord{\text{fockDatum}}\left(\xi\right) = \mathord{\text{integrated}}\left(\mathord{\text{\_}}, \mathord{\text{O.harmonicPoly}}\left(\xi\right), \mathord{\text{O.auxDatum.1}}\right)
$$

**Lean declaration (line 151)**

```lean
@[simp] abbrev fockDatum ξ := integrated _ (O.harmonicPoly ξ) O.auxDatum.1
```

## `conjKernel`

> For g in U(W)(𝔸) and finite h in U(V), the linear form ξ ↦ conj θ(ω_{a,b}(g, h)(v_{P_ξ̄} ⊗
> Υ)), with ξ̄ the complex conjugate of ξ.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 155)**

```lean
def conjKernel g h := IsLinearMap.mk' (R := ℂ) (fun ξ ↦ conj
  (pairTheta _ _ O.a O.b (O.fockDatum (star ξ)) (g, 1, h))) (by constructor <;> simp [pairTheta])
```

## `θ`

> The linear map from forms Ξ on V to functions on U(W)(𝔸): θΞ(g) is the class sum, at the
> level of O, of h ↦ `AuxPair.conjKernel` g h (Ξ(h)).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 160)**

```lean
def θ : O.FormV →ₗ[ℂ] G E O.signs → ℂ := by use ⟨fun Ξ g ↦ stdClassSum O.levelGroup fun h ↦
  O.conjKernel g h (Ξ h), ?_⟩ <;> simp [apply_eq_evalForm, classSum, Finset.mul_sum, funext_iff]
```

## `heckePolyOnForms`

> The operator H_w(X) = ∑_{i≤n} (−X)^i q^{i(i−1)/2} T_{w,i} on the forms on V, with q the norm
> of w.

This declaration is shown in the original Lean. Unsupported term have.

**Lean declaration (line 167)**

```lean
def heckePolyOnForms (X : ℂ) : Module.End ℂ O.FormV :=
  (heckePolyOp (algFormRep ..) hw X).restrict fun _ h ↦ have := (heckeSplit_mem_levelSpace
    hw · (LevelPlaces.LevelForm.mem_sphericalAt ⟨_, h⟩ hS) levelOf_le_Kf h)
  by simp [heckePolyOp, heckePolyEval, sum_mem, Submodule.smul_mem, *]
```

## `heckePolyOnForms_eq_smul`

**Lemma**

For any parameter $y$, $p$, parameter of type $\mathord{\text{IsSphericalWith}}\left(\mathord{\text{rightRegular}}\,\ldots, \mathord{\text{hw}}, p, \mathord{\text{y.1.1}}\right)$ $h$, parameter $X$, $\mathord{\text{O.heckePolyOnForms}}\left(\mathord{\text{hw}}, \mathord{\text{hS}}, X, y\right)$ equals $p\left(X\right) \cdot y$.

$$
\begin{gathered}
\forall\, y, p,\; h : \mathord{\text{IsSphericalWith}}\left(\mathord{\text{rightRegular}}\,\ldots, \mathord{\text{hw}}, p, \mathord{\text{y.1.1}}\right),\; X, \\
\mathord{\text{O.heckePolyOnForms}}\left(\mathord{\text{hw}}, \mathord{\text{hS}}, X, y\right) = p\left(X\right) \cdot y
\end{gathered}
$$

**Lean declaration (line 173)**

```lean
lemma heckePolyOnForms_eq_smul {y p} (h : IsSphericalWith (rightRegular ..) hw p y.1.1) X :
  O.heckePolyOnForms hw hS X y = p X • y
```

## `rankDiff`

> The difference of ranks t = n − r = dim V − dim W (truncated at zero) of the auxiliary pair.

**Abbreviation**

Given parameter of type $\mathord{\text{AuxPair}}\left(E, r, n\right)$ $\mathord{\text{\_}}$, define $\mathord{\text{rankDiff}}\left(\mathord{\text{\_}}\right)$ as $\mathord{\text{card}}\left(n\right) - \mathord{\text{card}}\left(r\right)$.

$$
\mathord{\text{rankDiff}}\left(\mathord{\text{\_}}\right) = \mathord{\text{card}}\left(n\right) - \mathord{\text{card}}\left(r\right)
$$

**Lean declaration (line 178)**

```lean
abbrev rankDiff (_ : AuxPair E r n) := card n - card r
```

## `testValue`

> The complex number q^{1−n+r/2} υ(ϖ_w)^{r−2r₋}, with q the norm of w, ϖ_w the chosen
> uniformiser, r₋ the number of minus signs of W.

**Definition**

Given parameter $w$, define $\mathord{\text{testValue}}\left(w\right)$ as $\left(\mathord{\text{O.a.frobValue}}\left(r, w\right) \cdot \mathord{\text{w.q}}^{\mathord{\text{O.rankDiff}} - 1}\right)^{-1}$.

$$
\mathord{\text{testValue}}\left(w\right) = \left(\mathord{\text{O.a.frobValue}}\left(r, w\right) \cdot \mathord{\text{w.q}}^{\mathord{\text{O.rankDiff}} - 1}\right)^{-1}
$$

**Lean declaration (line 182)**

```lean
def testValue w := (O.a.frobValue r w * w.q ^ (O.rankDiff - 1))⁻¹
```

## `Lifts`

> At each split w with w, w̄ off the places, y is spherical with Hecke polynomial ∏_{l<n−r}(1
> − q^l νT) · H_{z(w)}(q^{n−r} νT/ν'), ν, ν' the `AutChar.frobValue` of a, b in ranks r, n.

**Definition**

Given parameter of type $\mathord{\text{O.FormV}}$ $y$, parameter of type $\mathord{\text{\_}} \to \mathord{\text{\_}}$ $z$, define $\mathord{\text{Lifts}}\left(y, z\right)$ as $\forall\, w,\;\mathord{\text{hw}} : \mathord{\text{\_}} \ne w,\quad w \notin \mathord{\text{O.places.conjClosure}} \Longrightarrow \mathord{\text{IsSphericalWith}}\left(\mathord{\text{rightRegular}}\,\ldots, \mathord{\text{hw}}, T \mapsto \mathord{\text{trivialHecke}}\left(\mathord{\text{w.q}}, \mathord{\text{O.rankDiff}}, \mathord{\text{O.a.frobValue}}\left(r, w\right) \cdot T\right) \cdot \mathord{\text{heckePolyEval}}\left(r, w, z\left(w\right), \frac{\mathord{\text{w.q}}^{\mathord{\text{O.rankDiff}}} \cdot \mathord{\text{O.a.frobValue}}\left(r, w\right)}{\mathord{\text{O.b.frobValue}}\left(n, w\right)} \cdot T\right), \mathord{\text{y.1.1}}\right)$.

$$
\mathord{\text{Lifts}}\left(y, z\right) = \forall\, w,\;\mathord{\text{hw}} : \mathord{\text{\_}} \ne w,\quad w \notin \mathord{\text{O.places.conjClosure}} \Longrightarrow \mathord{\text{IsSphericalWith}}\left(\mathord{\text{rightRegular}}\,\ldots, \mathord{\text{hw}}, T \mapsto \mathord{\text{trivialHecke}}\left(\mathord{\text{w.q}}, \mathord{\text{O.rankDiff}}, \mathord{\text{O.a.frobValue}}\left(r, w\right) \cdot T\right) \cdot \mathord{\text{heckePolyEval}}\left(r, w, z\left(w\right), \frac{\mathord{\text{w.q}}^{\mathord{\text{O.rankDiff}}} \cdot \mathord{\text{O.a.frobValue}}\left(r, w\right)}{\mathord{\text{O.b.frobValue}}\left(n, w\right)} \cdot T\right), \mathord{\text{y.1.1}}\right)
$$

**Lean declaration (line 186)**

```lean
def Lifts (y : O.FormV) (z : _ → _) := ∀ w (hw : _ ≠ w), w ∉ O.places.conjClosure →
  IsSphericalWith (rightRegular ..) hw (fun T ↦ trivialHecke w.q O.rankDiff (O.a.frobValue r w *
  T) * heckePolyEval r w (z w) (w.q ^ O.rankDiff * O.a.frobValue r w / O.b.frobValue n w * T)) y.1.1
```

## `LevelPlaces.chosenModulusSq`

> The modulus M², where M is the product of the primes of the family M of S.

**Abbreviation**

Given parameter of type $\mathord{\text{LevelPlaces}}\left(E\right)$ $S$, define $\mathord{\text{LevelPlaces.chosenModulusSq}}\left(S\right)$ as $\mathord{\text{S.levelModulus}}\left(2, \mathord{\text{false}}\right)$.

$$
\mathord{\text{LevelPlaces.chosenModulusSq}}\left(S\right) = \mathord{\text{S.levelModulus}}\left(2, \mathord{\text{false}}\right)
$$

**Lean declaration (line 199)**

```lean
abbrev LevelPlaces.chosenModulusSq (S : LevelPlaces E) := S.levelModulus 2 false
```

## `map_block_eq_blockGL`

**Lemma**

For any parameter $R$, parameter $f$, $\varepsilon$, parameter of type $\mathord{\text{Kf}}\left(E, N\right)$ $k$, parameter of type $\mathord{\text{Kf}}\left(E, m\right)$ $l$, assuming $R$ is a commutative ring, There exists parameter $h$ such that $\mathord{\text{Kf.map}}\left(\left(S := R\right), n, f, \left\langle \mathord{\text{U.block}}\left(\varepsilon, \left(k, l\right)\right), h \right\rangle\right)$ equals $\mathord{\text{reindexGL}}\left(\varepsilon, \mathord{\text{blockGL}}\left(\left(\mathord{\text{Kf.map}}\left(N, f, k\right), \mathord{\text{Kf.map}}\left(m, f, l\right)\right)\right)\right)$.

$$
\begin{gathered}
\forall\, R,\; \left[\mathord{\text{CommRing}}\left(R\right)\right],\; f, \varepsilon,\; k : \mathord{\text{Kf}}\left(E, N\right),\; l : \mathord{\text{Kf}}\left(E, m\right), \\
\exists\, h,\quad \mathord{\text{Kf.map}}\left(\left(S := R\right), n, f, \left\langle \mathord{\text{U.block}}\left(\varepsilon, \left(k, l\right)\right), h \right\rangle\right) = \mathord{\text{reindexGL}}\left(\varepsilon, \mathord{\text{blockGL}}\left(\left(\mathord{\text{Kf.map}}\left(N, f, k\right), \mathord{\text{Kf.map}}\left(m, f, l\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 201)**

```lean
lemma map_block_eq_blockGL {R} [CommRing R] f ε (k : Kf E N) (l : Kf E m) : ∃ h, Kf.map (S := R) n f
  ⟨U.block ε (k, l), h⟩ = reindexGL ε (blockGL (Kf.map N f k, Kf.map m f l))
```

## `levelModulus_ideal_le`

**Lemma**

$\mathord{\text{S.levelModulus}}\left(2\right).\mathord{\text{ideal}}$ is less than or equal to $\mathord{\text{S.chosenModulusSq.ideal}}$.

$$
\mathord{\text{S.levelModulus}}\left(2\right).\mathord{\text{ideal}} \le \mathord{\text{S.chosenModulusSq.ideal}}
$$

**Lean declaration (line 205)**

```lean
lemma levelModulus_ideal_le : (S.levelModulus 2).ideal ≤ S.chosenModulusSq.ideal
```

## `places_levelModulus_false`

**Lemma**

For any parameter $c$, assuming $c$ is nonzero, $\mathord{\text{S.levelModulus}}\left(c, \mathord{\text{false}}\right).\mathord{\text{places}}$ equals $\mathord{\text{Set.range}}\left(\mathord{\text{S.chosenPlace}}\right)$.

$$
\begin{gathered}
\forall\, c,\; \left[c\ne 0\right], \\
\mathord{\text{S.levelModulus}}\left(c, \mathord{\text{false}}\right).\mathord{\text{places}} = \mathord{\text{Set.range}}\left(\mathord{\text{S.chosenPlace}}\right)
\end{gathered}
$$

**Lean declaration (line 208)**

```lean
lemma places_levelModulus_false {c} [NeZero c] : (S.levelModulus c false).places =
  Set.range S.chosenPlace
```

## `reduceToR₀`

> The reduction homomorphism from the ring R₁ modulo M²Q to the ring R₀ modulo M².

**Abbreviation**

define $\mathord{\text{reduceToR₀}}$ as $\mathord{\text{factor}}\left(\mathord{\text{levelModulus\_ideal\_le}}\right)$ with values of type $\mathord{\text{S.levelModulus}}\left(2\right).\mathord{\text{ResRing}} \mathbin{\text{→+*}} \mathord{\text{S.chosenModulusSq.ResRing}}$.

$$
\mathord{\text{reduceToR₀}} = \mathord{\text{factor}}\left(\mathord{\text{levelModulus\_ideal\_le}}\right)
$$

**Lean declaration (line 213)**

```lean
abbrev reduceToR₀ : (S.levelModulus 2).ResRing →+* S.chosenModulusSq.ResRing :=
  factor levelModulus_ideal_le
```

## `liftMod_mem_supportedOn`

**Lemma**

For any parameter of type $\mathord{\text{GL}}\left(n, \mathord{\text{S.chosenModulusSq.ResRing}}\right)$ $B$, $\uparrow \mathord{\text{liftMod}}\left(B\right)$ belongs to $\mathord{\text{supportedOn}}\left(n, \mathord{\text{Set.range}}\left(\mathord{\text{S.chosenPlace}}\right)\right)$.

$$
\begin{gathered}
\forall\, B : \mathord{\text{GL}}\left(n, \mathord{\text{S.chosenModulusSq.ResRing}}\right), \\
\uparrow \mathord{\text{liftMod}}\left(B\right) \in \mathord{\text{supportedOn}}\left(n, \mathord{\text{Set.range}}\left(\mathord{\text{S.chosenPlace}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 216)**

```lean
lemma liftMod_mem_supportedOn (B : GL n S.chosenModulusSq.ResRing) : ↑(liftMod B) ∈ supportedOn n
  (Set.range S.chosenPlace)
```

## `atPlace_twistPlace_eq_one`

**Lemma**

For any parameter $k$, parameter $i$, assuming $k$ belongs to $\mathord{\text{supportedOn}}\left(n, \mathord{\text{Set.range}}\left(\mathord{\text{S.chosenPlace}}\right)\right)$ (denoted by $h$), $\mathord{\text{k.atPlace}}\left(\mathord{\text{S.twistPlace}}\left(i\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, k,\; h : k \in \mathord{\text{supportedOn}}\left(n, \mathord{\text{Set.range}}\left(\mathord{\text{S.chosenPlace}}\right)\right),\; i, \\
\mathord{\text{k.atPlace}}\left(\mathord{\text{S.twistPlace}}\left(i\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 224)**

```lean
lemma atPlace_twistPlace_eq_one {k} (h : k ∈ supportedOn n (Set.range S.chosenPlace)) i :
  k.atPlace (S.twistPlace i) = 1
```

## `DividedSplitting`

> A splitting N ⊕ m ≃ n carrying z to `O.incl`, embeddings of r and of a in N, and
> `HasColumnsBelow` for k⁺ on N and k⁻ on m.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 229)**

```lean
structure DividedSplitting (z : r ↪ m) extends ε : N ⊕ m ≃ n where
  ε_ι i : ε (inr (z i)) = O.incl i
  (fixedEmb : r ↪ N) (dividedEmb : a ↪ N) low : HasColumnsBelow n N O.colsPlus ∧
    HasColumnsBelow n m O.colsMinus
```

## `AuxPair.genIdele`

> The chosen integral idele generating the product M of the places `O.chosenPlace`, equal to 1 at
> the places not dividing M.

**Definition**

define $\mathord{\text{AuxPair.genIdele}}$ as $\mathord{\text{O.levelModulus}}\left(1, \mathord{\text{false}}\right).\mathord{\text{generator}}$.

$$
\mathord{\text{AuxPair.genIdele}} = \mathord{\text{O.levelModulus}}\left(1, \mathord{\text{false}}\right).\mathord{\text{generator}}
$$

**Lean declaration (line 236)**

```lean
def AuxPair.genIdele := (O.levelModulus 1 false).generator
```

## `AuxPair.genIntAdele`

> For an auxiliary pair O, the idele `AuxPair.genIdele` generating the modulus M, regarded as an
> element of the ring Ô of integral finite adeles of E.

**Abbreviation**

define $\mathord{\text{AuxPair.genIntAdele}}$ as $\left\langle \mathord{\text{O.genIdele}}, \mathord{\text{generator\_spec}}\left(\mathord{\text{\_}}\right).1 \right\rangle$ with values of type $\mathord{\text{Ô}}\left(E\right)$.

$$
\mathord{\text{AuxPair.genIntAdele}} = \left\langle \mathord{\text{O.genIdele}}, \mathord{\text{generator\_spec}}\left(\mathord{\text{\_}}\right).1 \right\rangle
$$

**Lean declaration (line 240)**

```lean
abbrev AuxPair.genIntAdele : Ô E := ⟨O.genIdele, (generator_spec _).1⟩
```

## `genIdele_apply_of_notMem`

**Lemma**

For any parameter $w$, if $w$ does not belong to $\mathord{\text{Set.range}}\left(\mathord{\text{O.chosenPlace}}\right)$, then $\mathord{\text{O.genIdele.1}}\left(w\right)$ equals $1$.

$$
\begin{gathered}
\forall\, w, \\
w \notin \mathord{\text{Set.range}}\left(\mathord{\text{O.chosenPlace}}\right)\;\Longrightarrow \\
\mathord{\text{O.genIdele.1}}\left(w\right) = 1
\end{gathered}
$$

**Lean declaration (line 244)**

```lean
lemma genIdele_apply_of_notMem {w} : w ∉ Set.range O.chosenPlace →
  O.genIdele.1 w = 1
```

## `reduction_levelModulus_eq_zero_iff`

**Lemma**

For any parameter $c$, $x$, $\mathord{\text{O.levelModulus}}\left(c, \mathord{\text{false}}\right).\mathord{\text{reduction}}\left(x\right)$ equals $0$ if and only if $\mathord{\text{O.genIdele}}^{-1}.1^{c} \cdot x$ belongs to $\mathord{\text{Ô}}\left(E\right)$.

$$
\begin{gathered}
\forall\, c, x, \\
\mathord{\text{O.levelModulus}}\left(c, \mathord{\text{false}}\right).\mathord{\text{reduction}}\left(x\right) = 0 \iff \mathord{\text{O.genIdele}}^{-1}.1^{c} \cdot x \in \mathord{\text{Ô}}\left(E\right)
\end{gathered}
$$

**Lean declaration (line 247)**

```lean
lemma reduction_levelModulus_eq_zero_iff {c x} : (O.levelModulus c false).reduction x = 0 ↔
  O.genIdele⁻¹.1 ^ c * x ∈ Ô E
```

## `genResidue`

> The image in the residue ring R₀ = O_E/M² of the idele `AuxPair.genIdele` generating M; it
> depends on O only, not on V.

**Abbreviation**

Given parameter of type $\mathord{\text{DividedSplitting}}\left(N, m, a, O, z\right)$ $\mathord{\text{\_}}$, define $\mathord{\text{genResidue}}\left(\mathord{\text{\_}}\right)$ as $\mathord{\text{O.chosenModulusSq.reduction}}\left(\mathord{\text{O.genIntAdele}}\right)$.

$$
\mathord{\text{genResidue}}\left(\mathord{\text{\_}}\right) = \mathord{\text{O.chosenModulusSq.reduction}}\left(\mathord{\text{O.genIntAdele}}\right)
$$

**Lean declaration (line 256)**

```lean
abbrev genResidue (_ : DividedSplitting N m a O z) := O.chosenModulusSq.reduction O.genIntAdele
```

## `genResidue_smul_eq_iff`

**Lemma**

For any parameter $k$, $c$, parameter of type $\mathord{\text{Matrix}}\left(k, c, \mathord{\text{O.levelModulus}}\left(2\right).\mathord{\text{ResRing}}\right)$ $S$, parameter $u$, $\mathord{\text{V.genResidue}} \cdot \mathord{\text{S.map}}\left(\mathord{\text{reduceToR₀}}\right)$ equals $\mathord{\text{V.genResidue}} \cdot \mathord{\text{inclMatrix}}\left(\mathord{\text{\_}}, u\right)$ if and only if (For any parameter $i$, $\mathord{\text{S.map}}\left(\mathord{\text{levelResidueAt}}\left(\mathord{\text{inl}}\left(i\right)\right)\right)$ equals $\mathord{\text{inclMatrix}}\left(\mathord{\text{\_}}, u\right)$).

$$
\begin{gathered}
\forall\, k, c,\; S : \mathord{\text{Matrix}}\left(k, c, \mathord{\text{O.levelModulus}}\left(2\right).\mathord{\text{ResRing}}\right),\; u, \\
\mathord{\text{V.genResidue}} \cdot \mathord{\text{S.map}}\left(\mathord{\text{reduceToR₀}}\right) = \mathord{\text{V.genResidue}} \cdot \mathord{\text{inclMatrix}}\left(\mathord{\text{\_}}, u\right) \iff \left(\forall\, i,\quad \mathord{\text{S.map}}\left(\mathord{\text{levelResidueAt}}\left(\mathord{\text{inl}}\left(i\right)\right)\right) = \mathord{\text{inclMatrix}}\left(\mathord{\text{\_}}, u\right)\right)
\end{gathered}
$$

**Lean declaration (line 258)**

```lean
lemma genResidue_smul_eq_iff {k c} (S : Matrix k c (O.levelModulus 2).ResRing) u :
    V.genResidue • S.map reduceToR₀ = V.genResidue • inclMatrix _ u ↔ ∀ i,
  S.map (levelResidueAt (inl i)) = inclMatrix _ u
```

## `stackedDet`

> The determinant of the columns j of the complex matrix η stacked over the n′×n variable
> matrix at τ.

**Definition**

define $\mathord{\text{stackedDet}}$ as $\mathord{\text{η.map}}\left(C\right).\mathord{\text{fromRows}}\left(\mathord{\text{of}}\left(a, b \mapsto X\left(\left(\tau, a, b\right)\right)\right)\right).\mathord{\text{submatrix}}\left(\mathord{\text{id}}, j\right).\mathord{\text{det}}$.

$$
\mathord{\text{stackedDet}} = \mathord{\text{η.map}}\left(C\right).\mathord{\text{fromRows}}\left(\mathord{\text{of}}\left(a, b \mapsto X\left(\left(\tau, a, b\right)\right)\right)\right).\mathord{\text{submatrix}}\left(\mathord{\text{id}}, j\right).\mathord{\text{det}}
$$

**Lean declaration (line 277)**

```lean
def stackedDet := (((η.map C).fromRows (of fun a b ↦ X (τ, a, b))).submatrix id j).det
```

## `unitModulus`

> The modulus of E whose ideal is the whole ring of integers.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 280)**

```lean
abbrev unitModulus : Modulus E := ⟨⊤, top_ne_bot, (by simp [·.2.1])⟩
```

## `carrierForm`

> The carrier: the theta lift of the constant 1 from U(I_m⁻) to the unitary group of signature
> (2m, m), characters υ^m and 1, modulus 1, polynomial ∏_τ det(y⁻_τ)^{2m}.

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 289)**

```lean
def carrierForm := Space.lift (pairThetaKer (stdSpace ..).neg (signedSpace E (1 ⊕ᵥ -1 :
  Fin (2 * m) ⊕ Fin m → _)) (upsilonU1 ^ m) 1)
  (modDatum _ _ (unitModulus E) 1 (polyVector _ (∏ τ, letterMinor τ .inr id ^ (2 * m)))) fun _ ↦ 1
```

## `carrierXi`

> The function Ξ°(h) on U(I_{n′})(𝔸_f): the class sum over U(I_m), level K₀, of the theta
> kernel with characters c, 1, constant datum and polynomial 1.

**Definition**

Given parameter $c$, $h$, define $\mathord{\text{carrierXi}}\left(c, h\right)$ as $\mathord{\text{stdClassSum}}\left(\mathord{\text{Kf}}\left(E, \mathord{\text{Fin}}\left(m\right)\right), \left(\mathord{\text{modKernelI}}\left(\left(n' := n'\right), \mathord{\text{stdSpace}}\,\ldots, c, 1, \mathord{\text{unitModulus}}\left(E\right), 1, 1, \left\langle 1, \mathord{\cdot} \right\rangle, h\right)\right)\right)$.

$$
\mathord{\text{carrierXi}}\left(c, h\right) = \mathord{\text{stdClassSum}}\left(\mathord{\text{Kf}}\left(E, \mathord{\text{Fin}}\left(m\right)\right), \left(\mathord{\text{modKernelI}}\left(\left(n' := n'\right), \mathord{\text{stdSpace}}\,\ldots, c, 1, \mathord{\text{unitModulus}}\left(E\right), 1, 1, \left\langle 1, \mathord{\cdot} \right\rangle, h\right)\right)\right)
$$

**Lean declaration (line 297)**

```lean
def carrierXi c h :=
  stdClassSum (Kf E (Fin m)) (modKernelI (n' := n') (stdSpace ..) c 1 (unitModulus E) 1 1 ⟨1, ·⟩ h)
```

## `exists_det_fromCols`

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 304)**

```lean
lemma exists_det_fromCols (e : L ≃ a ⊕ N) Z : ∃ (Y : Matrix a L ℂ) (γ : ℂ), (∀ X, ((fromCols X
  Z).submatrix id e).det = γ * (Y * X)ᵀ.det) ∧ ‖γ‖ ^ 2 * ‖(Y * Yᴴ).det‖ ≤ ‖(Zᴴ * Z).det‖ :=
  (isValuationPair_top.exists_mul_clear_cols Zᴴ (.trans .inr e.symm.toEmbedding)).elim fun V _ ↦ by
  let U := V.1.submatrix id e.symm
  have G W X := ((U.toCols₁.fromCols W).submatrix id e)ᴴ.det_mul ((fromCols X Z).submatrix id e)
  simp [↓det_conjTranspose, ← submatrix_mul, ↓det_transpose, mul_comm,
    (conjTranspose_injective (by aesop) : U.toCols₁ᴴ * Z = 0)] at *
  have H X := by simpa [← eq_div_iff, U, mul_div_right_comm] using (G U.toCols₂ X).symm
  exact ⟨_, _, H, by cases (by simpa [H, ← mul_assoc, U] using congr(‖$(G Z U.toCols₁)‖)) <;>
    simp [*, field]⟩
```

## `twoSidedSubst`

> The substitution x_τ ↦ c_τᵀ x_τ g_τᵀ on complex polynomials in the entries of N×L matrices
> x_τ.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 317)**

```lean
abbrev twoSidedSubst := aeval (R := ℂ) fun (τ, a, b) ↦ ∑ i, ∑ j,
  (c τ i a * g τ b j) • @X ℂ _ _ (τ, i, j)
```

## `inFirstCols`

> Rewrites a polynomial in matrix entries x_{τ,i,c} as a polynomial in the first p columns,
> with coefficients polynomials in the entries of the columns indexed by L.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 322)**

```lean
def inFirstCols := aeval (R := ℂ) fun (τ, a, b) ↦ (Sum.elim (X ⟨⟨τ, a⟩, @Fin.val p ·⟩)
  (C <| @X ℂ (Φ × N × L) _ ⟨τ, a, ·⟩) b : MatrixPoly (Σ _, N) _)
```

## `stackedDetProd`

> The product over τ and k of the determinants of M_{τk} stacked over the variable matrix x_τ
> (`stackedDet`), columns ordered by e.

**Definition**

define $\mathord{\text{stackedDetProd}}$ as $\prod_{\tau} \prod_{k} \mathord{\text{stackedDet}}\left(\tau, M\left(\tau, k\right), e\right)$.

$$
\mathord{\text{stackedDetProd}} = \prod_{\tau} \prod_{k} \mathord{\text{stackedDet}}\left(\tau, M\left(\tau, k\right), e\right)
$$

**Lean declaration (line 327)**

```lean
def stackedDetProd := ∏ τ, ∏ k, stackedDet τ (M τ k) e
```

## `twoSidedSubst_stackedDetProd`

> The substitution x_τ ↦ c_τᵀ x_τ g_τᵀ sends the product over τ, k of the determinants of
> M_{τk} g_τᵀ stacked over x_τ to ∏_τ (det c_τ · det g_τ)^{#ι(τ)} times the same product for
> the matrices M_{τk}.

**Lemma**

$\mathord{\text{twoSidedSubst}}\left(c, g, \mathord{\text{stackedDetProd}}\left(e, \tau, k \mapsto M\left(\tau, k\right) \cdot g\left(\tau, \mathord{\text{ᵀ}}\right)\right)\right)$ equals $\left(\prod_{\tau} \left(c\left(\tau\right).\mathord{\text{det}} \cdot g\left(\tau\right).\mathord{\text{det}}\right)^{\mathord{\text{card}}\left(\iota\left(\tau\right)\right)}\right) \cdot \mathord{\text{stackedDetProd}}\left(e, M\right)$.

$$
\mathord{\text{twoSidedSubst}}\left(c, g, \mathord{\text{stackedDetProd}}\left(e, \tau, k \mapsto M\left(\tau, k\right) \cdot g\left(\tau, \mathord{\text{ᵀ}}\right)\right)\right) = \left(\prod_{\tau} \left(c\left(\tau\right).\mathord{\text{det}} \cdot g\left(\tau\right).\mathord{\text{det}}\right)^{\mathord{\text{card}}\left(\iota\left(\tau\right)\right)}\right) \cdot \mathord{\text{stackedDetProd}}\left(e, M\right)
$$

**Lean declaration (line 332)**

```lean
lemma twoSidedSubst_stackedDetProd : twoSidedSubst c g (stackedDetProd e fun τ k ↦ M τ k * (g τ)ᵀ) =
    (∏ τ, ((c τ).det * (g τ).det) ^ card (ι τ)) • stackedDetProd e M
```

## `firstColsCoord`

> The l-th coordinate of F in the first p columns: the Fock pairing of inFirstCols F with the
> basis polynomial l of weight κ, divided by the hook number; a polynomial in the remaining
> variables.

**Definition**

Given parameter $\kappa$, $F$, $l$, define $\mathord{\text{firstColsCoord}}\left(\kappa, F, l\right)$ as $\left(\mathord{\text{hookNumber}}\left(\kappa, \mathord{\text{rankAt}}\left(N\right)\right) : \mathbb{C}\right)^{-1} \cdot \mathord{\text{fockPairing}}\left(\mathord{\text{\_}}, \mathord{@}\mathord{\text{inFirstCols}}\left(\Phi, L, N, p, F\right), \mathord{\text{nablaBasis}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \kappa, l\right)\right)$.

$$
\mathord{\text{firstColsCoord}}\left(\kappa, F, l\right) = \left(\mathord{\text{hookNumber}}\left(\kappa, \mathord{\text{rankAt}}\left(N\right)\right) : \mathbb{C}\right)^{-1} \cdot \mathord{\text{fockPairing}}\left(\mathord{\text{\_}}, \mathord{@}\mathord{\text{inFirstCols}}\left(\Phi, L, N, p, F\right), \mathord{\text{nablaBasis}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \kappa, l\right)\right)
$$

**Lean declaration (line 342)**

```lean
def firstColsCoord κ F l :=
  (hookNumber κ (rankAt N) : ℂ)⁻¹ • fockPairing _ (@inFirstCols Φ L N p F) (nablaBasis _ _ κ l)
```

## `twoSidedSubst_firstColsCoord`

**Lemma**

For any parameter $F$, $F'$, complex number $s$, parameter $\kappa$, $l$, assuming $\mathord{\text{twoSidedSubst}}\left(c, \left(\mathord{\text{fromBlocks}}\left(1, 0, 0\right) \mathbin{<\!|} g\left(\mathord{\cdot}\right)\right), F'\right)$ equals $s \cdot F$ (denoted by $H$), $\mathord{\text{twoSidedSubst}}\left(c, g, \sum_{l'} \mathord{\text{schur}}\left(\kappa, c, l, l'\right) \cdot \mathord{\text{firstColsCoord}}\left(\kappa, F', l'\right)\right)$ equals $s \cdot \mathord{\text{firstColsCoord}}\left(\left(p := p\right), \kappa, F, l\right)$.

$$
\begin{gathered}
\forall\, F, F',\; s\in \mathbb{C},\; H : \mathord{\text{twoSidedSubst}}\left(c, \left(\mathord{\text{fromBlocks}}\left(1, 0, 0\right) \mathbin{<\!|} g\left(\mathord{\cdot}\right)\right), F'\right) = s \cdot F,\; \kappa, l, \\
\mathord{\text{twoSidedSubst}}\left(c, g, \sum_{l'} \mathord{\text{schur}}\left(\kappa, c, l, l'\right) \cdot \mathord{\text{firstColsCoord}}\left(\kappa, F', l'\right)\right) = s \cdot \mathord{\text{firstColsCoord}}\left(\left(p := p\right), \kappa, F, l\right)
\end{gathered}
$$

**Lean declaration (line 345)**

```lean
lemma twoSidedSubst_firstColsCoord {F F'} {s : ℂ} (H : twoSidedSubst c (fromBlocks 1 0 0 <|
  g ·) F' = s • F) κ l : twoSidedSubst c g (∑ l', schur κ c l l' • firstColsCoord κ F' l') =
  s • firstColsCoord (p := p) κ F l
```

## Lean context

```lean
noncomputable section

open Matrix NumberField ComplexConjugate Fintype Subgroup Space WeilData Sum MatMul

section

variable {E r n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype r] [Fintype n] (S :
  LevelPlaces E) (u : r ↪ n)

attribute [local irreducible] IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers

end

variable (E r n : Type) [Field E] [CMType E] [Fintype r] [Fintype n] (S : LevelPlaces E) (u : r ↪ n)
  [WeilData E]

namespace AuxPair

attribute [instance] hasWeight

variable {E r n} (O : AuxPair E r n)

omit [WeilData E] in

variable {w : FinPlace E} (hw : _ ≠ w) (hS : w ∉ O.places.conjClosure)

omit [WeilData E] in

end AuxPair

open Ideal Modulus Set Gf LevelPlaces Quotient MvPolynomial Finset

section

variable {E r n N m a : Type} [Field E] [NumberField E] [IsCMField E] [Fintype r] [Fintype n]
  [Fintype N] [Fintype m] {S : LevelPlaces E}

end

variable {E r n : Type} (N m a : Type) [Field E] [CMType E] [Fintype r] [Fintype n] [Fintype N]
  [Fintype m] {S : LevelPlaces E} (O : AuxPair E r n)

variable {N} {m} {a} {O} {z : r ↪ m} (V : DividedSplitting N m a O z)

namespace DividedSplitting

end DividedSplitting

section

variable {Φ l n n' : Type} [Fintype l] [Fintype n'] (τ : Φ) (η : Matrix l n ℂ) (j : l ⊕ n' → n)
  (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E]

end

variable {Φ l n n' : Type} [Fintype l] [Fintype n'] (τ : Φ) (j : l ⊕ n' → n) (E : Type) [Field E]
  [CMType E] [WeilData E] (m : ℕ)

variable {E}

variable {Φ a L N : Type} [Fintype a] [Fintype N] [Fintype L] (e : a ⊕ N ≃ L) {p : ℕ} [Fintype Φ]
  {ι : Φ → Type} [∀ τ, Fintype (ι τ)] (M : ∀ τ, ι τ → _) (c : Φ → Matrix N N ℂ)
  (g : Φ → Matrix L L ℂ)
```
