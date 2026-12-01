# Mathematical notes on `AdaptedHom.lean`

Source file `src/Lib/SiegelWeil/SingularForms/AdaptedHom.lean`

Declarations identified: 22.
Declarations shown in the original Lean: 7.

See the Lean context at the end for file-level parameters and notation.

> Known result: Witt's extension theorem for hermitian forms, unimodular lattices, and the Iwasawa
> decomposition. Over fields the result is proved in full, by quasi-reflections. Over the integral
> finite adeles it is proved by a polar decomposition, for primitive frames of the identity form over
> a CM field containing the roots of unity of order 5040. Source: U. A. First, Witt's extension
> theorem for quadratic spaces over semiperfect rings, J. Pure Appl. Algebra 219 (2015), Cor. 4.9,
> 4.11 (fields: Dieudonné, La géométrie des groupes classiques, 1955; lattices: Jacobowitz, Amer. J.
> Math. 84 (1962)).
> 
> Part of: Singular forms are governed by their coefficients at unimodular indices (known result; see
> Lib.SiegelWeil.SingularForms.SingularForms).
> 
> This file: Adelic Iwasawa decomposition for unitary parabolics; centre of radical and Fourier
> coefficients. Fourier coefficients of automorphic functions along centre of a radical: basic laws,
> inversion. Radical of a line stabiliser: modulus on hermitian matrices, cocompact rational points.
> Adapted splittings pass to Hom spaces; slices there written in Kronecker frames.

## `radicalCentre`

> For an adelic p×p matrix M, the element 1 + k(M − M*)k*ε of the centre of the unipotent
> radical of the stabiliser of the isotropic frame k.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 30)**

```lean
def radicalCentre := AddChar.mk (H.radicalElt 0 <| -toAdele (j * 2 : E) • ·)
  (ext_mat (by simp [radicalElt])) (by simp [radicalElt_mul])
```

## `mat_radicalCentre`

**Lemma**

For any parameter $M$, $\mathord{\text{H.radicalCentre}}\left(M\right).\mathord{\text{mat}}$ equals $1 + \mathord{\text{H.kAdelic}} \cdot \left(M - \mathord{\text{Mᴴ}}\right) \cdot \mathord{\text{H.lCoord}}$.

$$
\begin{gathered}
\forall\, M, \\
\mathord{\text{H.radicalCentre}}\left(M\right).\mathord{\text{mat}} = 1 + \mathord{\text{H.kAdelic}} \cdot \left(M - \mathord{\text{Mᴴ}}\right) \cdot \mathord{\text{H.lCoord}}
\end{gathered}
$$

**Lean declaration (line 33)**

```lean
@[simp] lemma mat_radicalCentre M : (H.radicalCentre M).mat = 1 + H.kAdelic * (M - Mᴴ) *
  H.lCoord
```

## `mul_radicalCentre`

**Lemma**

For any parameter $g$, $c$, parameter of type $\mathord{\text{H.ActsOnFrame}}\left(g, c\right)$ $h$, parameter $M$, $g \cdot \mathord{\text{H.radicalCentre}}\left(M\right)$ equals $\mathord{\text{H.radicalCentre}}\left(c \cdot M \cdot \mathord{\text{cᴴ}}\right) \cdot g$.

$$
\begin{gathered}
\forall\, g, c,\; h : \mathord{\text{H.ActsOnFrame}}\left(g, c\right),\; M, \\
g \cdot \mathord{\text{H.radicalCentre}}\left(M\right) = \mathord{\text{H.radicalCentre}}\left(c \cdot M \cdot \mathord{\text{cᴴ}}\right) \cdot g
\end{gathered}
$$

**Lean declaration (line 36)**

```lean
lemma mul_radicalCentre {g c} (h : H.ActsOnFrame g c) M : g * H.radicalCentre M = H.radicalCentre
  (c * M * cᴴ) * g
```

## `radicalCentre_mem`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 40)**

```lean
@[simp] lemma radicalCentre_mem : ∀ M ∈ ratMatrices .., H.radicalCentre M ∈ W.Γ
  | _, ⟨a, rfl⟩ => by simpa using! H.radicalElt_mem_Gamma 0 ⟨-(j * 2 : E) • a, by aesop⟩
```

## `continuous_radicalCentre`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{H.radicalCentre}}\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{H.radicalCentre}}\right)
$$

**Lean declaration (line 43)**

```lean
@[fun_prop] lemma continuous_radicalCentre :
  Continuous H.radicalCentre
```

## `centreCoeff`

> The Fourier coefficient at T of a function D at g: the mean of ψ(tr TM)·D(z(M)g) over adelic
> matrices M modulo rational ones, z = `Space.Splitting.radicalCentre`.

**Definition**

Given parameter of type $\mathord{\text{Matrix}}\,\ldots$ $T$, parameter of type $\mathord{\text{\_}} \to \mathbb{C}$ $D$, parameter $g$, define $\mathord{\text{centreCoeff}}\left(T, D, g\right)$ as $\mathord{\text{quotMean}}\left(\mathord{\text{ratMatrices}}\,\ldots, M \mapsto \mathord{\text{stdAddChar}}\left(E, \left(\mathord{\text{T.map}}\left(\mathord{\text{toAdele}}\right) \cdot M\right).\mathord{\text{trace}}\right) \cdot D\left(\mathord{\text{H.radicalCentre}}\left(M\right) \cdot g\right)\right)$.

$$
\mathord{\text{centreCoeff}}\left(T, D, g\right) = \mathord{\text{quotMean}}\left(\mathord{\text{ratMatrices}}\,\ldots, M \mapsto \mathord{\text{stdAddChar}}\left(E, \left(\mathord{\text{T.map}}\left(\mathord{\text{toAdele}}\right) \cdot M\right).\mathord{\text{trace}}\right) \cdot D\left(\mathord{\text{H.radicalCentre}}\left(M\right) \cdot g\right)\right)
$$

**Lean declaration (line 48)**

```lean
def centreCoeff (T : Matrix ..) (D : _ → ℂ) g := quotMean (ratMatrices ..) fun M ↦
  stdAddChar E (T.map toAdele * M).trace * D (H.radicalCentre M * g)
```

## `iwasawa_of_witt`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 52)**

```lean
lemma iwasawa_of_witt {wt : p → ℕ} {S} [CommRing S] [StarRing S] {A : Matrix n n S} {P : Set _} {C :
  Set (U A)} (f : _ →+* S) u (hP : ∀ {X : Matrix n p S}, HasLeftInv X → ∃ b ∈ parabolic (R := S) wt,
  P (X * b.1)) (hW : ∀ {X Y}, P X → P Y → Xᴴ * A * X = 0 → Yᴴ * A * Y = 0 → ∃ κ ∈ C, κ.1.1 * X =
  Y) (hA : H.lCoord.map f = (H.kAdelic.map f)ᴴ * A := by simp [← ext_iff, lCoord, stdForm,
  signMatrix]) : ∃ κ ∈ C, ∃ b ∈ parabolic wt, (u * κ).1.1 * H.kAdelic.map f =
  H.kAdelic.map f * b.1 := by choose b _ p using (fun g : U A ↦ @hP (g⁻¹.1.1 * H.kAdelic.map f)
  ⟨H.kCoord.map f * g.1.1, by simp [← Matrix.map_mul]⟩); refine ((hW (p 1) (p
  u) ?_ ?_).imp fun κ ⟨c, e⟩ ↦ ⟨c, b u * (b 1)⁻¹, by bound, by simpa using! congr(u.1.1 * $e * (b
  1).2)⟩) <;> rw [gram_mul, U.gram_invariant, ← hA, ← Matrix.map_mul] <;> simp
```

## `iwasawa`

> Iwasawa decomposition: for g in G(W) there are κ in K_∞K₀ and b in GL_p(𝔸), block upper
> triangular for the ordering wt, with gκk = kb for the isotropic frame k, and gκ a unipotent
> element times the Levi element of (b, u) for some u.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 65)**

```lean
lemma iwasawa g (wt : p → ℕ := 0) : ∃ κ ∈ maxCompact E s, ∃ b, b.1.BlockTriangular wt ∧
    H.ActsOnFrame (g * κ) b.1 ∧ ∃ c z u, g * κ = H.radicalElt c z * H.levi (b, u) := by
  choose a _ b _ _ using fun w ↦ H.iwasawa_of_witt (evalInf w) (g.1 w) (exists_orthonormal_mul wt)
    fun {A B} (_ : Aᴴ * A = 1) _ _
    _ ↦ let F (x : Matrix n p ℂ) := x.fromCols (signMatrix s * x); by refine ((witt ⟨.I, ?_⟩ ?_
      IsHermInvolution.isUnit ⟨(F A)ᴴ, ?_⟩ ⟨(F B)ᴴ, ?_⟩ ?_).elim fun (g : USign s) (e : _ * F A =
      F B) ↦ (exists_polar g).elim fun κ ⟨z, p@⟨(_ : _ = _), _⟩, _⟩ ↦ have := congr($g.prop * F A)
      ⟨κ, κ.2, mul_right_injective_of_inv _ _ ((p.add .one).isUnit.unit * κ⁻¹).4 ?_⟩) <;> simp_all
             [F, fromCols_ext_iff, ← (signMatrix s).mul_assoc (signMatrix s), @eq_comm _ _ B,
      ← maxCompactU.coe_inv, add_comm]
  refine (H.iwasawa_of_witt (.snd ..) g.2 (isValuationPair_Ohat.exists_isPrimitiveMatrix_mul · wt)
    (fun _ _ ↦ witt_Ô · ·
    (by aesop))).elim fun c ⟨_, d, _, _⟩ ↦ ⟨(a, c), by tauto, mkAdelicGL (b, d), by aesop_cat, ?e,
    (H.exists_eq_radicalElt_mul_levi ?e).imp (by simp [↓Units.val_inj]; tauto)⟩
  apply matrix_ext_𝔸 <;> simpa only [Matrix.map_mul]
```

## `_root_.IsAutFunction`

> D is a continuous function on the adelic unitary group of W that is left invariant under the
> rational points.

**Definition of the proposition**

$\mathord{\text{Continuous}}\left(D\right)$ holds and $\mathord{\text{W.Γ.FixesLeft}}\left(D\right)$ holds.

$$
\mathord{\text{Continuous}}\left(D\right) \land \mathord{\text{W.Γ.FixesLeft}}\left(D\right)
$$

**Lean declaration (line 86)**

```lean
def _root_.IsAutFunction := Continuous D ∧ W.Γ.FixesLeft D
```

## `isContPeriodic_radicalCentre`

**Lemma**

For any parameter $g$, $\mathord{\text{IsContPeriodic}}\left(\mathord{\text{ratMatrices}}\,\ldots, \left(D \mathbin{<\!|} \mathord{\text{H.radicalCentre}}\left(\mathord{\cdot}\right) \cdot g\right)\right)$ holds.

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{IsContPeriodic}}\left(\mathord{\text{ratMatrices}}\,\ldots, \left(D \mathbin{<\!|} \mathord{\text{H.radicalCentre}}\left(\mathord{\cdot}\right) \cdot g\right)\right)
\end{gathered}
$$

**Lean declaration (line 93)**

```lean
lemma isContPeriodic_radicalCentre g : IsContPeriodic (ratMatrices ..) (D <|
  H.radicalCentre · * g)
```

## `continuous_centreCoeff`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{H.centreCoeff}}\left(T, D\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{H.centreCoeff}}\left(T, D\right)\right)
$$

**Lean declaration (line 98)**

```lean
@[fun_prop] lemma continuous_centreCoeff : Continuous (H.centreCoeff T D)
```

## `centreCoeff_radicalCentre_mul`

**Lemma**

For any parameter $M$, $g$, $\mathord{\text{stdAddChar}}\left(E, \left(\mathord{\text{T.map}}\left(\mathord{\text{toAdele}}\right) \cdot M\right).\mathord{\text{trace}}\right) \cdot \mathord{\text{H.centreCoeff}}\left(T, D, \mathord{\text{H.radicalCentre}}\left(M\right) \cdot g\right)$ equals $\mathord{\text{H.centreCoeff}}\left(T, D, g\right)$.

$$
\begin{gathered}
\forall\, M, g, \\
\mathord{\text{stdAddChar}}\left(E, \left(\mathord{\text{T.map}}\left(\mathord{\text{toAdele}}\right) \cdot M\right).\mathord{\text{trace}}\right) \cdot \mathord{\text{H.centreCoeff}}\left(T, D, \mathord{\text{H.radicalCentre}}\left(M\right) \cdot g\right) = \mathord{\text{H.centreCoeff}}\left(T, D, g\right)
\end{gathered}
$$

**Lean declaration (line 103)**

```lean
lemma centreCoeff_radicalCentre_mul M g : stdAddChar E (T.map toAdele * M).trace * H.centreCoeff T D
  (H.radicalCentre M * g) = H.centreCoeff T D g
```

## `centreCoeff_rat_mul`

**Lemma**

For any parameter $T$, parameter $\gamma$, parameter $c$, parameter of type $\mathord{\text{H.ActsOnFrame}}\left(\gamma, \mathord{\text{c.map}}\left(\mathord{\text{toAdele}}\right)\right)$ $h$, parameter $g$, assuming $\gamma$ belongs to $\mathord{\text{W.Γ}}$ (denoted by $\mathord{\text{hγ}}$), $\mathord{\text{H.centreCoeff}}\left(T, D, \gamma \cdot g\right)$ equals $\mathord{\text{H.centreCoeff}}\left(\mathord{\text{cᴴ}} \cdot T \cdot c, D, g\right)$.

$$
\begin{gathered}
\forall\, T,\; \gamma,\; \mathord{\text{hγ}} : \gamma \in \mathord{\text{W.Γ}},\; c,\; h : \mathord{\text{H.ActsOnFrame}}\left(\gamma, \mathord{\text{c.map}}\left(\mathord{\text{toAdele}}\right)\right),\; g, \\
\mathord{\text{H.centreCoeff}}\left(T, D, \gamma \cdot g\right) = \mathord{\text{H.centreCoeff}}\left(\mathord{\text{cᴴ}} \cdot T \cdot c, D, g\right)
\end{gathered}
$$

**Lean declaration (line 107)**

```lean
lemma centreCoeff_rat_mul T {γ} (hγ : γ ∈ W.Γ) c (h : H.ActsOnFrame γ (c.map toAdele)) g :
  H.centreCoeff T D (γ * g) =
  H.centreCoeff (cᴴ * T * c) D g
```

## `centreCoeff_sub`

> For automorphic D, D' on the group of W, F(g) = D(gY) − c·D'(g) is automorphic, and along
> every splitting H its Fourier coefficient at T and g is that of D at gY minus c times that
> of D' at g.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 117)**

```lean
lemma centreCoeff_sub {D'} (h' : IsAutFunction W D') c Y : let F := (D <| · * Y) - c •
    D'; IsAutFunction W F ∧ ∀ (H : W.Splitting W₀ p) T g, H.centreCoeff T F g = H.centreCoeff T D
    (g * Y) - c * H.centreCoeff T D' g := ⟨⟨hD.rec (h'.rec (by fun_prop)), by simp_all [hD.2,
  h'.2]⟩, by simp_intro .. [mul_sub, ← quotMean_const_mul, mul_left_comm _ c]; refine
  integral_sub ?_ (.const_mul ?_ _) <;> exact (isDualFamily_ratMatrices.isContPeriodic_mul
  (isContPeriodic_radicalCentre _ ‹_› _) _).integrable_out⟩
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{CompactSpace}}\left(\mathord{\text{maxCompact}}\left(E, t\right)\right)$.

$$
\mathord{\text{CompactSpace}}\left(\mathord{\text{maxCompact}}\left(E, t\right)\right)
$$

**Lean declaration (line 130)**

```lean
instance : CompactSpace (maxCompact E t)
```

## `map_conjugate_selfAdjoint`

**Lemma**

For any parameter of type $\mathord{\text{GL}}\left(\mathord{\text{Unit}}, \mathord{\text{𝔸}}\left(E\right)\right)$ $a$, parameter $\mu$, assuming an instance of $\mathord{\text{IsAddHaarMeasure}}\left(\mu\right)$ is available, $\mathord{\text{μ.map}}\left(\left(\beta := \mathord{\text{selfAdjoint}}\left(\mathord{\text{\_}}\right)\right), \left(\left\langle \mathord{\text{\_}}, \mathord{\text{.conjugate}}\left(\mathord{\cdot}.2, \mathord{\text{a.1}}\right) \right\rangle\right)\right)$ equals $\mathord{\text{ENNReal.ofReal}}\left(\mathord{\text{ideleAbs}}\left(\mathord{\text{a.det}}\right)^{-1}\right) \cdot \mu$.

$$
\begin{gathered}
\forall\, a : \mathord{\text{GL}}\left(\mathord{\text{Unit}}, \mathord{\text{𝔸}}\left(E\right)\right),\; \mu,\; \left[\mathord{\text{IsAddHaarMeasure}}\left(\mu\right)\right], \\
\mathord{\text{μ.map}}\left(\left(\beta := \mathord{\text{selfAdjoint}}\left(\mathord{\text{\_}}\right)\right), \left(\left\langle \mathord{\text{\_}}, \mathord{\text{.conjugate}}\left(\mathord{\cdot}.2, \mathord{\text{a.1}}\right) \right\rangle\right)\right) = \mathord{\text{ENNReal.ofReal}}\left(\mathord{\text{ideleAbs}}\left(\mathord{\text{a.det}}\right)^{-1}\right) \cdot \mu
\end{gathered}
$$

**Lean declaration (line 132)**

```lean
lemma map_conjugate_selfAdjoint {a : GL Unit (𝔸 E)} μ [IsAddHaarMeasure μ] :
  μ.map (β := selfAdjoint _) (⟨_, .conjugate ·.2 a.1⟩) = ENNReal.ofReal (ideleAbs a.det)⁻¹ • μ
```

## `exists_isCompact_rat_mul_radicalElt_mem`

> For a splitting of V' over V along an isotropic line, the radical is cocompact modulo its
> rational points: some compact set K has n(y,z)·n(c,b) ∈ K for every n(c,b) and a suitable
> rational n(y,z), with n = `Space.Splitting.radicalElt`.

**Lemma**

There exists parameter $K$ such that $\mathord{\text{IsCompact}}\left(K\right)$ holds and (For any parameter $c$, $b$, There exists parameter $y$, $z$ such that $\mathord{\text{D.radicalElt}}\left(y, z\right)$ belongs to $\mathord{\text{V'.Γ}}$ and $\mathord{\text{D.radicalElt}}\left(y, z\right) \cdot \mathord{\text{D.radicalElt}}\left(c, b\right)$ belongs to $K$).

$$
\exists\, K,\quad \mathord{\text{IsCompact}}\left(K\right) \land \left(\forall\, c, b,\quad \exists\, y, z,\quad \mathord{\text{D.radicalElt}}\left(y, z\right) \in \mathord{\text{V'.Γ}} \land \mathord{\text{D.radicalElt}}\left(y, z\right) \cdot \mathord{\text{D.radicalElt}}\left(c, b\right) \in K\right)
$$

**Lean declaration (line 145)**

```lean
lemma exists_isCompact_rat_mul_radicalElt_mem : ∃ K, IsCompact K ∧ ∀ c b, ∃ y z,
  D.radicalElt y z ∈ V'.Γ ∧ D.radicalElt y z * D.radicalElt c b ∈ K
```

## `adaptedHomBasis`

> The invertible adelic matrix (x⁻¹)ᴴ ⊗ 1, a Kronecker product of the adjoint of the inverse
> adelic frame x of T with the p×p identity.

**Definition**

define $\mathord{\text{adaptedHomBasis}}$ as $\mathord{\text{kroneckerGL}}\left(\left(n := p\right), \mathord{\text{star}}\left(\mathord{\text{T.x}}^{-1}\right), 1\right)$.

$$
\mathord{\text{adaptedHomBasis}} = \mathord{\text{kroneckerGL}}\left(\left(n := p\right), \mathord{\text{star}}\left(\mathord{\text{T.x}}^{-1}\right), 1\right)
$$

**Lean declaration (line 159)**

```lean
def adaptedHomBasis := kroneckerGL (n := p) (star T.x⁻¹) 1
```

## `frameAt_homSource`

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 168)**

```lean
lemma frameAt_homSource : (A.homSource T).frameAt 1 (adaptedHomBasis p T) =
  ((1 ⊗ₖ A.kCoordᵀ).fromCols (stdForm E t ⊗ₖ A.lCoordᵀ)).fromCols
  (1 ⊗ₖ A.iCoordᵀ) := by simp [Splitting.frameAt, homSource_iAdelic, mul_assoc, dualFrame]
```

## `sourceTerm_eq_adapted_mixedTerm`

**Lemma**

For any parameter $x$, assuming an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available, $\mathord{\text{A.sourceTerm}}\left(T, x\right)$ equals $\mathord{\text{A.homSource}}\left(T\right).\mathord{\text{mixedTerm}}\left(\mathord{\text{adaptedHomBasis}}\left(p, T\right)^{-1}.1\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{matToVec}}, x\right)\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{WeilData}}\left(E\right)\right],\; x, \\
\mathord{\text{A.sourceTerm}}\left(T, x\right) = \mathord{\text{A.homSource}}\left(T\right).\mathord{\text{mixedTerm}}\left(\mathord{\text{adaptedHomBasis}}\left(p, T\right)^{-1}.1\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{matToVec}}, x\right)\right)
\end{gathered}
$$

**Lean declaration (line 172)**

```lean
lemma sourceTerm_eq_adapted_mixedTerm [WeilData E] x : A.sourceTerm T x =
  (A.homSource T).mixedTerm ((adaptedHomBasis p T)⁻¹.1ᴴ *ᵥ matToVec x)
```

## `IsOrthoIntegral.kronecker`

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 177)**

```lean
lemma IsOrthoIntegral.kronecker {B : Matrix r p _} : IsOrthoIntegral M → IsOrthoIntegral B →
  IsOrthoIntegral (M ⊗ₖ Bᴴᵀ) := by
  simp_all [mul_mem, map_kronecker, B.conjTranspose_map (evalInf _) (by tauto), star_mem_Ô]
```

## `isAdapted_homSource`

**Lemma**

assuming an instance of $\mathord{\text{IsBaseAdapted}}\left(A\right)$ is available, $\mathord{\text{A.homSource}}\left(T\right).\mathord{\text{IsAdapted}}\left(1, \mathord{\text{adaptedHomBasis}}\left(p, T\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[h : \mathord{\text{IsBaseAdapted}}\left(A\right)\right], \\
\mathord{\text{A.homSource}}\left(T\right).\mathord{\text{IsAdapted}}\left(1, \mathord{\text{adaptedHomBasis}}\left(p, T\right)\right)
\end{gathered}
$$

**Lean declaration (line 181)**

```lean
lemma isAdapted_homSource [h : IsBaseAdapted A] : (A.homSource T).IsAdapted 1
  (adaptedHomBasis p T)
```

## Lean context

```lean
noncomputable section

namespace Space.Splitting

open Matrix WeilData ComplexOrder MatMul G MeasureTheory QuotientAddGroup IsDualFamily

variable {E : Type*} [Field E] [CMType E] [WeilData E] {n n₀ p} [Fintype n] [Fintype n₀] [Fintype p]
  {s s₀} {W : Space E n s} {W₀ : Space E n₀ s₀} (H : W.Splitting W₀ p)

omit [WeilData E] in

variable {E : _} [Field E] [CMType E] [WeilData E] {n p n₀ : _} [Fintype n] [Fintype p] [Fintype n₀]
  {s : _} (W : Space E n s) (D : _ → ℂ)

variable {W D} {s₀ : _} {W₀ : Space E n₀ s₀} (H : W.Splitting W₀ p) (hD : IsAutFunction W D) {T}

include hD

attribute [local simp] mul_assoc centreCoeff AddChar.map_add_eq_mul

end Space.Splitting

open MeasureTheory Measure WeilData MatMul Matrix Kronecker Space Splitting Equiv

variable {E} [Field E] [CMType E] [WeilData E] {n m} [Fintype n] [Fintype m] {s t}
  {V' : Space E m t} {V : Space E n s} (D : V'.Splitting V Unit)

variable {E : _} [Field E] [CMType E] {n : _} {n' r} (p) [Fintype n] [Fintype n']
  [Fintype r] [Fintype p] {s : _} {s'} {t : _} {W : Space E n s} {W' : Space E n' s'} (A :
  W'.Splitting W p) (T : Space E r t)

variable {p} {M : Matrix n' n (𝔸 E)}

attribute [local simp] adaptedHomBasis kroneckerGL star_eq_conjTranspose stdForm diagonal_apply
  homSource_lAdelic homSource_kAdelic IsOrthoIntegral

attribute [local simp ←] conjTranspose_mul

omit [Fintype n] [Fintype p] in
```
