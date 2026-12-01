# Mathematical notes on `ColumnLattices.lean`

Source file `src/Lib/General/LinearAlgebra/ColumnLattices.lean`

Declarations identified: 25.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of linear algebra and matrices (textbook or folklore).
> 
> Known result: commutativity of the spherical Hecke algebra of GL_n and the Eichler commutation
> relation. Only split places of unitary groups are treated, and commutativity is proved by Gelfand's
> trick. The relation is an identity of Hecke polynomials on the unramified datum, obtained by summing
> over subspaces of the residue space, without the Satake transform. Source: T. Tamagawa, On the zeta
> functions of a division algebra, Ann. Math. 77 (1963); S. Rallis, Langlands' functoriality and the
> Weil representation, Amer. J. Math. 104 (1982); R. Howe, Theta series and invariant theory,
> Corvallis 1979.
> 
> This file: Smith normal form over rings that are valuation rings up to idempotents. Integral and
> unimodular matrices, congruence subgroups of unitary groups: basic lemmas. Inverse transpose,
> adjoints of spherical Hecke operators, commutativity by Gelfand's trick. Basic facts on integral
> lattices, column spans and generalised index over a subring.

## `IsValuationPair.smith_normal_form`

> Smith normal form: if the subring R of a commutative ring A satisfies `IsValuationPair`, every
> square matrix y over A is k·D·k' with k, k' in GL_n(R) and D diagonal with entries in A.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 23)**

```lean
lemma IsValuationPair.smith_normal_form {A n} [CommRing A] {R} [Fintype n] (val : @IsValuationPair A
  _ R) y : ∃ᵉ (k ∈ intGL n R) (k' ∈ intGL n R) (d), y = k.1 * diagonal d * k'.1 := by
  simp [intGL, -val_map_apply]
  induction' h : card n with _ ih generalizing n
  simp_all [card_eq_zero_iff, ← ext_iff]
  obtain ⟨p⟩ := Finset.card_eq_succ.1 h
  let B (c : Fin 2 → GL n R) := map R.subtype (c 0) * y * map R.subtype (c 1)
  choose c H using (id fun c d ↦ (val (B c p p) (B d p p)).elim fun e h ↦ ⟨c * cutGL (Subtype.ext
    h.1) ∘
    (c⁻¹ * d), by simp [B, cutGL, mul_add, add_mul, Matrix.map_smul, Matrix.map_add,
    R.smul_def] at h ⊢; grind⟩ : Directed LE.le (R ∙ B · p p)).finite_le (.swap _ p ∘ ·)
  choose w W using (mem_span_singleton (x := B c · ·).1 (Set.mem_of_eq_of_mem
    (dotProduct_comm ..) (by repeat apply @sum_smul_mem R; intros
                             simpa [B, -val_map_apply] using H ![_, _])))
  let e := Equiv.sumCompl (· = p)
  choose k l d E using ih ((B c - of (w · p • B c p)).toBlock (· ≠ p) _) (by simp_all)
  use c⁻¹ 0 * .mk'' (reindex e e (fromBlocks 1 0 (of (w · ·)) k)) (by simp), .mk'' (reindex e e
    (fromBlocks 1 (of (w · ·)) 0 l)) (by simp) * c⁻¹ 1, ((B c p ·.1) ⊕ᵥ d) ∘ e.2
  simp [mul_assoc, Units.eq_inv_mul_iff_mul_eq, -coe_units_inv]
  simp_all only [← mul_assoc, Units.eq_mul_inv_iff_mul_eq, R.smul_def, smul_eq_mul]
  apply (B c).ext; simp [e.surjective.forall₂, e, entrywise, ← e.sum_comp, apply_ite,
    ↓mul_diagonal] at E ⊢; grind-linarith
```

## `Membership.mem.isIntMatrix`

**Lemma**

if $k$ belongs to $\mathord{\text{intGL}}\left(n, R\right)$, then $\mathord{\text{IsIntMatrix}}\left(R, \mathord{\text{k.1}}\right)$ holds.

$$
\begin{gathered}
k \in \mathord{\text{intGL}}\left(n, R\right)\;\Longrightarrow \\
\mathord{\text{IsIntMatrix}}\left(R, \mathord{\text{k.1}}\right)
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma Membership.mem.isIntMatrix : k ∈ intGL n R → IsIntMatrix R k.1
```

## `Membership.mem.isIntMatrix_inv`

**Lemma**

if $k$ belongs to $\mathord{\text{intGL}}\left(n, R\right)$, then $\mathord{\text{IsIntMatrix}}\left(R, k^{-1}.1\right)$ holds.

$$
\begin{gathered}
k \in \mathord{\text{intGL}}\left(n, R\right)\;\Longrightarrow \\
\mathord{\text{IsIntMatrix}}\left(R, k^{-1}.1\right)
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
lemma Membership.mem.isIntMatrix_inv : k ∈ intGL n R → IsIntMatrix R k⁻¹.1
```

## `mulVec_mem_intVectors_iff`

**Lemma**

For any parameter $w$, assuming $k$ belongs to $\mathord{\text{intGL}}\left(n, R\right)$ (denoted by $h$), $k \cdot \mathord{\text{ᵥ}}\left(w\right)$ belongs to $\mathord{\text{intVectors}}\left(R, n\right)$ if and only if $w$ belongs to $\mathord{\text{intVectors}}\left(R, n\right)$.

$$
\begin{gathered}
\forall\, h : k \in \mathord{\text{intGL}}\left(n, R\right),\; w, \\
k \cdot \mathord{\text{ᵥ}}\left(w\right) \in \mathord{\text{intVectors}}\left(R, n\right) \iff w \in \mathord{\text{intVectors}}\left(R, n\right)
\end{gathered}
$$

**Lean declaration (line 57)**

```lean
lemma mulVec_mem_intVectors_iff (h : k ∈ intGL n R) {w} : k *ᵥ w ∈ intVectors R n ↔
  w ∈ intVectors R n
```

## `IsIntMatrix.isInt_conjTranspose`

**Lemma**

assuming an instance of $\mathord{\text{IsStarStable}}\left(R\right)$ is available, if $\mathord{\text{IsIntMatrix}}\left(R, M\right)$ holds, then $\mathord{\text{IsIntMatrix}}\left(R, \mathord{\text{Mᴴ}}\right)$ holds.

$$
\begin{gathered}
\forall\, \left[i : \mathord{\text{IsStarStable}}\left(R\right)\right], \\
\mathord{\text{IsIntMatrix}}\left(R, M\right)\;\Longrightarrow \\
\mathord{\text{IsIntMatrix}}\left(R, \mathord{\text{Mᴴ}}\right)
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
lemma IsIntMatrix.isInt_conjTranspose [i : IsStarStable R] : IsIntMatrix R M → IsIntMatrix R Mᴴ
```

## `unitaryLevel_one_le_normalizer`

> The integral points of U(J) normalise the principal congruence subgroup of U(J) of level u.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 66)**

```lean
lemma unitaryLevel_one_le_normalizer {y} : y ∈ unitaryLevel R 1 J → x ∈ unitaryLevel R u J →
  y * x * y⁻¹ ∈ unitaryLevel R u J
  | ⟨h, _⟩ => .imp (by aesop) (by simpa using h.isIntMatrix.mul · |>.mul h.isIntMatrix_inv)
```

## `mem_besselU`

**Lemma**

$x$ belongs to $\mathord{\text{T.besselU}}$ if and only if (For any parameter $i$, $j$, if $\mathord{\text{FI.level}}\left(j\right)$ is less than or equal to $\mathord{\text{FI.level}}\left(i\right)$, then $\mathord{\text{x.1}}\left(i, j\right)$ equals $\left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(i, j\right)$).

$$
x \in \mathord{\text{T.besselU}} \iff \left(\forall\, i, j,\quad \mathord{\text{FI.level}}\left(j\right) \le \mathord{\text{FI.level}}\left(i\right) \Longrightarrow \mathord{\text{x.1}}\left(i, j\right) = \left(1 : \mathord{\text{Matrix}}\,\ldots\right)\left(i, j\right)\right)
$$

**Lean declaration (line 70)**

```lean
lemma mem_besselU : x ∈ T.besselU ↔ ∀ i j, FI.level j ≤ FI.level i → x.1 i j =
  (1 : Matrix ..) i j
```

## `IsIntMatrix.neg`

**Lemma**

if $\mathord{\text{IsIntMatrix}}\left(R, M\right)$ holds, then $\mathord{\text{IsIntMatrix}}\left(R, -M\right)$ holds.

$$
\begin{gathered}
\mathord{\text{IsIntMatrix}}\left(R, M\right)\;\Longrightarrow \\
\mathord{\text{IsIntMatrix}}\left(R, -M\right)
\end{gathered}
$$

**Lean declaration (line 76)**

```lean
lemma IsIntMatrix.neg : IsIntMatrix R M → IsIntMatrix R (-M)
```

## `splitGram_mul`

**Lemma**

For any parameter $T'$, if $T \cdot T'$ equals $1$, then $\mathord{\text{T.splitGram}} \cdot \mathord{\text{T'.splitGram}}$ equals $1$.

$$
\begin{gathered}
\forall\, T', \\
T \cdot T' = 1\;\Longrightarrow \\
\mathord{\text{T.splitGram}} \cdot \mathord{\text{T'.splitGram}} = 1
\end{gathered}
$$

**Lean declaration (line 79)**

```lean
lemma splitGram_mul {T'} : T * T' = 1 → T.splitGram * T'.splitGram = 1
```

## `unitaryLevel_one`

**Lemma**

$\mathord{\text{unitaryLevel}}\left(R, 1, J\right)$ equals $\mathord{\text{intGL}}\left(n, R\right).\mathord{\text{subgroupOf}}\left(\mathord{\text{\_}}\right)$.

$$
\mathord{\text{unitaryLevel}}\left(R, 1, J\right) = \mathord{\text{intGL}}\left(n, R\right).\mathord{\text{subgroupOf}}\left(\mathord{\text{\_}}\right)
$$

**Lean declaration (line 81)**

```lean
lemma unitaryLevel_one : unitaryLevel R 1 J = (intGL n R).subgroupOf _
```

## `IsUnimodular.isIntMatrix`

**Lemma**

if $\mathord{\text{IsUnimodular}}\left(R, J\right)$ holds, then $\mathord{\text{IsIntMatrix}}\left(R, J\right)$ holds.

$$
\begin{gathered}
\mathord{\text{IsUnimodular}}\left(R, J\right)\;\Longrightarrow \\
\mathord{\text{IsIntMatrix}}\left(R, J\right)
\end{gathered}
$$

**Lean declaration (line 83)**

```lean
lemma IsUnimodular.isIntMatrix : IsUnimodular R J → IsIntMatrix R J
```

## `IsUnimodular.isUnit_det_and_isIntMatrix_inv`

**Lemma**

if $\mathord{\text{IsUnimodular}}\left(R, J\right)$ holds, then $\mathord{\text{IsUnit}}\left(\mathord{\text{J.det}}\right)$ holds and $\mathord{\text{IsIntMatrix}}\left(R, J^{-1}\right)$ holds.

$$
\begin{gathered}
\mathord{\text{IsUnimodular}}\left(R, J\right)\;\Longrightarrow \\
\mathord{\text{IsUnit}}\left(\mathord{\text{J.det}}\right) \land \mathord{\text{IsIntMatrix}}\left(R, J^{-1}\right)
\end{gathered}
$$

**Lean declaration (line 85)**

```lean
lemma IsUnimodular.isUnit_det_and_isIntMatrix_inv : IsUnimodular R J → IsUnit J.det ∧
  IsIntMatrix R J⁻¹
```

## `IsUnimodular.mem_unitaryLevel`

> Let J be unimodular hermitian over a conjugation-stable subring R and u ∈ R a unit of A. An
> isometry x of J with u⁻¹(x − 1) integral lies in the principal congruence subgroup of level
> u.

**Lemma**

For any parameter of type $\mathord{\text{IsUnimodular}}\left(R, J\right)$ $H$, parameter of type $\mathord{\text{IsIntMatrix}}\left(R, u^{-1} \cdot \left(\mathord{\text{x.1.1}} - 1\right)\right)$ $h$, assuming an instance of $\mathord{\text{IsStarStable}}\left(R\right)$ is available and $\mathord{\text{u.1}}$ belongs to $R$ (denoted by $\mathord{\text{hu}}$), $x$ belongs to $\mathord{\text{unitaryLevel}}\left(R, u, J\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsStarStable}}\left(R\right)\right],\; H : \mathord{\text{IsUnimodular}}\left(R, J\right),\; \mathord{\text{hu}} : \mathord{\text{u.1}} \in R,\; h : \mathord{\text{IsIntMatrix}}\left(R, u^{-1} \cdot \left(\mathord{\text{x.1.1}} - 1\right)\right), \\
x \in \mathord{\text{unitaryLevel}}\left(R, u, J\right)
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
lemma IsUnimodular.mem_unitaryLevel [IsStarStable R] (H : IsUnimodular R J) (hu : u.1 ∈ R) (h :
  IsIntMatrix R (u⁻¹ • (x.1.1 - 1))) :
  x ∈ unitaryLevel R u J
```

## `IsUnimodular.splitGram`

> If the Gram matrix T on V_ϱ is hermitian and invertible over the subring R, then so is the
> Gram matrix of the whole space obtained by adding ϱ hyperbolic planes.

**Lemma**

if $\mathord{\text{IsUnimodular}}\left(R, T\right)$ holds, then $\mathord{\text{IsUnimodular}}\left(R, \mathord{\text{T.splitGram}}\right)$ holds.

$$
\begin{gathered}
\mathord{\text{IsUnimodular}}\left(R, T\right)\;\Longrightarrow \\
\mathord{\text{IsUnimodular}}\left(R, \mathord{\text{T.splitGram}}\right)
\end{gathered}
$$

**Lean declaration (line 99)**

```lean
lemma IsUnimodular.splitGram : IsUnimodular R T → IsUnimodular R T.splitGram
```

## `invTransposeGL`

> The automorphism g ↦ (gᵀ)⁻¹ of the group GL_n(R).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 109)**

```lean
noncomputable def invTransposeGL :=
  (⟨.mk (transposeGL ·⁻¹) (transposeGL ·⁻¹), by simp [← val_inj]⟩ : GL n R ≃* _)
```

## `invTransposeGL_mem_intGL`

**Lemma**

For any parameter $k$, $\mathord{\text{invTransposeGL}}\left(k\right)$ belongs to $\mathord{\text{intGL}}\left(n, O\right)$ if and only if $k$ belongs to $\mathord{\text{intGL}}\left(n, O\right)$.

$$
\begin{gathered}
\forall\, k, \\
\mathord{\text{invTransposeGL}}\left(k\right) \in \mathord{\text{intGL}}\left(n, O\right) \iff k \in \mathord{\text{intGL}}\left(n, O\right)
\end{gathered}
$$

**Lean declaration (line 112)**

```lean
@[simp] lemma invTransposeGL_mem_intGL k : invTransposeGL k ∈ intGL n O ↔
  k ∈ intGL n O
```

## `exists_invTransposeGL_inv_eq`

> For a subring O of R satisfying `IsValuationPair` and g in GL_n(R), there is k in GL_n(O) with
> gᵀ = (kᵀ)⁻¹gk, that is, with gk symmetric.

**Lemma**

For any parameter of type $\mathord{\text{IsValuationPair}}\left(O\right)$ $h$, parameter $g$, There exists parameter $k$ such that $k$ belongs to $\mathord{\text{intGL}}\left(n, O\right)$ and $\mathord{\text{invTransposeGL}}\left(g^{-1}\right)$ equals $\mathord{\text{invTransposeGL}}\left(k\right) \cdot g \cdot k$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsValuationPair}}\left(O\right),\; g, \\
\exists\, k,\quad k \in \mathord{\text{intGL}}\left(n, O\right) \land \mathord{\text{invTransposeGL}}\left(g^{-1}\right) = \mathord{\text{invTransposeGL}}\left(k\right) \cdot g \cdot k
\end{gathered}
$$

**Lean declaration (line 117)**

```lean
lemma exists_invTransposeGL_inv_eq (h : IsValuationPair O) g : ∃ k ∈ intGL n O, invTransposeGL g⁻¹ =
  invTransposeGL k * g * k
```

## `IsBiInvariant.heckeFun_adjoint`

> Let O be a valuation subring of a field F, K = GL_n(O), f K-bi-invariant on finitely many
> cosets, B a GL_n(F)-invariant pairing, σ-semilinear in the first variable. For K-fixed v,
> v', f*(g) = σ(f(g⁻¹)) has the same property and B(fv, v') = B(v, f*v').

**Lemma**

assuming For any parameter $g$, $x$, $y$, $B\left(\pi\left(g, x\right), \mathord{\text{π'}}\left(g, y\right)\right)$ equals $B\left(x, y\right)$ (denoted by $\mathord{\text{hB}}$), $\mathord{\text{letI}}\left(K\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hB}} : \forall\, g, x, y,\quad B\left(\pi\left(g, x\right), \mathord{\text{π'}}\left(g, y\right)\right) = B\left(x, y\right), \\
\mathord{\text{letI}}\left(K\right)
\end{gathered}
$$

**Lean declaration (line 131)**

```lean
lemma IsBiInvariant.heckeFun_adjoint (hB : ∀ g x y, B (π g x) (π' g y) =
  B x y) : letI K
```

## `IsBiInvariant.heckeFun_comm`

> Gelfand's trick: for a valuation subring O of a field F and K = GL_n(O), K-bi-invariant
> functions f, f' on GL_n(F), supported on finitely many cosets, commute in their action `heckeFun` on
> a K-fixed vector v.
> 
> Known result: Commutativity of the spherical Hecke algebra of GL_n.

**Lemma**

$\mathord{\text{letI}}\left(T\right)$ holds.

$$
\mathord{\text{letI}}\left(T\right)
$$

**Lean declaration (line 147)**

```lean
lemma IsBiInvariant.heckeFun_comm : letI T
```

## `liftIntegralFn`

> For π : R → B, the ℂ-linear map sending a function f on matrices over B to the function on
> matrices S over A that is f(πS) for S integral, else 0.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 164)**

```lean
noncomputable def liftIntegralFn {B} (π : R → B) [Fintype m] :=
  IsLinearMap.mk' (R := ℂ) (fun (f : _ → ℂ) (S
  : Matrix m n A) ↦ if h : ∀ i j, S i j ∈ R then f (of (π ⟨_, h · ·⟩)) else 0) ⟨by aesop, by aesop⟩
```

## `isOpen_intVectors`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 168)**

```lean
lemma isOpen_intVectors [TopologicalSpace A] (h : @IsOpen A _ R := by tauto) :
  IsOpen (intVectors R n).carrier := isOpen_pi_iff'.2 (by tauto)
```

## `colLattice_le`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 171)**

```lean
lemma colLattice_le {L} (h : ∀ j, M.col j ∈ L) : colLattice R M ≤ L
  | _, ⟨_, y, rfl⟩ => by simpa [mulVec_eq_sum] using! L.sum_smul_mem (⟨_, y ·⟩) (by tauto)
```

## `liftIntegralFn_mul`

> For π : R → B, a ∈ GL_n(R), b ∈ GL_m(R) and an m × n matrix M over A, the value of
> `liftIntegralFn` π f at bMa equals the value at M of the lift of X ↦ f(π(b)Xπ(a)).

**Lemma**

For any parameter $B$, parameter of type $R \mathbin{\text{→+*}} B$ $\pi$, parameter $f$, parameter of type $\mathord{\text{GL}}\left(n, R\right)$ $a$, parameter of type $\mathord{\text{GL}}\left(m, R\right)$ $b$, assuming $B$ is a commutative ring and $m$ is a finite type, $\mathord{\text{liftIntegralFn}}\left(\pi, f, \mathord{\text{b.map}}\left(\mathord{\text{R.subtype}}\right).1 \cdot M \cdot \mathord{\text{a.map}}\left(\mathord{\text{R.subtype}}\right).1\right)$ equals $\mathord{\text{liftIntegralFn}}\left(\pi, \left(f \mathbin{<\!|} \mathord{\text{b.map}}\left(\pi\right).1 \cdot \mathord{\cdot} \cdot \mathord{\text{a.map}}\left(\pi\right).1\right), M\right)$.

$$
\begin{gathered}
\forall\, B,\; \left[\mathord{\text{CommRing}}\left(B\right)\right],\; \pi : R \mathbin{\text{→+*}} B,\; \left[\mathord{\text{Fintype}}\left(m\right)\right],\; f,\; a : \mathord{\text{GL}}\left(n, R\right),\; b : \mathord{\text{GL}}\left(m, R\right), \\
\mathord{\text{liftIntegralFn}}\left(\pi, f, \mathord{\text{b.map}}\left(\mathord{\text{R.subtype}}\right).1 \cdot M \cdot \mathord{\text{a.map}}\left(\mathord{\text{R.subtype}}\right).1\right) = \mathord{\text{liftIntegralFn}}\left(\pi, \left(f \mathbin{<\!|} \mathord{\text{b.map}}\left(\pi\right).1 \cdot \mathord{\cdot} \cdot \mathord{\text{a.map}}\left(\pi\right).1\right), M\right)
\end{gathered}
$$

**Lean declaration (line 176)**

```lean
lemma liftIntegralFn_mul {B} [CommRing B] (π : R →+* B) [Fintype m] f (a : GL n R)
    (b : GL m R) : liftIntegralFn π f ((b.map R.subtype).1 * M * (a.map R.subtype).1) =
    liftIntegralFn π (f <| (b.map π).1 * · * (a.map π).1) M
```

## `single_mem_intVectors`

**Lemma**

For any parameter $j$, $\mathord{\text{Pi.single}}\left(j, 1\right)$ belongs to $\mathord{\text{intVectors}}\left(R, n\right)$.

$$
\begin{gathered}
\forall\, j, \\
\mathord{\text{Pi.single}}\left(j, 1\right) \in \mathord{\text{intVectors}}\left(R, n\right)
\end{gathered}
$$

**Lean declaration (line 186)**

```lean
lemma single_mem_intVectors j : Pi.single j 1 ∈ intVectors R n
```

## `col_mem_colLattice`

**Lemma**

For any parameter $j$, $\mathord{\text{M.col}}\left(j\right)$ belongs to $\mathord{\text{colLattice}}\left(R, M\right)$.

$$
\begin{gathered}
\forall\, j, \\
\mathord{\text{M.col}}\left(j\right) \in \mathord{\text{colLattice}}\left(R, M\right)
\end{gathered}
$$

**Lean declaration (line 188)**

```lean
lemma col_mem_colLattice j : M.col j ∈ colLattice R M
```

## Lean context

```lean
open Matrix Submodule Fintype GeneralLinearGroup

open MatMul QuotientGroup Units

section

variable {A l n μ} [CommRing A] {R : Subring A} {M : Matrix l μ A} [Fintype n] {𝔰 : Shape} {k}

variable {u} [StarRing A] {J : Matrix n n A} {T : 𝔰.Form A} {x}

attribute [local simp] IsIntMatrix splitGram IsUnimodular unitaryLevel mem_intGL

omit [StarRing A] in

omit [StarRing A] in

end

section

variable {n} [Fintype n] {R} [CommRing R] {O : Subring R}

variable {A W W' F} [CommSemiring A] [AddCommMonoid W] [Module A W] [AddCommMonoid W'] [Module A W']
  [Field F] {O : ValuationSubring F} {π π'} {f f' : GL n F → A} {v : W} (hb : IsBiInvariant (intGL n
  O.1) f) (h' : IsBiInvariant (intGL n O.1) f') {σ : A →+* A} {Z} [AddCommMonoid Z] [Module A Z]
  (B : W →ₛₗ[σ] W' →ₗ[A] Z) {v'} (h1 : v ∈ levelSpace (A := A) π (intGL n O.1))

include h1 hb

include h'

end

variable {A} [CommRing A] {R : Subring A} {m n} [Fintype n] {M : Matrix m n A}

omit [Fintype n] in
```
