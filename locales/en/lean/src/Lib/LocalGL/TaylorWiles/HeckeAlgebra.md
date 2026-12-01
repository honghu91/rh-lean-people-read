# Mathematical notes on `HeckeAlgebra.lean`

Source file `src/Lib/LocalGL/TaylorWiles/HeckeAlgebra.lean`

Declarations identified: 12.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Taylor–Wiles freeness at auxiliary primes, up to the orders of the stabilisers (known
> result; see Lib.LocalGL.TaylorWiles.AuxPlaceOperators).
> 
> This file: Algebra of scalar systems preserving integral forms, its action and closedness.

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{FiniteDimensional}}\left(\mathbb{C}, \mathord{\text{D.formsOfLevel}}\left(L\right)\right)$.

$$
\mathord{\text{FiniteDimensional}}\left(\mathbb{C}, \mathord{\text{D.formsOfLevel}}\left(L\right)\right)
$$

**Lean declaration (line 16)**

```lean
instance : FiniteDimensional ℂ (D.formsOfLevel L)
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{Fintype}}\left(\mathord{\text{D.Eigensystem}}\left(L\right)\right)$.

$$
\mathord{\text{Fintype}}\left(\mathord{\text{D.Eigensystem}}\left(L\right)\right)
$$

**Lean declaration (line 22)**

```lean
noncomputable instance : Fintype (D.Eigensystem L)
```

## `eventually_isOffLevel`

> For a finite family L, all but finitely many places w satisfy `BaseLevel.IsOffLevel`: w, w̄ ∉ S,
> w ∤ ℓ, and, if w splits, each isotypic form of level L is spherical at w with the chosen
> eigenvalues of its system.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 30)**

```lean
lemma eventually_isOffLevel : ∀ᶠ w in .cofinite, D.IsOffLevel L w := by
  simpa [IsOffLevel, Set.toFinite, FG.of_finite, fun x : Isotypic V κ ↦ fg_induction (motive :=
    fun U _ ↦ U ≤ x.1 → ∀ᶠ w in Filter.cofinite, U ≤ eigenformsAt V κ w (x.heckeEigenvalues w))
    (by simp [Isotypic.mem_iff_eventually]) (by simp_all [-Filter.eventually_cofinite]),
    -Filter.eventually_cofinite] using eventually_notMem_star_notMem ..
```

## `formsOfLevel_le_levelSpace`

**Lemma**

$\mathord{\text{D.formsOfLevel}}\left(L\right)$ is less than or equal to $\mathord{\text{levelSpace}}\left(\mathord{\text{V.formTranslation}}\left(\kappa\right), \mathord{\text{Kf}}\,\ldots \sqcap \mathord{\text{trivialOn}}\left(n, \uparrow \left(\mathord{\text{Set.finite\_range}}\left(L\right).\mathord{\text{toFinset}} \cup \mathord{\text{D.S}}\right)\right)\right)$.

$$
\mathord{\text{D.formsOfLevel}}\left(L\right) \le \mathord{\text{levelSpace}}\left(\mathord{\text{V.formTranslation}}\left(\kappa\right), \mathord{\text{Kf}}\,\ldots \sqcap \mathord{\text{trivialOn}}\left(n, \uparrow \left(\mathord{\text{Set.finite\_range}}\left(L\right).\mathord{\text{toFinset}} \cup \mathord{\text{D.S}}\right)\right)\right)
$$

**Lean declaration (line 36)**

```lean
lemma formsOfLevel_le_levelSpace : D.formsOfLevel L ≤ levelSpace (V.formTranslation κ)
  (Kf .. ⊓ trivialOn n ↑((Set.finite_range L).toFinset ∪ D.S))
```

## `diagOp`

> For a function t from systems to Q̄_ℓ, a chosen endomorphism of the space of forms acting on
> the isotypic space of each system x by the scalar ι⁻¹(t(x)).

**Definition**

define $\mathord{\text{diagOp}}$ as $\mathord{\text{DFinsupp.lsum}}\left(\mathbb{N}, x \mapsto \mathord{\text{ιℓ.symm}}\left(t\left(x\right)\right) \cdot \mathord{\text{x.1.1.subtype}}\right) \circ \mathord{\text{ₗ}}\left(\left(\mathord{\text{DFinsupp.lsum}}\left(\mathbb{N}, \left(\mathord{\cdot}.1.1.\mathord{\text{subtype}}\right)\right)\right).\mathord{\text{leftInverse}}\right)$ with values of type $\mathord{\text{End}}\left(\mathbb{C}, \mathord{\text{V.forms}}\left(\kappa\right)\right)$.

$$
\mathord{\text{diagOp}} = \mathord{\text{DFinsupp.lsum}}\left(\mathbb{N}, x \mapsto \mathord{\text{ιℓ.symm}}\left(t\left(x\right)\right) \cdot \mathord{\text{x.1.1.subtype}}\right) \circ \mathord{\text{ₗ}}\left(\left(\mathord{\text{DFinsupp.lsum}}\left(\mathbb{N}, \left(\mathord{\cdot}.1.1.\mathord{\text{subtype}}\right)\right)\right).\mathord{\text{leftInverse}}\right)
$$

**Lean declaration (line 42)**

```lean
@[irreducible] noncomputable def diagOp : End ℂ (V.forms κ) := DFinsupp.lsum ℕ
    (fun x ↦ ιℓ.symm (t x) • x.1.1.subtype) ∘ₗ (DFinsupp.lsum ℕ (·.1.1.subtype)).leftInverse
```

## `diagOp_apply`

**Lemma**

For any parameter $x$, parameter $f$, assuming $f$ belongs to $\mathord{\text{x.1.1}}$ (denoted by $m$), $\mathord{\text{diagOp}}\left(t, f\right)$ equals $\mathord{\text{ιℓ.symm}}\left(t\left(x\right)\right) \cdot f$.

$$
\begin{gathered}
\forall\, x,\; f,\; m : f \in \mathord{\text{x.1.1}}, \\
\mathord{\text{diagOp}}\left(t, f\right) = \mathord{\text{ιℓ.symm}}\left(t\left(x\right)\right) \cdot f
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma diagOp_apply x {f} (m : f ∈ x.1.1) : diagOp t f =
  ιℓ.symm (t x) • f
```

## `formsOfLevel_le_of_eigensystem`

> The space `BaseLevel.formsOfLevel` is spanned by its eigenforms: a subspace N containing its
> intersection with every isotypic space of level L contains all of it.

**Lemma**

For any parameter $N$, assuming For any parameter of type $\mathord{\text{D.Eigensystem}}\left(L\right)$ $x$, $\mathord{\text{x.1.1}} \sqcap \mathord{\text{D.formsOfLevel}}\left(L\right)$ is less than or equal to $N$ (denoted by $H$), $\mathord{\text{D.formsOfLevel}}\left(L\right)$ is less than or equal to $N$.

$$
\begin{gathered}
\forall\, N,\; H : \forall\, x : \mathord{\text{D.Eigensystem}}\left(L\right),\quad \mathord{\text{x.1.1}} \sqcap \mathord{\text{D.formsOfLevel}}\left(L\right) \le N, \\
\mathord{\text{D.formsOfLevel}}\left(L\right) \le N
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma formsOfLevel_le_of_eigensystem {N} (H : ∀ x : D.Eigensystem L, x.1.1 ⊓ D.formsOfLevel L ≤ N) :
  D.formsOfLevel L ≤ N
```

## `formEnd_ext`

**Lemma**

For any parameter of type $\mathord{\text{D.FormEnd}}\left(L\right)$ $a$, $b$, assuming For any parameter of type $\mathord{\text{D.Eigensystem}}\left(L\right)$ $x$, parameter $y$, if $\uparrow y$ belongs to $\mathord{\text{x.1.1}}$, then $a\left(y\right)$ equals $b\left(y\right)$ (denoted by $H$), $a$ equals $b$.

$$
\begin{gathered}
\forall\, a, b : \mathord{\text{D.FormEnd}}\left(L\right),\; H : \forall\, x : \mathord{\text{D.Eigensystem}}\left(L\right),\;y,\quad \uparrow y \in \mathord{\text{x.1.1}} \Longrightarrow a\left(y\right) = b\left(y\right), \\
a = b
\end{gathered}
$$

**Lean declaration (line 59)**

```lean
lemma formEnd_ext {a b : D.FormEnd L} (H : ∀ (x : D.Eigensystem L) y, ↑y ∈ x.1.1 → a y = b y) : a =
  b
```

## `systemAction`

> The O-algebra map sending a function t from systems to Q̄_ℓ to the operator on
> `BaseLevel.formsOfLevel` L that multiplies forms of the system x by ι⁻¹(t(x)).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 65)**

```lean
noncomputable def systemAction : (D.Eigensystem L → PadicAlgCl ℓ) →ₐ[EllAdicIntegers] D.FormEnd
  L := by use! fun t ↦ (diagOp t).restrict (formsOfLevel_le_of_eigensystem fun x f ⟨p, q⟩ ↦
  mem_comap.2 (diagOp_apply t x p ▸ smul_mem _ _ q)) <;> intros <;> exact formEnd_ext fun x f m ↦ by
            ext; simp [diagOp_apply _ x m, ← iota_ell_algebraMap] <;> ring
```

## `heckeAlgebra`

> The Hecke algebra: functions t from systems to Q̄_ℓ such that scaling the x-component by
> ι⁻¹(t(x)), for each system x, keeps integral forms of `BaseLevel.formsOfLevel` integral.

**Definition**

Given parameter $L$, define $\mathord{\text{heckeAlgebra}}\left(L\right)$ as $\mathord{\text{D.integralEnd}}\left(\left(J := J\right), L\right).\mathord{\text{comap}}\left(\mathord{\text{systemAction}}\right)$.

$$
\mathord{\text{heckeAlgebra}}\left(L\right) = \mathord{\text{D.integralEnd}}\left(\left(J := J\right), L\right).\mathord{\text{comap}}\left(\mathord{\text{systemAction}}\right)
$$

**Lean declaration (line 72)**

```lean
noncomputable def heckeAlgebra L := (D.integralEnd (J := J) L).comap systemAction
```

## `heckeAction`

> The O-algebra homomorphism sending t in the Hecke algebra to the lattice-preserving operator
> that multiplies forms of the system x by ι⁻¹(t(x)).

**Definition**

define $\mathord{\text{heckeAction}}$ as $\mathord{\text{systemAction.comp}}\left(\mathord{\text{heckeAlgebra}}\left(L\right).\mathord{\text{val}}\right).\mathord{\text{codRestrict}}\left(\mathord{\text{\_}}, \left(\mathord{\cdot}.2\right)\right)$ with values of type $\mathord{\text{D.heckeAlgebra}}\left(L\right) \mathbin{\text{→ₐ}_{\mathord{\text{EllAdicIntegers}}}} \mathord{\text{D.integralEnd}}\left(L\right)$.

$$
\mathord{\text{heckeAction}} = \mathord{\text{systemAction.comp}}\left(\mathord{\text{heckeAlgebra}}\left(L\right).\mathord{\text{val}}\right).\mathord{\text{codRestrict}}\left(\mathord{\text{\_}}, \left(\mathord{\cdot}.2\right)\right)
$$

**Lean declaration (line 76)**

```lean
noncomputable def heckeAction : D.heckeAlgebra L →ₐ[EllAdicIntegers] D.integralEnd L :=
  (systemAction.comp (heckeAlgebra L).val).codRestrict _ (·.2)
```

## `isClosed_heckeAlgebra`

> The Hecke algebra is closed in the space of Q̄_ℓ-valued functions on systems.

**Lemma**

$\mathord{\text{IsClosed}}\left(\mathord{\text{SetLike.coe}}\left(\mathord{\text{D.heckeAlgebra}}\left(L\right)\right)\right)$ holds.

$$
\mathord{\text{IsClosed}}\left(\mathord{\text{SetLike.coe}}\left(\mathord{\text{D.heckeAlgebra}}\left(L\right)\right)\right)
$$

**Lean declaration (line 80)**

```lean
lemma isClosed_heckeAlgebra :
  IsClosed (SetLike.coe (D.heckeAlgebra L))
```

## Lean context

```lean
open Gf LinearMap Module Submodule

variable {ℓ} [ThePrime ℓ] [PadicIso ℓ] {E} [Field E] [CMType E]
  {n} [Fintype n] {V κ c} {D : BaseLevel (n := n) V κ c} {J} [Finite J] {L : J →
  FinPlace E} (t : D.Eigensystem L → PadicAlgCl ℓ)

namespace BaseLevel

omit [PadicIso ℓ] in

omit [Finite J] in
```
