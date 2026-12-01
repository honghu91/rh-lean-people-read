# Mathematical notes on `AdaptedSplitting.lean`

Source file `src/Lib/Weil/MixedModel/AdaptedSplitting.lean`

Declarations identified: 10.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
> (known result; see Lib.Weil.MixedModel.ZeroTermLaw).
> 
> Part of: Witt's extension theorem for hermitian forms; unimodular lattices; Iwasawa decomposition
> (known result; see Lib.SiegelWeil.SingularForms.AdaptedHom).
> 
> This file: Zero term along an isotropic subspace taken in stages; independent of the frame. Witt
> decomposition: every isotropic frame splits off hyperbolic planes plus a framed complement. Adapted
> splittings; the standard splitting of a space plus hyperbolic planes.

## `Space.ratMap_mul_toAdele`

**Lemma**

For any parameter $i$, parameter of type $\mathord{\text{Matrix}}\left(\mathord{\text{n₀}}, p, E\right)$ $k$, $\mathord{\text{V.ratMap}}\left(\mathord{\text{V₀}}, i\right) \cdot \left(\mathord{\text{V₀.x}}^{-1}.1 \cdot \mathord{\text{k.map}}\left(\mathord{\text{toAdele}}\right)\right)$ equals $\mathord{\text{V.x}}^{-1}.1 \cdot \left(i \cdot k\right).\mathord{\text{map}}\left(\mathord{\text{toAdele}}\right)$.

$$
\begin{gathered}
\forall\, i,\; k : \mathord{\text{Matrix}}\left(\mathord{\text{n₀}}, p, E\right), \\
\mathord{\text{V.ratMap}}\left(\mathord{\text{V₀}}, i\right) \cdot \left(\mathord{\text{V₀.x}}^{-1}.1 \cdot \mathord{\text{k.map}}\left(\mathord{\text{toAdele}}\right)\right) = \mathord{\text{V.x}}^{-1}.1 \cdot \left(i \cdot k\right).\mathord{\text{map}}\left(\mathord{\text{toAdele}}\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
@[simp] lemma Space.ratMap_mul_toAdele i (k : Matrix n₀ p E) :
    V.ratMap V₀ i * (V₀.x⁻¹.1 * k.map toAdele) = V.x⁻¹.1 * (i * k).map toAdele
```

## `Space.ratMap_mul_ratMap`

**Lemma**

For any parameter $i$, $k$, $\mathord{\text{V.ratMap}}\left(\mathord{\text{V₀}}, i\right) \cdot \mathord{\text{V₀.ratMap}}\left(\mathord{\text{V₁}}, k\right)$ equals $\mathord{\text{V.ratMap}}\left(\mathord{\text{V₁}}, i \cdot k\right)$.

$$
\begin{gathered}
\forall\, i, k, \\
\mathord{\text{V.ratMap}}\left(\mathord{\text{V₀}}, i\right) \cdot \mathord{\text{V₀.ratMap}}\left(\mathord{\text{V₁}}, k\right) = \mathord{\text{V.ratMap}}\left(\mathord{\text{V₁}}, i \cdot k\right)
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
lemma Space.ratMap_mul_ratMap i k : V.ratMap V₀ i * V₀.ratMap V₁ k = V.ratMap V₁ (i * k)
```

## `Space.map_mulVec_mem_ratVectors`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 30)**

```lean
lemma Space.map_mulVec_mem_ratVectors [Fintype p] [WeilData E] c : ∀ b ∈ _root_.ratVectors E p,
  .map c toAdele *ᵥ b ∈ _root_.ratVectors E q | _, ⟨a, rfl⟩ => ⟨_, funext (toAdele.map_mulVec c a)⟩
```

## `Space.Splitting.comp_kAdelic`

**Lemma**

$\mathord{\text{D.comp}}\left(D'\right).\mathord{\text{kAdelic}}$ equals $\mathord{\text{D.kAdelic.fromCols}}\left(\mathord{\text{D.iAdelic}} \cdot \mathord{\text{D'.kAdelic}}\right)$.

$$
\mathord{\text{D.comp}}\left(D'\right).\mathord{\text{kAdelic}} = \mathord{\text{D.kAdelic.fromCols}}\left(\mathord{\text{D.iAdelic}} \cdot \mathord{\text{D'.kAdelic}}\right)
$$

**Lean declaration (line 38)**

```lean
lemma Space.Splitting.comp_kAdelic : (D.comp D').kAdelic =
  D.kAdelic.fromCols (D.iAdelic * D'.kAdelic)
```

## `Space.Splitting.zeroTerm_comp`

> Zero terms can be taken in stages: for splittings of V over V₀ and of V₀ over V₁, the zero
> term of the composite splitting is the zero term of the second applied after that of the
> first.

**Lemma**

For any parameter $f$, $\mathord{\text{D.comp}}\left(D'\right).\mathord{\text{zeroTerm}}\left(f\right)$ equals $\mathord{\text{D'.zeroTerm}}\left(\mathord{\text{D.zeroTerm}}\left(f\right)\right)$.

$$
\begin{gathered}
\forall\, f, \\
\mathord{\text{D.comp}}\left(D'\right).\mathord{\text{zeroTerm}}\left(f\right) = \mathord{\text{D'.zeroTerm}}\left(\mathord{\text{D.zeroTerm}}\left(f\right)\right)
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
lemma Space.Splitting.zeroTerm_comp f : (D.comp D').zeroTerm f = D'.zeroTerm (D.zeroTerm f)
```

## `Space.Splitting.zeroTerm_congr`

> Two splittings of V over V₀, with isotropic frames k and k′ (of possibly different index
> sets), have the same zero-term map 𝒮(V) → 𝒮(V₀) if k*Jk′ = 0 and their embeddings of V₀
> coincide.

**Lemma**

For any parameter of type $\mathord{\text{V.Splitting}}\left(\mathord{\text{\_}}, q\right)$ $D'$, assuming $\mathord{\text{D.kᴴ}} \cdot \mathord{\text{V.J}} \cdot \mathord{\text{D'.k}}$ equals $0$ (denoted by $\mathord{\text{hk}}$) and $\mathord{\text{D'.i}}$ equals $\mathord{\text{D.i}}$ (denoted by $\mathord{\text{hi}}$), $\mathord{\text{D'.zeroTerm}}$ equals $\mathord{\text{D.zeroTerm}}$.

$$
\begin{gathered}
\forall\, D' : \mathord{\text{V.Splitting}}\left(\mathord{\text{\_}}, q\right),\; \mathord{\text{hk}} : \mathord{\text{D.kᴴ}} \cdot \mathord{\text{V.J}} \cdot \mathord{\text{D'.k}} = 0,\; \mathord{\text{hi}} : \mathord{\text{D'.i}} = \mathord{\text{D.i}}, \\
\mathord{\text{D'.zeroTerm}} = \mathord{\text{D.zeroTerm}}
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma Space.Splitting.zeroTerm_congr (D' : V.Splitting _ q) (hk : D.kᴴ * V.J * D'.k = 0) (hi :
  D'.i = D.i) : D'.zeroTerm = D.zeroTerm
```

## `Space.exists_splitting`

> Every q×p matrix k over E with a left inverse and k*Jk = 0, J the Gram matrix of V, is the
> isotropic frame k of a splitting of V over some space V₀.

**Lemma**

For any parameter $s$, $p$, parameter of type $\mathord{\text{Space}}\left(E, q, s\right)$ $V$, parameter $k$, parameter of type $\mathord{\text{HasLeftInv}}\left(k\right)$ $\mathord{\text{hk}}$, assuming an instance of $\mathord{\text{Fintype}}.\{\text{0}\}\left(p\right)$ is available and $\mathord{\text{kᴴ}} \cdot \mathord{\text{V.J}} \cdot k$ equals $0$ (denoted by $h$), There exists parameter $m$, $\mathord{\text{s₀}}$, $\mathord{\text{V₀}}$, $D$ such that $\left(D : \mathord{\text{V.Splitting}}\left(\left(\mathord{\text{V₀}} : \mathord{\text{Space}}\left(E, \mathord{\text{Fin}}\left(m\right), \mathord{\text{s₀}}\right)\right), p\right)\right).k$ equals $k$.

$$
\begin{gathered}
\forall\, s, p,\; \left[\mathord{\text{Fintype}}.\{\text{0}\}\left(p\right)\right],\; V : \mathord{\text{Space}}\left(E, q, s\right),\; k,\; \mathord{\text{hk}} : \mathord{\text{HasLeftInv}}\left(k\right),\; h : \mathord{\text{kᴴ}} \cdot \mathord{\text{V.J}} \cdot k = 0, \\
\exists\, m, \mathord{\text{s₀}}, \mathord{\text{V₀}}, D,\quad \left(D : \mathord{\text{V.Splitting}}\left(\left(\mathord{\text{V₀}} : \mathord{\text{Space}}\left(E, \mathord{\text{Fin}}\left(m\right), \mathord{\text{s₀}}\right)\right), p\right)\right).k = k
\end{gathered}
$$

**Lean declaration (line 65)**

```lean
lemma Space.exists_splitting {s p} [Fintype.{0} p] (V : Space E q s) {k} (hk : HasLeftInv k)
    (h : kᴴ * V.J * k = 0) : ∃ m s₀ V₀ D, (D : V.Splitting (V₀ : Space E (Fin m) s₀) p).k = k
```

## `IsBaseAdapted`

> The splitting is adapted: the adelic frame (l, k, ι) has orthonormal columns at every
> infinite place and integral entries at every finite place.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 88)**

```lean
class IsBaseAdapted {m p : Type} [Fintype n] [Fintype m] [Fintype p] {s t} {V' : Space E m t} {V :
  Space E n s} (D : V'.Splitting V p) where
  isOrthoIntegral : IsOrthoIntegral ((D.lAdelic.fromCols D.kAdelic).fromCols D.iAdelic)
```

## `removePlanes`

> The tautological splitting over V of the sum of p hyperbolic planes and V.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 93)**

```lean
noncomputable def removePlanes : (hypSum p V).Splitting V p := by
  use (fromRows 0 1).fromRows 0, (fromRows 1 0).fromRows 0, fromRows 0 1 <;> simp +arith [hypSum]
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{IsBaseAdapted}}\left(\mathord{\text{removePlanes}}\left(p, V\right)\right)$.

$$
\mathord{\text{IsBaseAdapted}}\left(\mathord{\text{removePlanes}}\left(p, V\right)\right)
$$

**Lean declaration (line 96)**

```lean
instance : IsBaseAdapted (removePlanes p V)
```

## Lean context

```lean
open Classical ComplexOrder Fintype MatMul Matrix Sgn Space Splitting

attribute [local simp] Splitting.comp Splitting.zeroTerm_apply iAdelic kAdelic Space.ratMap
  funext_iff

variable {E n n₀ p n₁ q : Type*} [Field E] [CMType E] [Fintype n] {s : n → ℤˣ} [Fintype n₀]
  {s₀ : n₀ → ℤˣ} {V : Space E n s} {V₀ : Space E n₀ s₀} [Fintype n₁]
  {s₁ : n₁ → ℤˣ} {V₁ : Space E n₁ s₁}

variable (V V₀)

variable [Fintype p] [Fintype q]

variable {V V₀} [WeilData E] (D : V.Splitting V₀ p) (D' : V₀.Splitting V₁ q)

omit [WeilData E] in

variable {E : Type} [Field.{0} E] [CMType E] [WeilData E] {n : Type} (p : Type) [Fintype n]
  [Fintype.{0} p] {s : n → ℤˣ} (V : Space E n s)
```
