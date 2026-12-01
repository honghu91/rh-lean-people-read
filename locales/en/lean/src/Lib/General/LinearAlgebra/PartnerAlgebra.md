# Mathematical notes on `PartnerAlgebra.lean`

Source file `src/Lib/General/LinearAlgebra/PartnerAlgebra.lean`

Declarations identified: 18.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of linear algebra and matrices (textbook or folklore).
> 
> Part of: Tower property: constant term of a theta lift along an isotropic line (known result; see
> Lib.SiegelWeil.Tower.LargeSideConstantTerm).
> 
> This file: Primitive matrices extend to bases; partner data and their laws under integral
> matrices.

## `invLastRows`

> For k in GL_n(R) and the indices split as b ⊔ a, the rows of k⁻¹ indexed by a.

**Abbreviation**

define $\mathord{\text{invLastRows}}$ as $k^{-1}.1.\mathord{\text{submatrix}}\left(e \circ \mathord{\text{.inr}}, \mathord{\text{id}}\right)$.

$$
\mathord{\text{invLastRows}} = k^{-1}.1.\mathord{\text{submatrix}}\left(e \circ \mathord{\text{.inr}}, \mathord{\text{id}}\right)
$$

**Lean declaration (line 20)**

```lean
abbrev invLastRows := k⁻¹.1.submatrix (e ∘ .inr) id
```

## `firstCols`

> For k in GL_n(R) and the indices split as b ⊔ a, the columns of k indexed by b.

**Abbreviation**

define $\mathord{\text{firstCols}}$ as $\mathord{\text{k.1.submatrix}}\left(\mathord{\text{id}}, e \circ \mathord{\text{.inl}}\right)$.

$$
\mathord{\text{firstCols}} = \mathord{\text{k.1.submatrix}}\left(\mathord{\text{id}}, e \circ \mathord{\text{.inl}}\right)
$$

**Lean declaration (line 23)**

```lean
abbrev firstCols := k.1.submatrix id (e ∘ .inl)
```

## `IsPartner`

> Φ vanishes off the matrices x_k, Ψ off the y_k (k in GL_n(O); `invLastRows`, `firstCols`), and
> Φ(x_k) = χ(det k)Ψ(y_k) for all such k.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 27)**

```lean
structure IsPartner (χ : MulChar R ℂ) (Φ Ψ : _ → ℂ) where
  supp_left x : Φ x ≠ 0 → ∃ k ∈ intGL n O, x = invLastRows e k
  supp_right y : Ψ y ≠ 0 → ∃ k ∈ intGL n O, y = firstCols e k
  apply_eq : ∀ k ∈ intGL n O, Φ (invLastRows e k) = χ k.1.det * Ψ (firstCols e k)
```

## `invFirstRows`

> For an invertible matrix k and a splitting of the indices into two blocks, the rows of k⁻¹
> indexed by the first block.

**Abbreviation**

define $\mathord{\text{invFirstRows}}$ as $k^{-1}.1.\mathord{\text{submatrix}}\left(e \circ \mathord{\text{.inl}}, \mathord{\text{id}}\right)$.

$$
\mathord{\text{invFirstRows}} = k^{-1}.1.\mathord{\text{submatrix}}\left(e \circ \mathord{\text{.inl}}, \mathord{\text{id}}\right)
$$

**Lean declaration (line 38)**

```lean
abbrev invFirstRows := k⁻¹.1.submatrix (e ∘ .inl) id
```

## `invFirstRows_mul_firstCols`

**Lemma**

$\mathord{\text{invFirstRows}}\left(e, k\right) \cdot \mathord{\text{firstCols}}\left(e, k\right)$ equals $1$.

$$
\mathord{\text{invFirstRows}}\left(e, k\right) \cdot \mathord{\text{firstCols}}\left(e, k\right) = 1
$$

**Lean declaration (line 41)**

```lean
lemma invFirstRows_mul_firstCols : invFirstRows e k * firstCols e k = 1
```

## `hasLeftInv_invLastRows_transpose`

**Lemma**

$\mathord{\text{HasLeftInv}}\left(\mathord{\text{invLastRows}}\left(e, k\right), \mathord{\text{ᵀ}}\right)$ holds.

$$
\mathord{\text{HasLeftInv}}\left(\mathord{\text{invLastRows}}\left(e, k\right), \mathord{\text{ᵀ}}\right)
$$

**Lean declaration (line 44)**

```lean
lemma hasLeftInv_invLastRows_transpose : HasLeftInv (invLastRows e k)ᵀ
```

## `IsPrimitiveMatrix.mul_iff`

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(b, a, R\right)$ $x$, if $\mathord{\text{IsPrimitiveMatrix}}\left(O, y\right)$ holds, then $\mathord{\text{IsPrimitiveMatrix}}\left(O, y \cdot x\right)$ holds if and only if $\mathord{\text{IsPrimitiveMatrix}}\left(O, x\right)$ holds.

$$
\begin{gathered}
\forall\, x : \mathord{\text{Matrix}}\left(b, a, R\right), \\
\mathord{\text{IsPrimitiveMatrix}}\left(O, y\right)\;\Longrightarrow \\
\mathord{\text{IsPrimitiveMatrix}}\left(O, y \cdot x\right) \iff \mathord{\text{IsPrimitiveMatrix}}\left(O, x\right)
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma IsPrimitiveMatrix.mul_iff {x : Matrix b a R} : IsPrimitiveMatrix O y →
  (IsPrimitiveMatrix O (y * x) ↔ IsPrimitiveMatrix O x)
```

## `isPrimitiveMatrix_iff_mem_intGL`

**Lemma**

$\mathord{\text{IsPrimitiveMatrix}}\left(O, \mathord{\text{k.1}}\right)$ holds if and only if $k$ belongs to $\mathord{\text{intGL}}\left(n, O\right)$.

$$
\mathord{\text{IsPrimitiveMatrix}}\left(O, \mathord{\text{k.1}}\right) \iff k \in \mathord{\text{intGL}}\left(n, O\right)
$$

**Lean declaration (line 52)**

```lean
lemma isPrimitiveMatrix_iff_mem_intGL : IsPrimitiveMatrix O k.1 ↔
  k ∈ intGL n O
```

## `isPrimitiveMatrix_firstCols`

**Lemma**

For any parameter $k$, assuming $k$ belongs to $\mathord{\text{intGL}}\left(n, O\right)$ (denoted by $\mathord{\text{hk}}$), $\mathord{\text{IsPrimitiveMatrix}}\left(O, \mathord{\text{firstCols}}\left(e, k\right)\right)$ holds.

$$
\begin{gathered}
\forall\, k,\; \mathord{\text{hk}} : k \in \mathord{\text{intGL}}\left(n, O\right), \\
\mathord{\text{IsPrimitiveMatrix}}\left(O, \mathord{\text{firstCols}}\left(e, k\right)\right)
\end{gathered}
$$

**Lean declaration (line 56)**

```lean
lemma isPrimitiveMatrix_firstCols {k} (hk : k ∈ intGL n O) :
  IsPrimitiveMatrix O (firstCols e k)
```

## `exists_invLastRows_iff_transpose`

**Lemma**

For any parameter $x$, (There exists parameter $k$ such that $k$ belongs to $\mathord{\text{intGL}}\left(n, O\right)$ and $x$ equals $\mathord{\text{invLastRows}}\left(e, k\right)$) if and only if (There exists parameter $k$ such that $k$ belongs to $\mathord{\text{intGL}}\left(n, O\right)$ and $\mathord{\text{xᵀ}}$ equals $\mathord{\text{firstCols}}\left(\mathord{\text{.trans}}\left(\mathord{\text{.sumComm}}\,\ldots, e\right), k\right)$).

$$
\begin{gathered}
\forall\, x, \\
\left(\exists\, k,\quad k \in \mathord{\text{intGL}}\left(n, O\right) \land x = \mathord{\text{invLastRows}}\left(e, k\right)\right) \iff \left(\exists\, k,\quad k \in \mathord{\text{intGL}}\left(n, O\right) \land \mathord{\text{xᵀ}} = \mathord{\text{firstCols}}\left(\mathord{\text{.trans}}\left(\mathord{\text{.sumComm}}\,\ldots, e\right), k\right)\right)
\end{gathered}
$$

**Lean declaration (line 60)**

```lean
lemma exists_invLastRows_iff_transpose {x} : (∃ k ∈ intGL n O, x = invLastRows e k) ↔
  ∃ k ∈ intGL n O, xᵀ = firstCols (.trans (.sumComm ..) e) k
```

## `det_fromRows_invLastRows`

**Lemma**

For any parameter $s$, assuming $a$ is a finite type, $\mathord{\text{fromRows}}\left(s, \mathord{\text{invLastRows}}\left(e, k\right)\right).\mathord{\text{submatrix}}\left(\mathord{\text{e.symm}}, \mathord{\text{id}}\right).\mathord{\text{det}} \cdot \mathord{\text{k.1.det}}$ equals $\left(s \cdot \mathord{\text{firstCols}}\left(e, k\right)\right).\mathord{\text{det}}$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Fintype}}\left(a\right)\right],\; s, \\
\mathord{\text{fromRows}}\left(s, \mathord{\text{invLastRows}}\left(e, k\right)\right).\mathord{\text{submatrix}}\left(\mathord{\text{e.symm}}, \mathord{\text{id}}\right).\mathord{\text{det}} \cdot \mathord{\text{k.1.det}} = \left(s \cdot \mathord{\text{firstCols}}\left(e, k\right)\right).\mathord{\text{det}}
\end{gathered}
$$

**Lean declaration (line 64)**

```lean
lemma det_fromRows_invLastRows [Fintype a] s :
  ((fromRows s (invLastRows e k)).submatrix e.symm id).det * k.1.det = (s * firstCols e k).det
```

## `invLastRows_mul_firstCols`

**Lemma**

$\mathord{\text{invLastRows}}\left(e, k\right) \cdot \mathord{\text{firstCols}}\left(e, k\right)$ equals $0$.

$$
\mathord{\text{invLastRows}}\left(e, k\right) \cdot \mathord{\text{firstCols}}\left(e, k\right) = 0
$$

**Lean declaration (line 72)**

```lean
lemma invLastRows_mul_firstCols : invLastRows e k * firstCols e k = 0
```

## `firstCols_mul_invFirstRows`

**Lemma**

assuming $\mathord{\text{invLastRows}}\left(e, k\right) \cdot y$ equals $0$ (denoted by $h$), $\mathord{\text{firstCols}}\left(e, k\right) \cdot \left(\mathord{\text{invFirstRows}}\left(e, k\right) \cdot y\right)$ equals $y$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{invLastRows}}\left(e, k\right) \cdot y = 0, \\
\mathord{\text{firstCols}}\left(e, k\right) \cdot \left(\mathord{\text{invFirstRows}}\left(e, k\right) \cdot y\right) = y
\end{gathered}
$$

**Lean declaration (line 76)**

```lean
lemma firstCols_mul_invFirstRows (h : invLastRows e k * y = 0) :
  firstCols e k * (invFirstRows e k * y) = y
```

## `exists_firstCols_eq_mul`

**Lemma**

For any parameter $O$, $g$, parameter $f$, assuming $g$ belongs to $\mathord{\text{intGL}}\left(b, O\right)$ (denoted by $\mathord{\text{hg}}$) and $f$ belongs to $\mathord{\text{intGL}}\left(a, O\right)$ (denoted by $\mathord{\text{hf}}$) and $k$ belongs to $\mathord{\text{intGL}}\left(n, O\right)$ (denoted by $\mathord{\text{hk}}$), There exists parameter $j$ such that $j$ belongs to $\mathord{\text{intGL}}\left(n, O\right)$ and ($\mathord{\text{firstCols}}\left(e, j\right)$ equals $\mathord{\text{firstCols}}\left(e, k\right) \cdot \mathord{\text{g.1}}$ and ($\mathord{\text{invLastRows}}\left(e, j\right)$ equals $\mathord{\text{f.1}} \cdot \mathord{\text{invLastRows}}\left(e, k\right)$ and $\mathord{\text{j.1.det}} \cdot \mathord{\text{f.1.det}}$ equals $\mathord{\text{k.1.det}} \cdot \mathord{\text{g.1.det}}$)).

$$
\begin{gathered}
\forall\, O, g,\; \mathord{\text{hg}} : g \in \mathord{\text{intGL}}\left(b, O\right),\; f,\; \mathord{\text{hf}} : f \in \mathord{\text{intGL}}\left(a, O\right),\; \mathord{\text{hk}} : k \in \mathord{\text{intGL}}\left(n, O\right), \\
\exists\, j,\quad j \in \mathord{\text{intGL}}\left(n, O\right) \land \mathord{\text{firstCols}}\left(e, j\right) = \mathord{\text{firstCols}}\left(e, k\right) \cdot \mathord{\text{g.1}} \land \mathord{\text{invLastRows}}\left(e, j\right) = \mathord{\text{f.1}} \cdot \mathord{\text{invLastRows}}\left(e, k\right) \land \mathord{\text{j.1.det}} \cdot \mathord{\text{f.1.det}} = \mathord{\text{k.1.det}} \cdot \mathord{\text{g.1.det}}
\end{gathered}
$$

**Lean declaration (line 80)**

```lean
lemma exists_firstCols_eq_mul O g (hg : g ∈ intGL b O) f (hf : f ∈ intGL a O) (hk : k ∈ intGL n O) :
  ∃ j ∈ intGL n O, firstCols e j = firstCols e k * g.1 ∧ invLastRows e j = f.1 * invLastRows e k ∧
  j.1.det * f.1.det = k.1.det * g.1.det
```

## `_root_.IsValuationPair.exists_firstCols_iff`

> If the subring O of R satisfies `IsValuationPair`, an n × b matrix y is the block of b-columns
> of an element of GL_n(O) exactly when y has entries in O and a left inverse over O.

**Lemma**

For any parameter of type $\mathord{\text{IsValuationPair}}\left(O\right)$ $\mathord{\text{val}}$, (There exists parameter $k$ such that $k$ belongs to $\mathord{\text{intGL}}\left(n, O\right)$ and $y$ equals $\mathord{\text{firstCols}}\left(e, k\right)$) if and only if $\mathord{\text{IsPrimitiveMatrix}}\left(O, y\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{val}} : \mathord{\text{IsValuationPair}}\left(O\right), \\
\left(\exists\, k,\quad k \in \mathord{\text{intGL}}\left(n, O\right) \land y = \mathord{\text{firstCols}}\left(e, k\right)\right) \iff \mathord{\text{IsPrimitiveMatrix}}\left(O, y\right)
\end{gathered}
$$

**Lean declaration (line 95)**

```lean
lemma _root_.IsValuationPair.exists_firstCols_iff (val : IsValuationPair O) : (∃ k ∈ intGL n O, y =
  firstCols e k) ↔ IsPrimitiveMatrix O y
```

## `lift_of_reduction`

**Lemma**

For any parameter of type $\mathord{\text{Subring}}\left(F\right)$ $O$, parameter of type $O \mathbin{\text{→+*}} R$ $\pi$, parameter of type $\mathord{\text{IsLocalHom}}\left(\pi\right)$ $\mathord{\text{\_}}$, parameter of type $\mathord{\text{Surjective}}\left(\pi\right)$ $\mathord{\text{hπ}}$, parameter $\mathord{\text{χ'}}$, parameter of type $\mathord{\text{IsPartner}}\left(\top, e, \chi, \Phi, \Psi\right)$ $h$, assuming For any parameter $u$, if $\mathord{\text{IsUnit}}\left(u\right)$ holds, then $\mathord{\text{χ'}}\left(u\right)$ equals $\chi\left(\pi\left(u\right)\right)$ (denoted by $\mathord{\text{hχ}}$), $\mathord{\text{IsPartner}}\left(O, e, \mathord{\text{χ'}}, \mathord{\text{liftIntegralFn}}\left(\pi, \Phi\right), \mathord{\text{liftIntegralFn}}\left(\pi, \Psi\right)\right)$ holds.

$$
\begin{gathered}
\forall\, O : \mathord{\text{Subring}}\left(F\right),\; \pi : O \mathbin{\text{→+*}} R,\; \mathord{\text{\_}} : \mathord{\text{IsLocalHom}}\left(\pi\right),\; \mathord{\text{hπ}} : \mathord{\text{Surjective}}\left(\pi\right),\; \mathord{\text{χ'}},\; \mathord{\text{hχ}} : \forall\, u,\quad \mathord{\text{IsUnit}}\left(u\right) \Longrightarrow \mathord{\text{χ'}}\left(u\right) = \chi\left(\pi\left(u\right)\right),\; h : \mathord{\text{IsPartner}}\left(\top, e, \chi, \Phi, \Psi\right), \\
\mathord{\text{IsPartner}}\left(O, e, \mathord{\text{χ'}}, \mathord{\text{liftIntegralFn}}\left(\pi, \Phi\right), \mathord{\text{liftIntegralFn}}\left(\pi, \Psi\right)\right)
\end{gathered}
$$

**Lean declaration (line 101)**

```lean
lemma lift_of_reduction {O : Subring F} (π : O →+* R) (_ : IsLocalHom π) (hπ : Surjective π) {χ'}
  (hχ : ∀ u, IsUnit u → χ' u = χ (π u)) (h : IsPartner ⊤ e χ Φ Ψ) :
  IsPartner O e χ' (liftIntegralFn π Φ) (liftIntegralFn π Ψ)
```

## `left_mul`

> If Φ, Ψ are partners for χ, then χ(det g)·Φ(gx) = Φ(x) for all g in GL_a(O) and all a × n
> matrices x.

**Lemma**

For any parameter $g$, $x$, assuming $g$ belongs to $\mathord{\text{intGL}}\left(a, O\right)$ (denoted by $m$), $\chi\left(\mathord{\text{g.1.det}}\right) \cdot \Phi\left(\mathord{\text{g.1}} \cdot x\right)$ equals $\Phi\left(x\right)$.

$$
\begin{gathered}
\forall\, g, x,\; m : g \in \mathord{\text{intGL}}\left(a, O\right), \\
\chi\left(\mathord{\text{g.1.det}}\right) \cdot \Phi\left(\mathord{\text{g.1}} \cdot x\right) = \Phi\left(x\right)
\end{gathered}
$$

**Lean declaration (line 118)**

```lean
lemma left_mul {g x} (m : g ∈ intGL a O) : χ g.1.det * Φ (g.1 * x) = Φ x
```

## `right_mul`

**Lemma**

For any parameter $g$, parameter $y$, assuming $g$ belongs to $\mathord{\text{intGL}}\left(b, O\right)$ (denoted by $m$), $\Psi\left(y \cdot \mathord{\text{g.1}}\right) \cdot \chi\left(\mathord{\text{g.1.det}}\right)$ equals $\Psi\left(y\right)$.

$$
\begin{gathered}
\forall\, g,\; m : g \in \mathord{\text{intGL}}\left(b, O\right),\; y, \\
\Psi\left(y \cdot \mathord{\text{g.1}}\right) \cdot \chi\left(\mathord{\text{g.1.det}}\right) = \Psi\left(y\right)
\end{gathered}
$$

**Lean declaration (line 121)**

```lean
lemma right_mul g (m : g ∈ intGL b O) y : Ψ (y * g.1) * χ g.1.det = Ψ y
```

## Lean context

```lean
noncomputable section

open Matrix Function MatMul

variable {R a b n : Type} [CommRing R] [Fintype b] [Fintype n] (O : Subring R)
  {y : Matrix n b R} (e : b ⊕ a ≃ n) (k : GL n R)

variable {O}

attribute [local simp ←] submatrix_mul ext_iff map_inv

attribute [local simp] mem_intGL liftIntegralFn extend

omit [Fintype b] in

omit [Fintype b] in

omit [Fintype b] in

omit [Fintype b] in

omit [Fintype b] in

variable [Fintype a]

namespace IsPartner

attribute [scoped grind] IsPartner Units.val_one det_one coe_units_inv isUnits_det_units one_mem
  invFirstRows_mul_firstCols firstCols_mul_invFirstRows invLastRows_mul_firstCols
  isPrimitiveMatrix_firstCols isPrimitiveMatrix_iff

attribute [scoped grind =_] det_fromRows_invLastRows isPrimitiveMatrix_iff_mem_intGL

variable {e χ Φ Ψ F} [CommRing F] (h : IsPartner O e χ Φ Ψ)

include h
```
