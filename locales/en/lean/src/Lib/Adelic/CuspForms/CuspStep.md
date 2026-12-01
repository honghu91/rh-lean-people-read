# Mathematical notes on `CuspStep.lean`

Source file `src/Lib/Adelic/CuspForms/CuspStep.lean`

Declarations identified: 9.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms
> (known result; see Lib.Adelic.CuspForms.Petersson).
> 
> This file: Parametrisation and product rule of the unipotent radical; norm bounds for integral
> matrices. Deep in the cusp a cuspidal function is bounded by its oscillation, explicit depth.

## `radicalElem`

> For n × n matrices J, T over a commutative ring with involution, the matrix 1 + 2(T − Tᴴ −
> TᴴJT)J.

**Definition**

define $\mathord{\text{radicalElem}}$ as $1 + 2 \cdot \left(\left(T - \mathord{\text{Tᴴ}} - \mathord{\text{Tᴴ}} \cdot J' \cdot T\right) \cdot J'\right)$.

$$
\mathord{\text{radicalElem}} = 1 + 2 \cdot \left(\left(T - \mathord{\text{Tᴴ}} - \mathord{\text{Tᴴ}} \cdot J' \cdot T\right) \cdot J'\right)
$$

**Lean declaration (line 19)**

```lean
noncomputable def radicalElem := 1 + 2 * ((T - Tᴴ - Tᴴ * J' * T) * J')
```

## `radicalElem_spec`

> Let J be hermitian invertible, aᴴJa = aᴴJy = 0, ye + 2bsaᴴJ = 1, (u, 1) ∈ `dilationGroup` a, r
> any map. For some c, d, x = ex((a·r(d) − y·r(c))saᴴ) is unitary, (x, 1) ∈ `dilationGroup` a, xu =
> ex((y(c − r(c)) − a(d − r(d)))saᴴ), ex = `Reduction.radicalElem`.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 26)**

```lean
lemma radicalElem_spec {u : U J} (hu : (u, 1) ∈ dilationGroup a) (hJ : Jᴴ = J) (hJ' : IsUnit J) b s
  (r : _ → _) (ha : aᴴ * (J * a) = 0) (hy : aᴴ * (J * y) = 0) (h : y * e + 2 * b * s * aᴴ * J = 1) :
  ∃ c d, let x := radicalElem J ((a * r d - y * r c) * s * aᴴ)
  ∃ h, (U.of hJ' x h, 1) ∈ dilationGroup a ∧ x * u =
    radicalElem J ((y * (c - r c) - a * (d - r d)) * s * aᴴ) :=
  have R {w} (g : aᴴ * (J * w) = 0) (z : Matrix n n R) := by simpa [← eq_sub_iff_add_eq, hJ, hu.1]
    using congr(($h, $g, $gᴴ, $(u.2), $(u.2) * a, ($(u.2) * a)ᴴ, $hᴴ) <• z)
  let c := e * (u - 1 - a * (b * s)ᴴ * J * u) * b
  have : u = radicalElem J (y * c * s * aᴴ) := hJ'.mul_left_cancel (hJ'.mul_right_cancel (by
    linear_combination (norm := (simp [c, R ha]; grind))
      (e - 2 * c * s * aᴴ * J)ᴴ * hu.2 _ _ hy hy * e * J))
  ⟨c, -(y * r c * s)ᴴ * J * y * c, by simp +contextual [dilationGroup, Subgroup.ofDiv, *]; grind
    [R hy 1]⟩
```

## `IsIntBounded`

> The adelic matrix a is integral at all finite places and has operator norm at most r at each
> infinite place.

**Definition of the proposition**

$\mathord{\text{RingHom.snd}}\,\ldots.\mathord{\text{mapMatrix}}\left(a'\right)$ belongs to $\mathord{\text{Ô}}\left(E\right).\mathord{\text{matrix}}$ and (For any parameter $w$, $\left\lVert \mathord{\text{evalInf}}\left(w\right).\mathord{\text{mapMatrix}}\left(a'\right) \right\rVert$ is less than or equal to $r'$).

$$
\mathord{\text{RingHom.snd}}\,\ldots.\mathord{\text{mapMatrix}}\left(a'\right) \in \mathord{\text{Ô}}\left(E\right).\mathord{\text{matrix}} \land \left(\forall\, w,\quad \left\lVert \mathord{\text{evalInf}}\left(w\right).\mathord{\text{mapMatrix}}\left(a'\right) \right\rVert \le r'\right)
$$

**Lean declaration (line 44)**

```lean
def IsIntBounded := (RingHom.snd ..).mapMatrix a' ∈ (Ô E).matrix ∧ ∀ w, ‖(evalInf w).mapMatrix a'‖ ≤
  r'
```

## `IsIntBounded.star`

**Lemma**

For any parameter of type $\mathord{\text{IsIntBounded}}\left(r, a\right)$ $h$, $\mathord{\text{IsIntBounded}}\left(r, \mathord{\text{aᴴ}}\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsIntBounded}}\left(r, a\right), \\
\mathord{\text{IsIntBounded}}\left(r, \mathord{\text{aᴴ}}\right)
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma IsIntBounded.star (h : IsIntBounded r a) :
    IsIntBounded r aᴴ
```

## `IsIntBounded.nsmul`

**Lemma**

For any parameter of type $\mathord{\text{IsIntBounded}}\left(r, a\right)$ $h$, natural number $M$, $\mathord{\text{IsIntBounded}}\left(M \cdot r, M \cdot a\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsIntBounded}}\left(r, a\right),\; M\in \mathbb{N}, \\
\mathord{\text{IsIntBounded}}\left(M \cdot r, M \cdot a\right)
\end{gathered}
$$

**Lean declaration (line 50)**

```lean
lemma IsIntBounded.nsmul (h : IsIntBounded r a) (M : ℕ) :
    IsIntBounded (M * r) (M • a)
```

## `IsIntBounded.mul_and_sub`

**Lemma**

For any parameter $b$, $t$, parameter of type $\mathord{\text{IsIntBounded}}\left(r, a\right)$ $h$, if $\mathord{\text{IsIntBounded}}\left(t, b\right)$ holds, then $\mathord{\text{IsIntBounded}}\left(r \cdot t, a \cdot b\right)$ holds and $\mathord{\text{IsIntBounded}}\left(r + t, a - b\right)$ holds.

$$
\begin{gathered}
\forall\, b, t,\; h : \mathord{\text{IsIntBounded}}\left(r, a\right), \\
\mathord{\text{IsIntBounded}}\left(t, b\right)\;\Longrightarrow \\
\mathord{\text{IsIntBounded}}\left(r \cdot t, a \cdot b\right) \land \mathord{\text{IsIntBounded}}\left(r + t, a - b\right)
\end{gathered}
$$

**Lean declaration (line 53)**

```lean
lemma IsIntBounded.mul_and_sub {b t} (h : IsIntBounded r a) : IsIntBounded t b →
  IsIntBounded (r * t) (a * b) ∧ IsIntBounded (r + t) (a - b)
```

## `_root_.cuspConst`

> The real number 8fn·rd(E) + 12n⁶[E:ℚ]²N + 1, with f the number of infinite places of E,
> rd(E) its root discriminant and n the rank.

**Definition**

define $\mathord{\text{\_root\_.cuspConst}}$ as $8 \cdot \left(\mathord{\text{numInfPlaces}}\left(E\right) \cdot \mathord{\text{card}}\left(n\right)\right) \cdot \mathord{\text{rootDiscr}}\left(E\right) + \left(48 \cdot \mathord{\text{card}}\left(n\right)^{6} \cdot \mathord{\text{numInfPlaces}}\left(E\right)^{2} \cdot N + 1\right)$.

$$
\mathord{\text{\_root\_.cuspConst}} = 8 \cdot \left(\mathord{\text{numInfPlaces}}\left(E\right) \cdot \mathord{\text{card}}\left(n\right)\right) \cdot \mathord{\text{rootDiscr}}\left(E\right) + \left(48 \cdot \mathord{\text{card}}\left(n\right)^{6} \cdot \mathord{\text{numInfPlaces}}\left(E\right)^{2} \cdot N + 1\right)
$$

**Lean declaration (line 62)**

```lean
noncomputable def _root_.cuspConst := 8 * (numInfPlaces E * card n) * rootDiscr E +
    (48 * card n ^ 6 * numInfPlaces E ^ 2 * N + 1)
```

## `_root_.one_le_cuspConst`

**Lemma**

$1$ is less than or equal to $\mathord{\text{cuspConst}}\left(E, n, N\right)$.

$$
1 \le \mathord{\text{cuspConst}}\left(E, n, N\right)
$$

**Lean declaration (line 65)**

```lean
lemma _root_.one_le_cuspConst : 1 ≤
  cuspConst E n N
```

## `_root_.Space.IsForm.norm_le_of_firstMinimum_lt`

> Let F be a form of level K(M), its type a cusp kernel, N ≠ 0 in the different, κ =
> `cuspConst`, 0 < δ ≤ 1, λ(g) < (δ/(Mκ²))ⁿ. If |F(gx) − F(g)| ≤ C for real x with all ‖x_w −
> 1‖ ≤ δ, then |F(g)| ≤ C.

**Lemma**

For any parameter of type $\mathord{\text{V.IsForm}}\left(e, F\right)$ $\mathord{\text{hF}}$, parameter of type $\mathord{\text{IsCuspKernel}}\left(B, e\right)$ $\mathord{\text{he}}$, parameter $N$, natural number $M$, parameter of type $\mathord{\text{HasLevel}}\left(F, \mathord{\text{principalLevel}}\left(n, M\right)\right)$ $\mathord{\text{hK}}$, parameter $\delta$, parameter $g$, $C$, assuming $N$ is nonzero and $\uparrow N$ belongs to $\mathord{\text{differentIdeal}}\left(\mathbb{Z}, \mathord{\text{𝓞}}\left(E\right)\right)$ (denoted by $\mathord{\text{hN'}}$) and $M$ does not equal $0$ (denoted by $\mathord{\text{hM}}$) and $0$ is less than $\delta$ (denoted by $\mathord{\text{h0}}$) and $\delta$ is less than or equal to $1$ (denoted by $\mathord{\text{h1}}$) and $\mathord{\text{V.move}}\left(g\right).\mathord{\text{firstMinimum}}$ is less than $\frac{\delta}{M \cdot \mathord{\text{cuspConst}}\left(E, n, N\right)^{2}}^{\mathord{\text{card}}\left(n\right)}$ (denoted by $h$) and For any parameter $x$, if $\mathord{\text{dist}}\left(x, 1\right)$ is less than or equal to $\delta$, then $\left\lVert F\left(g \cdot \left(x, 1\right)\right) - F\left(g\right) \right\rVert$ is less than or equal to $C$ (denoted by $c$), $\left\lVert F\left(g\right) \right\rVert$ is less than or equal to $C$.

$$
\begin{gathered}
\forall\, \mathord{\text{hF}} : \mathord{\text{V.IsForm}}\left(e, F\right),\; \mathord{\text{he}} : \mathord{\text{IsCuspKernel}}\left(B, e\right),\; N,\; \left[N\ne 0\right],\; \mathord{\text{hN'}} : \uparrow N \in \mathord{\text{differentIdeal}}\left(\mathbb{Z}, \mathord{\text{𝓞}}\left(E\right)\right),\; M\in \mathbb{N},\; \mathord{\text{hM}} : M \ne 0,\; \mathord{\text{hK}} : \mathord{\text{HasLevel}}\left(F, \mathord{\text{principalLevel}}\left(n, M\right)\right),\; \delta,\; \mathord{\text{h0}} : 0 < \delta,\; \mathord{\text{h1}} : \delta \le 1,\; g, C,\; h : \mathord{\text{V.move}}\left(g\right).\mathord{\text{firstMinimum}} < \frac{\delta}{M \cdot \mathord{\text{cuspConst}}\left(E, n, N\right)^{2}}^{\mathord{\text{card}}\left(n\right)},\; c : \forall\, x,\quad \mathord{\text{dist}}\left(x, 1\right) \le \delta \Longrightarrow \left\lVert F\left(g \cdot \left(x, 1\right)\right) - F\left(g\right) \right\rVert \le C, \\
\left\lVert F\left(g\right) \right\rVert \le C
\end{gathered}
$$

**Lean declaration (line 78)**

```lean
lemma _root_.Space.IsForm.norm_le_of_firstMinimum_lt (hF : V.IsForm e F) (he :
  IsCuspKernel B e) {N} [NeZero N] (hN' : ↑N ∈ differentIdeal ℤ (𝓞 E)) {M : ℕ} (hM : M ≠ 0) (hK :
  HasLevel F (principalLevel n M)) {δ} (h0 : 0 < δ) (h1 : δ ≤ 1) {g C} (h :
  (V.move g).firstMinimum < (δ / (M * cuspConst E n N ^ 2)) ^ card n)
  (c : ∀ x, dist x 1 ≤ δ → ‖F (g * (x, 1)) - F g‖ ≤ C) : ‖F g‖ ≤ C
```

## Lean context

```lean
open Finset Fintype G Matrix NumberField RightActions Submodule Norms.L2Operator

namespace Reduction

variable {n R} [Fintype n] [CommRing R] [StarRing R] {J a y e : Matrix n n R} (J' T : Matrix n n R)

attribute [scoped simp] radicalElem two_mul mul_sub mul_add sub_mul add_mul mul_assoc

variable {E} [Field E] [CMType E] {r} {a : Matrix n n (𝔸 E)} (r') (a' : Matrix n n (𝔸 E))

variable (E n : Type) [Field E] [CMType E] [Fintype n] (N : ℕ) {s} {V : Space E n s} {F B}
  {e : GInf E s → ℂ}

open Reduction

attribute [local simp] diagonal_natCast Matrix.map_add Matrix.map_natCast Matrix.map_sub
  IsIntBounded Space.map_J

variable {E n}
```
