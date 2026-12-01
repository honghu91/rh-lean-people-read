# Mathematical notes on `HeckeCounts.lean`

Source file `src/Lib/LocalGL/Iwahori/HeckeCounts.lean`

Declarations identified: 15.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Exponents, U-operators and spherical vectors at pro-p Iwahori level; conjugacy in I t I
> (known result; see Lib.LocalGL.Tadic.ChainLemma).
> 
> This file: Degree of I t I; spherical T_j acts on exponents by elementary symmetric functions.

## `iwahoriDegree`

> The number ∏_{i<j} ‖t_j/t_i‖ for a family t of units of E_w; for dominant t it is the factor
> in `hecke_dominant_eq_iwahoriDegree_smul`.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 24)**

```lean
@[simp] noncomputable def iwahoriDegree : ℂ := ∏ p with Prod.fst p < p.2, ‖(t p.2 / t p.1).1‖
```

## `hecke_dominant_eq_iwahoriDegree_smul`

> For ρ a smooth representation of GL_N(E_w), t dominant and x fixed by the pro-p Iwahori
> subgroup I₁, the Hecke operator of the double coset I₁tI₁ sends x to ∏_{i<j} |t_j/t_i| · U_t
> x.

**Lemma**

For any parameter $t$, assuming an instance of $\mathord{\text{IsSmoothRep}}\left(\rho\right)$ is available and $t$ belongs to $\mathord{\text{dominantTorus}}$ (denoted by $\mathord{\text{ht}}$) and $x$ belongs to $\mathord{\text{levelSpace}}\left(\rho, \mathord{\text{proIwahori}}\right)$ (denoted by $\mathord{\text{hx}}$), $\mathord{\text{heckeFun}}\left(\rho, \mathord{\text{proIwahori}}, \mathord{\text{iwahoriDoubleCoset}}\left(t\right).\mathord{\text{indicator}}\left(1\right), x\right)$ equals $\mathord{\text{iwahoriDegree}}\left(t\right) \cdot \mathord{\text{compactMean}}\left(\rho, \mathord{\text{proIwahori}}, \rho\left(\mathord{\text{diagGL}}\left(t\right), x\right)\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsSmoothRep}}\left(\rho\right)\right],\; t,\; \mathord{\text{ht}} : t \in \mathord{\text{dominantTorus}},\; \mathord{\text{hx}} : x \in \mathord{\text{levelSpace}}\left(\rho, \mathord{\text{proIwahori}}\right), \\
\mathord{\text{heckeFun}}\left(\rho, \mathord{\text{proIwahori}}, \mathord{\text{iwahoriDoubleCoset}}\left(t\right).\mathord{\text{indicator}}\left(1\right), x\right) = \mathord{\text{iwahoriDegree}}\left(t\right) \cdot \mathord{\text{compactMean}}\left(\rho, \mathord{\text{proIwahori}}, \rho\left(\mathord{\text{diagGL}}\left(t\right), x\right)\right)
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
@[simp↓] lemma hecke_dominant_eq_iwahoriDegree_smul [IsSmoothRep ρ] {t} (ht :
  t ∈ dominantTorus) (hx : x ∈ levelSpace ρ proIwahori) : heckeFun ρ proIwahori ((iwahoriDoubleCoset
  t).indicator 1) x = iwahoriDegree t • compactMean ρ proIwahori (ρ (diagGL t) x)
```

## `coe_normAbsChar_locField`

**Lemma**

For any parameter of type $\mathord{\text{LocField}}\left(w, \mathord{\text{ˣ}}\right)$ $x$, $\mathord{\text{normAbsChar}}\left(x\right).1$ equals $\left\lVert \mathord{\text{x.1}} \right\rVert$.

$$
\begin{gathered}
\forall\, x : \mathord{\text{LocField}}\left(w, \mathord{\text{ˣ}}\right), \\
\mathord{\text{normAbsChar}}\left(x\right).1 = \left\lVert \mathord{\text{x.1}} \right\rVert
\end{gathered}
$$

**Lean declaration (line 61)**

```lean
lemma coe_normAbsChar_locField (x : (LocField w)ˣ) :
  (normAbsChar x).1 = ‖x.1‖
```

## `heckeCoset_mulSingle_zero_eq`

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 64)**

```lean
lemma heckeCoset_mulSingle_zero_eq (hϖ : v ϖ.1 = exp (-1)) [IsSmoothRep ρ] [NeZero N] (h :
  x ∈ levelSpace ρ proIwahori) : let t := mulSingle 0 ϖ; t ∈ dominantTorus ∧ heckeCoset ρ proIwahori
    (diagGL t) x = (w.q : ℂ) ^ (N - 1) • compactMean ρ proIwahori (ρ (diagGL t) x) := by
  cases N <;> simp_all +decide [heckeCoset, dominantTorus, Monotone, norm_locField_eq_q_zpow,
    prod_filter, forall_fin_succ, Fintype.prod_prod_type, prod_univ_succ, univ_eq_empty]
```

## `partialCosets`

> The g in `basicDoubleCoset` (the double coset of the j-th Hecke operator) whose lattice g𝒪^N
> contains the first r basis vectors, i.e. the first r columns of g⁻¹ are integral.

**Definition**

Given parameter $r$, $j$, define $\mathord{\text{partialCosets}}\left(r, j\right)$ as $\left\{ g \in \mathord{\text{basicDoubleCoset}}\left(\mathord{\text{Fin}}\left(N\right), w, j\right) \;\middle|\; \forall\, b, a,\quad \mathord{\text{b.1}} < r \Longrightarrow v\left(g^{-1}\left(a, b\right)\right) \le 1 \right\}$.

$$
\mathord{\text{partialCosets}}\left(r, j\right) = \left\{ g \in \mathord{\text{basicDoubleCoset}}\left(\mathord{\text{Fin}}\left(N\right), w, j\right) \;\middle|\; \forall\, b, a,\quad \mathord{\text{b.1}} < r \Longrightarrow v\left(g^{-1}\left(a, b\right)\right) \le 1 \right\}
$$

**Lean declaration (line 72)**

```lean
def partialCosets r j := {g ∈ basicDoubleCoset (Fin N) w j | ∀ b a, b.1 < r → v (g⁻¹ a b) ≤ 1}
```

## `partialHecke`

> The sum of ρ(g) over the lattices g𝒪^N of `partialCosets` r j: the operator T^r_j.

**Definition**

Given parameter $r$, $j$, define $\mathord{\text{partialHecke}}\left(r, j\right)$ as $\mathord{\text{heckeFun}}\left(\rho, \mathord{\text{Kw}}\,\ldots, \mathord{\text{partialCosets}}\left(r, j\right).\mathord{\text{indicator}}\left(1\right)\right)$.

$$
\mathord{\text{partialHecke}}\left(r, j\right) = \mathord{\text{heckeFun}}\left(\rho, \mathord{\text{Kw}}\,\ldots, \mathord{\text{partialCosets}}\left(r, j\right).\mathord{\text{indicator}}\left(1\right)\right)
$$

**Lean declaration (line 76)**

```lean
noncomputable def partialHecke r j := heckeFun ρ (Kw ..) ((partialCosets r j).indicator 1)
```

## `mul_mem_partialCosets_iff`

**Lemma**

$\left(k \in \mathord{\text{blockParahoric}}\left(\left(\mathord{\cdot} + 1 - m\right)\right) \to \left(k \cdot g \in \mathord{\text{partialCosets}}\left(m, j\right) \iff g \in \mathord{\text{partialCosets}}\left(m, j\right)\right)\right)$ holds and (if $k$ belongs to $\mathord{\text{Kw}}\left(\mathord{\text{Fin}}\left(N\right), w\right)$, then $g \cdot k$ belongs to $\mathord{\text{partialCosets}}\left(m, j\right)$ if and only if $g$ belongs to $\mathord{\text{partialCosets}}\left(m, j\right)$).

$$
\left(k \in \mathord{\text{blockParahoric}}\left(\left(\mathord{\cdot} + 1 - m\right)\right) \to \left(k \cdot g \in \mathord{\text{partialCosets}}\left(m, j\right) \iff g \in \mathord{\text{partialCosets}}\left(m, j\right)\right)\right) \land \left(k \in \mathord{\text{Kw}}\left(\mathord{\text{Fin}}\left(N\right), w\right) \Longrightarrow \left(g \cdot k \in \mathord{\text{partialCosets}}\left(m, j\right) \iff g \in \mathord{\text{partialCosets}}\left(m, j\right)\right)\right)
$$

**Lean declaration (line 78)**

```lean
@[simp] lemma mul_mem_partialCosets_iff : (k ∈ blockParahoric (· + 1 - m) →
  (k * g ∈ partialCosets m j ↔ g ∈ partialCosets m j)) ∧
  (k ∈ Kw (Fin N) w → (g * k ∈ partialCosets m j ↔ g ∈ partialCosets m j))
```

## `hasFiniteCosets_partialCosets`

**Lemma**

$\mathord{\text{HasFiniteCosets}}\left(\left(A := \mathbb{C}\right), \mathord{\text{Kw}}\left(\mathord{\text{Fin}}\left(N\right), w\right), \mathord{\text{partialCosets}}\left(m, j\right).\mathord{\text{indicator}}\left(1\right)\right)$ holds.

$$
\mathord{\text{HasFiniteCosets}}\left(\left(A := \mathbb{C}\right), \mathord{\text{Kw}}\left(\mathord{\text{Fin}}\left(N\right), w\right), \mathord{\text{partialCosets}}\left(m, j\right).\mathord{\text{indicator}}\left(1\right)\right)
$$

**Lean declaration (line 88)**

```lean
lemma hasFiniteCosets_partialCosets : HasFiniteCosets (A := ℂ) (Kw (Fin N) w)
  ((partialCosets m j).indicator 1)
```

## `partialHecke_zero_eq_heckeGL`

> T⁰_j = T_j: with no condition on basis vectors (r = 0), the operator summing ρ over the
> cosets of `partialCosets` is the j-th Hecke operator of GL_N(E_w).

**Lemma**

$\mathord{\text{partialHecke}}\left(\rho, 0, j\right)$ equals $\mathord{\text{heckeGL}}\left(\rho, j\right)$.

$$
\mathord{\text{partialHecke}}\left(\rho, 0, j\right) = \mathord{\text{heckeGL}}\left(\rho, j\right)
$$

**Lean declaration (line 94)**

```lean
lemma partialHecke_zero_eq_heckeGL : partialHecke ρ 0 j =
  heckeGL ρ j
```

## `partialHecke_top_eq_zero`

**Lemma**

$\mathord{\text{partialHecke}}\left(\rho, N, j + 1\right)$ equals $0$.

$$
\mathord{\text{partialHecke}}\left(\rho, N, j + 1\right) = 0
$$

**Lean declaration (line 97)**

```lean
@[simp] lemma partialHecke_top_eq_zero : partialHecke ρ N (j + 1) = 0
```

## `partialHecke_mem_levelSpace`

**Lemma**

$\mathord{\text{partialHecke}}\left(\rho, m, j, x\right)$ belongs to $\mathord{\text{levelSpace}}\left(\rho, \left(\mathord{\text{blockParahoric}}\left(\left(\mathord{\cdot} + 1 - m\right)\right)\right)\right)$.

$$
\mathord{\text{partialHecke}}\left(\rho, m, j, x\right) \in \mathord{\text{levelSpace}}\left(\rho, \left(\mathord{\text{blockParahoric}}\left(\left(\mathord{\cdot} + 1 - m\right)\right)\right)\right)
$$

**Lean declaration (line 103)**

```lean
lemma partialHecke_mem_levelSpace : partialHecke ρ m j x ∈ levelSpace ρ (blockParahoric
  (· + 1 - m))
```

## `partialHecke_zero_right`

**Lemma**

$\mathord{\text{partialHecke}}\left(\rho, m, 0, x\right)$ equals $x$.

$$
\mathord{\text{partialHecke}}\left(\rho, m, 0, x\right) = x
$$

**Lean declaration (line 106)**

```lean
lemma partialHecke_zero_right : partialHecke ρ m 0 x =
  x
```

## `partialHecke_hyperplane_count`

> Let T^r_j be the Hecke operator of `partialCosets` r j, x fixed by GL_N(𝒪_w), b diagonal with ϖ
> at index r (from 0), 1 elsewhere, and ψ linear, invariant under the k⁻¹ ∈ I₁ with k diagonal off row
> r. Then q^(N−1−r) ψ(ρ(b)T^(r+1)_j x) = q^j ψ(T^r_(j+1) x − T^(r+1)_(j+1) x).

**Lemma**

For any parameter $W$, parameter of type $V \mathbin{\text{→ₗ}_{\mathbb{C}}} W$ $\psi$, parameter $j$, assuming an instance of $\mathord{\text{AddCommGroup}}\left(W\right)$ is available and an instance of $\mathord{\text{Module}}\left(\mathbb{C}, W\right)$ is available and For any parameter $k$, if (For any parameter $i$, if $i$ does not equal $r$, then For any parameter $l$, if $l$ does not equal $i$, then $\mathord{\text{k.1}}\left(i, l\right)$ equals $0$) and $k^{-1}$ belongs to $\mathord{\text{proIwahori}}$, then For any parameter $z$, $\psi\left(\rho\left(k^{-1}, z\right)\right)$ equals $\psi\left(z\right)$ (denoted by $\mathord{\text{hψ}}$), $\left(\mathord{\text{w.q}}^{\mathord{\text{r.rev.1}}} : \mathbb{C}\right) \cdot \psi\left(\rho\left(\mathord{\text{diagGL}}\left(\mathord{\text{mulSingle}}\left(r, \mathord{\text{ϖ}}\right)\right), \mathord{\text{partialHecke}}\left(\rho, r + 1, j, x\right)\right)\right)$ equals $\psi\left(\left(\mathord{\text{w.q}} : \mathbb{C}\right)^{j} \cdot \left(\mathord{\text{partialHecke}}\left(\rho, r, j + 1, x\right) - \mathord{\text{partialHecke}}\left(\rho, r + 1, j + 1, x\right)\right)\right)$.

$$
\begin{gathered}
\forall\, W,\; \left[\mathord{\text{AddCommGroup}}\left(W\right)\right],\; \left[\mathord{\text{Module}}\left(\mathbb{C}, W\right)\right],\; \psi : V \mathbin{\text{→ₗ}_{\mathbb{C}}} W,\; \mathord{\text{hψ}} : \forall\, k,\quad \left(\forall\, i,\quad i \ne r \Longrightarrow \left(\forall\, l,\quad l \ne i \Longrightarrow \mathord{\text{k.1}}\left(i, l\right) = 0\right)\right) \Longrightarrow k^{-1} \in \mathord{\text{proIwahori}} \Longrightarrow \left(\forall\, z,\quad \psi\left(\rho\left(k^{-1}, z\right)\right) = \psi\left(z\right)\right),\; j, \\
\left(\mathord{\text{w.q}}^{\mathord{\text{r.rev.1}}} : \mathbb{C}\right) \cdot \psi\left(\rho\left(\mathord{\text{diagGL}}\left(\mathord{\text{mulSingle}}\left(r, \mathord{\text{ϖ}}\right)\right), \mathord{\text{partialHecke}}\left(\rho, r + 1, j, x\right)\right)\right) = \psi\left(\left(\mathord{\text{w.q}} : \mathbb{C}\right)^{j} \cdot \left(\mathord{\text{partialHecke}}\left(\rho, r, j + 1, x\right) - \mathord{\text{partialHecke}}\left(\rho, r + 1, j + 1, x\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 115)**

```lean
lemma partialHecke_hyperplane_count {W} [AddCommGroup W] [Module ℂ W] {ψ : V →ₗ[ℂ] W} (hψ : ∀ k,
  (∀ i ≠ r, ∀ l ≠ i, k.1 i l = 0) → k⁻¹ ∈ proIwahori → ∀ z, ψ (ρ k⁻¹ z) = ψ z) j :
  (w.q ^ r.rev.1 : ℂ) • ψ (ρ (diagGL (mulSingle r ϖ)) (partialHecke ρ (r + 1) j x)) =
  ψ ((w.q : ℂ) ^ j • (partialHecke ρ r (j + 1) x - partialHecke ρ (r + 1) (j + 1) x))
```

## `IsExponent.apply_partialHecke`

> Satake's formula, in stages: for an exponent (ξ, l), ξ = `torusChar` θ, y_i = θ_i(ϖ), x fixed by
> GL_N(𝒪_w), r ≤ N, and T^r_j the Hecke operator of `partialCosets` r j, l(T^r_j x) =
> q^(−j(j−1)/2) e_j(y_r, …, y_(N−1)) l(x).

**Lemma**

For any parameter $\theta$, $l$, parameter of type $\mathord{\text{IsExponent}}\left(\mathord{\text{.of}}\left(\rho\right), \mathord{\text{torusChar}}\left(\theta\right), l\right)$ $\mathord{\text{hl}}$, parameter $r$, assuming an instance of $\mathord{\text{IsSmoothRep}}\left(\rho\right)$ is available and $r$ is less than or equal to $N$ (denoted by $h$), For any parameter $j$, $l\left(\mathord{\text{\_root\_.partialHecke}}\left(\rho, r, j, x\right)\right)$ equals $\frac{\mathord{\text{esymm}}\left(\mathord{\text{List.ofFn}}\left(i \mapsto \theta\left(i, \mathord{\text{ϖ}}\right).1\right).\mathord{\text{drop}}\left(r\right), j\right)}{\mathord{\text{w.q}}^{\mathord{\text{j.choose}}\left(2\right)}} \cdot l\left(x\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsSmoothRep}}\left(\rho\right)\right],\; \theta, l,\; \mathord{\text{hl}} : \mathord{\text{IsExponent}}\left(\mathord{\text{.of}}\left(\rho\right), \mathord{\text{torusChar}}\left(\theta\right), l\right),\; r,\; h : r \le N, \\
\forall\, j, \\
l\left(\mathord{\text{\_root\_.partialHecke}}\left(\rho, r, j, x\right)\right) = \frac{\mathord{\text{esymm}}\left(\mathord{\text{List.ofFn}}\left(i \mapsto \theta\left(i, \mathord{\text{ϖ}}\right).1\right).\mathord{\text{drop}}\left(r\right), j\right)}{\mathord{\text{w.q}}^{\mathord{\text{j.choose}}\left(2\right)}} \cdot l\left(x\right)
\end{gathered}
$$

**Lean declaration (line 159)**

```lean
lemma IsExponent.apply_partialHecke [IsSmoothRep ρ] {θ l} (hl :
  IsExponent (.of ρ) (torusChar θ) l) {r} (h : r ≤ N) : ∀ j, l (_root_.partialHecke
  ρ r j x) = esymm ((List.ofFn fun i ↦ (θ i ϖ).1).drop r) j / w.q ^ j.choose 2 * l x
```

## `partialHecke_dual`

> Duality of lattices. Let T^r_j sum over the cosets in `partialCosets` r j, x be GL_N(𝒪_w)-fixed,
> r + i + j = N. Then T^r_j for the representation g ↦ ρ((gᵀ)⁻¹) sends x to ρ(diag(1_r,
> ϖ⁻¹1_{N−r})) T^r_i x, with T^r_i taken for ρ.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 173)**

```lean
lemma partialHecke_dual i (e : m + (i + j) = N) : partialHecke (ρ.comp invTransposeGL.toMonoidHom) m
  j x = ρ (diagGL (if ·.1 < m then 1 else ϖ⁻¹)) (partialHecke ρ m i x) :=
  (heckeFun_comp _ (by simp [← mul_assoc]) hx hasFiniteCosets_partialCosets
  invTransposeGL.surjective invTransposeGL_mem_intGL (by tauto) fun g ↦ by
  subst e; have := g.det_ne_zero; simp [invTransposeGL, partialCosets, basicDoubleCoset, diagGL,
  apply_ite, *, prod_univ_add, field, ← g⁻¹.val_det_apply]; grind [le_of_lt, lt_mul_exp_iff_le
  one_ne_zero]).trans (apply_heckeFun hasFiniteCosets_partialCosets (by simp) hx _).2
```

## Lean context

```lean
open Fin Module Nat Pi DoubleCoset Finset Matrix Valued WithZero Function.HasFiniteSupport
  Ideal.Quotient

attribute [-simp] coe_units_inv

attribute [local simp] mulSingle_apply Set.indicator transposeGL ite_apply

variable {E V} [Field E] [NumberField E] {w : FinPlace E} [AddCommGroup V] [Module ℂ V] {N j}
  {ρ : Representation ℂ (GL (Fin N) (LocField w)) V} {ϖ : (LocField w)ˣ} (hϖ : v ϖ.1 =
  exp (-1)) {g k m x} (hx : x ∈ levelSpace ρ (Kw ..)) (r : Fin N) (t : Fin N → (LocField w)ˣ)

attribute [-simp] WithZero.inv_exp

attribute [local simp] WithZero.exp_neg

variable (ρ) in

include hx

include hϖ

open Multiset
```
