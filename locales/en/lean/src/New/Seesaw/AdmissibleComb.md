# Mathematical notes on `AdmissibleComb.lean`

Source file `src/New/Seesaw/AdmissibleComb.lean`

Declarations identified: 12.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: size bookkeeping for the data of this proof.
> 
> This file: Calculus of finite combinations tracking support, denominator and size of conjugates.

## `IsAdmissibleComb`

> The statement that z = ∑ r(x) v(x) for some finitely supported r that is admissible
> (`IsAdmissibleCoeffs`) for A, n, d, p, B.

**Definition of the proposition**

For any parameter $A$, $n$, $d$, $p$, $B$, $z$, There exists parameter $r$ such that $\mathord{\text{IsAdmissibleCoeffs}}\left(A, n, d, p, B, r\right)$ holds and $z$ equals $\mathord{\text{r.sum}}\left(x \mapsto \left(\mathord{\cdot} \cdot v\left(x\right)\right)\right)$.

$$
\begin{gathered}
\forall\, A, n, d, p, B, z, \\
\exists\, r,\quad \mathord{\text{IsAdmissibleCoeffs}}\left(A, n, d, p, B, r\right) \land z = \mathord{\text{r.sum}}\left(x \mapsto \left(\mathord{\cdot} \cdot v\left(x\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 12)**

```lean
def IsAdmissibleComb A n d p B z := ∃ r, IsAdmissibleCoeffs A n d p B r ∧ z = r.sum fun x ↦
  (· • v x)
```

## `of_sum`

**Lemma**

For any parameter of type $\alpha \to \mathbb{C}$ $c$, assuming For any parameter $i$, if $i$ belongs to $s$, then $d \cdot c\left(i\right)$ belongs to $\mathord{\text{integralAway}}\left(n\right)$ (denoted by $\mathord{\text{hc}}$) and if $p$ holds, then For any parameter of type $\mathbb{C} \mathbin{\text{≃+*}} \mathbb{C}$ $\sigma$, $\sum_{i \in s} \left\lVert \sigma\left(c\left(i\right)\right) \right\rVert$ is less than or equal to $B$ (denoted by $\mathord{\text{hB}}$), $\mathord{\text{IsAdmissibleComb}}\left(v, s, n, d, p, B, \sum_{i \in s} c\left(i\right) \cdot v\left(i\right)\right)$ holds.

$$
\begin{gathered}
\forall\, c : \alpha \to \mathbb{C},\; \mathord{\text{hc}} : \forall\, i,\quad i \in s \Longrightarrow d \cdot c\left(i\right) \in \mathord{\text{integralAway}}\left(n\right),\; \mathord{\text{hB}} : p \to \left(\forall\, \sigma : \mathbb{C} \mathbin{\text{≃+*}} \mathbb{C},\quad \sum_{i \in s} \left\lVert \sigma\left(c\left(i\right)\right) \right\rVert \le B\right), \\
\mathord{\text{IsAdmissibleComb}}\left(v, s, n, d, p, B, \sum_{i \in s} c\left(i\right) \cdot v\left(i\right)\right)
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma of_sum {c : α → ℂ} (hc : ∀ i ∈ s, d * c i ∈ integralAway n) (hB : p → ∀ σ : ℂ ≃+* ℂ, ∑ i ∈ s,
  ‖σ (c i)‖ ≤ B) : IsAdmissibleComb v s n d p B (∑ i ∈ s, c i • v i)
```

## `single`

**Lemma**

For any parameter $x$, assuming $x$ belongs to $A$ (denoted by $\mathord{\text{hx}}$), $\mathord{\text{IsAdmissibleComb}}\left(v, A, n, d, p, 1, v\left(x\right)\right)$ holds.

$$
\begin{gathered}
\forall\, x,\; \mathord{\text{hx}} : x \in A, \\
\mathord{\text{IsAdmissibleComb}}\left(v, A, n, d, p, 1, v\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
lemma single x (hx : x ∈ A) : IsAdmissibleComb v A n d p 1 (v x)
```

## `bind`

> If z is an admissible combination of the v x, x ∈ A (denominator d, size B), and each such v
> x is an admissible combination of the v' (d', B'), then so is z, with any denominator e divisible by
> dd' and, under p, any size C ≥ B|B'|.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 32)**

```lean
lemma bind {e C} d' B' (H : ∀ x ∈ A, IsAdmissibleComb v' A' n d' p B' (v x)) (hd :
  d * d' ∣ e := by simp) (hB : p → B * |B'| ≤ C := by simp) : IsAdmissibleComb v' A' n e p C z := by
  obtain ⟨⟨c, hc, ⟨⟩⟩, ⟨⟩⟩ := h, hd; choose! r hr e using H
  use c.support.sum (⇑c • r), ⟨?_, ?_, ?_⟩ <;> intros <;> simp_all [↓← @linearCombination_apply α',
    sum, hc.1, Finset.mul_sum] <;> (try apply sum_mem) <;> try grind [IsAdmissibleCoeffs,
    Finset.sum_eq_zero, mul_mem, natCast_mem, mul_comm, mul_assoc]
  grw [← hB, ← hc.3 ⟨⟩, sum_mul, sum, ← le_abs_self, norm_sum_le, Finset.sum_comm, norm_mul_le]
  gcongr
  grw [← (hr _ (hc.1 _ ‹_›)).3 ⟨⟩, mul_sum, ← Finset.sum_filter_ne_zero, sum]; gcongr; aesop_cat
```

## `map`

**Lemma**

For any parameter of type $Z \mathbin{\text{→ₗ}_{\mathbb{C}}} Z'$ $L$, $\mathord{\text{IsAdmissibleComb}}\left(L \circ v, A, n, d, p, B, L\left(z\right)\right)$ holds.

$$
\begin{gathered}
\forall\, L : Z \mathbin{\text{→ₗ}_{\mathbb{C}}} Z', \\
\mathord{\text{IsAdmissibleComb}}\left(L \circ v, A, n, d, p, B, L\left(z\right)\right)
\end{gathered}
$$

**Lean declaration (line 42)**

```lean
lemma map (L : Z →ₗ[ℂ] Z') : IsAdmissibleComb (L ∘ v) A n d p B (L z)
```

## `smul`

**Lemma**

For any parameter $c$, assuming $c$ belongs to $\mathord{\text{integralAway}}\left(n\right)$ (denoted by $\mathord{\text{hc}}$) and if $p$ holds, then For any parameter of type $\mathbb{C} \mathbin{\text{≃+*}} \mathbb{C}$ $\sigma$, $\left\lVert \sigma\left(c\right) \right\rVert$ is less than or equal to $1$ (denoted by $\mathord{\text{hc'}}$), $\mathord{\text{IsAdmissibleComb}}\left(v, A, n, d, p, B, c \cdot z\right)$ holds.

$$
\begin{gathered}
\forall\, c,\; \mathord{\text{hc}} : c \in \mathord{\text{integralAway}}\left(n\right),\; \mathord{\text{hc'}} : p \to \left(\forall\, \sigma : \mathbb{C} \mathbin{\text{≃+*}} \mathbb{C},\quad \left\lVert \sigma\left(c\right) \right\rVert \le 1\right), \\
\mathord{\text{IsAdmissibleComb}}\left(v, A, n, d, p, B, c \cdot z\right)
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
lemma smul {c} (hc : c ∈ integralAway n) (hc' : p → ∀ σ : ℂ ≃+* ℂ, ‖σ c‖ ≤ 1) :
  IsAdmissibleComb v A n d p B (c • z)
```

## `smul_of_eq_zero_or_isOfFinOrder`

**Lemma**

For any complex number $\zeta$, assuming $\zeta$ equals $0$ or $\mathord{\text{IsOfFinOrder}}\left(\zeta\right)$ holds (denoted by $o$), $\mathord{\text{IsAdmissibleComb}}\left(v, A, n, d, p, B, \zeta \cdot z\right)$ holds.

$$
\begin{gathered}
\forall\, \zeta\in \mathbb{C},\; o : \zeta = 0 \lor \mathord{\text{IsOfFinOrder}}\left(\zeta\right), \\
\mathord{\text{IsAdmissibleComb}}\left(v, A, n, d, p, B, \zeta \cdot z\right)
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
lemma smul_of_eq_zero_or_isOfFinOrder {ζ : ℂ} (o : ζ = 0 ∨ IsOfFinOrder ζ) : IsAdmissibleComb v A n
  d p B (ζ • z)
```

## `of_eq_isOfFinOrder_smul`

**Lemma**

if (For any parameter $x$, if $x$ belongs to $A$, then There exists complex number $\zeta$ such that $\mathord{\text{IsOfFinOrder}}\left(\zeta\right)$ holds and (There exists parameter $y$ such that $y$ belongs to $A'$ and $v\left(x\right)$ equals $\zeta \cdot v'\left(y\right)$)), then $\mathord{\text{IsAdmissibleComb}}\left(v', A', n, d, p, B, z\right)$ holds.

$$
\begin{gathered}
\left(\forall\, x,\quad x \in A \Longrightarrow \left(\exists\, \zeta\in \mathbb{C},\quad \mathord{\text{IsOfFinOrder}}\left(\zeta\right) \land \left(\exists\, y,\quad y \in A' \land v\left(x\right) = \zeta \cdot v'\left(y\right)\right)\right)\right)\;\Longrightarrow \\
\mathord{\text{IsAdmissibleComb}}\left(v', A', n, d, p, B, z\right)
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma of_eq_isOfFinOrder_smul : (∀ x ∈ A, ∃ ζ : ℂ, IsOfFinOrder ζ ∧ ∃ y ∈ A', v x = ζ • v' y) →
    IsAdmissibleComb v' A' n d p B z
```

## `map_bilinear`

**Lemma**

For any parameter $W$, parameter of type $Z \mathbin{\text{→ₗ}_{\mathbb{C}}} Z' \mathbin{\text{→ₗ}_{\mathbb{C}}} W$ $b$, parameter of type $\mathord{\text{IsAdmissibleComb}}\left(v', A', n, d', p, B', z'\right)$ $g$, assuming an instance of $\mathord{\text{AddCommGroup}}\left(W\right)$ is available and an instance of $\mathord{\text{Module}}\left(\mathbb{C}, W\right)$ is available, $\mathord{\text{IsAdmissibleComb}}\left(x \mapsto b\left(v\left(\mathord{\text{x.1}}\right), v'\left(\mathord{\text{x.2}}\right)\right), A \times \mathord{\text{ˢ}}\left(A'\right), n, d \cdot d', p, B \cdot \left\lvert B' \right\rvert, b\left(z, z'\right)\right)$ holds.

$$
\begin{gathered}
\forall\, W,\; \left[\mathord{\text{AddCommGroup}}\left(W\right)\right],\; \left[\mathord{\text{Module}}\left(\mathbb{C}, W\right)\right],\; b : Z \mathbin{\text{→ₗ}_{\mathbb{C}}} Z' \mathbin{\text{→ₗ}_{\mathbb{C}}} W,\; g : \mathord{\text{IsAdmissibleComb}}\left(v', A', n, d', p, B', z'\right), \\
\mathord{\text{IsAdmissibleComb}}\left(x \mapsto b\left(v\left(\mathord{\text{x.1}}\right), v'\left(\mathord{\text{x.2}}\right)\right), A \times \mathord{\text{ˢ}}\left(A'\right), n, d \cdot d', p, B \cdot \left\lvert B' \right\rvert, b\left(z, z'\right)\right)
\end{gathered}
$$

**Lean declaration (line 56)**

```lean
lemma map_bilinear {W} [AddCommGroup W] [Module ℂ W] (b : Z →ₗ[ℂ] Z' →ₗ[ℂ] W) (g :
  IsAdmissibleComb v' A' n d' p B'
  z') : IsAdmissibleComb (fun x ↦ b (v x.1) (v' x.2)) (A ×ˢ A') n (d * d') p (B * |B'|) (b z z')
```

## `smul_mem`

> Let z be a combination (`IsAdmissibleComb`) of the v x, x ∈ A, with coefficients integral
> away from n up to the denominator d; l a prime not dividing n, ι : ℂ → ℂ_l. Then dz lies in
> every module over ι⁻¹(𝒪_{ℂ_l}) containing all v x.

**Lemma**

For any parameter $l$, parameter of type $\mathord{\text{l.Coprime}}\left(n\right)$ $\mathord{\text{hq}}$, parameter of type $\mathord{\text{Submodule}}\left(\mathord{\text{embValRing}}, Z\right)$ $M$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{l.Prime}}\right)$ is available and an instance of $\mathord{\text{PadicPlace}}\left(l\right)$ is available and For any parameter $x$, if $x$ belongs to $A$, then $v\left(x\right)$ belongs to $M$ (denoted by $\mathord{\text{hv}}$), $\left(d : \mathbb{C}\right) \cdot z$ belongs to $M$.

$$
\begin{gathered}
\forall\, l,\; \left[\mathord{\text{Fact}}\left(\mathord{\text{l.Prime}}\right)\right],\; \left[\mathord{\text{PadicPlace}}\left(l\right)\right],\; \mathord{\text{hq}} : \mathord{\text{l.Coprime}}\left(n\right),\; M : \mathord{\text{Submodule}}\left(\mathord{\text{embValRing}}, Z\right),\; \mathord{\text{hv}} : \forall\, x,\quad x \in A \Longrightarrow v\left(x\right) \in M, \\
\left(d : \mathbb{C}\right) \cdot z \in M
\end{gathered}
$$

**Lean declaration (line 64)**

```lean
lemma smul_mem {l} [Fact l.Prime] [PadicPlace l] (hq : l.Coprime n) {M : Submodule embValRing Z}
    (hv : ∀ x ∈ A, v x ∈ M) : (d : ℂ) • z ∈ M
```

## `pure`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 71)**

```lean
lemma pure {α F : ℕ → _} [∀ j, AddGroup (α j)] [∀ j, AddCommGroup (F j)] [∀ j, Module ℂ (F j)] {v :
  ∀ i, α (2 * i) × α (2 * i + 1) → F i} {A : ∀ _, AddSubgroup _} {f} d B m :
  (∀ i < m, IsAdmissibleComb (v i) (A _ ×ˢ A _) n d p B (f i)) → IsAdmissibleComb (fun y : ∀ _, _ ↦
  TensorChain.pure (v · (y _, y _)) m) {y | ∀ j, y j ∈ A j} n (d ^ m) p (|B| ^ m) (TensorChain.pure
  f m) := m.rec (single 0 ∘ by simp) fun m i h ↦ ((i (by grind)).map_bilinear (TensorProduct.mk
  ..).flip (h m .refl)).of_eq_isOfFinOrder_smul fun (s, t, u) _ ↦ ⟨1, .one, update (update s _ t) _
  u, by grind [SetLike.mem_coe], congr($(by simp) ⊗ₜ $(TensorChain.pure_congr (by grind)))⟩
```

## `normUnit_smul`

**Lemma**

For any complex number $C$, parameter $a$, assuming $d$ does not equal $0$ (denoted by $\mathord{\text{hd}}$), if $\mathord{\text{IsAdmissibleComb}}\left(\left(C \cdot v\left(\mathord{\cdot}\right)\right), A, n, d, p, B, z\right)$ holds, then $\mathord{\text{IsAdmissibleComb}}\left(v, A, n, 1, p, d \cdot B, \mathord{\text{normUnit}}\left(\frac{a \cdot C}{d}\right).1 \cdot a \cdot z\right)$ holds.

$$
\begin{gathered}
\forall\, C\in \mathbb{C},\; a,\; \mathord{\text{hd}} : d \ne 0, \\
\mathord{\text{IsAdmissibleComb}}\left(\left(C \cdot v\left(\mathord{\cdot}\right)\right), A, n, d, p, B, z\right)\;\Longrightarrow \\
\mathord{\text{IsAdmissibleComb}}\left(v, A, n, 1, p, d \cdot B, \mathord{\text{normUnit}}\left(\frac{a \cdot C}{d}\right).1 \cdot a \cdot z\right)
\end{gathered}
$$

**Lean declaration (line 79)**

```lean
lemma normUnit_smul {C : ℂ} a (hd : d ≠ 0) : IsAdmissibleComb (C • v ·) A n d p B z →
  IsAdmissibleComb v A n 1 p (d * B) ((normUnit (a * C / d)).1 • a • z)
```

## Lean context

```lean
open Finsupp Function

variable {α α' Z Z'} [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Z'] [Module ℂ Z'] (v : α → Z)

namespace IsAdmissibleComb

variable {v A} {A' : Set α'} {n d p B z v' d' B' z' s} (h : IsAdmissibleComb v A n d p B z)

attribute [local simp] single_apply smul_smul smul_sum IsAdmissibleCoeffs.mk

include h

omit h
```
