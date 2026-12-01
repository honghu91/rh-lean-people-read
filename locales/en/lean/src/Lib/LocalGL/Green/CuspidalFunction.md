# Mathematical notes on `CuspidalFunction.lean`

Source file `src/Lib/LocalGL/Green/CuspidalFunction.lean`

Declarations identified: 16.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: The Brauer lift is a virtual character; cuspidal times Steinberg is induced from a
> torus (known result; see Lib.LocalGL.Green.CuspidalInnerProduct).
> 
> Part of: Green's characters of GL_n(F_q) and the parabolic-induction ring (known result; see
> Lib.LocalGL.Green.LabelDegree).
> 
> This file: Adjoint of multiplication; it is a derivation for cuspidal functions (Zelevinsky). Möbius
> function (Steinberg) lives on semisimple classes; minus the Brauer lift divided by `constOne` is
> cuspidal.

## `Hall.rankInner_mul_eq_rankInner_skew`

**Lemma**

assuming For any parameter $c$, if $\mathord{\text{c.dim}}$ does not equal $d$, then $f\left(c\right)$ equals $0$ (denoted by $\mathord{\text{hf}}$), $\mathord{\text{rankInner}}\left(d + n, f \cdot H, F\right)$ equals $\mathord{\text{rankInner}}\left(n, H, \mathord{\text{skew}}\left(d, f, F\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hf}} : \forall\, c,\quad \mathord{\text{c.dim}} \ne d \Longrightarrow f\left(c\right) = 0, \\
\mathord{\text{rankInner}}\left(d + n, f \cdot H, F\right) = \mathord{\text{rankInner}}\left(n, H, \mathord{\text{skew}}\left(d, f, F\right)\right)
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
lemma Hall.rankInner_mul_eq_rankInner_skew (hf : ∀ c, c.dim ≠ d → f c = 0) :
  rankInner (d + n) (f * H) F = rankInner n H (skew d f F)
```

## `Hall.simClassOf_eq_of_dim_zero`

**Lemma**

assuming $\mathord{\text{o.dim}}$ equals $0$ (denoted by $h$), $o$ equals $\mathord{\text{simClassOf}}\left(\left(0 : \mathord{\text{Module.End}}\left(k, \mathord{\text{Fin}}\left(0\right) \to k\right)\right)\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{o.dim}} = 0, \\
o = \mathord{\text{simClassOf}}\left(\left(0 : \mathord{\text{Module.End}}\left(k, \mathord{\text{Fin}}\left(0\right) \to k\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
lemma Hall.simClassOf_eq_of_dim_zero (h : o.dim = 0) : o = simClassOf (0 :
  Module.End k (Fin 0 → k))
```

## `Hall.mul_apply_of_dim_zero`

**Lemma**

assuming $\mathord{\text{o.dim}}$ equals $0$ (denoted by $h$), $\left(F \cdot H\right)\left(o\right)$ equals $F\left(o\right) \cdot H\left(o\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{o.dim}} = 0, \\
\left(F \cdot H\right)\left(o\right) = F\left(o\right) \cdot H\left(o\right)
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
@[simp] lemma Hall.mul_apply_of_dim_zero (h : o.dim = 0) : (F * H) o = F o * H o
```

## `Hall.rankInner_mul_of_isCuspidal`

**Lemma**

$\mathord{\text{rankInner}}\left(d, c, F \cdot H\right)$ equals $\mathord{\text{rankInner}}\left(d, c, F\right) \cdot \mathord{\text{rankInner}}\left(0, \mathord{\text{constOne}}, H\right) + \mathord{\text{rankInner}}\left(0, \mathord{\text{constOne}}, F\right) \cdot \mathord{\text{rankInner}}\left(d, c, H\right)$.

$$
\mathord{\text{rankInner}}\left(d, c, F \cdot H\right) = \mathord{\text{rankInner}}\left(d, c, F\right) \cdot \mathord{\text{rankInner}}\left(0, \mathord{\text{constOne}}, H\right) + \mathord{\text{rankInner}}\left(0, \mathord{\text{constOne}}, F\right) \cdot \mathord{\text{rankInner}}\left(d, c, H\right)
$$

**Lean declaration (line 33)**

```lean
lemma Hall.rankInner_mul_of_isCuspidal : rankInner d c (F * H) =
  rankInner d c F * rankInner 0 constOne H + rankInner 0 constOne F * rankInner d c H
```

## `Hall.skew_of_isCuspidal`

**Lemma**

$\mathord{\text{skew}}\left(d, f, c\right)$ equals $\mathord{\text{rankInner}}\left(d, f, c\right) \cdot 1$.

$$
\mathord{\text{skew}}\left(d, f, c\right) = \mathord{\text{rankInner}}\left(d, f, c\right) \cdot 1
$$

**Lean declaration (line 39)**

```lean
lemma Hall.skew_of_isCuspidal : skew d f c = rankInner d f c • 1
```

## `Hall.skew_mul`

**Lemma**

$\mathord{\text{skew}}\left(d, c, F \cdot H\right)$ equals $\mathord{\text{skew}}\left(d, c, F\right) \cdot H + F \cdot \mathord{\text{skew}}\left(d, c, H\right)$.

$$
\mathord{\text{skew}}\left(d, c, F \cdot H\right) = \mathord{\text{skew}}\left(d, c, F\right) \cdot H + F \cdot \mathord{\text{skew}}\left(d, c, H\right)
$$

**Lean declaration (line 41)**

```lean
lemma Hall.skew_mul : skew d c (F * H) = skew d c F * H + F * skew d c H
```

## `crapo_complementation`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 53)**

```lean
lemma crapo_complementation {L} [Lattice L] [BoundedOrder L] [IsModularLattice L] [Fintype L] {μ :
  L → ℂ} (M : ∀ X ≠ ⊥, ∑ U with U ≤ X, μ U = 0) (h : μ ⊤ ≠ 0) (W : L) : IsComplemented W :=
  (exists_maximal_of_wellFoundedGT _ ⟨⊥, by simp⟩).imp fun C ⟨d, m⟩ ↦ ⟨d,
  codisjoint_iff_le_sup.2 (by_contra (h ∘ (wellFounded_lt.1 ⊤).rec fun U _ _ _ ↦ by rw [← M U,
  ← @sum_sdiff L _ {A | A ≤ U ⊓ (W ⊔ C)}, M, sum_eq_single U] <;> grind [Ne.lt_of_le, disjoint_iff,
  le_sup_left, le_sup_right, le_inf_iff, d.disjoint_sup_right_of_disjoint_sup_left (c := U)]))⟩
```

## `mu_mul_constOne`

**Lemma**

$\mathord{\text{moebius}} \cdot \mathord{\text{constOne}}$ equals $\left(1 : \mathord{\text{Hall}}\left(k\right)\right)$.

$$
\mathord{\text{moebius}} \cdot \mathord{\text{constOne}} = \left(1 : \mathord{\text{Hall}}\left(k\right)\right)
$$

**Lean declaration (line 63)**

```lean
lemma mu_mul_constOne : moebius * constOne = (1 : Hall k)
```

## `sum_inverse_constOne`

**Lemma**

$\sum_{W : \mathord{\text{StableSubspace}}\left(g\right)} \mathord{\text{moebius}}\left(\mathord{\text{simClassOf}}\left(\mathord{\text{W.endOnSub}}\right)\right)$ equals $\left(1 : \mathord{\text{Hall}}\left(k\right)\right)\left(\mathord{\text{simClassOf}}\left(g\right)\right)$.

$$
\sum_{W : \mathord{\text{StableSubspace}}\left(g\right)} \mathord{\text{moebius}}\left(\mathord{\text{simClassOf}}\left(\mathord{\text{W.endOnSub}}\right)\right) = \left(1 : \mathord{\text{Hall}}\left(k\right)\right)\left(\mathord{\text{simClassOf}}\left(g\right)\right)
$$

**Lean declaration (line 65)**

```lean
lemma sum_inverse_constOne : ∑ W : StableSubspace g, moebius (simClassOf W.endOnSub) =
  (1 : Hall k) (simClassOf g)
```

## `isSemisimple_of_mu_ne_zero`

**Lemma**

assuming $\mathord{\text{moebius}}\left(\mathord{\text{simClassOf}}\left(g\right)\right)$ does not equal $0$ (denoted by $h$), $\mathord{\text{g.IsSemisimple}}$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{moebius}}\left(\mathord{\text{simClassOf}}\left(g\right)\right) \ne 0, \\
\mathord{\text{g.IsSemisimple}}
\end{gathered}
$$

**Lean declaration (line 71)**

```lean
lemma isSemisimple_of_mu_ne_zero (h : moebius (simClassOf g) ≠ 0) : g.IsSemisimple
```

## `mu_apply_of_dim_zero`

**Lemma**

assuming $\mathord{\text{o.dim}}$ equals $0$ (denoted by $h$), $\mathord{\text{moebius}}\left(o\right)$ equals $1$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{o.dim}} = 0, \\
\mathord{\text{moebius}}\left(o\right) = 1
\end{gathered}
$$

**Lean declaration (line 77)**

```lean
@[simp] lemma mu_apply_of_dim_zero (h : o.dim = 0) :
  moebius o = 1
```

## `blockAverage_mulMu`

**Lemma**

For any parameter $a$, $b$, $\mathord{\text{B.mulMu.blockAverage}}\left(a, b\right)$ equals $\mathord{\text{moebius}}\left(a\right) \cdot \mathord{\text{moebius}}\left(b\right) \cdot B\left(\mathord{\text{simClassOf}}\left(\mathord{\text{b.out.2.prodMap}}\left(\mathord{\text{a.out.2}}\right)\right)\right)$.

$$
\begin{gathered}
\forall\, a, b, \\
\mathord{\text{B.mulMu.blockAverage}}\left(a, b\right) = \mathord{\text{moebius}}\left(a\right) \cdot \mathord{\text{moebius}}\left(b\right) \cdot B\left(\mathord{\text{simClassOf}}\left(\mathord{\text{b.out.2.prodMap}}\left(\mathord{\text{a.out.2}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 80)**

```lean
@[simp ↓] lemma blockAverage_mulMu a b : B.mulMu.blockAverage a b =
  moebius a * moebius b * B (simClassOf (b.out.2.prodMap a.out.2))
```

## `conj_mu`

**Lemma**

For any parameter of type $\mathord{\text{SimClass}}\left(k\right)$ $c$, $\mathord{\text{conj}}\left(\mathord{\text{moebius}}\left(c\right)\right)$ equals $\mathord{\text{moebius}}\left(c\right)$.

$$
\begin{gathered}
\forall\, c : \mathord{\text{SimClass}}\left(k\right), \\
\mathord{\text{conj}}\left(\mathord{\text{moebius}}\left(c\right)\right) = \mathord{\text{moebius}}\left(c\right)
\end{gathered}
$$

**Lean declaration (line 95)**

```lean
@[simp] lemma conj_mu : ∀ c : SimClass k, conj (moebius c) = moebius c
```

## `greenCuspidal_mul_constOne`

**Lemma**

$\mathord{\text{greenCuspidal}}\left(k, \eta\right) \cdot \mathord{\text{constOne}}$ equals $-\mathord{\text{brauerLift}}\left(k, \eta\right)$.

$$
\mathord{\text{greenCuspidal}}\left(k, \eta\right) \cdot \mathord{\text{constOne}} = -\mathord{\text{brauerLift}}\left(k, \eta\right)
$$

**Lean declaration (line 98)**

```lean
@[simp] lemma greenCuspidal_mul_constOne :
  greenCuspidal k η * constOne = -brauerLift k η
```

## `greenCuspidal_eq_zero_of_dim_lt_one`

**Lemma**

For any parameter $c$, if $\mathord{\text{c.dim}}$ is less than $1$, then $\mathord{\text{greenCuspidal}}\left(k, \eta, c\right)$ equals $0$.

$$
\begin{gathered}
\forall\, c, \\
\mathord{\text{c.dim}} < 1\;\Longrightarrow \\
\mathord{\text{greenCuspidal}}\left(k, \eta, c\right) = 0
\end{gathered}
$$

**Lean declaration (line 104)**

```lean
lemma greenCuspidal_eq_zero_of_dim_lt_one c : c.dim < 1 →
  greenCuspidal k η c = 0
```

## `isCuspidal_greenCuspidal`

**Lemma**

$\mathord{\text{greenCuspidal}}\left(k, \eta\right).\mathord{\text{IsCuspidal}}$ holds.

$$
\mathord{\text{greenCuspidal}}\left(k, \eta\right).\mathord{\text{IsCuspidal}}
$$

**Lean declaration (line 107)**

```lean
lemma isCuspidal_greenCuspidal : (greenCuspidal k η).IsCuspidal
```

## Lean context

```lean
attribute [local simp] Finset.mul_sum Hall.IsCuspidal Hall.blockAverage_of_dim_eq_zero
  Hall.rankInner Hall.skew

variable {k} [Field k] [Finite k] {F H c f : Hall k} {d n} {o : SimClass k} (hc :
  c.IsCuspidal) (hd : d ≠ 0)

omit [Finite k] in

include hc hd

omit hc hd

namespace Hall

open Module Finset StableSubspace Submodule LinearMap ComplexConjugate End Polynomial

variable {k : _} {V K} [Field k] [Finite k] [AddCommGroup V] [Module k V] [Module.Finite k V] {g :
  End k V} {o : SimClass k} (B : Hall k) [Field K] [Algebra k K] (η : K → ℂ)

attribute [local simp] mul_simClassOf sum_filter projection_apply_of_mem_left greenCuspidal
  aroots_mul charpoly_monic Monic.ne_zero sum_inverse_constOne
```
