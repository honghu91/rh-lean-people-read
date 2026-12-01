# Mathematical notes on `GaussUnfolding.lean`

Source file `src/Lib/Shimura/GoodReduction/GaussUnfolding.lean`

Declarations identified: 5.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic number theory (textbook or folklore).
> 
> Part of: Good reduction of unitary PEL abelian varieties, in analytic form (no toric degeneration)
> (known result; see Lib.Shimura.GoodReduction.ArcReduction).
> 
> This file: Mean of the theta kernel as Gauss sum times Gaussian integral; real fourth power.

## `gauss_sum_pow_four_real`

> Let κ ≠ 0 and r lie in R, and let q be a function on κ⁻¹L/L with q(z) = exp B(x, rx) for
> every lift x of z. Then the fourth power of the Gauss sum ∑ q(z) is real.

**Lemma**

For any parameter $\kappa$, $r$, parameter of type $\mathord{\text{h.MulKernel}}\left(\kappa\right) \to \mathbb{C}$ $q$, assuming an instance of $\mathord{\text{IsFullRankLattice}}\left(L\right)$ is available and an instance of $\mathord{\text{IsDomain}}\left(R\right)$ is available and an instance of $\mathord{\text{Module.Finite}}\left(\mathbb{Z}, R\right)$ is available and $\kappa$ is nonzero and For any parameter of type $\mathord{\text{h.divLattice}}\left(\kappa\right)$ $x$, $q\left(x\right)$ equals $\mathord{\text{exp}}\left(B\left(x, F\left(r, x\right)\right)\right)$ (denoted by $H$), $\left(\sum_{z} \mathord{\text{conj}}\left(q\left(z\right)\right)\right)^{4}$ equals $\left(\sum_{z} q\left(z\right)\right)^{4}$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsFullRankLattice}}\left(L\right)\right],\; \left[\mathord{\text{IsDomain}}\left(R\right)\right],\; \left[\mathord{\text{Module.Finite}}\left(\mathbb{Z}, R\right)\right],\; \kappa, r,\; \left[\kappa\ne 0\right],\; q : \mathord{\text{h.MulKernel}}\left(\kappa\right) \to \mathbb{C},\; H : \forall\, x : \mathord{\text{h.divLattice}}\left(\kappa\right),\quad q\left(x\right) = \mathord{\text{exp}}\left(B\left(x, F\left(r, x\right)\right)\right), \\
\left(\sum_{z} \mathord{\text{conj}}\left(q\left(z\right)\right)\right)^{4} = \left(\sum_{z} q\left(z\right)\right)^{4}
\end{gathered}
$$

**Lean declaration (line 18)**

```lean
lemma gauss_sum_pow_four_real [IsFullRankLattice L] [IsDomain R] [Module.Finite ℤ R]
    {κ r} [NeZero κ] (q : h.MulKernel κ → ℂ) (H : ∀ x : h.divLattice κ,
  q x = exp (B x (F r x))) : (∑ z, conj (q z)) ^ 4 = (∑ z, q z) ^ 4
```

## `exp_eq_of_mem_lattice`

**Lemma**

For any parameter $s$, $t$, if $x$ belongs to $L$ and $y$ belongs to $L$ and $s$ equals $t + B\left(x, y\right) - B\left(y, x\right)$, then $\mathord{\text{exp}}\left(s\right)$ equals $\mathord{\text{exp}}\left(t\right)$.

$$
\begin{gathered}
\forall\, s, t, \\
x \in L\;\Longrightarrow \\
y \in L\;\Longrightarrow \\
s = t + B\left(x, y\right) - B\left(y, x\right)\;\Longrightarrow \\
\mathord{\text{exp}}\left(s\right) = \mathord{\text{exp}}\left(t\right)
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma exp_eq_of_mem_lattice {s t} : x ∈ L → y ∈ L → s = t + B x y - B y x → exp s = exp t
```

## `poincareSeries_add`

**Lemma**

For any parameter $l$, assuming $l$ belongs to $L$ (denoted by $\mathord{\text{hl}}$), $\mathord{\text{h.isAppellHumbert.poincareSeries}}\left(x + l, y\right)$ equals $\mathord{\text{h.multiplier}}\left(l\right)^{-1} \cdot \mathord{\text{exp}}\left(-\left(B\left(l, x\right) + \frac{B\left(l, l\right)}{2}\right)\right) \cdot \mathord{\text{h.isAppellHumbert.poincareSeries}}\left(x, y\right)$.

$$
\begin{gathered}
\forall\, l,\; \mathord{\text{hl}} : l \in L, \\
\mathord{\text{h.isAppellHumbert.poincareSeries}}\left(x + l, y\right) = \mathord{\text{h.multiplier}}\left(l\right)^{-1} \cdot \mathord{\text{exp}}\left(-\left(B\left(l, x\right) + \frac{B\left(l, l\right)}{2}\right)\right) \cdot \mathord{\text{h.isAppellHumbert.poincareSeries}}\left(x, y\right)
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
lemma poincareSeries_add l (hl : l ∈ L) : h.isAppellHumbert.poincareSeries (x + l) y =
  (h.multiplier l)⁻¹ * exp (-(B l x + B l l / 2)) * h.isAppellHumbert.poincareSeries x y
```

## `isContPeriodic_poincareSeries`

**Lemma**

For any parameter $a$, $w$, $\mathord{\text{IsContPeriodic}}\left(\mathord{\text{L.toAddSubgroup}}, x \mapsto \mathord{\text{h.isAppellHumbert.poincareSeries}}\left(F\left(\mathord{\text{star}}\left(a\right), x + w\right), F\left(a, x + w\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, a, w, \\
\mathord{\text{IsContPeriodic}}\left(\mathord{\text{L.toAddSubgroup}}, x \mapsto \mathord{\text{h.isAppellHumbert.poincareSeries}}\left(F\left(\mathord{\text{star}}\left(a\right), x + w\right), F\left(a, x + w\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma isContPeriodic_poincareSeries a w : IsContPeriodic L.toAddSubgroup fun x ↦
  h.isAppellHumbert.poincareSeries (F (star a) (x + w)) (F a (x + w))
```

## `isSelfAdjoint_quotMean_pow`

> If c − c̄ acts invertibly on V, the mean over V/L of x ↦ K(c̄x, cx), times the complex
> conjugate of det(c̄ | V), has real fourth power; K is the Poincaré series
> `IsAppellHumbert.poincareSeries` for B and the canonical multiplier of β.

**Lemma**

For any parameter $c$, parameter $\kappa$, assuming an instance of $\mathord{\text{IsDomain}}\left(R\right)$ is available and an instance of $\mathord{\text{Module.Finite}}\left(\mathbb{Z}, R\right)$ is available and $\kappa$ is nonzero and $\kappa$ equals $c - \mathord{\text{star}}\left(c\right)$ (denoted by $k$), $\mathord{\text{IsSelfAdjoint}}\left(\left(\mathord{\text{quotMean}}\left(\mathord{\text{L.toAddSubgroup}}, x \mapsto \mathord{\text{h.isAppellHumbert.poincareSeries}}\left(F\left(\mathord{\text{star}}\left(c\right), x\right), F\left(c, x\right)\right)\right) \cdot \mathord{\text{conj}}\left(F\left(\mathord{\text{star}}\left(c\right)\right).\mathord{\text{det}}\right)\right)^{4}\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsDomain}}\left(R\right)\right],\; \left[\mathord{\text{Module.Finite}}\left(\mathbb{Z}, R\right)\right],\; c,\; \kappa,\; \left[\kappa\ne 0\right],\; k : \kappa = c - \mathord{\text{star}}\left(c\right), \\
\mathord{\text{IsSelfAdjoint}}\left(\left(\mathord{\text{quotMean}}\left(\mathord{\text{L.toAddSubgroup}}, x \mapsto \mathord{\text{h.isAppellHumbert.poincareSeries}}\left(F\left(\mathord{\text{star}}\left(c\right), x\right), F\left(c, x\right)\right)\right) \cdot \mathord{\text{conj}}\left(F\left(\mathord{\text{star}}\left(c\right)\right).\mathord{\text{det}}\right)\right)^{4}\right)
\end{gathered}
$$

**Lean declaration (line 56)**

```lean
lemma isSelfAdjoint_quotMean_pow [IsDomain R] [Module.Finite ℤ R]
    c {κ} [NeZero κ] (k : κ = c - star c) :
  IsSelfAdjoint ((quotMean L.toAddSubgroup (fun x ↦
  h.isAppellHumbert.poincareSeries (F (star c) x) (F c x)) * conj (F (star c)).det) ^ 4)
```

## Lean context

```lean
namespace IsHermitianAction

open Complex ComplexConjugate Matrix Module MeasureTheory ComplexOrder QuotientAddGroup Fintype

variable {V R} [FinComplexSpace V] [CommRing R] [StarRing R] {L : Submodule ℤ V} {B F} {β :
  R} (h : IsHermitianAction L B F β) {x y}

include h

variable [IsFullRankLattice L]
```
