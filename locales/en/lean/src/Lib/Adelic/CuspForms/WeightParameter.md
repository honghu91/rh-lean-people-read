# Mathematical notes on `WeightParameter.lean`

Source file `src/Lib/Adelic/CuspForms/WeightParameter.lean`

Declarations identified: 10.

See the Lean context at the end for file-level parameters and notation.

> Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms
> (known result; see Lib.Adelic.CuspForms.Petersson).
> 
> This file: Harish-Chandra parameter versus highest weight; highest coefficient, degree and dimension
> on compact unitary groups.

## `hcParameter_strictAnti`

**Lemma**

For any parameter $w$, $\mathord{\text{StrictAnti}}\left(\mathord{\text{hcParameter}}\left(\kappa, e, N, w\right)\right)$ holds.

$$
\begin{gathered}
\forall\, w, \\
\mathord{\text{StrictAnti}}\left(\mathord{\text{hcParameter}}\left(\kappa, e, N, w\right)\right)
\end{gathered}
$$

**Lean declaration (line 16)**

```lean
lemma hcParameter_strictAnti {w} : StrictAnti (hcParameter κ e N w)
```

## `isHCParam_hcParameter`

**Lemma**

For any parameter $n$, parameter $\kappa$, $e$, assuming $n$ is a finite type, $\mathord{\text{IsHCParam}}\left(\kappa, e, w : \Phi,\;i \mapsto \mathord{\text{hcParameter}}\left(\kappa, e, \mathord{\text{card}}\left(n\right), w, \mathord{\text{equivFin}}\left(n, i\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, n,\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; \kappa, e, \\
\mathord{\text{IsHCParam}}\left(\kappa, e, w : \Phi,\;i \mapsto \mathord{\text{hcParameter}}\left(\kappa, e, \mathord{\text{card}}\left(n\right), w, \mathord{\text{equivFin}}\left(n, i\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
lemma isHCParam_hcParameter n [Fintype n] κ e : IsHCParam κ e fun (w : Φ) i ↦
  hcParameter κ e (card n) w (equivFin n i)
```

## `hcParameter_eq_of_steps`

> Fix w. If an integer sequence L has L(p) = L(p+1) + 2κ_w(p+1) + 2 whenever p+1 < N and
> equals `hcParameter` at one index q < N, then it equals `hcParameter` at every p < N.

**Lemma**

For any parameter of type $\mathbb{N} \to \mathbb{Z}$ $L$, parameter $q$, assuming For any parameter $p$, if $p + 1$ is less than $N$, then $L\left(p\right)$ equals $L\left(p + 1\right) + 2 \cdot \kappa\left(w, p + 1\right) + 2$ (denoted by $\mathord{\text{hs}}$) and $q$ is less than $N$ (denoted by $\mathord{\text{h₀}}$) and $L\left(q\right)$ equals $\mathord{\text{hcParameter}}\left(\kappa, e, N, w, q\right)$ (denoted by $h$), For any parameter $p$, if $p$ is less than $N$, then $\mathord{\text{hcParameter}}\left(\kappa, e, N, w, p\right)$ equals $L\left(p\right)$.

$$
\begin{gathered}
\forall\, L : \mathbb{N} \to \mathbb{Z},\; \mathord{\text{hs}} : \forall\, p,\quad p + 1 < N \Longrightarrow L\left(p\right) = L\left(p + 1\right) + 2 \cdot \kappa\left(w, p + 1\right) + 2,\; q,\; \mathord{\text{h₀}} : q < N,\; h : L\left(q\right) = \mathord{\text{hcParameter}}\left(\kappa, e, N, w, q\right), \\
\forall\, p, \\
p < N\;\Longrightarrow \\
\mathord{\text{hcParameter}}\left(\kappa, e, N, w, p\right) = L\left(p\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
lemma hcParameter_eq_of_steps (L : ℕ → ℤ) (hs : ∀ p, p + 1 < N → L p = L (p + 1) + 2 * κ w (p + 1) +
  2) {q} (h₀ : q < N) (h : L q = hcParameter κ e N w q) : ∀ p < N, hcParameter κ e N w p = L p
```

## `highestVector_cyclic`

> Irreducibility: let each l_w be injective, v = `highestVector` κ l, and x range over the product
> of compact unitary groups. If ⟨v, xu⟩ = 0 for all x, or the linear form f kills all xv, then
> f(u) = 0.

**Lemma**

For any parameter of type $\forall\, w,\quad l\left(w\right).\mathord{\text{Injective}}$ $h$, parameter $e$, parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathbb{C}$ $f$, parameter $u$, if ((For any parameter $x$, $\mathord{\text{gramForm}}\left(\mathord{\text{highestVector}}\left(\kappa, l\right), \mathord{\text{conjWeylRep}}\left(\kappa, e, \left(s := 1\right), x, u\right)\right)$ equals $0$) or (For any parameter $x$, $f\left(\mathord{\text{conjWeylRep}}\left(\kappa, e, \left(s := 1\right), x, \mathord{\text{highestVector}}\left(\kappa, l\right)\right)\right)$ equals $0$)), then $f\left(u\right)$ equals $0$.

$$
\begin{gathered}
\forall\, h : \forall\, w,\quad l\left(w\right).\mathord{\text{Injective}},\; e,\; f : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathbb{C},\; u, \\
\left(\forall\, x,\quad \mathord{\text{gramForm}}\left(\mathord{\text{highestVector}}\left(\kappa, l\right), \mathord{\text{conjWeylRep}}\left(\kappa, e, \left(s := 1\right), x, u\right)\right) = 0\right) \lor \left(\forall\, x,\quad f\left(\mathord{\text{conjWeylRep}}\left(\kappa, e, \left(s := 1\right), x, \mathord{\text{highestVector}}\left(\kappa, l\right)\right)\right) = 0\right)\;\Longrightarrow \\
f\left(u\right) = 0
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma highestVector_cyclic (h : ∀ w, (l w).Injective) e (f : _ →ₗ[ℂ] ℂ) u : (∀ x,
  gramForm (highestVector κ l) (conjWeylRep κ e (s := 1) x u) = 0) ∨ (∀ x,
  f (conjWeylRep κ e (s := 1) x (highestVector κ l)) = 0) → f u = 0
```

## `IsHCParam.eq_hcParameter`

**Lemma**

For any parameter $i$, $l\left(w, i\right)$ equals $\mathord{\text{hcParameter}}\left(\kappa, e, \mathord{\text{card}}\left(n\right), w, \mathord{\text{decrPosition}}\left(l\left(w\right), i\right)\right)$.

$$
\begin{gathered}
\forall\, i, \\
l\left(w, i\right) = \mathord{\text{hcParameter}}\left(\kappa, e, \mathord{\text{card}}\left(n\right), w, \mathord{\text{decrPosition}}\left(l\left(w\right), i\right)\right)
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
lemma IsHCParam.eq_hcParameter i : l w i = hcParameter κ e (card n) w (decrPosition (l w) i)
```

## `IsHCParam.exists_decrPosition_eq`

**Lemma**

For any parameter $q$, assuming $q$ is less than $\mathord{\text{card}}\left(n\right)$ (denoted by $\mathord{\text{hq}}$), There exists parameter $i$ such that $\mathord{\text{decrPosition}}\left(l\left(w\right), i\right)$ equals $q$ and ($l\left(w, i\right)$ equals $\mathord{\text{hcParameter}}\left(\kappa, e, \mathord{\text{card}}\left(n\right), w, q\right)$ and (For any parameter $x$, if $x$ is less than $l\left(w, i\right)$, then $q$ is less than $\#\left\{ k \;\middle|\; x < l\left(w, k\right) \right\}$)).

$$
\begin{gathered}
\forall\, q,\; \mathord{\text{hq}} : q < \mathord{\text{card}}\left(n\right), \\
\exists\, i,\quad \mathord{\text{decrPosition}}\left(l\left(w\right), i\right) = q \land l\left(w, i\right) = \mathord{\text{hcParameter}}\left(\kappa, e, \mathord{\text{card}}\left(n\right), w, q\right) \land \left(\forall\, x,\quad x < l\left(w, i\right) \Longrightarrow q < \#\left\{ k \;\middle|\; x < l\left(w, k\right) \right\}\right)
\end{gathered}
$$

**Lean declaration (line 45)**

```lean
lemma IsHCParam.exists_decrPosition_eq {q} (hq : q < card n) : ∃ i, decrPosition (l w) i = q ∧
  l w i = hcParameter κ e (card n) w q ∧ ∀ x <
  l w i, q < #{k | x < l w k}
```

## `IsHCParam.hasGap`

**Lemma**

For any parameter $c$, $l\left(w\right).\mathord{\text{HasGap}}\left(c\right)$ holds.

$$
\begin{gathered}
\forall\, c, \\
l\left(w\right).\mathord{\text{HasGap}}\left(c\right)
\end{gathered}
$$

**Lean declaration (line 50)**

```lean
lemma IsHCParam.hasGap c : (l w).HasGap c
```

## `IsHCParam.lowestKType_eq`

> If l is twice the Harish-Chandra parameter of (κ, e), then for signs all 1, `lowestKType` of l_w
> at i equals e_w + Σ_{p<h<|n|} κ_w(h), p the number of j with l_w(j) > l_w(i).

**Lemma**

For any parameter $i$, $l\left(w\right).\mathord{\text{lowestKType}}\left(i\right)$ equals $e\left(w\right) + \mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(n\right), \kappa, \left(w, \mathord{\text{decrPosition}}\left(l\left(w\right), i\right)\right)\right)$.

$$
\begin{gathered}
\forall\, i, \\
l\left(w\right).\mathord{\text{lowestKType}}\left(i\right) = e\left(w\right) + \mathord{\text{diagramWeight}}\left(\mathord{\text{rankAt}}\left(n\right), \kappa, \left(w, \mathord{\text{decrPosition}}\left(l\left(w\right), i\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
lemma IsHCParam.lowestKType_eq i : (l w).lowestKType i = e w + diagramWeight (rankAt n) κ (w,
  decrPosition (l w) i)
```

## `IsHCParam.gramForm_conjWeylRep_eq_dsCoeff`

> If l is twice the Harish-Chandra parameter of (κ, e), the matrix coefficient ⟨v⁺, ρ(x)v⁺⟩ of
> ρ = `conjWeylRep` on the product of compact groups U(n), at v⁺ = `highestVector`, is ∏_w conj
> ψ_{l_w}(x_w), with ψ = `HCParam.dsCoeff`.

**Lemma**

For any parameter $x$, $\mathord{\text{gramForm}}\left(\mathord{\text{highestVector}}\left(\kappa, l\right), \mathord{\text{conjWeylRep}}\left(\kappa, e, \left(s := 1\right), x, \mathord{\text{highestVector}}\left(\kappa, l\right)\right)\right)$ equals $\prod_{w} \mathord{\text{conj}}\left(l\left(w\right).\mathord{\text{dsCoeff}}\left(x\left(w\right)\right)\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{gramForm}}\left(\mathord{\text{highestVector}}\left(\kappa, l\right), \mathord{\text{conjWeylRep}}\left(\kappa, e, \left(s := 1\right), x, \mathord{\text{highestVector}}\left(\kappa, l\right)\right)\right) = \prod_{w} \mathord{\text{conj}}\left(l\left(w\right).\mathord{\text{dsCoeff}}\left(x\left(w\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 61)**

```lean
lemma IsHCParam.gramForm_conjWeylRep_eq_dsCoeff x : gramForm (highestVector κ l)
  (conjWeylRep κ e (s := 1) x (highestVector κ l)) = ∏ w, conj ((l w).dsCoeff (x w))
```

## `IsHCParam.prod_formalDegree`

> If l is twice the Harish-Chandra parameter of (κ, e), the product over w of the formal
> degrees `formalDegree` of l_w
> for the compact group U(n) equals the dimension of the representation of weight κ.

**Lemma**

$\prod_{w} l\left(w\right).\mathord{\text{formalDegree}}$ equals $\mathord{\text{card}}\left(\mathord{\text{WeylIndex}}\left(n, \kappa\right)\right)$.

$$
\prod_{w} l\left(w\right).\mathord{\text{formalDegree}} = \mathord{\text{card}}\left(\mathord{\text{WeylIndex}}\left(n, \kappa\right)\right)
$$

**Lean declaration (line 71)**

```lean
lemma IsHCParam.prod_formalDegree : ∏ w, (l w).formalDegree = card (WeylIndex n κ)
```

## Lean context

```lean
open MeasureTheory Complex ComplexConjugate Finset Fintype

variable {Φ n} [Fintype Φ] [Fintype n] {κ e N} {l : Φ → @HCParam n 1} (h : IsHCParam κ e l) (w)

attribute [local grind] hcParameter IsHCParam decrPosition

include h
```
