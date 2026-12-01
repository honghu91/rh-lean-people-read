# Mathematical notes on `CentralProjections.lean`

Source file `src/Lib/General/Groups/CentralProjections.lean`

Declarations identified: 10.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of group theory (textbook or folklore).
> 
> This file: Central idempotents of group algebras and their tensor products over product groups.

## `IsClassFunction.commute`

**Lemma**

For any parameter of type $\mathord{\text{IsClassFunction}}\left(\mathord{\text{e.coeff}}\right)$ $h$, parameter $x$, $\mathord{\text{Commute}}\left(x, e\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsClassFunction}}\left(\mathord{\text{e.coeff}}\right),\; x, \\
\mathord{\text{Commute}}\left(x, e\right)
\end{gathered}
$$

**Lean declaration (line 12)**

```lean
lemma IsClassFunction.commute (h : IsClassFunction e.coeff) x :
    Commute x e
```

## `asAlgebraHom_eq_sum`

**Lemma**

For any parameter of type $\mathord{\text{Representation}}\left(\mathbb{C}, H, V\right)$ $\sigma$, parameter of type $\mathbb{C}\left[H\right]$ $e$, assuming $H$ is a finite type, $\mathord{\text{σ.asAlgebraHom}}\left(e\right)$ equals $\sum_{s} \mathord{\text{e.coeff}}\left(s\right) \cdot \sigma\left(s\right)$.

$$
\begin{gathered}
\forall\, \sigma : \mathord{\text{Representation}}\left(\mathbb{C}, H, V\right),\; e : \mathbb{C}\left[H\right],\; \left[\mathord{\text{Fintype}}\left(H\right)\right], \\
\mathord{\text{σ.asAlgebraHom}}\left(e\right) = \sum_{s} \mathord{\text{e.coeff}}\left(s\right) \cdot \sigma\left(s\right)
\end{gathered}
$$

**Lean declaration (line 15)**

```lean
lemma asAlgebraHom_eq_sum (σ : Representation ℂ H V) {e : ℂ[H]} [Fintype H] :
    σ.asAlgebraHom e = ∑ s, e.coeff s • σ s
```

## `IsCentralProj`

> e is a central idempotent of the complex group algebra of a group.

**Definition of the proposition**

For any parameter of type $\mathbb{C}\left[H\right]$ $e$, $\mathord{\text{IsIdempotentElem}}\left(e\right)$ holds and $\mathord{\text{IsClassFunction}}\left(\mathord{\text{e.coeff}}\right)$ holds.

$$
\begin{gathered}
\forall\, e : \mathbb{C}\left[H\right], \\
\mathord{\text{IsIdempotentElem}}\left(e\right) \land \mathord{\text{IsClassFunction}}\left(\mathord{\text{e.coeff}}\right)
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
def IsCentralProj (e : ℂ[H]) := IsIdempotentElem e ∧ IsClassFunction e.coeff
```

## `piTensorElem`

> The multiplicative map sending (x_i), x_i in ℂ[G_i], to ⊗x_i in ℂ[∏G_i], whose coefficient
> at (s_i) is the product of the coefficients x_i(s_i).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 26)**

```lean
@[simps!] noncomputable def piTensorElem : (∀ i, ℂ[G i]) →* ℂ[∀ i, G i] :=
    ⟨⟨fun x ↦ groupAlgElem fun s ↦ ∏ i, (x i).coeff (s i), by aesop⟩, by aesop⟩
```

## `asAlgebraHom_piTensorElem_mulSingle`

> For a complex representation ρ of a finite product ∏ G_j of finite groups and x in ℂ[G_i],
> the pure tensor with x at i and 1 elsewhere acts as x acts in the restriction of ρ to the
> factor G_i.

**Lemma**

For any parameter $i$, $x$, $\mathord{\text{ρ.asAlgebraHom}}\left(\mathord{\text{piTensorElem}}\left(\mathord{\text{Pi.mulSingle}}\left(i, x\right)\right)\right)$ equals $\mathord{\text{asAlgebraHom}}\left(\mathord{\text{ρ.comp}}\left(\mathord{\text{.mulSingle}}\left(G, i\right)\right), x\right)$.

$$
\begin{gathered}
\forall\, i, x, \\
\mathord{\text{ρ.asAlgebraHom}}\left(\mathord{\text{piTensorElem}}\left(\mathord{\text{Pi.mulSingle}}\left(i, x\right)\right)\right) = \mathord{\text{asAlgebraHom}}\left(\mathord{\text{ρ.comp}}\left(\mathord{\text{.mulSingle}}\left(G, i\right)\right), x\right)
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma asAlgebraHom_piTensorElem_mulSingle i x : ρ.asAlgebraHom (piTensorElem (Pi.mulSingle i x)) =
  asAlgebraHom (ρ.comp (.mulSingle G i)) x
```

## `piTensorElem_apply_eq_zero`

**Lemma**

For any parameter $v$, parameter $i$, assuming $\mathord{\text{asAlgebraHom}}\left(\mathord{\text{ρ.comp}}\left(\mathord{\text{.mulSingle}}\left(G, i\right)\right), x\left(i\right), v\right)$ equals $0$ (denoted by $h$), $\mathord{\text{ρ.asAlgebraHom}}\left(\mathord{\text{piTensorElem}}\left(x\right), v\right)$ equals $0$.

$$
\begin{gathered}
\forall\, v,\; i,\; h : \mathord{\text{asAlgebraHom}}\left(\mathord{\text{ρ.comp}}\left(\mathord{\text{.mulSingle}}\left(G, i\right)\right), x\left(i\right), v\right) = 0, \\
\mathord{\text{ρ.asAlgebraHom}}\left(\mathord{\text{piTensorElem}}\left(x\right), v\right) = 0
\end{gathered}
$$

**Lean declaration (line 37)**

```lean
lemma piTensorElem_apply_eq_zero {v} i (h : asAlgebraHom (ρ.comp (.mulSingle G i)) (x i) v = 0) :
    ρ.asAlgebraHom (piTensorElem x) v = 0
```

## `piTensorElem_mul_eq_zero`

**Lemma**

For any parameter $y$, parameter $i$, assuming $x\left(i\right) \cdot y\left(i\right)$ equals $0$ (denoted by $h$), $\mathord{\text{piTensorElem}}\left(x\right) \cdot \mathord{\text{piTensorElem}}\left(y\right)$ equals $0$.

$$
\begin{gathered}
\forall\, y,\; i,\; h : x\left(i\right) \cdot y\left(i\right) = 0, \\
\mathord{\text{piTensorElem}}\left(x\right) \cdot \mathord{\text{piTensorElem}}\left(y\right) = 0
\end{gathered}
$$

**Lean declaration (line 41)**

```lean
lemma piTensorElem_mul_eq_zero {y} i (h : x i * y i = 0) : piTensorElem x * piTensorElem
  y = 0
```

## `one_sub`

**Lemma**

if $\mathord{\text{IsCentralProj}}\left(e\right)$ holds, then $\mathord{\text{IsCentralProj}}\left(1 - e\right)$ holds.

$$
\begin{gathered}
\mathord{\text{IsCentralProj}}\left(e\right)\;\Longrightarrow \\
\mathord{\text{IsCentralProj}}\left(1 - e\right)
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma one_sub : IsCentralProj e → IsCentralProj (1 - e)
```

## `map`

**Lemma**

For any parameter of type $\mathord{\text{IsCentralProj}}\left(e\right)$ $h$, parameter $\sigma$, $\mathord{\text{IsCentralProj}}\left(\mathord{\text{mapRingHom}}\left(H, \sigma, e\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsCentralProj}}\left(e\right),\; \sigma, \\
\mathord{\text{IsCentralProj}}\left(\mathord{\text{mapRingHom}}\left(H, \sigma, e\right)\right)
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
lemma map (h : IsCentralProj e) σ : IsCentralProj (mapRingHom H σ e)
```

## `piTensorElem`

**Lemma**

For any parameter of type $\forall\, i,\quad \mathord{\text{IsCentralProj}}\left(x\left(i\right)\right)$ $h$, $\mathord{\text{IsCentralProj}}\left(\mathord{\text{\_root\_.piTensorElem}}\left(x\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \forall\, i,\quad \mathord{\text{IsCentralProj}}\left(x\left(i\right)\right), \\
\mathord{\text{IsCentralProj}}\left(\mathord{\text{\_root\_.piTensorElem}}\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 50)**

```lean
lemma piTensorElem (h : ∀ i, IsCentralProj (x i)) :
    IsCentralProj (_root_.piTensorElem x)
```

## Lean context

```lean
open Fint Function MonoidAlgebra Representation

variable {H} [Group H] {e : ℂ[H]} {V} [AddCommGroup V] [Module ℂ V] {ι} [Fintype ι] {G : ι → _}
  [∀ i, Group (G i)] [∀ i, Finite (G i)] {ρ : Representation ℂ (∀ i, G i) V} {x : ∀ i, ℂ[G i]}

attribute [local simp] Finset.prod_boole Finset.prod_univ_sum Finsupp.single_apply
  Finsupp.sum_fintype coeff_mul_apply_left one_def

namespace IsCentralProj
```
