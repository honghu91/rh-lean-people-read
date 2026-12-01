# Mathematical notes on `RowVolume.lean`

Source file `src/New/Rows/RowVolume.lean`

Declarations identified: 8.

See the Lean context at the end for file-level parameters and notation.

> Part of: The rows repay the cost of the idle directions (see New.Rows.LiftVolumeHeight).
> 
> This file: Volume of the chain on rows factors into volumes of single lifts.

## `normDet_sq_eq_pow_mul_det`

> Let u: U → V be a linear map of finite-dimensional complex Hilbert spaces and S an
> endomorphism of U with ⟨ux, uy⟩ = a⟨x, Sy⟩ for all x, y. Then det(u*u) = a^D·det S, D = dim
> U.

**Lemma**

For any parameter of type $U \mathbin{\text{→ₗ}_{\mathbb{C}}} V$ $u$, parameter of type $\mathord{\text{End}}\left(\mathbb{C}, U\right)$ $S$, parameter $a$, assuming an instance of $\mathord{\text{Module.Finite}}\left(\mathbb{C}, U\right)$ is available and For any parameter $x$, $y$, $\mathord{\text{inner}}\left(\mathbb{C}, u\left(x\right), u\left(y\right)\right)$ equals $a \cdot \mathord{\text{inner}}\left(\mathbb{C}, x, S\left(y\right)\right)$ (denoted by $h$), $\mathord{\text{u.normDet}}^{2}$ equals $a^{\mathord{\text{finrank}}\left(\mathbb{C}, U\right)} \cdot \mathord{\text{S.det}}$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Module.Finite}}\left(\mathbb{C}, U\right)\right],\; u : U \mathbin{\text{→ₗ}_{\mathbb{C}}} V,\; S : \mathord{\text{End}}\left(\mathbb{C}, U\right),\; a,\; h : \forall\, x, y,\quad \mathord{\text{inner}}\left(\mathbb{C}, u\left(x\right), u\left(y\right)\right) = a \cdot \mathord{\text{inner}}\left(\mathbb{C}, x, S\left(y\right)\right), \\
\mathord{\text{u.normDet}}^{2} = a^{\mathord{\text{finrank}}\left(\mathbb{C}, U\right)} \cdot \mathord{\text{S.det}}
\end{gathered}
$$

**Lean declaration (line 15)**

```lean
lemma normDet_sq_eq_pow_mul_det [Module.Finite ℂ U]
    (u : U →ₗ[ℂ] V) (S : End ℂ U) {a} (h : ∀ x y, inner ℂ (u x) (u y) =
  a * inner ℂ x (S y)) : u.normDet ^ 2 = a ^ finrank ℂ U * S.det
```

## `Data.liftVolume`

> For an m-fold twist ϑ, the volume det(u*u) of u = θ_j^* for the twist ϑ^j, restricted to the
> good forms on U(W_j).

**Definition**

Given parameter of type $\mathord{\text{D.MFoldTwist}}$ $\mathord{\text{ϑ}}$, parameter $j$, define $\mathord{\text{Data.liftVolume}}\left(\mathord{\text{ϑ}}, j\right)$ as $\left(\mathord{\text{D.goodLift}}\left(\mathord{\text{ϑ.pow}}\left(j\right), j\right).\mathord{\text{normDet}} : \mathbb{C}\right)^{2}$.

$$
\mathord{\text{Data.liftVolume}}\left(\mathord{\text{ϑ}}, j\right) = \left(\mathord{\text{D.goodLift}}\left(\mathord{\text{ϑ.pow}}\left(j\right), j\right).\mathord{\text{normDet}} : \mathbb{C}\right)^{2}
$$

**Lean declaration (line 23)**

```lean
noncomputable def Data.liftVolume (ϑ : D.MFoldTwist) j := ((D.goodLift (ϑ.pow j) j).normDet : ℂ) ^ 2
```

## `Data.Θ`

> The lift Θ_ϑ: the composite `Data.iotaAtLevel` of the m theta lifts for the twist ϑ, restricted
> to the rows.

**Abbreviation**

Given parameter of type $\mathord{\text{D.MFoldTwist}}$ $\mathord{\text{ϑ}}$, define $\mathord{\text{Data.Θ}}\left(\mathord{\text{ϑ}}\right)$ as $\mathord{\text{D.iotaAtLevel}}\left(\mathord{\text{ϑ}}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{D.rows.subtype}}\right)$.

$$
\mathord{\text{Data.Θ}}\left(\mathord{\text{ϑ}}\right) = \mathord{\text{D.iotaAtLevel}}\left(\mathord{\text{ϑ}}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{D.rows.subtype}}\right)
$$

**Lean declaration (line 27)**

```lean
noncomputable abbrev Data.Θ (ϑ : D.MFoldTwist) := D.iotaAtLevel ϑ ∘ₗ D.rows.subtype
```

## `Data.𝔷`

> The volume 𝔷(ϑ) = det(u*u) of u = ι_ϑ (`Data.iotaAtLevel`) restricted to the space of rows.

**Definition**

Given parameter $\mathord{\text{ϑ}}$, define $\mathord{\text{Data.𝔷}}\left(\mathord{\text{ϑ}}\right)$ as $\left(\mathord{\text{D.Θ}}\left(\mathord{\text{ϑ}}\right).\mathord{\text{normDet}} : \mathbb{C}\right)^{2}$.

$$
\mathord{\text{Data.𝔷}}\left(\mathord{\text{ϑ}}\right) = \left(\mathord{\text{D.Θ}}\left(\mathord{\text{ϑ}}\right).\mathord{\text{normDet}} : \mathbb{C}\right)^{2}
$$

**Lean declaration (line 30)**

```lean
noncomputable def Data.𝔷 ϑ := ((D.Θ ϑ).normDet : ℂ) ^ 2
```

## `Data.volume_iota_eq_prod_liftVolume`

> There are c(ϑ) with 0 ≠ 𝔷(ϑ) = |c(ϑ)|^D ∏_{j=1}^m λ_j(ϑ^j), D = `Data.rowDim`, for all ϑ whose
> first m powers are twists; under `Data.IsFitFamily`, |c(θ(ι))/c(1)|^{−2} has height at most
> 2m²t·x^999. Here λ_j(ϑ^j) is `Data.liftVolume` ϑ j.
> 
> The rows repay the cost of the idle directions.

**Lemma**

There exists parameter $c$ such that $\mathord{\text{D.CostsSquares}}\left(\mathord{\text{D.m}} \cdot \mathord{\text{D.m}}, c\right)$ holds and (For any parameter $\mathord{\text{ϑ}}$, $\mathord{\text{D.𝔷}}\left(\mathord{\text{ϑ}}\right)$ does not equal $0$ and $\mathord{\text{D.𝔷}}\left(\mathord{\text{ϑ}}\right)$ equals $\left\lVert c\left(\mathord{\text{ϑ}}\right) \right\rVert^{\mathord{\text{D.rowDim}}} \cdot \left(\prod_{j \in \mathord{\text{Icc}}\left(1, \mathord{\text{D.m}}\right)} \mathord{\text{D.liftVolume}}\left(\mathord{\text{ϑ}}, j\right)\right)$).

$$
\exists\, c,\quad \mathord{\text{D.CostsSquares}}\left(\mathord{\text{D.m}} \cdot \mathord{\text{D.m}}, c\right) \land \left(\forall\, \mathord{\text{ϑ}},\quad \mathord{\text{D.𝔷}}\left(\mathord{\text{ϑ}}\right) \ne 0 \land \mathord{\text{D.𝔷}}\left(\mathord{\text{ϑ}}\right) = \left\lVert c\left(\mathord{\text{ϑ}}\right) \right\rVert^{\mathord{\text{D.rowDim}}} \cdot \left(\prod_{j \in \mathord{\text{Icc}}\left(1, \mathord{\text{D.m}}\right)} \mathord{\text{D.liftVolume}}\left(\mathord{\text{ϑ}}, j\right)\right)\right)
$$

**Lean declaration (line 37)**

```lean
lemma Data.volume_iota_eq_prod_liftVolume : ∃ c, D.CostsSquares (D.m * D.m) c ∧ ∀ ϑ, D.𝔷 ϑ ≠ 0 ∧
  D.𝔷 ϑ = ‖c ϑ‖ ^ D.rowDim * ∏ j ∈ Icc 1 D.m, D.liftVolume ϑ j
```

## `Data.range_tupleIdem_le`

> For a representation f of the group algebra and a good tuple of labels c
> (`Data.goodTupleFamilies`), the image of the idempotent of c lies in the image of `Data.e₀`.

**Lemma**

For any parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₐ}_{\mathbb{C}}} \mathord{\text{End}}\left(\mathbb{C}, U\right)$ $f$, parameter $c$, assuming $c$ belongs to $\mathord{\text{D.goodTupleFamilies}}$ (denoted by $h$), $f\left(\mathord{\text{tupleIdem}}\left(\mathord{\text{\_}}, c\right)\right).\mathord{\text{range}}$ is less than or equal to $f\left(\mathord{\text{D.e₀}}\right).\mathord{\text{range}}$.

$$
\begin{gathered}
\forall\, f : \mathord{\text{\_}} \mathbin{\text{→ₐ}_{\mathbb{C}}} \mathord{\text{End}}\left(\mathbb{C}, U\right),\; c,\; h : c \in \mathord{\text{D.goodTupleFamilies}}, \\
f\left(\mathord{\text{tupleIdem}}\left(\mathord{\text{\_}}, c\right)\right).\mathord{\text{range}} \le f\left(\mathord{\text{D.e₀}}\right).\mathord{\text{range}}
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
lemma Data.range_tupleIdem_le {f : _ →ₐ[ℂ] End ℂ U} {c} (h : c ∈ D.goodTupleFamilies) :
    (f (tupleIdem _ c)).range ≤ (f D.e₀).range
```

## `Data.groupAlgAction_auxLift`

**Lemma**

For any parameter $\mathord{\text{ϑ}}$, parameter of type $\mathord{\text{D.LiftIndex}}$ $j$, parameter $x$, parameter $y$, $\mathord{\text{D.auxLift}}\left(\mathord{\text{ϑ}}, j, \mathord{\text{D.principalRep}}\left(\mathord{\text{\_}}\right).\mathord{\text{asAlgebraHom}}\left(x, y\right)\right)$ equals $\mathord{\text{D.auxPair}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{groupAlgAction}}\left(x, \mathord{\text{D.auxLift}}\left(\mathord{\text{ϑ}}, j, y\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{ϑ}},\; j : \mathord{\text{D.LiftIndex}},\; x,\; y, \\
\mathord{\text{D.auxLift}}\left(\mathord{\text{ϑ}}, j, \mathord{\text{D.principalRep}}\left(\mathord{\text{\_}}\right).\mathord{\text{asAlgebraHom}}\left(x, y\right)\right) = \mathord{\text{D.auxPair}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{groupAlgAction}}\left(x, \mathord{\text{D.auxLift}}\left(\mathord{\text{ϑ}}, j, y\right)\right)
\end{gathered}
$$

**Lean declaration (line 67)**

```lean
lemma Data.groupAlgAction_auxLift {ϑ} {j : D.LiftIndex} {x} y :
  D.auxLift ϑ j ((D.principalRep _).asAlgebraHom x y) = (D.auxPair ϑ j).groupAlgAction x (D.auxLift
  ϑ j y)
```

## `Data.range_goodLift_le`

> For 1 ≤ j ≤ m, a subspace N that contains θ_{j,ϑ}^* y for every good form y on U(W_j) with a
> Hecke eigensystem whose lift lies in the image of the idempotent of one good tuple contains all
> lifts of good forms (the range of `Data.goodLift`).

**Lemma**

For any parameter $\mathord{\text{ϑ}}$, parameter of type $\mathord{\text{D.LiftIndex}}$ $j$, parameter $N$, assuming For any parameter $p$, For any parameter $y$, if $y$ belongs to $\mathord{\text{D.goodForms}}\left(\mathord{\text{\_}}\right) \sqcap \mathord{\text{D.eigenPart}}\left(\mathord{\text{\_}}, p\right)$, then For any parameter $c$, if $c$ belongs to $\mathord{\text{D.goodTupleFamilies}}$ and $\mathord{\text{D.auxLift}}\left(\mathord{\text{ϑ}}, j, y\right)$ belongs to $\mathord{\text{AuxPair.groupAlgAction}}\left(\mathord{\text{\_}}, \mathord{\text{tupleIdem}}\left(\mathord{\text{\_}}, c\right)\right).\mathord{\text{range}}$, then $\mathord{\text{D.auxLift}}\left(\mathord{\text{ϑ}}, j, y\right)$ belongs to $N$ (denoted by $h$), $\mathord{\text{D.goodLift}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{range}}$ is less than or equal to $N$.

$$
\begin{gathered}
\forall\, \mathord{\text{ϑ}},\; j : \mathord{\text{D.LiftIndex}},\; N,\; h : \forall\, p,\quad \forall\, y,\quad y \in \mathord{\text{D.goodForms}}\left(\mathord{\text{\_}}\right) \sqcap \mathord{\text{D.eigenPart}}\left(\mathord{\text{\_}}, p\right) \Longrightarrow \left(\forall\, c,\quad c \in \mathord{\text{D.goodTupleFamilies}} \Longrightarrow \mathord{\text{D.auxLift}}\left(\mathord{\text{ϑ}}, j, y\right) \in \mathord{\text{AuxPair.groupAlgAction}}\left(\mathord{\text{\_}}, \mathord{\text{tupleIdem}}\left(\mathord{\text{\_}}, c\right)\right).\mathord{\text{range}} \Longrightarrow \mathord{\text{D.auxLift}}\left(\mathord{\text{ϑ}}, j, y\right) \in N\right), \\
\mathord{\text{D.goodLift}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{range}} \le N
\end{gathered}
$$

**Lean declaration (line 75)**

```lean
lemma Data.range_goodLift_le {ϑ} {j : D.LiftIndex} {N} (h : ∀ p, ∀ y ∈ D.goodForms _ ⊓ D.eigenPart _
  p, ∀ c ∈ D.goodTupleFamilies, D.auxLift ϑ j y ∈ (AuxPair.groupAlgAction _ (tupleIdem _ c)).range →
  D.auxLift ϑ j y ∈ N) : (D.goodLift ϑ j).range ≤ N
```

## Lean context

```lean
open Finset Fint LinearMap Module

variable {U V} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] {P} (D : Data P)
```
