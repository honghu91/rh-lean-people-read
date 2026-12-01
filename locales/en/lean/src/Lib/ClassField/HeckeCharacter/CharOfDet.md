# Mathematical notes on `CharOfDet.lean`

Source file `src/Lib/ClassField/HeckeCharacter/CharOfDet.lean`

Declarations identified: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM
> field (known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).
> 
> This file: Tame Hecke character on determinants of integral adelic points is product of residue
> characters.

## `apply_det_eq_prod`

> Let μ have weight e and tame part ψ, trivial outside finitely many distinct places w_i. For
> k in the stabiliser K₀ of the standard lattice, μ(det k) = ∏_i ψ_{w_i}(det(k mod w_i)).

**Lemma**

For any parameter of type $\mathord{\text{μ.HasWeight}}\left(e, \psi\right)$ $h$, parameter $\iota$, parameter of type $\iota \to \mathord{\text{\_}}$ $w$, parameter of type $\mathord{\text{w.Injective}}$ $\mathord{\text{hw}}$, parameter $k$, assuming $\iota$ is a finite type and For any parameter $u$, if $u$ does not belong to $\mathord{\text{Set.range}}\left(w\right)$, then $\psi\left(u\right)$ equals $1$ (denoted by $\mathord{\text{hψ}}$), $\mathord{\text{μ.1}}\left(\mathord{\text{detFin}}\left(s, \mathord{\text{k.1}}\right)\right)$ equals $\prod_{i} \psi\left(w\left(i\right), \mathord{\text{Kf.reduceAt}}\left(\mathord{\text{\_}}, k\right).1.\mathord{\text{det}}\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{μ.HasWeight}}\left(e, \psi\right),\; \iota,\; \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; w : \iota \to \mathord{\text{\_}},\; \mathord{\text{hw}} : \mathord{\text{w.Injective}},\; \mathord{\text{hψ}} : \forall\, u,\quad u \notin \mathord{\text{Set.range}}\left(w\right) \Longrightarrow \psi\left(u\right) = 1,\; k, \\
\mathord{\text{μ.1}}\left(\mathord{\text{detFin}}\left(s, \mathord{\text{k.1}}\right)\right) = \prod_{i} \psi\left(w\left(i\right), \mathord{\text{Kf.reduceAt}}\left(\mathord{\text{\_}}, k\right).1.\mathord{\text{det}}\right)
\end{gathered}
$$

**Lean declaration (line 17)**

```lean
lemma apply_det_eq_prod (h : μ.HasWeight e ψ) {ι} [Fintype ι] {w : ι → _} (hw : w.Injective) (hψ :
  ∀ u ∉ Set.range w, ψ u = 1) k : μ.1 (detFin s k.1) = ∏ i, ψ (w i) (Kf.reduceAt _ k).1.det
```

## `apply_det_eq_one`

**Lemma**

For any parameter of type $\mathord{\text{μ.HasWeight}}\left(e, 1\right)$ $h$, parameter $k$, assuming $k$ belongs to $\mathord{\text{Kf}}\,\ldots$ (denoted by $\mathord{\text{hk}}$), $\mathord{\text{μ.1}}\left(\mathord{\text{detFin}}\left(s, k\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{μ.HasWeight}}\left(e, 1\right),\; k,\; \mathord{\text{hk}} : k \in \mathord{\text{Kf}}\,\ldots, \\
\mathord{\text{μ.1}}\left(\mathord{\text{detFin}}\left(s, k\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
lemma apply_det_eq_one (h : μ.HasWeight e 1) {k} (hk : k ∈ Kf ..) : μ.1 (detFin s k) = 1
```

## Lean context

```lean
namespace AutChar.HasWeight

open Matrix Prod IsIntMatrix

variable {E n} [Field E] [CMType E] [Fintype n] {μ : AutChar E} {e ψ} {s : n → _}
```
