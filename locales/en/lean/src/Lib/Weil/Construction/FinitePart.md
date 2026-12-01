# Mathematical notes on `FinitePart.lean`

Source file `src/Lib/Weil/Construction/FinitePart.lean`

Declarations identified: 10.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
> result; see Lib.Weil.DualPair.PairSplitting).
> 
> This file: Finite part of the Weil representation: stable, smooth, vacuum characterised by lattice
> invariance.

## `finitePart`

> The finite part 𝒲_f: the subspace of 𝒮(V) spanned by the translates of the vacuum under the
> finite Heisenberg operators `Space.finHeisOp`.

**Definition**

Given parameter of type $\mathord{\text{Space}}\left(E, n, s\right)$ $V$, define $\mathord{\text{finitePart}}\left(V\right)$ as $\mathord{\text{span}}\left(\mathbb{C}, \left(\mathord{\text{.range}}\left(\left(\mathord{\text{V.finHeisOp}}\left(\mathord{\cdot}, \mathord{\text{V.vacElem}}\right)\right)\right)\right)\right)$.

$$
\mathord{\text{finitePart}}\left(V\right) = \mathord{\text{span}}\left(\mathbb{C}, \left(\mathord{\text{.range}}\left(\left(\mathord{\text{V.finHeisOp}}\left(\mathord{\cdot}, \mathord{\text{V.vacElem}}\right)\right)\right)\right)\right)
$$

**Lean declaration (line 18)**

```lean
noncomputable def finitePart (V : Space E n s) := span ℂ (.range (V.finHeisOp · V.vacElem))
```

## `vacElem_mem_finitePart`

**Lemma**

$\mathord{\text{V.vacElem}}$ belongs to $\mathord{\text{V.finitePart}}$.

$$
\mathord{\text{V.vacElem}} \in \mathord{\text{V.finitePart}}
$$

**Lean declaration (line 20)**

```lean
@[simp] lemma vacElem_mem_finitePart : V.vacElem ∈ V.finitePart
```

## `finHeisOp_mem_finitePart`

**Lemma**

if $f$ belongs to $\mathord{\text{V.finitePart}}$, then $\mathord{\text{V.finHeisOp}}\left(x, f\right)$ belongs to $\mathord{\text{V.finitePart}}$.

$$
\begin{gathered}
f \in \mathord{\text{V.finitePart}}\;\Longrightarrow \\
\mathord{\text{V.finHeisOp}}\left(x, f\right) \in \mathord{\text{V.finitePart}}
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
lemma finHeisOp_mem_finitePart : f ∈ V.finitePart → V.finHeisOp x f ∈ V.finitePart
```

## `rho_finVec_mem_finitePart`

**Lemma**

if $f$ belongs to $\mathord{\text{V.finitePart}}$, then $\mathord{\text{V.ϱ}}\left(\mathord{\text{finVec}}\left(x\right), f\right)$ belongs to $\mathord{\text{V.finitePart}}$.

$$
\begin{gathered}
f \in \mathord{\text{V.finitePart}}\;\Longrightarrow \\
\mathord{\text{V.ϱ}}\left(\mathord{\text{finVec}}\left(x\right), f\right) \in \mathord{\text{V.finitePart}}
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
lemma rho_finVec_mem_finitePart : f ∈ V.finitePart → V.ϱ (finVec x) f ∈ V.finitePart
```

## `projReal_of_mem_finitePart`

**Lemma**

if $f$ belongs to $\mathord{\text{V.finitePart}}$, then $\mathord{\text{V.projReal}}\left(f\right)$ equals $f$.

$$
\begin{gathered}
f \in \mathord{\text{V.finitePart}}\;\Longrightarrow \\
\mathord{\text{V.projReal}}\left(f\right) = f
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
@[simp] lemma projReal_of_mem_finitePart : f ∈ V.finitePart → V.projReal f =
  f
```

## `isLocallyConstant_rho_finVec`

> For f in the finite part 𝒲_f, the map x ↦ ϱ(αx)f on finite adelic vectors x is locally
> constant.

**Lemma**

if $f$ belongs to $\mathord{\text{V.finitePart}}$, then $\mathord{\text{IsLocallyConstant}}\left(x \mapsto \mathord{\text{V.ϱ}}\left(\mathord{\text{finVec}}\left(x\right), f\right)\right)$ holds.

$$
\begin{gathered}
f \in \mathord{\text{V.finitePart}}\;\Longrightarrow \\
\mathord{\text{IsLocallyConstant}}\left(x \mapsto \mathord{\text{V.ϱ}}\left(\mathord{\text{finVec}}\left(x\right), f\right)\right)
\end{gathered}
$$

**Lean declaration (line 36)**

```lean
lemma isLocallyConstant_rho_finVec : f ∈ V.finitePart → IsLocallyConstant fun x ↦
  V.ϱ (finVec x) f
```

## `projOn_mem_finitePart`

**Lemma**

For any parameter $S$, if $f$ belongs to $\mathord{\text{V.finitePart}}$, then $\mathord{\text{V.projOn}}\left(S, f\right)$ belongs to $\mathord{\text{V.finitePart}}$.

$$
\begin{gathered}
\forall\, S, \\
f \in \mathord{\text{V.finitePart}}\;\Longrightarrow \\
\mathord{\text{V.projOn}}\left(S, f\right) \in \mathord{\text{V.finitePart}}
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma projOn_mem_finitePart {S} : f ∈ V.finitePart →
  V.projOn S f ∈ V.finitePart
```

## `omega_mem_finitePart`

> The finite adelic unitary group preserves the finite part: if f lies in 𝒲_f, then so does
> ω(1,g)f for every finite point g.

**Lemma**

For any parameter $g$, if $f$ belongs to $\mathord{\text{V.finitePart}}$, then $\mathord{\text{V.ω}}\left(\left(1, g\right), f\right)$ belongs to $\mathord{\text{V.finitePart}}$.

$$
\begin{gathered}
\forall\, g, \\
f \in \mathord{\text{V.finitePart}}\;\Longrightarrow \\
\mathord{\text{V.ω}}\left(\left(1, g\right), f\right) \in \mathord{\text{V.finitePart}}
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma omega_mem_finitePart g : f ∈ V.finitePart → V.ω (1, g) f ∈ V.finitePart
```

## `exists_eq_smul_omega_vacElem`

> Let g be in G_f and f in the finite part 𝒲_f. If all operators `Space.finHeisOp` at gy, y in
> Ô^n, fix f, then f is a complex multiple of ω(g)vac.

**Lemma**

For any parameter $g$, assuming $f$ belongs to $\mathord{\text{V.finitePart}}$ (denoted by $\mathord{\text{hf}}$) and For any parameter $y$, if $y$ belongs to $\mathord{\text{stdLattice}}\left(E, n\right)$, then $\mathord{\text{V.finHeisOp}}\left(\mathord{\text{g.1.1}} \cdot \mathord{\text{ᵥ}}\left(y\right), f\right)$ equals $f$ (denoted by $h$), There exists complex number $c$ such that $f$ equals $c \cdot \mathord{\text{V.ω}}\left(\left(1, g\right), \mathord{\text{V.vacElem}}\right)$.

$$
\begin{gathered}
\forall\, g,\; \mathord{\text{hf}} : f \in \mathord{\text{V.finitePart}},\; h : \forall\, y,\quad y \in \mathord{\text{stdLattice}}\left(E, n\right) \Longrightarrow \mathord{\text{V.finHeisOp}}\left(\mathord{\text{g.1.1}} \cdot \mathord{\text{ᵥ}}\left(y\right), f\right) = f, \\
\exists\, c\in \mathbb{C},\quad f = c \cdot \mathord{\text{V.ω}}\left(\left(1, g\right), \mathord{\text{V.vacElem}}\right)
\end{gathered}
$$

**Lean declaration (line 57)**

```lean
lemma exists_eq_smul_omega_vacElem {g} (hf : f ∈ V.finitePart) (h : ∀ y ∈ stdLattice E n,
  V.finHeisOp (g.1.1 *ᵥ y) f = f) : ∃ c : ℂ, f =
  c • V.ω (1, g) V.vacElem
```

## `eventually_omega_eq_self`

> Vectors of the finite part are smooth: for f in 𝒲_f, ω(1,k)f = f for all k in a
> neighbourhood of 1 in the finite adelic unitary group.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 65)**

```lean
lemma eventually_omega_eq_self : f ∈ V.finitePart → ∀ᶠ k in nhds 1, V.ω (1, k) f = f := by
  apply span_induction <;> simp <;> intros <;> try apply Filter.EventuallyEq.comp₂ <;> tauto
  filter_upwards [((isLocallyConstant_rho_finVec V.vacElem_mem_finitePart).comp_continuous (f :=
    (·.1.1 *ᵥ ‹_›)) (by fun_prop)).eventually_eq 1, isOpen_Kf.mem_nhds (by simp)]
  simp_all [finHeisOp, @ω_of_mem_Kf (S := ⊤)]
```

## Lean context

```lean
open IsLocallyConstant Matrix Submodule

variable {E} [Field E] [CMType E] [WeilData E] {n}
  [Fintype n] {s} {V : Space E n s} {f} (x)

namespace Space

attribute [local simp] add_mem stdLattice.semichar projOn_finHeisOp integrated_finHeisOp
  finHeisOp_mem_finitePart smul_mem

attribute [irreducible] finitePart
```
