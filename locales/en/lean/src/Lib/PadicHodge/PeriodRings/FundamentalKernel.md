# Mathematical notes on `FundamentalKernel.lean`

Source file `src/Lib/PadicHodge/PeriodRings/FundamentalKernel.lean`

Declarations identified: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Fontaine's period rings and the fundamental exact sequence (known result; see
> Lib.PadicHodge.PeriodRings.BdR).
> 
> This file: Kernel of the fundamental exact sequence for B_max; pole bound by powers of μ.

## `pow_smul_mem_range_BPlus`

> Let y ∈ B, a ∈ ℕ, and let ν ∈ A_inf be divisible by μ. If the image of φ^n(y) in B_dR lies
> in t^(−a)B_dR^+ for every n ≥ 0, then ν^a y lies in the image of B^+.

**Lemma**

For any parameter of type $\mathord{\text{Bcris}}$ $y$, natural number $a$, parameter $\nu$, assuming $\mathord{\text{mu}}$ divides $\nu$ (denoted by $\mathord{\text{hν}}$) and For any parameter $n$, $\uparrow \left(\left(\left\langle \mathord{\text{.ofAdd}}\left(n\right), 1 \right\rangle : \mathord{\text{FrobGal}}\right) \cdot y\right)$ belongs to $\mathord{\text{hodgeFil}}\left(-a\right)$ (denoted by $h$), There exists parameter of type $\mathord{\text{BPlus}}$ $c$ such that $c$ equals $\nu^{a} \cdot y$.

$$
\begin{gathered}
\forall\, y : \mathord{\text{Bcris}},\; a\in \mathbb{N},\; \nu,\; \mathord{\text{hν}} : \mathord{\text{mu}} \mid \nu,\; h : \forall\, n,\quad \uparrow \left(\left(\left\langle \mathord{\text{.ofAdd}}\left(n\right), 1 \right\rangle : \mathord{\text{FrobGal}}\right) \cdot y\right) \in \mathord{\text{hodgeFil}}\left(-a\right), \\
\exists\, c : \mathord{\text{BPlus}},\quad c = \nu^{a} \cdot y
\end{gathered}
$$

**Lean declaration (line 14)**

```lean
lemma pow_smul_mem_range_BPlus (y : Bcris) (a : ℕ) {ν} (hν : mu ∣ ν) (h : ∀ n,
  ↑((⟨.ofAdd n, 1⟩ : FrobGal) • y) ∈ hodgeFil (-a)) : ∃ c : BPlus, c = ν ^ a • y
```

## `Bcris.exists_padic_eq_of_frobEnd_fixed`

> Kernel in the fundamental exact sequence: an element y of B with φ(y) = y whose image in
> B_dR lies in B_dR^+ belongs to Q_p.
> 
> Known result: Fontaine's period rings and the fundamental exact sequence.

**Lemma**

For any parameter of type $\mathord{\text{Bcris}}$ $y$, parameter of type $\mathord{\text{BdRPlus}}$ $x$, assuming $\mathord{\text{frobEnd}}\left(y\right)$ equals $y$ (denoted by $h$) and $\left(y : \mathord{\text{BdR}}\right)$ equals $x$ (denoted by $\mathord{\text{hx}}$), There exists parameter of type $\mathord{\text{ℚ\_}}\left[p\right]$ $a$ such that $a$ equals $y$.

$$
\begin{gathered}
\forall\, y : \mathord{\text{Bcris}},\; h : \mathord{\text{frobEnd}}\left(y\right) = y,\; x : \mathord{\text{BdRPlus}},\; \mathord{\text{hx}} : \left(y : \mathord{\text{BdR}}\right) = x, \\
\exists\, a : \mathord{\text{ℚ\_}}\left[p\right],\quad a = y
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
lemma Bcris.exists_padic_eq_of_frobEnd_fixed {y : Bcris} (h : frobEnd y = y) {x : BdRPlus} (hx :
  (y : BdR) = x) : ∃ a : ℚ_[p], a = y
```

## Lean context

```lean
open Algebra IsScalarTower IsLocalization.Away algebraMap Function

variable {p} [ThePrime p]
```
