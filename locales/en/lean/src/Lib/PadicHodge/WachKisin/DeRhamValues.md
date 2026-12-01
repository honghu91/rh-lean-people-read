# Mathematical notes on `DeRhamValues.lean`

Source file `src/Lib/PadicHodge/WachKisin/DeRhamValues.lean`

Declarations identified: 17.

See the Lean context at the end for file-level parameters and notation.

> Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
> Lib.PadicHodge.WachKisin.PeriodMatrixFrame).
> 
> This file: Value fields in B_dR, filtration lemmas, S-linear retractions preserve B_dR^+
> relations.

## `Lift.phiInvToBdR`

> The ring homomorphism A_inf → B_dR given by φ^{−a} followed by the structure map A_inf →
> B_dR.

**Definition**

Given parameter $a$, define $\mathord{\text{Lift.phiInvToBdR}}\left(a\right)$ as $\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{BdR}}\right).\mathord{\text{comp}}\left(\mathord{\text{MulSemiringAction.toRingHom}}\left(\mathord{\text{\_}}, \mathord{\text{Ainf}}, \left(\varphi^{a}\right)^{-1}\right)\right)$.

$$
\mathord{\text{Lift.phiInvToBdR}}\left(a\right) = \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{BdR}}\right).\mathord{\text{comp}}\left(\mathord{\text{MulSemiringAction.toRingHom}}\left(\mathord{\text{\_}}, \mathord{\text{Ainf}}, \left(\varphi^{a}\right)^{-1}\right)\right)
$$

**Lean declaration (line 15)**

```lean
noncomputable def Lift.phiInvToBdR a := (algebraMap _ BdR).comp
    (MulSemiringAction.toRingHom _ Ainf (φ ^ a)⁻¹)
```

## `Lift.KummerChart.valueField`

> The subfield 𝒦_a of B_dR generated over the fixed field K' of Γ' by the images of S_B and
> φ^{−a}S.

**Definition**

Given parameter $a$, define $\mathord{\text{Lift.KummerChart.valueField}}\left(a\right)$ as $\mathord{\text{IntermediateField.adjoin}}\left(\mathord{\text{localFieldOf}}\left(\mathord{\text{Γ'}}\right), \mathord{\text{.range}}\left(x : \mathord{\text{k.bicommutant}} \times \mathord{\text{k.S}} \mapsto \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{x.1}}\right) \cdot \mathord{\text{phiInvToBdR}}\left(a, \mathord{\text{x.2}}\right)\right)\right)$.

$$
\mathord{\text{Lift.KummerChart.valueField}}\left(a\right) = \mathord{\text{IntermediateField.adjoin}}\left(\mathord{\text{localFieldOf}}\left(\mathord{\text{Γ'}}\right), \mathord{\text{.range}}\left(x : \mathord{\text{k.bicommutant}} \times \mathord{\text{k.S}} \mapsto \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{x.1}}\right) \cdot \mathord{\text{phiInvToBdR}}\left(a, \mathord{\text{x.2}}\right)\right)\right)
$$

**Lean declaration (line 22)**

```lean
noncomputable def Lift.KummerChart.valueField a := IntermediateField.adjoin (localFieldOf Γ')
    (.range fun x : k.bicommutant × k.S ↦ algebraMap _ _ x.1 * phiInvToBdR a x.2)
```

## `Lift.phiInvToBdR_eq_zero_iff`

**Lemma**

$\mathord{\text{phiInvToBdR}}\left(a, r\right)$ equals $0$ if and only if $r$ equals $0$.

$$
\mathord{\text{phiInvToBdR}}\left(a, r\right) = 0 \iff r = 0
$$

**Lean declaration (line 28)**

```lean
@[simp] lemma Lift.phiInvToBdR_eq_zero_iff : phiInvToBdR a r = 0 ↔ r = 0
```

## `Lift.smul_mem_hodgeFil`

**Lemma**

For any parameter $x$, parameter of type $\mathord{\text{Gp}}\left(a\right)$ $g$, assuming an instance of $\mathord{\text{ThePrime}}\left(a\right)$ is available and $x$ belongs to $\mathord{\text{hodgeFil}}\left(n\right)$ (denoted by $h$), $g \cdot x$ belongs to $\mathord{\text{hodgeFil}}\left(n\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{ThePrime}}\left(a\right)\right],\; x,\; g : \mathord{\text{Gp}}\left(a\right),\; h : x \in \mathord{\text{hodgeFil}}\left(n\right), \\
g \cdot x \in \mathord{\text{hodgeFil}}\left(n\right)
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
lemma Lift.smul_mem_hodgeFil [ThePrime a] {x} (g : Gp a) (h : x ∈ hodgeFil n) :
  g • x ∈ hodgeFil n
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{MulSemiringAction}}\left(\mathord{\text{k.galMonoid}}, \mathord{\text{BdR}}\right)$.

$$
\mathord{\text{MulSemiringAction}}\left(\mathord{\text{k.galMonoid}}, \mathord{\text{BdR}}\right)
$$

**Lean declaration (line 37)**

```lean
noncomputable instance : MulSemiringAction k.galMonoid BdR
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{SMulDistribClass}}\left(\mathord{\text{k.galMonoid}}, \mathord{\text{Ainf}}, \mathord{\text{BdR}}\right)$.

$$
\mathord{\text{SMulDistribClass}}\left(\mathord{\text{k.galMonoid}}, \mathord{\text{Ainf}}, \mathord{\text{BdR}}\right)
$$

**Lean declaration (line 40)**

```lean
instance : SMulDistribClass k.galMonoid Ainf BdR
```

## `smul_phiInvToBdR`

**Lemma**

$g \cdot \mathord{\text{phiInvToBdR}}\left(a, r\right)$ equals $\mathord{\text{phiInvToBdR}}\left(a, g \cdot r\right)$.

$$
g \cdot \mathord{\text{phiInvToBdR}}\left(a, r\right) = \mathord{\text{phiInvToBdR}}\left(a, g \cdot r\right)
$$

**Lean declaration (line 42)**

```lean
@[simp] lemma smul_phiInvToBdR : g • phiInvToBdR a r =
  phiInvToBdR a (g • r)
```

## `galMonoid_smul_mem_hodgeFil`

**Lemma**

if $x$ belongs to $\mathord{\text{hodgeFil}}\left(n\right)$, then $g \cdot x$ belongs to $\mathord{\text{hodgeFil}}\left(n\right)$.

$$
\begin{gathered}
x \in \mathord{\text{hodgeFil}}\left(n\right)\;\Longrightarrow \\
g \cdot x \in \mathord{\text{hodgeFil}}\left(n\right)
\end{gathered}
$$

**Lean declaration (line 45)**

```lean
lemma galMonoid_smul_mem_hodgeFil : x ∈ hodgeFil n → g • x ∈ hodgeFil n
```

## `phiInvToBdR_mem_hodgeFil_one_iff`

> For r in A_inf, the image of φ^{−a}(r) in B_dR lies in tB_dR^+ if and only if φ^a(E) divides
> r in A_inf.

**Lemma**

$\mathord{\text{phiInvToBdR}}\left(a, r\right)$ belongs to $\mathord{\text{hodgeFil}}\left(1\right)$ if and only if $\uparrow \mathord{\text{k.frobE}}\left(a\right)$ divides $r$.

$$
\mathord{\text{phiInvToBdR}}\left(a, r\right) \in \mathord{\text{hodgeFil}}\left(1\right) \iff \uparrow \mathord{\text{k.frobE}}\left(a\right) \mid r
$$

**Lean declaration (line 49)**

```lean
lemma phiInvToBdR_mem_hodgeFil_one_iff : phiInvToBdR a r ∈ hodgeFil 1 ↔ ↑(k.frobE a) ∣ r
```

## `mul_mem_hodgeFil_iff_of_not_frobE_dvd`

> If r in A_inf is not divisible by φ^a(E), then for integers m, n and x in B_dR, φ^{−a}(r)^m·x
> lies in tⁿB_dR^+ if and only if x does.

**Lemma**

For any integer $m$, assuming it is not the case that $\uparrow \mathord{\text{k.frobE}}\left(a\right)$ divides $r$ (denoted by $\mathord{\text{hr}}$), $\mathord{\text{phiInvToBdR}}\left(a, r\right)^{m} \cdot x$ belongs to $\mathord{\text{hodgeFil}}\left(n\right)$ if and only if $x$ belongs to $\mathord{\text{hodgeFil}}\left(n\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hr}} : \neg \uparrow \mathord{\text{k.frobE}}\left(a\right) \mid r,\; m\in \mathbb{Z}, \\
\mathord{\text{phiInvToBdR}}\left(a, r\right)^{m} \cdot x \in \mathord{\text{hodgeFil}}\left(n\right) \iff x \in \mathord{\text{hodgeFil}}\left(n\right)
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
lemma mul_mem_hodgeFil_iff_of_not_frobE_dvd (hr : ¬↑(k.frobE a) ∣ r) (m : ℤ) :
  phiInvToBdR a r ^ m * x ∈ hodgeFil n ↔ x ∈ hodgeFil n
```

## `frobE_zpow_mem_hodgeFil`

> For every a ≥ 0 and every integer m, the m-th power of the image of φ^a(E) under φ^{−a}
> followed by A_inf → B_dR lies in t^m B_dR^+.

**Lemma**

For any parameter $a$, $m$, $\mathord{\text{phiInvToBdR}}\left(a, \mathord{\text{k.frobE}}\left(a\right)\right)^{m}$ belongs to $\mathord{\text{hodgeFil}}\left(m\right)$.

$$
\begin{gathered}
\forall\, a, m, \\
\mathord{\text{phiInvToBdR}}\left(a, \mathord{\text{k.frobE}}\left(a\right)\right)^{m} \in \mathord{\text{hodgeFil}}\left(m\right)
\end{gathered}
$$

**Lean declaration (line 61)**

```lean
lemma frobE_zpow_mem_hodgeFil a m : phiInvToBdR a (k.frobE a) ^ m ∈ hodgeFil m
```

## `phiInvToBdR_mem_valueField`

**Lemma**

For any parameter of type $\mathord{\text{k.S}}$ $s$, $\mathord{\text{phiInvToBdR}}\left(a, s\right)$ belongs to $\mathord{\text{valueField}}\left(a\right)$.

$$
\begin{gathered}
\forall\, s : \mathord{\text{k.S}}, \\
\mathord{\text{phiInvToBdR}}\left(a, s\right) \in \mathord{\text{valueField}}\left(a\right)
\end{gathered}
$$

**Lean declaration (line 65)**

```lean
lemma phiInvToBdR_mem_valueField (s : k.S) : phiInvToBdR a s ∈ valueField a
```

## `valueField_zero_le`

**Lemma**

$\mathord{\text{valueField}}\left(0\right)$ is less than or equal to $\mathord{\text{valueField}}\left(a\right)$.

$$
\mathord{\text{valueField}}\left(0\right) \le \mathord{\text{valueField}}\left(a\right)
$$

**Lean declaration (line 68)**

```lean
lemma valueField_zero_le : valueField 0 ≤ valueField a
```

## `mem_valueField_of_fixed`

> An element x of B_dR fixed by all of Γ' lies in B_dR^+ and in the field 𝒦₀
> (`Lift.KummerChart.valueField`).

**Lemma**

assuming For any parameter of type $\mathord{\text{Γ'}}$ $g$, $x$ equals $\mathord{\text{toGp}}\left(\mathord{\text{g.1}}\right) \cdot x$ (denoted by $h$), $x$ belongs to $\mathord{\text{hodgeFil}}\left(0\right)$ and $x$ belongs to $\mathord{\text{valueField}}\left(0\right)$.

$$
\begin{gathered}
\forall\, h : \forall\, g : \mathord{\text{Γ'}},\quad x = \mathord{\text{toGp}}\left(\mathord{\text{g.1}}\right) \cdot x, \\
x \in \mathord{\text{hodgeFil}}\left(0\right) \land x \in \mathord{\text{valueField}}\left(0\right)
\end{gathered}
$$

**Lean declaration (line 73)**

```lean
lemma mem_valueField_of_fixed (h : ∀ g : Γ', x = toGp g.1 • x) : x ∈ hodgeFil 0 ∧
  x ∈ valueField 0
```

## `coord₀_one`

**Lemma**

$\mathord{\text{k.coord₀}}\left(1\right)$ equals $1$.

$$
\mathord{\text{k.coord₀}}\left(1\right) = 1
$$

**Lean declaration (line 77)**

```lean
@[simp] lemma coord₀_one : k.coord₀ 1 = 1
```

## `sum_map_mem_of_valueField`

> Let f: A_inf → S be S-linear, r_l in A_inf and v_l in the field 𝒦_a
> (`Lift.KummerChart.valueField`), finitely many. A B_dR^+-submodule of B_dR that contains ∑
> φ^{−a}(r_l) v_l also contains ∑ φ^{−a}(f(r_l)) v_l.

**Lemma**

For any parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathord{\text{k.S}}}} \mathord{\text{k.S}}$ $f$, parameter $\iota$, parameter of type $\iota \to \mathord{\text{\_}}$ $v$, $r$, parameter of type $\mathord{\text{Submodule}}\left(\mathord{\text{BdRPlus}}, \mathord{\text{\_}}\right)$ $W$, assuming $\iota$ is a finite type and For any parameter $l$, $v\left(l\right)$ belongs to $\mathord{\text{valueField}}\left(a\right)$ (denoted by $\mathord{\text{hv}}$) and $\sum_{l} \mathord{\text{phiInvToBdR}}\left(a, r\left(l\right)\right) \cdot v\left(l\right)$ belongs to $W$ (denoted by $h$), $\sum_{l} \mathord{\text{phiInvToBdR}}\left(a, f\left(r\left(l\right)\right)\right) \cdot v\left(l\right)$ belongs to $W$.

$$
\begin{gathered}
\forall\, f : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathord{\text{k.S}}}} \mathord{\text{k.S}},\; \iota,\; \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; v, r : \iota \to \mathord{\text{\_}},\; \mathord{\text{hv}} : \forall\, l,\quad v\left(l\right) \in \mathord{\text{valueField}}\left(a\right),\; W : \mathord{\text{Submodule}}\left(\mathord{\text{BdRPlus}}, \mathord{\text{\_}}\right),\; h : \sum_{l} \mathord{\text{phiInvToBdR}}\left(a, r\left(l\right)\right) \cdot v\left(l\right) \in W, \\
\sum_{l} \mathord{\text{phiInvToBdR}}\left(a, f\left(r\left(l\right)\right)\right) \cdot v\left(l\right) \in W
\end{gathered}
$$

**Lean declaration (line 82)**

```lean
lemma sum_map_mem_of_valueField (f : _ →ₗ[k.S] k.S) {ι} [Fintype ι] (v r : ι → _) (hv : ∀ l,
  v l ∈ valueField a) {W : Submodule BdRPlus _} (h : ∑ l, phiInvToBdR a (r l) * v l ∈ W) : ∑ l,
  phiInvToBdR a (f (r l)) * v l ∈ W
```

## `smul_sub_mem_hodgeFil_of_valueField`

> Let x in B_dR^+ lie in the field 𝒦_a (`Lift.KummerChart.valueField`) and g, t_1, …, t_m in Γ'.
> If φ^a(E) divides (g − 1)∑ t_l s for all s in S, then (g − 1)∑ t_l x lies in tB_dR^+.

**Lemma**

For any parameter of type $\mathord{\text{galMonoid}}$ $g$, parameter $m$, parameter of type $\mathord{\text{Fin}}\left(m\right) \to \mathord{\text{galMonoid}}$ $t$, assuming $x$ belongs to $\mathord{\text{valueField}}\left(a\right)$ (denoted by $\mathord{\text{hx}}$) and $x$ belongs to $\mathord{\text{hodgeFil}}\left(0\right)$ (denoted by $h$) and For any parameter of type $\mathord{\text{k.S}}$ $s$, $\mathord{\text{k.frobE}}\left(a\right).1$ divides $g \cdot \left(\sum_{l} t\left(l\right) \cdot \mathord{\text{s.1}}\right) - \sum_{l} t\left(l\right) \cdot \mathord{\text{s.1}}$ (denoted by $\mathord{\text{hg}}$), $g \cdot \left(\sum_{l} t\left(l\right) \cdot x\right) - \sum_{l} t\left(l\right) \cdot x$ belongs to $\mathord{\text{hodgeFil}}\left(1\right)$.

$$
\begin{gathered}
\forall\, g : \mathord{\text{galMonoid}},\; m,\; t : \mathord{\text{Fin}}\left(m\right) \to \mathord{\text{galMonoid}},\; \mathord{\text{hx}} : x \in \mathord{\text{valueField}}\left(a\right),\; h : x \in \mathord{\text{hodgeFil}}\left(0\right),\; \mathord{\text{hg}} : \forall\, s : \mathord{\text{k.S}},\quad \mathord{\text{k.frobE}}\left(a\right).1 \mid g \cdot \left(\sum_{l} t\left(l\right) \cdot \mathord{\text{s.1}}\right) - \sum_{l} t\left(l\right) \cdot \mathord{\text{s.1}}, \\
g \cdot \left(\sum_{l} t\left(l\right) \cdot x\right) - \sum_{l} t\left(l\right) \cdot x \in \mathord{\text{hodgeFil}}\left(1\right)
\end{gathered}
$$

**Lean declaration (line 101)**

```lean
lemma smul_sub_mem_hodgeFil_of_valueField (g : galMonoid) {m} (t : Fin m → galMonoid) (hx :
  x ∈ valueField a) (h : x ∈ hodgeFil 0) (hg : ∀ s : k.S, (k.frobE a).1 ∣ g • ∑ l, t l • s.1 - ∑ l,
  t l • s.1) : g • ∑ l, t l • x - ∑ l, t l • x ∈ hodgeFil 1
```

## Lean context

```lean
open Algebra Finset Submodule IntermediateField.algebraAdjoinAdjoin Lift.FrobGroup

variable {p} [ThePrime p] [Γ : GroupOverGp p]

variable [k : Lift.KummerChart Γ] {a : ℕ} {r : Ainf} {n : ℤ} (g : k.galMonoid) {x : BdR}

attribute [-simp] LinearMap.map_smul_of_tower map_smul

omit [Lift.KummerChart Γ] in

namespace Lift.KummerChart
```
