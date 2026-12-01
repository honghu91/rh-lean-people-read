# Mathematical notes on `ExponentLattices.lean`

Source file `src/New/Lift/ExponentLattices.lean`

Declarations identified: 31.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Cokernel bounds and vanishing cup products for Kisin modules (see New.Lift.LongGap).
> 
> Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
> Lib.PadicHodge.WachKisin.PeriodMatrixFrame).
> 
> This file: Lattices with prescribed exponents at each E_a, cost of Galois steps, retraction API.

## `Lift.KummerChart.cost`

> The cost of the step n at p_a = φ^a(E): the number v_p(n) + d + 3a, with v_p(0) = 0 and d =
> `Lift.KummerChart.differentExp`.

**Definition**

Given parameter $a$, $n$, define $\mathord{\text{Lift.KummerChart.cost}}\left(a, n\right)$ as $\mathord{\text{padicValInt}}\left(p, n\right) + \left(\mathord{\text{differentExp}} + 3 \cdot a\right)\left(\mathord{\text{seal}}, \mathord{\text{WittVector.eval}}\right)$.

$$
\mathord{\text{Lift.KummerChart.cost}}\left(a, n\right) = \mathord{\text{padicValInt}}\left(p, n\right) + \left(\mathord{\text{differentExp}} + 3 \cdot a\right)\left(\mathord{\text{seal}}, \mathord{\text{WittVector.eval}}\right)
$$

**Lean declaration (line 24)**

```lean
def Lift.KummerChart.cost a n := padicValInt p n + (differentExp + 3 * a)

seal WittVector.eval
```

## `Lift.KummerChart.exists_depth_step`

> For n ≠ 0 there are g in Γ', a unit ω and υ, X in A_inf with g p_a = ω p_a, p_a ∣ gs − s for
> all s in S, zτX = ω^n − 1, and υX ≡ p^{cost(a,n)} modulo p_a = φ^a E.

**Lemma**

assuming $n$ does not equal $0$ (denoted by $\mathord{\text{hn}}$), There exists parameter of type $\mathord{\text{galMonoid}}$ $g$ such that There exists parameter of type $\mathord{\text{\_ˣ}}$ $\omega$ such that There exists parameter $\mathord{\text{υ}}$, $X$ such that $g \cdot \mathord{\text{k.frobE}}\left(a\right).1$ equals $\uparrow \omega \cdot \mathord{\text{k.frobE}}\left(a\right)$ and ((For any parameter of type $\mathord{\text{k.S}}$ $s$, $\mathord{\text{k.frobE}}\left(a\right).1$ divides $g \cdot s - s$) and ($\mathord{\text{k.frobE}}\left(a\right).1$ divides $\mathord{\text{υ}} \cdot X - p^{\mathord{\text{cost}}\left(a, n\right)}$ and $\mathord{\text{zTau}} \cdot X$ equals $\left(\omega^{n}\right).1 - 1$)).

$$
\begin{gathered}
\forall\, \mathord{\text{hn}} : n \ne 0, \\
\exists\, g : \mathord{\text{galMonoid}},\quad \exists\, \omega : \mathord{\text{\_ˣ}},\quad \exists\, \mathord{\text{υ}}, X,\quad g \cdot \mathord{\text{k.frobE}}\left(a\right).1 = \uparrow \omega \cdot \mathord{\text{k.frobE}}\left(a\right) \land \left(\forall\, s : \mathord{\text{k.S}},\quad \mathord{\text{k.frobE}}\left(a\right).1 \mid g \cdot s - s\right) \land \mathord{\text{k.frobE}}\left(a\right).1 \mid \mathord{\text{υ}} \cdot X - p^{\mathord{\text{cost}}\left(a, n\right)} \land \mathord{\text{zTau}} \cdot X = \left(\omega^{n}\right).1 - 1
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma Lift.KummerChart.exists_depth_step (hn : n ≠ 0) : ∃ g : galMonoid, ∃ ω : _ˣ, ∃ υ X,
  g • (k.frobE a).1 = ↑ω * k.frobE a ∧ (∀ s : k.S, (k.frobE a).1 ∣ g • s - s) ∧
  (k.frobE a).1 ∣ υ * X - p ^ cost a n ∧ zTau * X = (ω ^ n).1 - 1
```

## `Lift.KummerChart.exists_depth_step_zero`

> There are p^{d+3a} elements t_l of Γ', d = `Lift.KummerChart.differentExp`, such that φ^a(E)
> divides g(∑ t_l s) − ∑ t_l s in A_inf for all g in Γ' and s in S.

**Lemma**

There exists parameter of type $\mathord{\text{Fin}}\left(p^{\mathord{\text{cost}}\left(a, 0\right)}\right) \to \mathord{\text{galMonoid}}$ $t$ such that For any parameter of type $\mathord{\text{galMonoid}}$ $g$, parameter of type $\mathord{\text{k.S}}$ $s$, $\mathord{\text{k.frobE}}\left(a\right).1$ divides $g \cdot \left(\sum_{l} t\left(l\right) \cdot \mathord{\text{s.1}}\right) - \sum_{l} t\left(l\right) \cdot \mathord{\text{s.1}}$.

$$
\exists\, t : \mathord{\text{Fin}}\left(p^{\mathord{\text{cost}}\left(a, 0\right)}\right) \to \mathord{\text{galMonoid}},\quad \forall\, g : \mathord{\text{galMonoid}},\;s : \mathord{\text{k.S}},\quad \mathord{\text{k.frobE}}\left(a\right).1 \mid g \cdot \left(\sum_{l} t\left(l\right) \cdot \mathord{\text{s.1}}\right) - \sum_{l} t\left(l\right) \cdot \mathord{\text{s.1}}
$$

**Lean declaration (line 68)**

```lean
lemma Lift.KummerChart.exists_depth_step_zero : ∃ t : Fin (p ^ cost a 0) → galMonoid,
  ∀ (g : galMonoid) (s : k.S), (k.frobE a).1 ∣ g • ∑ l, t l • s.1 - ∑ l, t l • s.1
```

## `withExponents`

> The x in `kisinLocAinf` (A_inf·𝒩, 𝒩 = `kisinLoc`) at the letter i with exponents c:
> μ(φ^{−a}x) ∈ t^{c(a,u)}B_dR^+ for all a
> and all forms μ of type u ∈ U at σ^{−a}i, the letter a steps before i (`Letter.stepBack`).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 88)**

```lean
def withExponents : Submodule Ainf L.Ambient := L.kisinLocAinf ⊓ L.letterPart i ⊓ ⟨⟨⟨{x | ∀ a,
  ∀ u ∈ L.U (i.stepBack a), ∀ μ ∈ L.formsOfType (i.stepBack a) u, valueAt a μ x ∈ hodgeFil
  (c a u)}, by aesop⟩, by simp⟩, by simp_all [valueAt, frobGroup_smul_smul, smul_of_tower_mem]⟩
```

## `locLetterPart`

> The S-module of x in `Lift.KummerChart.JumpLattice.kisinLoc` at the letter i with the standard
> exponents of level l: 0 at φ^a E for a < l, −u for a ≥ l.

**Abbreviation**

define $\mathord{\text{locLetterPart}}$ as $\mathord{\text{L.kisinLoc}} \sqcap \mathord{\text{withExponents}}\left(i, \mathord{\text{stdExponent}}\left(l\right)\right).\mathord{\text{restrictScalars}}\left(\mathord{\text{\_}}\right)$.

$$
\mathord{\text{locLetterPart}} = \mathord{\text{L.kisinLoc}} \sqcap \mathord{\text{withExponents}}\left(i, \mathord{\text{stdExponent}}\left(l\right)\right).\mathord{\text{restrictScalars}}\left(\mathord{\text{\_}}\right)
$$

**Lean declaration (line 94)**

```lean
abbrev locLetterPart := L.kisinLoc ⊓ (withExponents i (stdExponent l)).restrictScalars _
```

## `valueAt_zero`

**Lemma**

$\mathord{\text{L.valueAt}}\left(0, \mu, x\right)$ equals $\mu\left(x\right)$.

$$
\mathord{\text{L.valueAt}}\left(0, \mu, x\right) = \mu\left(x\right)
$$

**Lean declaration (line 99)**

```lean
@[simp] lemma valueAt_zero : L.valueAt 0 μ x = μ x
```

## `frobE_smul_mem_kisinLocAinf_iff`

**Lemma**

$\mathord{\text{k.frobE}}\left(a\right).1 \cdot x$ belongs to $\mathord{\text{kisinLocAinf}}$ if and only if $x$ belongs to $\mathord{\text{kisinLocAinf}}$.

$$
\mathord{\text{k.frobE}}\left(a\right).1 \cdot x \in \mathord{\text{kisinLocAinf}} \iff x \in \mathord{\text{kisinLocAinf}}
$$

**Lean declaration (line 101)**

```lean
lemma frobE_smul_mem_kisinLocAinf_iff : (k.frobE a).1 • x ∈ kisinLocAinf ↔ x ∈ kisinLocAinf
```

## `frobEUnit_zpow_smul_mem_kisinLoc`

**Lemma**

$\mathord{\text{k.frobEUnit}}\left(a\right)^{n} \cdot x$ belongs to $\mathord{\text{L.kisinLoc}}$ if and only if $x$ belongs to $\mathord{\text{L.kisinLoc}}$.

$$
\mathord{\text{k.frobEUnit}}\left(a\right)^{n} \cdot x \in \mathord{\text{L.kisinLoc}} \iff x \in \mathord{\text{L.kisinLoc}}
$$

**Lean declaration (line 104)**

```lean
lemma frobEUnit_zpow_smul_mem_kisinLoc : k.frobEUnit a ^ n • x ∈ L.kisinLoc ↔ x ∈ L.kisinLoc
```

## `Hom.wittMap_mem_kisinLocAinf`

**Lemma**

if $x$ belongs to $\mathord{\text{L.kisinLocAinf}}$, then $\mathord{\text{F.wittMap}}\left(x\right)$ belongs to $\mathord{\text{L'.kisinLocAinf}}$.

$$
\begin{gathered}
x \in \mathord{\text{L.kisinLocAinf}}\;\Longrightarrow \\
\mathord{\text{F.wittMap}}\left(x\right) \in \mathord{\text{L'.kisinLocAinf}}
\end{gathered}
$$

**Lean declaration (line 110)**

```lean
lemma Hom.wittMap_mem_kisinLocAinf : x ∈ L.kisinLocAinf → F.wittMap x ∈ L'.kisinLocAinf
```

## `Hom.wittMap_mem_kisinLoc`

**Lemma**

if $x$ belongs to $\mathord{\text{L.kisinLoc}}$, then $\mathord{\text{F.wittMap}}\left(x\right)$ belongs to $\mathord{\text{L'.kisinLoc}}$.

$$
\begin{gathered}
x \in \mathord{\text{L.kisinLoc}}\;\Longrightarrow \\
\mathord{\text{F.wittMap}}\left(x\right) \in \mathord{\text{L'.kisinLoc}}
\end{gathered}
$$

**Lean declaration (line 113)**

```lean
lemma Hom.wittMap_mem_kisinLoc : x ∈ L.kisinLoc → F.wittMap x ∈ L'.kisinLoc
```

## `gal_smul_mem_kisinLocAinf`

**Lemma**

assuming $x$ belongs to $\mathord{\text{kisinLocAinf}}$ (denoted by $\mathord{\text{hx}}$), $g \cdot x$ belongs to $\mathord{\text{kisinLocAinf}}$.

$$
\begin{gathered}
\forall\, \mathord{\text{hx}} : x \in \mathord{\text{kisinLocAinf}}, \\
g \cdot x \in \mathord{\text{kisinLocAinf}}
\end{gathered}
$$

**Lean declaration (line 116)**

```lean
lemma gal_smul_mem_kisinLocAinf (hx : x ∈ kisinLocAinf) :
  g • x ∈ kisinLocAinf
```

## `mem_withExponents_of_mem_hodgeFil`

**Lemma**

assuming $x$ belongs to $\mathord{\text{withExponents}}\left(i, c\right)$ (denoted by $h$) and For any parameter $a$, For any parameter $u$, if $u$ belongs to $\mathord{\text{L.U}}\left(\mathord{\text{i.stepBack}}\left(a\right)\right)$ and $c\left(a, u\right)$ is less than $c'\left(a, u\right)$, then For any parameter $\mu$, if $\mu$ belongs to $\mathord{\text{L.formsOfType}}\left(\mathord{\text{i.stepBack}}\left(a\right), u\right)$, then $\mathord{\text{valueAt}}\left(a, \mu, x\right)$ belongs to $\mathord{\text{hodgeFil}}\left(c'\left(a, u\right)\right)$ (denoted by $H$), $x$ belongs to $\mathord{\text{withExponents}}\left(i, c'\right)$.

$$
\begin{gathered}
\forall\, h : x \in \mathord{\text{withExponents}}\left(i, c\right),\; H : \forall\, a,\quad \forall\, u,\quad u \in \mathord{\text{L.U}}\left(\mathord{\text{i.stepBack}}\left(a\right)\right) \Longrightarrow c\left(a, u\right) < c'\left(a, u\right) \Longrightarrow \left(\forall\, \mu,\quad \mu \in \mathord{\text{L.formsOfType}}\left(\mathord{\text{i.stepBack}}\left(a\right), u\right) \Longrightarrow \mathord{\text{valueAt}}\left(a, \mu, x\right) \in \mathord{\text{hodgeFil}}\left(c'\left(a, u\right)\right)\right), \\
x \in \mathord{\text{withExponents}}\left(i, c'\right)
\end{gathered}
$$

**Lean declaration (line 122)**

```lean
lemma mem_withExponents_of_mem_hodgeFil (h : x ∈ withExponents i c) (H : ∀ a,
  ∀ u ∈ L.U (i.stepBack a), c a u < c' a u → ∀ μ ∈ L.formsOfType (i.stepBack a) u,
  valueAt a μ x ∈ hodgeFil (c' a u)) : x ∈ withExponents i c'
```

## `mem_withExponents_of_le`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 127)**

```lean
lemma mem_withExponents_of_le (h : x ∈ withExponents i c) (H : ∀ a, ∀ u ∈ L.U (i.stepBack a), c' a
  u ≤ c a u := by grind) : x ∈ withExponents i c' := mem_withExponents_of_mem_hodgeFil h (by grind)
```

## `valueAt_mem_hodgeFil_of_mem_ainfLattice`

**Lemma**

assuming $\mu$ belongs to $\mathord{\text{formsOfType}}\left(\mathord{\text{i.stepBack}}\left(a\right), u\right)$ (denoted by $e$) and $x$ belongs to $\mathord{\text{ainfLattice}}$ (denoted by $\mathord{\text{hx}}$) and $x$ belongs to $\mathord{\text{letterPart}}\left(i\right)$ (denoted by $\mathord{\text{hi}}$), $\mathord{\text{valueAt}}\left(a, \mu, x\right)$ belongs to $\mathord{\text{hodgeFil}}\left(-u\right)$.

$$
\begin{gathered}
\forall\, e : \mu \in \mathord{\text{formsOfType}}\left(\mathord{\text{i.stepBack}}\left(a\right), u\right),\; \mathord{\text{hx}} : x \in \mathord{\text{ainfLattice}},\; \mathord{\text{hi}} : x \in \mathord{\text{letterPart}}\left(i\right), \\
\mathord{\text{valueAt}}\left(a, \mu, x\right) \in \mathord{\text{hodgeFil}}\left(-u\right)
\end{gathered}
$$

**Lean declaration (line 130)**

```lean
lemma valueAt_mem_hodgeFil_of_mem_ainfLattice (e : μ ∈ formsOfType (i.stepBack a) u) (hx :
  x ∈ ainfLattice) (hi : x ∈ letterPart i) :
  valueAt a μ x ∈ hodgeFil (-u)
```

## `Hom.map_mem_withExponents`

> Let F: L → L' be an equivariant map of lattice data, the jump set of L' lying in that of L
> at every letter. Then F sends elements with exponents c at the letter i to elements with
> exponents c at i.

**Lemma**

assuming $\mathord{\text{L'.U}}$ is less than or equal to $\mathord{\text{L.U}}$ (denoted by $e$), if $x$ belongs to $\mathord{\text{L.withExponents}}\left(i, c\right)$, then $\mathord{\text{F.wittMap}}\left(x\right)$ belongs to $\mathord{\text{L'.withExponents}}\left(i, c\right)$.

$$
\begin{gathered}
\forall\, e : \mathord{\text{L'.U}} \le \mathord{\text{L.U}}, \\
x \in \mathord{\text{L.withExponents}}\left(i, c\right)\;\Longrightarrow \\
\mathord{\text{F.wittMap}}\left(x\right) \in \mathord{\text{L'.withExponents}}\left(i, c\right)
\end{gathered}
$$

**Lean declaration (line 139)**

```lean
lemma Hom.map_mem_withExponents (e : L'.U ≤ L.U) : x ∈ L.withExponents i c →
  F.wittMap x ∈ L'.withExponents i c
```

## `mem_withExponents_of_smul`

> Saturation: let r in A_inf be prime to φ^a E for all a, and let x lie in
> `Lift.KummerChart.JumpLattice.kisinLocAinf`. If rx has exponents c at the letter i, then so does
> x.

**Lemma**

For any parameter $r$, assuming For any parameter $a$, it is not the case that $\mathord{\text{k.frobE}}\left(a\right).1$ divides $r$ (denoted by $\mathord{\text{hr}}$) and $x$ belongs to $\mathord{\text{kisinLocAinf}}$ (denoted by $\mathord{\text{hx}}$) and $r \cdot x$ belongs to $\mathord{\text{withExponents}}\left(i, c\right)$ (denoted by $H$), $x$ belongs to $\mathord{\text{withExponents}}\left(i, c\right)$.

$$
\begin{gathered}
\forall\, r,\; \mathord{\text{hr}} : \forall\, a,\quad \neg \mathord{\text{k.frobE}}\left(a\right).1 \mid r,\; \mathord{\text{hx}} : x \in \mathord{\text{kisinLocAinf}},\; H : r \cdot x \in \mathord{\text{withExponents}}\left(i, c\right), \\
x \in \mathord{\text{withExponents}}\left(i, c\right)
\end{gathered}
$$

**Lean declaration (line 147)**

```lean
lemma mem_withExponents_of_smul {r} (hr : ∀ a, ¬(k.frobE a).1 ∣ r) (hx : x ∈ kisinLocAinf) (H :
  r • x ∈ withExponents i c) :
  x ∈ withExponents i c
```

## `frobEUnit_zpow_mem_withExponents`

> If x has exponents c at the letter i (`Lift.KummerChart.JumpLattice.withExponents`), then (φ^b
> E)^m·x, m an integer, has any exponents c' with c'(a,u) ≤ c(a,u) + m for a = b and c'(a,u) ≤ c(a,u)
> otherwise, u in the jump sets.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 155)**

```lean
lemma frobEUnit_zpow_mem_withExponents b m (hx : x ∈ withExponents i c) (H : ∀ a,
  ∀ u ∈ L.U (i.stepBack a), c' a u ≤ c a u + if b = a then m else 0 := by clear * -; grind) :
  k.frobEUnit b ^ m • x ∈ withExponents i c' := hx.imp (.imp (mem_stabilizer_set.1 (zpow_mem
  (mem_stabilizer_set.2 fun _ ↦ frobE_smul_mem_kisinLocAinf_iff) m) x).2 (by simp_all
  [mem_letterPart_iff_letterProj])) fun _ a u v _ _ ↦ hodgeFil_anti (H a u v) (by split <;> simp_all
  [valueAt_frobEUnit_zpow_smul, add_comm, mul_mem_hodgeFil, frobE_zpow_mem_hodgeFil,
  mul_mem_hodgeFil_iff_of_not_frobE_dvd, not_frobE_dvd_frobE_of_ne, eq_comm])
```

## `kisinLocAinf_le_fracSpan`

**Lemma**

$\mathord{\text{L.kisinLocAinf}}$ is less than or equal to $\mathord{\text{L.fracSpan}}$.

$$
\mathord{\text{L.kisinLocAinf}} \le \mathord{\text{L.fracSpan}}
$$

**Lean declaration (line 163)**

```lean
lemma kisinLocAinf_le_fracSpan : L.kisinLocAinf ≤ L.fracSpan
```

## `valueAt_smul_sub`

**Lemma**

assuming $x$ belongs to $\mathord{\text{kisinLocAinf}}$ (denoted by $\mathord{\text{hx}}$) and $\mu$ belongs to $\mathord{\text{L.forms}}$ (denoted by $e$), $\mathord{\text{valueAt}}\left(a, \mu, g \cdot x - x\right)$ equals $g \cdot \mathord{\text{valueAt}}\left(a, \mu, x\right) - \mathord{\text{valueAt}}\left(a, \mu, x\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hx}} : x \in \mathord{\text{kisinLocAinf}},\; e : \mu \in \mathord{\text{L.forms}}, \\
\mathord{\text{valueAt}}\left(a, \mu, g \cdot x - x\right) = g \cdot \mathord{\text{valueAt}}\left(a, \mu, x\right) - \mathord{\text{valueAt}}\left(a, \mu, x\right)
\end{gathered}
$$

**Lean declaration (line 166)**

```lean
lemma valueAt_smul_sub (hx : x ∈ kisinLocAinf) (e : μ ∈ L.forms) : valueAt a μ (g • x - x) = g •
  valueAt a μ x - valueAt a μ x
```

## `smul_sub_mem_withExponents`

**Lemma**

For any parameter of type $\mathord{\text{k.galMonoid}}$ $g$, assuming $x$ belongs to $\mathord{\text{withExponents}}\left(i, c\right)$ (denoted by $\mathord{\text{hx}}$), $g \cdot x - x$ belongs to $\mathord{\text{withExponents}}\left(i, c\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hx}} : x \in \mathord{\text{withExponents}}\left(i, c\right),\; g : \mathord{\text{k.galMonoid}}, \\
g \cdot x - x \in \mathord{\text{withExponents}}\left(i, c\right)
\end{gathered}
$$

**Lean declaration (line 170)**

```lean
lemma smul_sub_mem_withExponents (hx : x ∈ withExponents i c) (g : k.galMonoid) : g • x - x ∈
  withExponents i c
```

## `smul_sub_mem_zTau_kisinLocAinf`

> For x in 𝒩 and g in Γ', gx − x is divisible by zτ in A_inf·𝒩, i.e. (gx − x)/(zτ) lies in
> A_inf·𝒩: the factor zτ can be split off.

**Lemma**

For any parameter of type $\mathord{\text{k.galMonoid}}$ $g$, assuming $x$ belongs to $\mathord{\text{L.kisinLoc}}$ (denoted by $\mathord{\text{hx}}$), $\mathord{\text{k.zTauUnit}}^{-1} \cdot \left(g \cdot x - x\right)$ belongs to $\mathord{\text{kisinLocAinf}}$.

$$
\begin{gathered}
\forall\, g : \mathord{\text{k.galMonoid}},\; \mathord{\text{hx}} : x \in \mathord{\text{L.kisinLoc}}, \\
\mathord{\text{k.zTauUnit}}^{-1} \cdot \left(g \cdot x - x\right) \in \mathord{\text{kisinLocAinf}}
\end{gathered}
$$

**Lean declaration (line 176)**

```lean
lemma smul_sub_mem_zTau_kisinLocAinf (g : k.galMonoid) (hx : x ∈ L.kisinLoc) : k.zTauUnit⁻¹ •
  (g • x - x) ∈ kisinLocAinf
```

## `phi_pow_mem_kisinLoc`

**Lemma**

assuming $x$ belongs to $\mathord{\text{kisinLoc}}$ (denoted by $\mathord{\text{hx}}$), $\varphi^{l} \cdot x$ belongs to $\mathord{\text{kisinLoc}}$.

$$
\begin{gathered}
\forall\, \mathord{\text{hx}} : x \in \mathord{\text{kisinLoc}}, \\
\varphi^{l} \cdot x \in \mathord{\text{kisinLoc}}
\end{gathered}
$$

**Lean declaration (line 190)**

```lean
lemma phi_pow_mem_kisinLoc (hx : x ∈ kisinLoc) : φ ^ l • x ∈ kisinLoc
```

## `span_kisinLoc`

**Lemma**

$\mathord{\text{span}}\left(\mathord{\text{\_}}, \uparrow \mathord{\text{L.kisinLoc}}\right)$ equals $\mathord{\text{L.kisinLocAinf}}$.

$$
\mathord{\text{span}}\left(\mathord{\text{\_}}, \uparrow \mathord{\text{L.kisinLoc}}\right) = \mathord{\text{L.kisinLocAinf}}
$$

**Lean declaration (line 197)**

```lean
lemma span_kisinLoc : span _ ↑L.kisinLoc = L.kisinLocAinf
```

## `valueAt_mem_valueField`

**Lemma**

assuming $\mu$ belongs to $\mathord{\text{forms}}$ (denoted by $\mathord{\text{hμ}}$) and $x$ belongs to $\mathord{\text{kisinLoc}}$ (denoted by $\mathord{\text{hx}}$), $\mathord{\text{valueAt}}\left(a, \mu, x\right)$ belongs to $\mathord{\text{valueField}}\left(a\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hμ}} : \mu \in \mathord{\text{forms}},\; \mathord{\text{hx}} : x \in \mathord{\text{kisinLoc}}, \\
\mathord{\text{valueAt}}\left(a, \mu, x\right) \in \mathord{\text{valueField}}\left(a\right)
\end{gathered}
$$

**Lean declaration (line 203)**

```lean
lemma valueAt_mem_valueField (hμ : μ ∈ forms) (hx : x ∈ kisinLoc) : valueAt a μ x ∈ valueField a
```

## `exists_coordRetract`

**Lemma**

There exists parameter of type $\mathord{\text{kisinLocAinf}} \mathbin{\text{→ₗ}_{\mathord{\text{k.S}}}} \mathord{\text{L.kisinLoc}}$ $r$ such that For any parameter $a$, For any parameter $x$, if $x$ belongs to $\mathord{\text{kisinLoc}}$, then For any parameter $m$, $r\left(\left\langle a \cdot x, m \right\rangle\right).1$ equals $\mathord{\text{k.coord₀}}\left(a\right) \cdot x$.

$$
\exists\, r : \mathord{\text{kisinLocAinf}} \mathbin{\text{→ₗ}_{\mathord{\text{k.S}}}} \mathord{\text{L.kisinLoc}},\quad \forall\, a,\quad \forall\, x,\quad x \in \mathord{\text{kisinLoc}} \Longrightarrow \left(\forall\, m,\quad r\left(\left\langle a \cdot x, m \right\rangle\right).1 = \mathord{\text{k.coord₀}}\left(a\right) \cdot x\right)
$$

**Lean declaration (line 216)**

```lean
lemma exists_coordRetract : ∃ r : kisinLocAinf →ₗ[k.S] L.kisinLoc, ∀ a, ∀ x ∈ kisinLoc, ∀ m,
  (r ⟨a • x, m⟩).1 = k.coord₀ a • x
```

## `coordRetract`

> A chosen S-linear map A_inf·𝒩 → 𝒩 sending a·x to λ₀(a)·x for a in A_inf and x in 𝒩, where
> λ₀: A_inf → S is the coordinate of 1.

**Definition**

define $\mathord{\text{coordRetract}}$ as $\mathord{\text{L.exists\_coordRetract.choose}}$.

$$
\mathord{\text{coordRetract}} = \mathord{\text{L.exists\_coordRetract.choose}}
$$

**Lean declaration (line 225)**

```lean
def coordRetract := L.exists_coordRetract.choose
```

## `coordRetract_sum`

**Lemma**

For any parameter $\iota$, parameter of type $\iota \to \mathord{\text{\_}}$ $a$, $v$, parameter $y$, assuming $\iota$ is a finite type and For any parameter $i$, $v\left(i\right)$ belongs to $\mathord{\text{L.kisinLoc}}$ (denoted by $\mathord{\text{hv}}$) and $\sum_{i} a\left(i\right) \cdot v\left(i\right)$ equals $\mathord{\text{y.1}}$ (denoted by $e$), $\mathord{\text{coordRetract}}\left(y\right).1$ equals $\sum_{i} \mathord{\text{k.coord₀}}\left(a\left(i\right)\right) \cdot v\left(i\right)$.

$$
\begin{gathered}
\forall\, \iota,\; \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; a, v : \iota \to \mathord{\text{\_}},\; \mathord{\text{hv}} : \forall\, i,\quad v\left(i\right) \in \mathord{\text{L.kisinLoc}},\; y,\; e : \sum_{i} a\left(i\right) \cdot v\left(i\right) = \mathord{\text{y.1}}, \\
\mathord{\text{coordRetract}}\left(y\right).1 = \sum_{i} \mathord{\text{k.coord₀}}\left(a\left(i\right)\right) \cdot v\left(i\right)
\end{gathered}
$$

**Lean declaration (line 227)**

```lean
lemma coordRetract_sum {ι} [Fintype ι] {a v : ι → _} (hv : ∀ i, v i ∈ L.kisinLoc) {y} (e : ∑ i,
  a i • v i = y.1) : (coordRetract y).1 = ∑ i, k.coord₀ (a i) • v i
```

## `coordRetract_of_mem_kisinLoc`

**Lemma**

For any parameter $\mathord{\text{hy}}$, assuming $x$ belongs to $\mathord{\text{L.kisinLoc}}$ (denoted by $\mathord{\text{hx}}$), $\mathord{\text{coordRetract}}\left(\left\langle x, \mathord{\text{hy}} \right\rangle\right).1$ equals $x$.

$$
\begin{gathered}
\forall\, \mathord{\text{hx}} : x \in \mathord{\text{L.kisinLoc}},\; \mathord{\text{hy}}, \\
\mathord{\text{coordRetract}}\left(\left\langle x, \mathord{\text{hy}} \right\rangle\right).1 = x
\end{gathered}
$$

**Lean declaration (line 231)**

```lean
lemma coordRetract_of_mem_kisinLoc (hx : x ∈ L.kisinLoc) hy : (coordRetract ⟨x, hy⟩).1 = x
```

## `Hom.map_coordRetract`

**Lemma**

For any parameter of type $\mathord{\text{L.kisinLocAinf}}$ $y$, parameter of type $\mathord{\text{L'.kisinLocAinf}}$ $y'$, assuming $\mathord{\text{F.wittMap}}\left(y\right)$ equals $y'$ (denoted by $e$), $\mathord{\text{F.wittMap}}\left(\mathord{\text{coordRetract}}\left(y\right)\right)$ equals $\mathord{\text{coordRetract}}\left(y'\right)$.

$$
\begin{gathered}
\forall\, y : \mathord{\text{L.kisinLocAinf}},\; y' : \mathord{\text{L'.kisinLocAinf}},\; e : \mathord{\text{F.wittMap}}\left(y\right) = y', \\
\mathord{\text{F.wittMap}}\left(\mathord{\text{coordRetract}}\left(y\right)\right) = \mathord{\text{coordRetract}}\left(y'\right)
\end{gathered}
$$

**Lean declaration (line 234)**

```lean
lemma Hom.map_coordRetract (y : L.kisinLocAinf) (y' : L'.kisinLocAinf) (e : F.wittMap y = y') :
    F.wittMap (coordRetract y) =
  coordRetract y'
```

## `valueAt_mem_of_hodgeFil_le`

> If x has exponents c at i and μ is a form of type u at the letter a steps before i, then
> μ(φ^{−a}x) lies in every B_dR^+-submodule W containing t^{c_a(v)}B_dR^+ for all allowed
> jumps v ≤ u; u itself need not be allowed.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 243)**

```lean
lemma valueAt_mem_of_hodgeFil_le W (hx : x ∈ withExponents i c) (hμ : μ ∈ formsOfType (i.stepBack a)
  u) (H : ∀ v ∈ L.U (i.stepBack a), v ≤ u → hodgeFil (c a v) ≤ W := by grind [hodgeFil_anti.imp]) :
  valueAt a μ x ∈ W := by_contra fun e ↦ have ⟨_, _, f⟩ := kisinLocAinf_le_fracSpan hx.1.1
  have F m := hodgeFil_anti (le_neg.1 (inf_le_right (b := -m)))
    (valueAt_mem_hodgeFil_of_mem_ainfLattice (Int.leInductionDown hμ (fun v l
    f ↦ formsOfType_subset_pred_of_notMem (fun w ↦ e (H v w l (hx.2 a v w μ f))) f) _ inf_le_left) f
    (smul_mem _ _ hx.1.2))
  have ⟨y, _⟩ := mem_hodgeFil.1 (F 0)
  by simp_all [show y = 0 from eq_zero_of_forall_pow_dvd fun _ ↦
    algebraMap_mem_hodgeFil_iff_xi_pow_dvd.1 (by simp_all)]
```

## `smul_sub_mem_zTauUnit_smul_of_deep`

> If x lies in 𝒩, g in Γ', and gx − x has exponents c at the letter i, then (gx − x)/(zτ) also
> has exponents c at i.

**Lemma**

assuming $x$ belongs to $\mathord{\text{L.kisinLoc}}$ (denoted by $\mathord{\text{hx}}$) and $g \cdot x - x$ belongs to $\mathord{\text{withExponents}}\left(i, c\right)$ (denoted by $H$), $\mathord{\text{k.zTauUnit}}^{-1} \cdot \left(g \cdot x - x\right)$ belongs to $\mathord{\text{withExponents}}\left(i, c\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hx}} : x \in \mathord{\text{L.kisinLoc}},\; H : g \cdot x - x \in \mathord{\text{withExponents}}\left(i, c\right), \\
\mathord{\text{k.zTauUnit}}^{-1} \cdot \left(g \cdot x - x\right) \in \mathord{\text{withExponents}}\left(i, c\right)
\end{gathered}
$$

**Lean declaration (line 256)**

```lean
lemma smul_sub_mem_zTauUnit_smul_of_deep (hx : x ∈ L.kisinLoc) (H : g • x - x ∈ withExponents i c) :
    k.zTauUnit⁻¹ • (g • x - x) ∈ withExponents i c
```

## Lean context

```lean
noncomputable section

open Finset Algebra MulAction MulSemiringAction NeZero Pointwise Polynomial Set Submodule
  Lift.FrobGroup

attribute [-instance] NormedAlgebra.toAlgebra NormedSpace.toModule SubsemiringClass.toCommSemiring

attribute [-simp] IsUnit.dvd IsUnit.dvd_mul_left IsUnit.mul_left_dvd span_coe_eq_restrictScalars
  map_smul pow_eq_one_iff smul_algebraMap

variable {p} [P : ThePrime p] [Γ : GroupOverGp p] [k : Lift.KummerChart Γ]

variable {O} {L : Lift.KummerChart.JumpLattice O} (l i a) {n : ℤ} (c : ℕ → ℤ → ℤ)

namespace Lift.KummerChart.JumpLattice

variable {a : ℕ} {i : Letter} {c : ℕ → ℤ → ℤ} {l : ℕ} {n u : ℤ} {L' c' μ} {x : L.Ambient} {g :
  galMonoid} (F : L.Hom L')
```
