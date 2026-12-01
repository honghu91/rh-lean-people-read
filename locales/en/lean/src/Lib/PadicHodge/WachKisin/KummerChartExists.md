# Mathematical notes on `KummerChartExists.lean`

Source file `src/Lib/PadicHodge/WachKisin/KummerChartExists.lean`

Declarations identified: 27.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
> Lib.PadicHodge.WachKisin.PeriodMatrixFrame).
> 
> Part of: Fontaine's period rings and the fundamental exact sequence (known result; see
> Lib.PadicHodge.PeriodRings.BdR).
> 
> This file: Weil pairs (s, m): products, powers, uniqueness of m. Embedding of W(F_q)
> into algebraic closure of Q_p via θ; fixers agree. Action of Frobenius and Galois group on A_inf,
> W(C^♭); Teichmüller roots of unity. Every p-adic field has a Kummer chart from a uniformiser and its
> root tower.

## `IsWeilPair.mul`

> Weil pairs multiply: if (s, m) and (t, m') are Weil pairs, then so is (st, m + m').

**Lemma**

if $\mathord{\text{IsWeilPair}}\left(j\left(t\right), m'\right)$ holds, then $\mathord{\text{IsWeilPair}}\left(j\left(s \cdot t\right), m + m'\right)$ holds.

$$
\begin{gathered}
\mathord{\text{IsWeilPair}}\left(j\left(t\right), m'\right)\;\Longrightarrow \\
\mathord{\text{IsWeilPair}}\left(j\left(s \cdot t\right), m + m'\right)
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
lemma IsWeilPair.mul : IsWeilPair (j t) m' → IsWeilPair (j (s * t)) (m + m')
```

## `IsWeilPair.pow`

**Lemma**

For any parameter $n$, $\mathord{\text{IsWeilPair}}\left(j\left(s^{n}\right), n \cdot m\right)$ holds.

$$
\begin{gathered}
\forall\, n, \\
\mathord{\text{IsWeilPair}}\left(j\left(s^{n}\right), n \cdot m\right)
\end{gathered}
$$

**Lean declaration (line 27)**

```lean
lemma IsWeilPair.pow n :
  IsWeilPair (j (s ^ n)) (n * m)
```

## `IsWeilPair.eq_pow_of_isFrob`

> If (s, m) is a Weil pair and s⁻¹ acts as x ↦ x^q modulo the maximal ideal of the valuation
> ring of Q̄_p, then q = p^m; in particular m = 0 if q = 1.

**Lemma**

For any parameter $q$, parameter of type $\mathord{\text{IsFrob}}\left(\mathord{\text{intQpBar}}\left(p\right), q, j\left(s\right)^{-1}\right)$ $b$, $q$ equals $p^{m}$.

$$
\begin{gathered}
\forall\, q,\; b : \mathord{\text{IsFrob}}\left(\mathord{\text{intQpBar}}\left(p\right), q, j\left(s\right)^{-1}\right), \\
q = p^{m}
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma IsWeilPair.eq_pow_of_isFrob {q} (b : IsFrob (intQpBar p) q (j s)⁻¹) : q = p ^ m
```

## `wittToQpBar`

> The Z_p-algebra homomorphism from Λ = W(F_{p^f}) to Q̄_p that becomes the restriction of θ
> after the inclusion of Q̄_p in C_p.

**Definition**

define $\mathord{\text{wittToQpBar}}$ as $\mathord{\text{exists\_algHom\_lift}}\left(\mathord{\text{OC.toPadicIntAlgHom}}\left(\mathord{\text{theta.comp}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{WittFq}}\left(\mathord{\text{𝔣}}\right), \mathord{\text{\_}}\right)\right)\right)\right).\mathord{\text{choose}}$.

$$
\mathord{\text{wittToQpBar}} = \mathord{\text{exists\_algHom\_lift}}\left(\mathord{\text{OC.toPadicIntAlgHom}}\left(\mathord{\text{theta.comp}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{WittFq}}\left(\mathord{\text{𝔣}}\right), \mathord{\text{\_}}\right)\right)\right)\right).\mathord{\text{choose}}
$$

**Lean declaration (line 46)**

```lean
def wittToQpBar :=
  (exists_algHom_lift (OC.toPadicIntAlgHom (theta.comp (algebraMap (WittFq 𝔣) _)))).choose
```

## `coe_wittToQpBar`

**Lemma**

$\mathord{\text{wittToQpBar}}\left(c\right)$ equals $\mathord{\text{theta}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, c\right)\right).1$.

$$
\mathord{\text{wittToQpBar}}\left(c\right) = \mathord{\text{theta}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, c\right)\right).1
$$

**Lean declaration (line 49)**

```lean
lemma coe_wittToQpBar : wittToQpBar c = (theta (algebraMap _ _ c)).1
```

## `wittToQpBar_injective`

**Lemma**

$\mathord{\text{Function.Injective}}\left(\mathord{@}\mathord{\text{wittToQpBar}}\left(p, \mathord{\text{\_}}, \mathord{\text{𝔣}}\right)\right)$ holds.

$$
\mathord{\text{Function.Injective}}\left(\mathord{@}\mathord{\text{wittToQpBar}}\left(p, \mathord{\text{\_}}, \mathord{\text{𝔣}}\right)\right)
$$

**Lean declaration (line 52)**

```lean
lemma wittToQpBar_injective : Function.Injective (@wittToQpBar p _ 𝔣)
```

## `smul_witt_eq_iff`

**Lemma**

$g \cdot \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{Ainf}}, c\right)$ equals $\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, c\right)$ if and only if $g\left(\mathord{\text{wittToQpBar}}\left(c\right)\right)$ equals $\mathord{\text{wittToQpBar}}\left(c\right)$.

$$
g \cdot \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{Ainf}}, c\right) = \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, c\right) \iff g\left(\mathord{\text{wittToQpBar}}\left(c\right)\right) = \mathord{\text{wittToQpBar}}\left(c\right)
$$

**Lean declaration (line 55)**

```lean
lemma smul_witt_eq_iff : g • algebraMap _ Ainf c = algebraMap _ _ c ↔ g (wittToQpBar c) =
  wittToQpBar c
```

## `FrobGroup`

> The group ℤ × Γ (ℤ written multiplicatively); on rings with bijective Frobenius φ, such as
> A_inf, the pair (n, g) acts as φ^n j(g).

**Definition**

Given parameter of type $\mathord{\text{GroupOverGp}}\left(p\right)$ $\Gamma$, define $\mathord{\text{FrobGroup}}\left(\Gamma\right)$ as $\mathord{\text{Multiplicative}}\left(\mathbb{Z}\right) \times \Gamma\left(\mathord{\text{deriving}}, \mathord{\text{Group}}\right)$.

$$
\mathord{\text{FrobGroup}}\left(\Gamma\right) = \mathord{\text{Multiplicative}}\left(\mathbb{Z}\right) \times \Gamma\left(\mathord{\text{deriving}}, \mathord{\text{Group}}\right)
$$

**Lean declaration (line 71)**

```lean
def FrobGroup (Γ : GroupOverGp p) := Multiplicative ℤ × Γ deriving Group
```

## `FrobGroup.snd`

> The projection homomorphism from ℤ × Γ (`Lift.FrobGroup`) onto its second factor Γ.

**Definition**

define $\mathord{\text{FrobGroup.snd}}$ as $\mathord{\text{.snd}}\,\ldots$ with values of type $\mathord{\text{FrobGroup}}\left(\Gamma\right) \mathbin{\text{→*}} \Gamma$.

$$
\mathord{\text{FrobGroup.snd}} = \mathord{\text{.snd}}\,\ldots
$$

**Lean declaration (line 74)**

```lean
def FrobGroup.snd : FrobGroup Γ →* Γ := .snd ..
```

## `FrobGroup.φ`

> The element (1, identity) of the group ℤ × Γ (`Lift.FrobGroup`), the one that acts as the
> Frobenius φ.

**Definition**

define $\mathord{\text{FrobGroup.φ}}$ as $\left(\mathord{\text{.ofAdd}}\left(1\right), 1\right)$ with values of type $\mathord{\text{FrobGroup}}\left(\Gamma\right)$.

$$
\mathord{\text{FrobGroup.φ}} = \left(\mathord{\text{.ofAdd}}\left(1\right), 1\right)
$$

**Lean declaration (line 78)**

```lean
def FrobGroup.φ : FrobGroup Γ := (.ofAdd 1, 1)
```

## `FrobGroup.inr`

> The inclusion homomorphism Γ → ℤ × Γ sending g to (0, g).

**Definition**

define $\mathord{\text{FrobGroup.inr}}$ as $\mathord{\text{.inr}}\,\ldots$ with values of type $\Gamma \mathbin{\text{→*}} \mathord{\text{FrobGroup}}\left(\Gamma\right)$.

$$
\mathord{\text{FrobGroup.inr}} = \mathord{\text{.inr}}\,\ldots
$$

**Lean declaration (line 81)**

```lean
def FrobGroup.inr : Γ →* FrobGroup Γ := .inr ..
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{MulSemiringAction}}\left(\mathord{\text{FrobGroup}}\left(\Gamma\right), \mathord{\text{OFlat}}\right)$.

$$
\mathord{\text{MulSemiringAction}}\left(\mathord{\text{FrobGroup}}\left(\Gamma\right), \mathord{\text{OFlat}}\right)
$$

**Lean declaration (line 83)**

```lean
instance : MulSemiringAction (FrobGroup Γ) OFlat
```

## `phi_smul_oFlat`

**Lemma**

For any parameter of type $\mathord{\text{OFlat}}$ $x$, $\mathord{\text{FrobGroup.φ}} \cdot x$ equals $\mathord{\text{frobEnd}}\left(x\right)$.

$$
\begin{gathered}
\forall\, x : \mathord{\text{OFlat}}, \\
\mathord{\text{FrobGroup.φ}} \cdot x = \mathord{\text{frobEnd}}\left(x\right)
\end{gathered}
$$

**Lean declaration (line 87)**

```lean
lemma phi_smul_oFlat (x : OFlat) : FrobGroup.φ • x = frobEnd x
```

## `frobGroup_phi_smul`

**Lemma**

For any parameter of type $\mathord{\text{Ainf}}$ $x$, $\mathord{\text{FrobGroup.φ}} \cdot x$ equals $\mathord{\text{frobEnd}}\left(x\right)$.

$$
\begin{gathered}
\forall\, x : \mathord{\text{Ainf}}, \\
\mathord{\text{FrobGroup.φ}} \cdot x = \mathord{\text{frobEnd}}\left(x\right)
\end{gathered}
$$

**Lean declaration (line 90)**

```lean
lemma frobGroup_phi_smul (x : Ainf) : FrobGroup.φ • x = frobEnd x
```

## `phi_smul_wittCFlat`

**Lemma**

For any parameter of type $\mathord{\text{WittCFlat}}$ $x$, $\mathord{\text{FrobGroup.φ}} \cdot x$ equals $\mathord{\text{frobenius}}\left(x\right)$.

$$
\begin{gathered}
\forall\, x : \mathord{\text{WittCFlat}}, \\
\mathord{\text{FrobGroup.φ}} \cdot x = \mathord{\text{frobenius}}\left(x\right)
\end{gathered}
$$

**Lean declaration (line 92)**

```lean
lemma phi_smul_wittCFlat (x : WittCFlat) : FrobGroup.φ • x = frobenius x
```

## `FrobGroup.phi_pow_smul`

This declaration is shown in the original Lean. Unsupported term [.

**Lean declaration (line 96)**

```lean
lemma FrobGroup.phi_pow_smul n (x : Ainf) : φ ^ n • x =
  frobEnd^[n] x := by simp [← funext frobGroup_phi_smul]
```

## `isUnit_teichmuller_sub`

**Lemma**

For any parameter of type $\mathord{\text{flatFq}}\left(f\right)$ $a$, $b$, assuming $a$ does not equal $b$ (denoted by $h$), $\mathord{\text{IsUnit}}\left(\mathord{\text{teichmuller}}\left(p, a\right) - \mathord{\text{teichmuller}}\left(p, b\right)\right)$ holds.

$$
\begin{gathered}
\forall\, a, b : \mathord{\text{flatFq}}\left(f\right),\; h : a \ne b, \\
\mathord{\text{IsUnit}}\left(\mathord{\text{teichmuller}}\left(p, a\right) - \mathord{\text{teichmuller}}\left(p, b\right)\right)
\end{gathered}
$$

**Lean declaration (line 101)**

```lean
lemma isUnit_teichmuller_sub {a b : flatFq f} (h : a ≠ b) : IsUnit
  (teichmuller p a - teichmuller p b)
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{HasEnoughRootsOfUnity}}\left(\mathord{\text{flatFq}}\left(f\right), p^{\mathord{\text{f.val}}} - 1\right)$.

$$
\mathord{\text{HasEnoughRootsOfUnity}}\left(\mathord{\text{flatFq}}\left(f\right), p^{\mathord{\text{f.val}}} - 1\right)
$$

**Lean declaration (line 104)**

```lean
instance : HasEnoughRootsOfUnity (flatFq f) (p ^ f.val - 1)
```

## `exists_flatFq_root`

> Let k be the field of p^f elements in O^♭ and s: W(k) → K a ring homomorphism to a field.
> Every x in K with x^{p^f} = x is s([a]) for the Teichmüller lift [a] of some a in k.

**Lemma**

For any parameter $K$, parameter of type $\mathord{\text{WittFq}}\left(f\right) \mathbin{\text{→+*}} K$ $s$, parameter $x$, assuming $K$ is a field and if $x$ does not equal $0$, then $x^{p^{\mathord{\text{f.val}}} - 1}$ equals $1$ (denoted by $H$), There exists parameter $a$ such that $s\left(\mathord{\text{teichmuller}}\left(p, a\right)\right)$ equals $x$.

$$
\begin{gathered}
\forall\, K,\; \left[\mathord{\text{Field}}\left(K\right)\right],\; s : \mathord{\text{WittFq}}\left(f\right) \mathbin{\text{→+*}} K,\; x,\; H : x \ne 0 \to x^{p^{\mathord{\text{f.val}}} - 1} = 1, \\
\exists\, a,\quad s\left(\mathord{\text{teichmuller}}\left(p, a\right)\right) = x
\end{gathered}
$$

**Lean declaration (line 109)**

```lean
lemma exists_flatFq_root {K} [Field K] (s : WittFq f →+* K) x (H : x ≠ 0 → x ^ (p ^ f.val - 1) =
  1) : ∃ a, s (teichmuller p a) = x
```

## `fixes_roots_iff_fixesLambda`

**Lemma**

For any parameter $g$, (For any parameter $\zeta$, if $\zeta^{p^{\mathord{\text{f.val}}} - 1}$ equals $1$, then $g\left(\zeta\right)$ equals $\zeta$) if and only if $\mathord{\text{FixesLambda}}\left(f, g\right)$ holds.

$$
\begin{gathered}
\forall\, g, \\
\left(\forall\, \zeta,\quad \zeta^{p^{\mathord{\text{f.val}}} - 1} = 1 \Longrightarrow g\left(\zeta\right) = \zeta\right) \iff \mathord{\text{FixesLambda}}\left(f, g\right)
\end{gathered}
$$

**Lean declaration (line 115)**

```lean
lemma fixes_roots_iff_fixesLambda g : (∀ ζ, ζ ^ (p ^ f.val - 1) = 1 → g ζ = ζ) ↔ FixesLambda f g
```

## `Lift.exists_smul_teichmuller_eq`

> Let C be a closed subgroup of G_p that is transitive on the n-th roots of π for every n > 0.
> If u, v in O^♭ have untilts with e-th power π, e > 0, then some g in C sends the Teichmüller
> lift [u] to [v].

**Lemma**

For any parameter of type $\mathord{\text{PadicAlgCl}}\left(p\right)$ $\pi$, parameter of type $\mathord{\text{OFlat}}$ $u$, $v$, parameter $e$, assuming an instance of $\mathord{@}\mathord{\text{IsClosed}}\left(\mathord{\text{Gp}}\left(p\right), \mathord{\text{\_}}, C\right)$ is available and For any parameter $x$, $y$, $n$, if $0$ is less than $n$ and $x^{n}$ equals $\pi$ and $y^{n}$ equals $x^{n}$, then There exists parameter $g$ such that $g$ belongs to $C$ and $g \cdot x$ equals $y$ (denoted by $H$) and $e$ is nonzero and $\left(\mathord{\text{u.untilt}}^{e}\right).1$ equals $\pi$ (denoted by $\mathord{\text{hu}}$) and $\mathord{\text{v.untilt}}^{e}$ equals $\mathord{\text{u.untilt}}^{e}$ (denoted by $\mathord{\text{hv}}$), There exists parameter $g$ such that $g$ belongs to $C$ and $g \cdot \mathord{\text{teichmuller}}\left(p, u\right)$ equals $\mathord{\text{teichmuller}}\left(p, v\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{hC}} : \mathord{@}\mathord{\text{IsClosed}}\left(\mathord{\text{Gp}}\left(p\right), \mathord{\text{\_}}, C\right)\right],\; \pi : \mathord{\text{PadicAlgCl}}\left(p\right),\; H : \forall\, x, y, n,\quad 0 < n \Longrightarrow x^{n} = \pi \Longrightarrow y^{n} = x^{n} \Longrightarrow \left(\exists\, g,\quad g \in C \land g \cdot x = y\right),\; u, v : \mathord{\text{OFlat}},\; e,\; \left[e\ne 0\right],\; \mathord{\text{hu}} : \left(\mathord{\text{u.untilt}}^{e}\right).1 = \pi,\; \mathord{\text{hv}} : \mathord{\text{v.untilt}}^{e} = \mathord{\text{u.untilt}}^{e}, \\
\exists\, g,\quad g \in C \land g \cdot \mathord{\text{teichmuller}}\left(p, u\right) = \mathord{\text{teichmuller}}\left(p, v\right)
\end{gathered}
$$

**Lean declaration (line 131)**

```lean
lemma Lift.exists_smul_teichmuller_eq [hC : @IsClosed (Gp p) _ C] {π : PadicAlgCl p} (H :
  ∀ {x y n}, 0 < n → x ^ n = π →
  y ^ n = x ^ n → ∃ g ∈ C, g • x = y) (u v : OFlat) e [NeZero e] (hu : (u.untilt ^ e).1 = π)
  (hv : v.untilt ^ e = u.untilt ^ e) : ∃ g ∈ C, g • teichmuller p u = teichmuller p v
```

## `Lift.KummerChart`

> A Kummer chart: a chart and a subgroup Γ' of index prime to p, containing the elements near
> 1, with j(Γ') the fixer of Λ and θ(z), containing for each l ≥ 0 a g with gz = [ε]^l z.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 149)**

```lean
class Lift.KummerChart extends chart : Chart where
  (Γ' : Subgroup Γ) (index_coprime : Γ'.index.Coprime p) fixes (g : Γ') :
    chart.FixesThetaZ (toGp g.1)
  isChartOf : chart.IsChartOf (toGp.comp Γ'.subtype)
  nearOne_le : nearOne Γ ≤ .map Γ'.subtype ⊤
  exists_smul_z l : ∃ g : Γ', toGp g.1 • chart.z.1 = teichmuller p epsTilt ^ l * chart.z
```

## `Lift.KummerChart.thetaPhiInv_phi_pow`

**Lemma**

For any parameter $a$, $r$, assuming an instance of $\mathord{\text{GroupOverGp}}\left(p\right)$ is available, $\mathord{\text{thetaPhiInv}}\left(a, \mathord{\text{FrobGroup.φ}}^{a} \cdot r\right)$ equals $\mathord{\text{theta}}\left(r\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{GroupOverGp}}\left(p\right)\right],\; a, r, \\
\mathord{\text{thetaPhiInv}}\left(a, \mathord{\text{FrobGroup.φ}}^{a} \cdot r\right) = \mathord{\text{theta}}\left(r\right)
\end{gathered}
$$

**Lean declaration (line 156)**

```lean
@[simp] lemma Lift.KummerChart.thetaPhiInv_phi_pow [GroupOverGp p] a r : thetaPhiInv a (FrobGroup.φ
  ^ a • r) = theta r
```

## `Lift.KummerChart.differentExp`

> The number d = 0 if the index e of the chart is 1, and d = v_p(e) + 1 otherwise.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 162)**

```lean
def Lift.KummerChart.differentExp := if k.e = 1 then 0 else padicValNat p k.e + 1
```

## `Lift.KummerChart.IsUnramified`

> The Kummer chart is unramified: E = z + p, the index e is 1, and d = 0.

**Definition of the proposition**

$\mathord{\text{k.E}}$ equals $\mathord{\text{k.z}} + p$ and ($\mathord{\text{k.e}}$ equals $1$ and $\mathord{\text{differentExp}}$ equals $0$).

$$
\mathord{\text{k.E}} = \mathord{\text{k.z}} + p \land \mathord{\text{k.e}} = 1 \land \mathord{\text{differentExp}} = 0
$$

**Lean declaration (line 165)**

```lean
def Lift.KummerChart.IsUnramified := k.E = k.z + p ∧ k.e = 1 ∧ differentExp = 0
```

## `Lift.KummerChart.chart_isChartOf`

**Lemma**

$\mathord{\text{k.chart.IsChartOf}}\left(\mathord{\text{Γ.overGp.toGp}}\right)$ holds.

$$
\mathord{\text{k.chart.IsChartOf}}\left(\mathord{\text{Γ.overGp.toGp}}\right)
$$

**Lean declaration (line 167)**

```lean
lemma Lift.KummerChart.chart_isChartOf : k.chart.IsChartOf Γ.overGp.toGp
```

## `Lift.exists_kummer_chart`

> If j(Γ) is open, there is a chart over Λ = W(F_{p^f}) with ef = [G_p : j(Γ)] such that j(Γ)
> fixes Λ and θ(z), contains the fixer of θ(S), a p^f-Frobenius and elements with gz = [ε]^l z
> for all l ≥ 0; e = 1, E = z + p if j(Γ) contains inertia.

**Lemma**

For any parameter $\Gamma$, assuming $\Gamma$ is a group and an instance of $\mathord{\text{OverGp}}\left(\Gamma, p\right)$ is available, There exists parameter of type $\mathord{\text{KummerChart}}\left(\left\langle \Gamma \right\rangle\right)$ $k$ such that (For any parameter $g$, $\mathord{\text{k.FixesThetaZ}}\left(\mathord{\text{𝒥.toGp}}\left(g\right)\right)$ holds) and ($\mathord{\text{k.e}} \cdot \mathord{\text{k.f}}$ equals $\mathord{\text{𝒥.toGp.range.index}}$ and ((if $\mathord{\text{inertiaGroup}}\left(\mathord{\text{\_}}, \mathord{\text{intQpBar}}\left(p\right)\right)$ is less than or equal to $\mathord{\text{𝒥.toGp.range}}$, then $\mathord{\text{k.IsUnramified}}$ holds) and (There exists parameter $\varphi$ such that $\varphi$ belongs to $\mathord{\text{𝒥.toGp.range}}$ and $\mathord{\text{IsFrob}}\left(\mathord{\text{intQpBar}}\left(p\right), p^{\mathord{\text{k.f.val}}}, \varphi\right)$ holds))).

$$
\begin{gathered}
\forall\, \Gamma,\; \left[\mathord{\text{Group}}\left(\Gamma\right)\right],\; \left[\mathord{\text{𝒥}} : \mathord{\text{OverGp}}\left(\Gamma, p\right)\right], \\
\exists\, k : \mathord{\text{KummerChart}}\left(\left\langle \Gamma \right\rangle\right),\quad \left(\forall\, g,\quad \mathord{\text{k.FixesThetaZ}}\left(\mathord{\text{𝒥.toGp}}\left(g\right)\right)\right) \land \mathord{\text{k.e}} \cdot \mathord{\text{k.f}} = \mathord{\text{𝒥.toGp.range.index}} \land \left(\mathord{\text{inertiaGroup}}\left(\mathord{\text{\_}}, \mathord{\text{intQpBar}}\left(p\right)\right) \le \mathord{\text{𝒥.toGp.range}} \Longrightarrow \mathord{\text{k.IsUnramified}}\right) \land \left(\exists\, \varphi,\quad \varphi \in \mathord{\text{𝒥.toGp.range}} \land \mathord{\text{IsFrob}}\left(\mathord{\text{intQpBar}}\left(p\right), p^{\mathord{\text{k.f.val}}}, \varphi\right)\right)
\end{gathered}
$$

**Lean declaration (line 173)**

```lean
lemma Lift.exists_kummer_chart Γ [Group Γ] [𝒥 : OverGp Γ p] : ∃ k : KummerChart ⟨Γ⟩,
  (∀ g, k.FixesThetaZ (𝒥.toGp g)) ∧ k.e * k.f = 𝒥.toGp.range.index ∧ (inertiaGroup _ (intQpBar p) ≤
  𝒥.toGp.range → k.IsUnramified) ∧ ∃ φ ∈ 𝒥.toGp.range, IsFrob (intQpBar p) (p ^ k.f.val) φ
```

## Lean context

```lean
noncomputable section

section

variable {p} [ι : ThePrime p] {m m' Γ s t} [Group Γ] {j : Γ →* _} (h : IsWeilPair (j s) m)

include h

omit h

namespace Lift

open WittVector

variable {p : _} [ThePrime p] {𝔣} {g : Gp p} {c : WittFq 𝔣}

end Lift

end

namespace Lift

open WittVector MulSemiringAction HasEnoughRootsOfUnity OFlat

variable {p} [ThePrime p] [Γ : GroupOverGp p] {f : ℕ+}

omit Γ

end Lift

open Fint Ideal IsLocalRing NeZero OFlat PadicComplex PowerSeries PreTilt WittVector

attribute [-simp] pow_left_inj₀

variable {p : outParam ℕ} [ThePrime p] (C : Subgroup (Gp p)) (Γ : outParam (GroupOverGp p))

variable {Γ} [k : Lift.KummerChart Γ]
```
