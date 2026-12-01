# Mathematical notes on `KummerChart.lean`

Source file `src/Lib/PadicHodge/WachKisin/KummerChart.lean`

Declarations identified: 20.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
> Lib.PadicHodge.WachKisin.PeriodMatrixFrame).
> 
> Part of: Fontaine's period rings and the fundamental exact sequence (known result; see
> Lib.PadicHodge.PeriodRings.BdR).
> 
> This file: Regularity of B_max: invariant fractions lie in W[1/p], via a Kummer chart. Kisin's ring
> W[[z]] in A_inf, primes φ^a E, Galois congruences, different bound.

## `Lift.Chart.IsChartOf.dvd_extendToBPlus`

> For a chart adapted to j, a_l in the field fixed by j(Γ), y_l ∈ B^+ (finitely many) and f an
> S-linear endomorphism of A_inf with extension f̂ to B^+, the sum Σ a_l y_l divides Σ a_l
> f̂(y_l) in B_dR^+.

**Lemma**

For any parameter of type $\mathord{\text{c.IsChartOf}}\left(\mathord{\text{𝒥.toGp}}\right)$ $\mathord{\text{hc}}$, parameter $\iota$, parameter of type $\iota \to \mathord{\text{\_}}$ $a$, parameter $f$, parameter of type $\iota \to \mathord{\text{\_}}$ $y$, assuming $\iota$ is a finite type and For any parameter $l$, $a\left(l\right)$ belongs to $\mathord{\text{localFieldOf}}\left(\Gamma\right)$ (denoted by $\mathord{\text{ha}}$), $\sum_{l} a\left(l\right) \cdot \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{BdRPlus}}, y\left(l\right)\right)$ divides $\sum_{l} \left(a\left(l\right) : \mathord{\text{BdRPlus}}\right) \cdot \mathord{\text{c.extendToBPlus}}\left(f, y\left(l\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hc}} : \mathord{\text{c.IsChartOf}}\left(\mathord{\text{𝒥.toGp}}\right),\; \iota,\; \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; a : \iota \to \mathord{\text{\_}},\; \mathord{\text{ha}} : \forall\, l,\quad a\left(l\right) \in \mathord{\text{localFieldOf}}\left(\Gamma\right),\; f,\; y : \iota \to \mathord{\text{\_}}, \\
\sum_{l} a\left(l\right) \cdot \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{BdRPlus}}, y\left(l\right)\right) \mid \sum_{l} \left(a\left(l\right) : \mathord{\text{BdRPlus}}\right) \cdot \mathord{\text{c.extendToBPlus}}\left(f, y\left(l\right)\right)
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
lemma Lift.Chart.IsChartOf.dvd_extendToBPlus (hc : c.IsChartOf 𝒥.toGp) {ι} [Fintype ι] (a : ι →
  _) (ha : ∀ l, a l ∈ localFieldOf Γ) f (y : ι → _) : ∑ l, a l * algebraMap _ BdRPlus (y l) ∣ ∑ l,
  (a l : BdRPlus) * c.extendToBPlus f (y l)
```

## `exists_witt_coeff_of_isChartOf`

> Let j: Γ → G_p have open image, containing every g that fixes θ(S) pointwise, S the ring of
> a chart over W(F_{p^𝔣}). If b, b' ∈ B, b' ≠ 0 and g(b)b' = b·g(b') on Γ, then p^m b = wb'
> for some m and w ∈ W(F_{p^𝔣}).

**Lemma**

For any parameter of type $\mathord{\text{c.IsChartOf}}\left(\mathord{\text{𝒥.toGp}}\right)$ $\mathord{\text{hc}}$, parameter of type $\mathord{\text{Bcris}}$ $b$, $b'$, assuming $b'$ does not equal $0$ (denoted by $\mathord{\text{h₀}}$) and For any parameter $g$, $b' \cdot \mathord{\text{𝒥.toGp}}\left(g\right) \cdot b$ equals $\mathord{\text{toGp}}\left(g\right) \cdot b' \cdot b$ (denoted by $h$), There exists parameter $m$ such that There exists parameter of type $\mathord{\text{WittFq}}\left(\mathord{\text{c.f}}\right)$ $w$ such that $p^{m} \cdot b$ equals $\left(w : \mathord{\text{Ainf}}\right) \cdot b'$.

$$
\begin{gathered}
\forall\, \mathord{\text{hc}} : \mathord{\text{c.IsChartOf}}\left(\mathord{\text{𝒥.toGp}}\right),\; b, b' : \mathord{\text{Bcris}},\; \mathord{\text{h₀}} : b' \ne 0,\; h : \forall\, g,\quad b' \cdot \mathord{\text{𝒥.toGp}}\left(g\right) \cdot b = \mathord{\text{toGp}}\left(g\right) \cdot b' \cdot b, \\
\exists\, m,\quad \exists\, w : \mathord{\text{WittFq}}\left(\mathord{\text{c.f}}\right),\quad p^{m} \cdot b = \left(w : \mathord{\text{Ainf}}\right) \cdot b'
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
lemma exists_witt_coeff_of_isChartOf (hc : c.IsChartOf 𝒥.toGp) {b b' : Bcris} (h₀ : b' ≠ 0) (h :
  ∀ g, b' * 𝒥.toGp g • b =
  toGp g • b' * b) : ∃ m, ∃ w : WittFq c.f, p ^ m * b = (w : Ainf) * b'
```

## `Bcris.exists_witt_ratio`

> If a, b ∈ B, b ≠ 0 and g(a)b = a·g(b) for all g near 1 in G_p, then p^n a = wb for some n,
> some f and some w ∈ W(F_{p^f}).

This declaration is shown in the original Lean. Unsupported symbol in.

**Lean declaration (line 87)**

```lean
lemma Bcris.exists_witt_ratio {a b : Bcris} (h₀ : b ≠ 0) (h : ∀ᶠ g : Gp p in nhds 1, b * g • a =
  g • b * a) : ∃ f n, ∃ w : WittFq f, p ^ n * a = (w : Ainf) * b :=
  have ⟨U, h⟩ := NonarchimedeanGroup.is_nonarchimedean _ h
  ⟨_, exists_witt_coeff_of_isChartOf (exists_kummer_chart _ (𝒥 :=
    ⟨_, ⟨U.1.range_subtype ▸ U.2⟩⟩)).choose.chart_isChartOf h₀ (h ·.2)⟩
```

## `galMonoid`

> The submonoid of ℤ × Γ consisting of the elements (0, g) with g in the subgroup Γ' of the
> Kummer chart.

**Definition**

define $\mathord{\text{galMonoid}}$ as $\mathord{\text{MonoidHom.mrange}}\left(\mathord{\text{inr.comp}}\left(\mathord{\text{k.Γ'.subtype}}\right)\right)$.

$$
\mathord{\text{galMonoid}} = \mathord{\text{MonoidHom.mrange}}\left(\mathord{\text{inr.comp}}\left(\mathord{\text{k.Γ'.subtype}}\right)\right)
$$

**Lean declaration (line 102)**

```lean
def galMonoid := MonoidHom.mrange (inr.comp k.Γ'.subtype)
```

## `zTau`

> The element δ = zτ of A_inf, where z is the coordinate of the Kummer chart.

**Definition**

define $\mathord{\text{zTau}}$ as $\mathord{\text{tau}} \cdot \mathord{\text{k.z}}$.

$$
\mathord{\text{zTau}} = \mathord{\text{tau}} \cdot \mathord{\text{k.z}}
$$

**Lean declaration (line 105)**

```lean
def zTau := tau * k.z
```

## `frobE_eq`

**Lemma**

$\mathord{\text{k.frobE}}\left(a\right).1$ equals $\varphi^{a} \cdot \mathord{\text{k.E}}$.

$$
\mathord{\text{k.frobE}}\left(a\right).1 = \varphi^{a} \cdot \mathord{\text{k.E}}
$$

**Lean declaration (line 107)**

```lean
lemma frobE_eq : (k.frobE a).1 = φ ^ a • k.E
```

## `p_not_dvd_frobE`

**Lemma**

it is not the case that $\uparrow p$ divides $\mathord{\text{k.frobE}}\left(a\right).1$.

$$
\neg \uparrow p \mid \mathord{\text{k.frobE}}\left(a\right).1
$$

**Lean declaration (line 109)**

```lean
lemma p_not_dvd_frobE : ¬↑p ∣ (k.frobE a).1
```

## `frobEUnit`

> The image in W(C^♭) of the element φ^a(E) of A_inf attached to the Kummer chart, as a unit; it
> is invertible because p does not divide φ^a(E).

**Definition**

define $\mathord{\text{frobEUnit}}$ as $\mathord{\text{isUnit\_WittCFlat\_of\_not\_p\_dvd}}\left(\mathord{\text{p\_not\_dvd\_frobE}}\left(a\right)\right).\mathord{\text{unit}}$.

$$
\mathord{\text{frobEUnit}} = \mathord{\text{isUnit\_WittCFlat\_of\_not\_p\_dvd}}\left(\mathord{\text{p\_not\_dvd\_frobE}}\left(a\right)\right).\mathord{\text{unit}}
$$

**Lean declaration (line 114)**

```lean
def frobEUnit := (isUnit_WittCFlat_of_not_p_dvd (p_not_dvd_frobE a)).unit
```

## `zTauUnit`

> The image in W(C^♭) of δ = zτ, as a unit; it is invertible because p divides neither z nor τ
> in A_inf.

**Definition**

define $\mathord{\text{zTauUnit}}$ as $\mathord{\text{isUnit\_WittCFlat\_of\_not\_p\_dvd}}\left(\mathord{\text{Ainf.prime\_p.not\_dvd\_mul}}\left(\mathord{\text{not\_p\_dvd\_tau}}, \mathord{\text{k.not\_p\_dvd\_z}}\right)\right).\mathord{\text{unit}}$.

$$
\mathord{\text{zTauUnit}} = \mathord{\text{isUnit\_WittCFlat\_of\_not\_p\_dvd}}\left(\mathord{\text{Ainf.prime\_p.not\_dvd\_mul}}\left(\mathord{\text{not\_p\_dvd\_tau}}, \mathord{\text{k.not\_p\_dvd\_z}}\right)\right).\mathord{\text{unit}}
$$

**Lean declaration (line 118)**

```lean
def zTauUnit :=
  (isUnit_WittCFlat_of_not_p_dvd (Ainf.prime_p.not_dvd_mul not_p_dvd_tau k.not_p_dvd_z)).unit
```

## `frobE_ne_zero`

**Lemma**

$\mathord{\text{k.frobE}}\left(a\right).1$ does not equal $0$.

$$
\mathord{\text{k.frobE}}\left(a\right).1 \ne 0
$$

**Lean declaration (line 125)**

```lean
@[simp high] lemma frobE_ne_zero : (k.frobE a).1 ≠ 0
```

## `exists_derivative_dvd_p_pow`

> For a Kummer chart there is a polynomial P over Λ with E dividing P(z) in S and θ(P'(z))
> dividing p^d in the integers of C_p, where d = 0 if e = 1 and d = v_p(e) + 1 otherwise.

**Lemma**

There exists parameter of type $\mathord{\text{WittFq}}\left(\mathord{\text{k.f}}\right)\left[X\right]$ $P$ such that $\mathord{\text{k.E}}$ divides $\mathord{\text{aeval}}\left(\mathord{\text{k.z}}, P\right)$ and $\mathord{\text{theta}}\left(\mathord{\text{aeval}}\left(\mathord{\text{k.z}}, \mathord{\text{P.derivative}}\right).1\right)$ divides $p^{\mathord{\text{differentExp}}}$.

$$
\exists\, P : \mathord{\text{WittFq}}\left(\mathord{\text{k.f}}\right)\left[X\right],\quad \mathord{\text{k.E}} \mid \mathord{\text{aeval}}\left(\mathord{\text{k.z}}, P\right) \land \mathord{\text{theta}}\left(\mathord{\text{aeval}}\left(\mathord{\text{k.z}}, \mathord{\text{P.derivative}}\right).1\right) \mid p^{\mathord{\text{differentExp}}}
$$

**Lean declaration (line 129)**

```lean
lemma exists_derivative_dvd_p_pow : ∃ P : (WittFq k.f)[X], k.E ∣ aeval k.z P ∧
  theta (aeval k.z P.derivative).1 ∣ p ^ differentExp
```

## `Instance 1`

> `Γ'` is a group over `G_p`.

**Typeclass instance**

provide an instance of $\mathord{\text{OverGp}}\left(\mathord{\text{Γ'}}, p\right)$.

$$
\mathord{\text{OverGp}}\left(\mathord{\text{Γ'}}, p\right)
$$

**Lean declaration (line 146)**

```lean
@[simps] instance : OverGp Γ' p
```

## `not_frobE_dvd_p`

> For a Kummer chart and a ≥ 0, the element p of A_inf is prime to φ^a(E), that is, not
> divisible by it.

**Lemma**

For any parameter $a$, it is not the case that $\mathord{\text{k.frobE}}\left(a\right).1$ divides $p$.

$$
\begin{gathered}
\forall\, a, \\
\neg \mathord{\text{k.frobE}}\left(a\right).1 \mid p
\end{gathered}
$$

**Lean declaration (line 151)**

```lean
lemma not_frobE_dvd_p a : ¬(k.frobE a).1 ∣ p
```

## `frobE_dvd_phi_pow_tau`

**Lemma**

assuming $a$ is less than $b$ (denoted by $h$), $\mathord{\text{k.frobE}}\left(a\right).1$ divides $\varphi^{b} \cdot \mathord{\text{tau}}$.

$$
\begin{gathered}
\forall\, h : a < b, \\
\mathord{\text{k.frobE}}\left(a\right).1 \mid \varphi^{b} \cdot \mathord{\text{tau}}
\end{gathered}
$$

**Lean declaration (line 153)**

```lean
lemma frobE_dvd_phi_pow_tau (h : a < b) :
  (k.frobE a).1 ∣ φ ^ b • tau
```

## `not_frobE_dvd_frobE_of_ne`

> For a Kummer chart and a ≠ b, the element φ^b(E) of A_inf is prime to φ^a(E), that is, not
> divisible by it.

**Lemma**

assuming $a$ does not equal $b$ (denoted by $h$), it is not the case that $\mathord{\text{k.frobE}}\left(a\right).1$ divides $\mathord{\text{k.frobE}}\left(b\right)$.

$$
\begin{gathered}
\forall\, h : a \ne b, \\
\neg \mathord{\text{k.frobE}}\left(a\right).1 \mid \mathord{\text{k.frobE}}\left(b\right)
\end{gathered}
$$

**Lean declaration (line 159)**

```lean
lemma not_frobE_dvd_frobE_of_ne (h : a ≠ b) : ¬(k.frobE a).1 ∣ k.frobE b
```

## `smul_phi_pow_comm`

**Lemma**

For any parameter $X$, parameter of type $X$ $x$, assuming an instance of $\mathord{\text{MulAction}}\left(\mathord{\text{FrobGroup}}\left(\Gamma\right), X\right)$ is available, $g \cdot \varphi^{a} \cdot x$ equals $\varphi^{a} \cdot g \cdot x$.

$$
\begin{gathered}
\forall\, X,\; \left[\mathord{\text{MulAction}}\left(\mathord{\text{FrobGroup}}\left(\Gamma\right), X\right)\right],\; x : X, \\
g \cdot \varphi^{a} \cdot x = \varphi^{a} \cdot g \cdot x
\end{gathered}
$$

**Lean declaration (line 163)**

```lean
lemma smul_phi_pow_comm {X} [MulAction (FrobGroup Γ) X] (x : X) : g • φ ^ a • x = φ ^ a • g • x
```

## `phi_pow_smul_z`

**Lemma**

$\varphi^{a} \cdot \mathord{\text{k.z.1}}$ equals $\mathord{\text{k.z}}^{p^{a}}$.

$$
\varphi^{a} \cdot \mathord{\text{k.z.1}} = \mathord{\text{k.z}}^{p^{a}}
$$

**Lean declaration (line 166)**

```lean
lemma phi_pow_smul_z : φ ^ a • k.z.1 = k.z ^ p ^ a
```

## `zTau_dvd_phi_pow_smul`

**Lemma**

For any parameter $a$, $\mathord{\text{k.zTau}}$ divides $\varphi^{a} \cdot \mathord{\text{k.zTau}}$.

$$
\begin{gathered}
\forall\, a, \\
\mathord{\text{k.zTau}} \mid \varphi^{a} \cdot \mathord{\text{k.zTau}}
\end{gathered}
$$

**Lean declaration (line 168)**

```lean
lemma zTau_dvd_phi_pow_smul a : k.zTau ∣ φ ^ a • k.zTau
```

## `not_frobE_dvd_zTau`

> For a Kummer chart and a ≥ 0, the element δ = zτ of A_inf is prime to φ^a(E), that is, not
> divisible by it.

**Lemma**

For any parameter $a$, it is not the case that $\uparrow \mathord{\text{k.frobE}}\left(a\right)$ divides $\mathord{\text{k.zTau}}$.

$$
\begin{gathered}
\forall\, a, \\
\neg \uparrow \mathord{\text{k.frobE}}\left(a\right) \mid \mathord{\text{k.zTau}}
\end{gathered}
$$

**Lean declaration (line 173)**

```lean
lemma not_frobE_dvd_zTau a : ¬↑(k.frobE a) ∣ k.zTau
```

## `zTau_mul_E_dvd_smul_sub`

> For a Kummer chart, g in its group Γ' and s ∈ S, the element zτE divides gs − s in A_inf.

**Lemma**

For any parameter of type $\mathord{\text{k.S}}$ $s$, $\mathord{\text{zTau}} \cdot \mathord{\text{k.E}}$ divides $g \cdot s - s$.

$$
\begin{gathered}
\forall\, s : \mathord{\text{k.S}}, \\
\mathord{\text{zTau}} \cdot \mathord{\text{k.E}} \mid g \cdot s - s
\end{gathered}
$$

**Lean declaration (line 177)**

```lean
lemma zTau_mul_E_dvd_smul_sub (s : k.S) : zTau * k.E ∣ g • s - s
```

## Lean context

```lean
noncomputable section

attribute [-simp] isUnit_map_iff map_smul

section

open BPlus BdRPlus Lift Polynomial IsLocalization IsScalarTower Algebra IsSeparable algebraMap

variable {p} [ThePrime p] {Γ} [Group Γ] [𝒥 : OverGp Γ p] {c : Chart}

end

namespace Lift.KummerChart

open Polynomial FrobGroup ValuationRing NeZero

variable {p} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ] (a : ℕ)

variable {a} {b : ℕ} (g : k.galMonoid)

attribute [local simp] Chart.theta_z_ne_zero ne frobE_dvd_iff zTau coeff_derivative
```
