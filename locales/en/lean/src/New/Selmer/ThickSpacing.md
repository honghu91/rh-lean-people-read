# Mathematical notes on `ThickSpacing.lean`

Source file `src/New/Selmer/ThickSpacing.lean`

Declarations identified: 5.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Crystalline losses above ℓ are affordable (see New.Selmer.RibetElement).
> 
> This file: Spacing lemma: no three thick places (`Data.thick`) in a short Frobenius arc;
> thick embeddings have the same sign if ℓ divides `Data.cycloConductor`.

## `fixes_emb_of_fixes_rootsOfUnity`

**Lemma**

For any parameter $x$, assuming For any parameter $\zeta$, if $\zeta^{\mathord{\text{D.cycloConductor}}}$ equals $1$, then $g\left(\zeta\right)$ equals $\zeta$ (denoted by $H$), $g\left(e\left(x\right)\right)$ equals $e\left(x\right)$.

$$
\begin{gathered}
\forall\, H : \forall\, \zeta,\quad \zeta^{\mathord{\text{D.cycloConductor}}} = 1 \Longrightarrow g\left(\zeta\right) = \zeta,\; x, \\
g\left(e\left(x\right)\right) = e\left(x\right)
\end{gathered}
$$

**Lean declaration (line 12)**

```lean
lemma fixes_emb_of_fixes_rootsOfUnity (H : ∀ ζ, ζ ^ D.cycloConductor = 1 → g ζ = ζ) x : g (e x) =
  e x
```

## `cmSign_spec`

**Lemma**

For any parameter of type $\mathord{\text{D.E}} \mathbin{\text{→+*}} \mathord{\text{\_}}$ $\sigma$, $\sigma\left(\mathord{\text{P.sqrtNegDInE}}\left(\mathord{\text{D.s}}\right)\right)$ equals $\mathord{\text{cmSign}}\left(\sigma\right) \cdot \mathord{\text{QuadField.sqrtNegD}}\left(\mathord{\text{P.d}}\right)$ and $\Phi\left(\mathord{\text{.mk}}\left(\sigma\right), \mathord{\text{P.ζ}}\left(\mathord{\text{\_}}\right)\right)$ equals $\sigma\left(\mathord{\text{P.ζ}}\left(\mathord{\text{\_}}\right)\right)^{\mathord{\text{cmSign}}\left(\sigma\right).1}$.

$$
\begin{gathered}
\forall\, \sigma : \mathord{\text{D.E}} \mathbin{\text{→+*}} \mathord{\text{\_}}, \\
\sigma\left(\mathord{\text{P.sqrtNegDInE}}\left(\mathord{\text{D.s}}\right)\right) = \mathord{\text{cmSign}}\left(\sigma\right) \cdot \mathord{\text{QuadField.sqrtNegD}}\left(\mathord{\text{P.d}}\right) \land \Phi\left(\mathord{\text{.mk}}\left(\sigma\right), \mathord{\text{P.ζ}}\left(\mathord{\text{\_}}\right)\right) = \sigma\left(\mathord{\text{P.ζ}}\left(\mathord{\text{\_}}\right)\right)^{\mathord{\text{cmSign}}\left(\sigma\right).1}
\end{gathered}
$$

**Lean declaration (line 18)**

```lean
lemma cmSign_spec (σ : D.E →+* _) : σ (P.sqrtNegDInE D.s) = cmSign σ * QuadField.sqrtNegD P.d ∧
  Φ (.mk σ) (P.ζ _) = σ (P.ζ _) ^ (cmSign σ).1
```

## `placeClass_ratio`

> Let g'g⁻¹ raise e(ζ)^{ℓ^a} to the power ℓ^n, and y be the ratio of the infinite places of
> the embeddings read by g and g'. Modulo any m ∣ N₁ prime to ℓ^a, y ≡ ±ℓ^n, the sign being
> the product of their signs.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 30)**

```lean
lemma placeClass_ratio {y} m d (c : (ℓ ^ a).Coprime m) (hy : .mk (complexEmbOf e g') * y =
  .mk (complexEmbOf e g) := by apply mul_div_cancel) : (@placeClass P _ m d y).1 =
  (cmSign (complexEmbOf e g) * cmSign (complexEmbOf e g') : ℤ) * ℓ ^ n := by
  have E := congr((g' (ιℓ $(hy ▸ phi_mul _ _ (ζ ..))) ^ (cmSign (complexEmbOf e g')).1) ^ ℓ ^ a)
  simp [galOfPlace_zeta, cmSign_spec, complexEmbOf, ← zpow_natCast, ← zpow_mul] at *
  rw [zpow_mul', h, ← zpow_mul, mul_rotate, ← div_eq_one_iff_eq, ← zpow_sub₀, ← sub_mul,
    (isPrimitiveRoot_zeta.map_of_injective e.injective).zpow_eq_one_iff_dvd] at E
  simpa [placeClass, unitsMap, mul_comm, ↓← mul_assoc, ← intCast_eq_intCast_iff_dvd_sub] using
    c.symm.cast.dvd_of_dvd_mul_right (d.natCast.trans E)
  repeat simp [isPrimitiveRoot_zeta.ne_zero, NeZero.ne, zpow_ne_zero]
```

## `not_thick_of_short_arc`

> Spacing: let ℓ ≤ kt, 0 < i < n ≤ 27s, and g'g⁻¹, g'g₁⁻¹ raise e(ζ)^{ℓ^a} to the powers ℓ^n,
> ℓ^i. If the embeddings read by g and g' are thick, that read by g₁ is not.

**Lemma**

assuming $\left(g' \cdot \mathord{\text{g₁}}^{-1}\right)\left(e\left(\mathord{\text{P.ζ}}\left(\mathord{\text{\_}}\right)\right)^{\mathord{\text{ℓ}}^{a}}\right)$ equals $\left(e\left(\mathord{\text{P.ζ}}\left(\mathord{\text{\_}}\right)\right)^{\mathord{\text{ℓ}}^{a}}\right)^{\mathord{\text{ℓ}}^{i}}$ (denoted by $\mathord{\text{h₁}}$) and $\mathord{\text{ℓ}}$ is less than or equal to $\mathord{\text{D.k}} \cdot \mathord{\text{D.t}}$ (denoted by $\mathord{\text{hk}}$) and $0$ is less than $i$ (denoted by $\mathord{\text{hi}}$) and $i$ is less than $n$ (denoted by $\mathord{\text{hn}}$) and $n$ is less than or equal to $27 \cdot \mathord{\text{D.s}}$ (denoted by $\mathord{\text{hL}}$), $\mathord{\text{.mk}}\left(\mathord{\text{complexEmbOf}}\left(e, \mathord{\text{g₁}}\right)\right)$ does not belong to $\mathord{\text{D.thick}}$.

$$
\begin{gathered}
\forall\, \mathord{\text{h₁}} : \left(g' \cdot \mathord{\text{g₁}}^{-1}\right)\left(e\left(\mathord{\text{P.ζ}}\left(\mathord{\text{\_}}\right)\right)^{\mathord{\text{ℓ}}^{a}}\right) = \left(e\left(\mathord{\text{P.ζ}}\left(\mathord{\text{\_}}\right)\right)^{\mathord{\text{ℓ}}^{a}}\right)^{\mathord{\text{ℓ}}^{i}},\; \mathord{\text{hk}} : \mathord{\text{ℓ}} \le \mathord{\text{D.k}} \cdot \mathord{\text{D.t}},\; \mathord{\text{hi}} : 0 < i,\; \mathord{\text{hn}} : i < n,\; \mathord{\text{hL}} : n \le 27 \cdot \mathord{\text{D.s}}, \\
\mathord{\text{.mk}}\left(\mathord{\text{complexEmbOf}}\left(e, \mathord{\text{g₁}}\right)\right) \notin \mathord{\text{D.thick}}
\end{gathered}
$$

**Lean declaration (line 45)**

```lean
lemma not_thick_of_short_arc (h₁ : (g' * g₁⁻¹) (e (P.ζ _) ^ ℓ ^ a) =
  (e (P.ζ _) ^ ℓ ^ a) ^ ℓ ^ i) (hk : ℓ ≤ D.k * D.t) (hi : 0 < i) (hn : i < n) (hL : n ≤ 27 * D.s) :
  .mk (complexEmbOf e g₁) ∉ D.thick
```

## `cmSign_eq_of_thick`

> Let the prime ℓ divide N₁d and e embed E in Q̄_ℓ. If the complex embeddings `complexEmbOf e g`
> and `complexEmbOf e g'` (g, g' in G_ℓ) both define thick places, then both or neither belong to the
> CM type.

**Lemma**

assuming $\mathord{\text{ℓ}}$ divides $\mathord{\text{D.cycloConductor}}$ (denoted by $c$), $\mathord{\text{cmSign}}\left(\mathord{\text{complexEmbOf}}\left(e, g\right)\right)$ equals $\mathord{\text{cmSign}}\left(\mathord{\text{complexEmbOf}}\left(e, g'\right)\right)$.

$$
\begin{gathered}
\forall\, c : \mathord{\text{ℓ}} \mid \mathord{\text{D.cycloConductor}}, \\
\mathord{\text{cmSign}}\left(\mathord{\text{complexEmbOf}}\left(e, g\right)\right) = \mathord{\text{cmSign}}\left(\mathord{\text{complexEmbOf}}\left(e, g'\right)\right)
\end{gathered}
$$

**Lean declaration (line 64)**

```lean
lemma cmSign_eq_of_thick (c : ℓ ∣ D.cycloConductor) : cmSign (complexEmbOf e g) =
  cmSign (complexEmbOf e g')
```

## Lean context

```lean
open Fact Int ZMod IsCyclotomicExtension Parameters IsAlgClosed

variable {P} {D : Data P} {ℓ} [hp : Fact ℓ.Prime] {e : D.E →+* PadicAlgCl ℓ} {g g' g₁ : Gp ℓ}

variable [PadicIso ℓ] {a i n} (t : .mk (complexEmbOf e g) ∈ D.thick) (t' : .mk (complexEmbOf e g') ∈
  D.thick) (h : (g' * g⁻¹) (e (P.ζ _) ^ ℓ ^ a) = (e (P.ζ D.s) ^ ℓ ^ a) ^ ℓ ^ n)

include h

variable (e g g' a n) in

include t t'

omit h
```
