# Mathematical notes on `ZeroTermLaw.lean`

Source file `src/Lib/Weil/MixedModel/ZeroTermLaw.lean`

Declarations identified: 6.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Known result: the Schrödinger and mixed models of the Weil representation and the action of
> parabolic subgroups. This file treats adelic unitary groups over a CM field and uses vectors with
> integrable coefficients instead of Schwartz functions. The representation is normalised by its
> vacuum coefficient, so the parabolic and split-place formulas are proved rather than taken as the
> definition. Source: C. Mœglin, M.-F. Vignéras, J.-L. Waldspurger, Correspondances de Howe sur un
> corps p-adique, LNM 1291, 1987; S. Kudla, Splitting metaplectic covers of dual reductive pairs,
> Israel J. Math. 87 (1994) 361–401; A. Weil, Acta Math. 111 (1964) n° 16–19, 41.
> 
> This file: Parabolic subgroup acts on the zero term by an explicit character of the determinant.

## `exists_hyp_levi_multiplier_nonneg`

> For a in GL_p(𝔸) and x the point of the space `hypSpace` of p hyperbolic planes, some g₁ in
> the adelic unitary group has matrix x⁻¹ diag(a*⁻¹, a) x, and Δ(g₁)υ(det a) is a nonnegative
> real number.

**Lemma**

There exists parameter of type $G\left(E, \mathord{\text{hypSigns}}\left(p\right)\right)$ $\mathord{\text{g₁}}$ such that $0$ is less than or equal to $\mathord{\text{weilMultiplier}}\left(\mathord{\text{g₁}}\right) \cdot \mathord{\text{υ.1}}\left(\mathord{\text{a.det}}\right)$ and $\mathord{\text{g₁.mat}}$ equals $\mathord{\text{hypSpace}}\left(E, p\right).x^{-1}.1 \cdot \mathord{\text{fromBlocks}}\left(a^{-1}.1, \mathord{\text{ᴴ}}, 0, 0, \mathord{\text{a.1}}\right) \cdot \mathord{\text{hypSpace}}\left(E, p\right).x$.

$$
\exists\, \mathord{\text{g₁}} : G\left(E, \mathord{\text{hypSigns}}\left(p\right)\right),\quad 0 \le \mathord{\text{weilMultiplier}}\left(\mathord{\text{g₁}}\right) \cdot \mathord{\text{υ.1}}\left(\mathord{\text{a.det}}\right) \land \mathord{\text{g₁.mat}} = \mathord{\text{hypSpace}}\left(E, p\right).x^{-1}.1 \cdot \mathord{\text{fromBlocks}}\left(a^{-1}.1, \mathord{\text{ᴴ}}, 0, 0, \mathord{\text{a.1}}\right) \cdot \mathord{\text{hypSpace}}\left(E, p\right).x
$$

**Lean declaration (line 29)**

```lean
lemma exists_hyp_levi_multiplier_nonneg : ∃ g₁ : G E (hypSigns p), 0 ≤ weilMultiplier g₁ * υ.1
  a.det ∧ g₁.mat = (hypSpace E p).x⁻¹.1 * fromBlocks a⁻¹.1ᴴ 0 0 a.1 * (hypSpace E p).x
```

## `integrable_dataInner_mixedTerm`

**Lemma**

For any parameter $f$, $f'$, $\mathord{\text{Integrable}}\left(x \mapsto \mathord{\text{V₀.dataInner}}\left(\mathord{\text{D.mixedTerm}}\left(x, f\right), \mathord{\text{D.mixedTerm}}\left(x, f'\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, f, f', \\
\mathord{\text{Integrable}}\left(x \mapsto \mathord{\text{V₀.dataInner}}\left(\mathord{\text{D.mixedTerm}}\left(x, f\right), \mathord{\text{D.mixedTerm}}\left(x, f'\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma integrable_dataInner_mixedTerm f f' : Integrable fun x ↦
  V₀.dataInner (D.mixedTerm x f) (D.mixedTerm x f')
```

## `integral_dataInner_mixedTerm`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 51)**

```lean
lemma integral_dataInner_mixedTerm : ∃ C, ∀ f f', ∫ x, V₀.dataInner (D.mixedTerm x f)
  (D.mixedTerm x f') = C * V.dataInner f f' := ⟨_, integral_form_eq_mul_modelInner (fun _ ↦
  V₀.dataInner.bilinearComp ..) D.integrable_dataInner_mixedTerm fun _ _ _ ↦
  .trans (congr(∫ x, V₀.dataInner $(isMixedLaw_mixedTerm ..) $(isMixedLaw_mixedTerm ..)).trans
  (by simp [← mul_assoc]; rfl)) (integral_add_right_eq_self ..)⟩
```

## `exists_zeroTerm_omega_eq_smul`

**Lemma**

There exists complex number $c$ such that For any parameter $f$, $\mathord{\text{D.zeroTerm}}\left(\mathord{\text{V.ω}}\left(g, f\right)\right)$ equals $c \cdot \mathord{\text{V₀.ω}}\left(\mathord{\text{g₀}}, \mathord{\text{D.zeroTerm}}\left(f\right)\right)$.

$$
\exists\, c\in \mathbb{C},\quad \forall\, f,\quad \mathord{\text{D.zeroTerm}}\left(\mathord{\text{V.ω}}\left(g, f\right)\right) = c \cdot \mathord{\text{V₀.ω}}\left(\mathord{\text{g₀}}, \mathord{\text{D.zeroTerm}}\left(f\right)\right)
$$

**Lean declaration (line 58)**

```lean
lemma exists_zeroTerm_omega_eq_smul : ∃ c : ℂ, ∀ f, D.zeroTerm (V.ω g f) =
  c • V₀.ω g₀ (D.zeroTerm f)
```

## `zeroTerm_omega_levi`

> If g is the Levi element of a splitting attached to a in GL_p(𝔸) and g₀ in the group of V₀,
> then ev(ω(g)f) = χ_𝔸(det a)⁻¹ ω(g₀) ev(f) for all f in 𝒮(V), where χ_𝔸 = υ|·|^(−½), |·| the
> idele norm.

**Lemma**

For any parameter $f$, $\mathord{\text{D.zeroTerm}}\left(\mathord{\text{V.ω}}\left(\mathord{\text{D.levi}}\left(\left(a, \mathord{\text{g₀}}\right)\right), f\right)\right)$ equals $\mathord{\text{chiAdelic}}\left(\mathord{\text{a.det}}\right)^{-1} \cdot \mathord{\text{V₀.ω}}\left(\mathord{\text{g₀}}, \mathord{\text{D.zeroTerm}}\left(f\right)\right)$.

$$
\begin{gathered}
\forall\, f, \\
\mathord{\text{D.zeroTerm}}\left(\mathord{\text{V.ω}}\left(\mathord{\text{D.levi}}\left(\left(a, \mathord{\text{g₀}}\right)\right), f\right)\right) = \mathord{\text{chiAdelic}}\left(\mathord{\text{a.det}}\right)^{-1} \cdot \mathord{\text{V₀.ω}}\left(\mathord{\text{g₀}}, \mathord{\text{D.zeroTerm}}\left(f\right)\right)
\end{gathered}
$$

**Lean declaration (line 70)**

```lean
lemma zeroTerm_omega_levi f : D.zeroTerm (V.ω (D.levi (a, g₀)) f) =
  (chiAdelic a.det)⁻¹ • V₀.ω g₀ (D.zeroTerm f)
```

## `zeroTerm_omega`

> If gk = ka with a in GL_p(𝔸) and gι = ιg₀ + kc with g₀ in the adelic group of V₀, then
> ev(ω(g)f) = υ(det a)⁻¹ |det a|^{1/2} ω(g₀) ev(f) for all f.
> 
> Known result: Schrödinger and mixed models of the Weil representation; action of parabolic
> subgroups.

**Lemma**

For any parameter $a$, parameter of type $\mathord{\text{D.ActsOnFrame}}\left(g, a\right)$ $\mathord{\text{hk}}$, parameter $d$, parameter $f$, assuming $\mathord{\text{D.iCoord}} \cdot \left(\mathord{\text{g.mat}} \cdot \mathord{\text{D.iAdelic}}\right)$ equals $\mathord{\text{g₀.mat}}$ (denoted by $\mathord{\text{hi}}$) and $\mathord{\text{a.det}}$ equals $\mathord{\text{d.1}}$ (denoted by $h$), $\mathord{\text{D.zeroTerm}}\left(\mathord{\text{V.ω}}\left(g, f\right)\right)$ equals $\mathord{\text{chiAdelic}}\left(d\right)^{-1} \cdot \mathord{\text{V₀.ω}}\left(\mathord{\text{g₀}}, \mathord{\text{D.zeroTerm}}\left(f\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hi}} : \mathord{\text{D.iCoord}} \cdot \left(\mathord{\text{g.mat}} \cdot \mathord{\text{D.iAdelic}}\right) = \mathord{\text{g₀.mat}},\; a,\; \mathord{\text{hk}} : \mathord{\text{D.ActsOnFrame}}\left(g, a\right),\; d,\; h : \mathord{\text{a.det}} = \mathord{\text{d.1}},\; f, \\
\mathord{\text{D.zeroTerm}}\left(\mathord{\text{V.ω}}\left(g, f\right)\right) = \mathord{\text{chiAdelic}}\left(d\right)^{-1} \cdot \mathord{\text{V₀.ω}}\left(\mathord{\text{g₀}}, \mathord{\text{D.zeroTerm}}\left(f\right)\right)
\end{gathered}
$$

**Lean declaration (line 100)**

```lean
lemma zeroTerm_omega (hi : D.iCoord * (g.mat * D.iAdelic) = g₀.mat) {a} (hk : D.ActsOnFrame g a) d
  (h : a.det = d.1) f : D.zeroTerm (V.ω g f) = (chiAdelic d)⁻¹ • V₀.ω g₀ (D.zeroTerm f)
```

## Lean context

```lean
open Circle Complex ComplexOrder Finset G MatMul Matrix MeasureTheory WeilData Heisenberg.IsVacuum

variable {E : Type*} [Field E] [CMType E] [WeilData E] {n} [Fintype n] {s n₀ p} [Fintype n₀]
  [Fintype p] {s₀} {V : Space E n s} {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ p) {g} (g₀ :
  G E s₀) (hi : D.iCoord * (g.mat * D.iAdelic) = g₀.mat) (a : GL p (𝔸 E)) (hk : D.ActsOnFrame g a)

namespace Space.Splitting

attribute [local simp ←] coe_inv_eq_conj conjTranspose_mul mixedTerm_zero

attribute [local simp] star_eq_conjTranspose levi_mul_iAdelic levi_mul_kAdelic levi_mul_lAdelic
  radicalElt_mul_iAdelic ω_ϱ

include hi hk in
```
