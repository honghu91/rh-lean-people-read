# Mathematical notes on `GlobalToLocal.lean`

Source file `src/New/Filling/GlobalToLocal.lean`

Declarations identified: 24.
Declarations shown in the original Lean: 9.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: dictionaries between two encodings of the same objects.
> 
> Set-up for this proof: general results applied to the objects of this proof.
> 
> Part of: Phase sums are sharply dominated by local Bessel kernels (see New.Filling.Moments).
> 
> This file: Dictionary between global data and the places in T; phase sums as local integrals.

## `IsIntegralOff`

> The element x of the finite adelic unitary group and its inverse have entries integral at
> every place outside T.

**Definition of the proposition**

For any parameter of type $\mathord{\text{S.GFin}}$ $x$, $\mathord{\text{x.1}}$ belongs to $\mathord{\text{intGL}}\left(\mathord{\text{\_}}, \mathord{\text{integralOff}}\left(T\right)\right)$.

$$
\begin{gathered}
\forall\, x : \mathord{\text{S.GFin}}, \\
\mathord{\text{x.1}} \in \mathord{\text{intGL}}\left(\mathord{\text{\_}}, \mathord{\text{integralOff}}\left(T\right)\right)
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
abbrev IsIntegralOff (x : S.GFin) := x.1 ∈ intGL _ (integralOff T)
```

## `cosetAmplitude`

> The sum of the amplitudes of uγu'⁻¹ over rational u, u' in 𝖴 with uγu'⁻¹ a term over (c, s,
> c') and h_c⁻¹uh_c integral off T.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 32)**

```lean
noncomputable def cosetAmplitude [Side] c s c' γ := ∑' x : besselU .. × besselU ..,
  ite (S.IsIntegralOff T (S.termPosition c c x.1.1) ∧
  x.1.1 * γ * x.2.1⁻¹ ∈ S.termsOver c s c') (S.amplitude c c' (x.1.1 * γ * x.2.1⁻¹)) 0
```

## `toPlaces`

> The homomorphism from the finite adelic unitary group (lattice basis) to the unitary group
> over the product of the completions at T, taking components at T.

**Definition**

define $\mathord{\text{toPlaces}}$ as $\mathord{\text{U.map}}\left(\mathord{\text{evalPlaces}}\left(T\right), \left(\mathord{\text{star\_evalPlaces}}\left(T, \mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.symm}}\right), \mathord{\text{S.map\_splitGram\_latMiddle}}\left(\mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{toPlaces}} = \mathord{\text{U.map}}\left(\mathord{\text{evalPlaces}}\left(T\right), \left(\mathord{\text{star\_evalPlaces}}\left(T, \mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.symm}}\right), \mathord{\text{S.map\_splitGram\_latMiddle}}\left(\mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 41)**

```lean
noncomputable def toPlaces :=
  U.map (evalPlaces T) (star_evalPlaces T · |>.symm) (S.map_splitGram_latMiddle _)
```

## `IsFillingLevel`

> F is a standard level on ∏_{w∈T} E_w (3ϱ+6 further hyperbolic pairs, orthonormal part of
> size |κ| − 6ϱ − 13) with modulus g, and P has the character `Filling.charOnPlaces`.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 46)**

```lean
class IsFillingLevel [P : IntegralPlace (LocProd T)] (F : Level (Fin (𝔰.k - (6 * 𝔰.ϱ + 13)))
  (S.latMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)) : Prop extends P.IsStdLevel F where
  psi_eq : P.ψ = S.charOnPlaces T
  g_eq : F.g = S.gIdele.map (evalPlaces T)
```

## `eventually_mem_integralOff`

> A finite adele is integral off T for all sufficiently large finite sets T of finite places.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 52)**

```lean
lemma eventually_mem_integralOff (a : 𝔸f E) : ∀ᶠ T in .atTop, a ∈ integralOff T :=
  Filter.eventually_atTop.2 ⟨a.2.toFinset, by simp [integralOff, compl_subset_comm]; tauto⟩
```

## `eventually_isIntegralOff`

> A point of the finite adelic unitary group is, with its inverse, integral off T for all
> sufficiently large finite sets T of finite places.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 57)**

```lean
lemma eventually_isIntegralOff : ∀ᶠ T in .atTop,
  S.IsIntegralOff T x := by simp [mem_intGL, eventually_mem_integralOff]
```

## `exists_places_integralOff`

> For finite T₀ ⊂ E^×, there are arbitrarily large finite conjugation-stable sets T of finite
> places off which all t^{±1} (t ∈ T₀), 1/g, 1/N, and the lattice basis matrix `Filling.latBasis`
> and its inverse are integral.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 63)**

```lean
lemma exists_places_integralOff (T₀ : Finset Eˣ) : ∃ᶠ T in .atTop, T.StarStable ∧
  (∀ t ∈ T₀, ↑t ∈ ratIntegralOff T ∧ ↑t⁻¹ ∈ ratIntegralOff T) ∧ Fact (↑S.gIdele⁻¹ ∈ integralOff T) ∧
  S.latBasis ∈ intGL _ (integralOff T) ∧ (S.N : E)⁻¹ ∈ ratIntegralOff T :=
  (Filter.frequently_atTop.2 fun T ↦ ⟨T ∪ T.image star, by simp, ⟨by aesop⟩⟩).and_eventually
  (by simp [mem_intGL, eventually_mem_integralOff, fact_iff])
```

## `ratToInf_weylElem_mul`

**Lemma**

For any parameter $\sigma$, $p$, parameter $v$, $\mathord{\text{S.ratToInf}}\left(\mathord{\text{weylElem}}\left(\mathord{\text{𝔰.ϱ}}, p\right) \cdot \sigma, v\right)$ equals $\mathord{\text{weylElem}}\left(\mathord{\text{𝔰.ϱ}}, i \mapsto \mathord{\text{unitOrOne}}\left(\mathord{\text{S.frameScaleSq}}\left(v, i\right) \cdot \Phi\left(v, p\left(i\right)\right)\right)\right) \cdot \mathord{\text{S.ratToInf}}\left(\sigma, v\right)$.

$$
\begin{gathered}
\forall\, \sigma, p,\; v, \\
\mathord{\text{S.ratToInf}}\left(\mathord{\text{weylElem}}\left(\mathord{\text{𝔰.ϱ}}, p\right) \cdot \sigma, v\right) = \mathord{\text{weylElem}}\left(\mathord{\text{𝔰.ϱ}}, i \mapsto \mathord{\text{unitOrOne}}\left(\mathord{\text{S.frameScaleSq}}\left(v, i\right) \cdot \Phi\left(v, p\left(i\right)\right)\right)\right) \cdot \mathord{\text{S.ratToInf}}\left(\sigma, v\right)
\end{gathered}
$$

**Lean declaration (line 71)**

```lean
lemma ratToInf_weylElem_mul {σ p} v : S.ratToInf (weylElem 𝔰.ϱ p * σ) v = weylElem 𝔰.ϱ (fun i ↦
  unitOrOne (S.frameScaleSq v i * Φ v (p i))) * S.ratToInf σ v
```

## `exists_toPlaces_eq`

> Every element y of the unitary group over the completions at T is the projection of a finite
> adelic element x integral off T, with x in 𝖴 if y is, and in 𝖧 if y is.

**Lemma**

For any parameter $y$, There exists parameter $x$ such that $\mathord{\text{S.toPlaces}}\left(T, x\right)$ equals $y$ and ($\mathord{\text{S.IsIntegralOff}}\left(T, x\right)$ holds and ((if $y$ belongs to $\mathord{\text{besselU}}$, then $x$ belongs to $\mathord{\text{besselU}}$) and (if $y$ belongs to $\mathord{\text{besselH}}$, then $x$ belongs to $\mathord{\text{besselH}}$))).

$$
\begin{gathered}
\forall\, y, \\
\exists\, x,\quad \mathord{\text{S.toPlaces}}\left(T, x\right) = y \land \mathord{\text{S.IsIntegralOff}}\left(T, x\right) \land \left(y \in \mathord{\text{besselU}} \Longrightarrow x \in \mathord{\text{besselU}}\right) \land \left(y \in \mathord{\text{besselH}} \Longrightarrow x \in \mathord{\text{besselH}}\right)
\end{gathered}
$$

**Lean declaration (line 78)**

```lean
lemma exists_toPlaces_eq y : ∃ x, S.toPlaces T x = y ∧ S.IsIntegralOff T x ∧
  (y ∈ besselU → x ∈ besselU) ∧ (y ∈ besselH →
  x ∈ besselH)
```

## `mem_unitaryLevel_iff`

**Lemma**

For any parameter $u$, assuming $\uparrow u^{-1}$ belongs to $\mathord{\text{integralOff}}\left(T\right)$ (denoted by $h$), $x$ belongs to $\mathord{\text{unitaryLevel}}\left(\mathord{\text{Ô}}\left(E\right), u, \mathord{\text{\_}}\right)$ if and only if ($\mathord{\text{S.IsIntegralOff}}\left(T, x\right)$ holds and $\mathord{\text{S.toPlaces}}\left(T, x\right)$ belongs to $\mathord{\text{unitaryLevel}}\left(O, \mathord{\text{u.map}}\left(\mathord{\text{evalPlaces}}\left(T\right)\right), \mathord{\text{\_}}\right)$).

$$
\begin{gathered}
\forall\, u,\; h : \uparrow u^{-1} \in \mathord{\text{integralOff}}\left(T\right), \\
x \in \mathord{\text{unitaryLevel}}\left(\mathord{\text{Ô}}\left(E\right), u, \mathord{\text{\_}}\right) \iff \mathord{\text{S.IsIntegralOff}}\left(T, x\right) \land \mathord{\text{S.toPlaces}}\left(T, x\right) \in \mathord{\text{unitaryLevel}}\left(O, \mathord{\text{u.map}}\left(\mathord{\text{evalPlaces}}\left(T\right)\right), \mathord{\text{\_}}\right)
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
lemma mem_unitaryLevel_iff {u} (h : ↑u⁻¹ ∈ integralOff T) : x ∈ unitaryLevel (Ô E) u _ ↔
  S.IsIntegralOff T x ∧ S.toPlaces T x ∈ unitaryLevel O (u.map (evalPlaces T)) _
```

## `mem_latStabilizer_iff`

**Lemma**

$x$ belongs to $\mathord{\text{S.latStabilizer}}$ if and only if ($\mathord{\text{S.IsIntegralOff}}\left(T, x\right)$ holds and $\mathord{\text{S.toPlaces}}\left(T, x\right)$ belongs to $\mathord{\text{unitaryLevel}}\left(O, 1, \mathord{\text{\_}}\right)$).

$$
x \in \mathord{\text{S.latStabilizer}} \iff \mathord{\text{S.IsIntegralOff}}\left(T, x\right) \land \mathord{\text{S.toPlaces}}\left(T, x\right) \in \mathord{\text{unitaryLevel}}\left(O, 1, \mathord{\text{\_}}\right)
$$

**Lean declaration (line 96)**

```lean
lemma mem_latStabilizer_iff : x ∈ S.latStabilizer ↔ S.IsIntegralOff T x ∧ S.toPlaces T x ∈
  unitaryLevel O 1 _
```

## `exists_isFillingLevel`

> For every conjugation-stable finite set T of finite places of E, the product ∏_{w∈T} E_w
> carries the structure of a finite place with character `Filling.charOnPlaces` and a standard level
> of modulus g, as in `Filling.IsFillingLevel`.

**Lemma**

For any parameter of type $\mathord{\text{Finset}}\left(\mathord{\text{\_}}\right)$ $T$, assuming an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available and an instance of $\mathord{\text{T.StarStable}}$ is available, There exists parameter of type $\mathord{\text{IntegralPlace}}\left(\mathord{\text{LocProd}}\left(T\right)\right)$ $\mathord{\text{\_}}$ such that There exists parameter $F$ such that $\mathord{\text{S.IsFillingLevel}}\left(T, F\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{WeilData}}\left(E\right)\right],\; T : \mathord{\text{Finset}}\left(\mathord{\text{\_}}\right),\; \left[\mathord{\text{T.StarStable}}\right], \\
\exists\, \mathord{\text{\_}} : \mathord{\text{IntegralPlace}}\left(\mathord{\text{LocProd}}\left(T\right)\right),\quad \exists\, F,\quad \mathord{\text{S.IsFillingLevel}}\left(T, F\right)
\end{gathered}
$$

**Lean declaration (line 102)**

```lean
lemma exists_isFillingLevel [WeilData E]
    (T : Finset _) [T.StarStable] : ∃ _ : IntegralPlace (LocProd T), ∃ F,
  S.IsFillingLevel T F
```

## `termPosition_floorGroup_spec`

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 159)**

```lean
lemma termPosition_floorGroup_spec {σ} (u :
  σ ∈ GT 𝔰.ϱ) c c' : let L := S.termPosition c c' σ; let φ := algebraMap E (𝔸f E)
    let ω j := σ.1.1 (𝔰.indexX₀ j) 𝔰.z
    let t := S.frameProducts σ 𝔰.top 𝔰.top; L ∈ GT 𝔰.ϱ ∧ orbitPoint 𝔰.top L⁻¹ = tailVector S.piBar
      (φ t) (c.out⁻¹.1.1 *ᵥ φ ∘ ω) ∧ S.N * star ω ⬝ᵥ ω = t * star t - S.N ^ 2 ∧ ∀ p,
      S.termPosition c c' (weylElem 𝔰.ϱ p * σ) = weylElem 𝔰.ϱ (Units.map φ ∘ p) * L := by
  have := floorGroup_apply u; simp [Sum.forall] at this
  refine ⟨by simp [mem_floorGroup, Sum.forall, this], ?_, ?_, ?_⟩
  · simp [orbitPoint, tailVector, ← mulVec_mulVec, -mulVec_single, -besselLatticeBasis]
    congr; simp [funext_iff, Sum.forall, splitGram, middleGram, mulVec, ← piBar_mul_star,
      ← mul_assoc, ← star_mul, this]
  · have := congr(diag $(σ.2) 𝔰.z)
    simp_all [middleGram, splitGram]; grind
  simp [Subtype.ext_iff, ← mul_assoc, Units.ext_iff, Sum.forall, weylElem, weylOn]
  bound
```

## `exists_hasSum_cosetAmplitude`

> Suppose all terms over (c,s,c') have nonzero leading minors and the block `Filling.termsOfLink`
> Λ is nonzero. Then s lifts to K, Λ = link(w₁σ) with σ fixing all e_a, e*_a, t = h(z,σz) ≠ 0,
> |t|_v > N at every infinite place v, and the block is ∑_p lim_T `Filling.cosetAmplitude`(w_pσ).

**Lemma**

For any parameter of type $\mathord{\text{Side}}$ $\pi$, parameter $c$, $s$, $c'$, $\Lambda$, assuming an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available and an instance of $\mathord{\text{S.IsAdmissible}}$ is available and $\mathord{\text{S.amplitudeSum}}\left(\mathord{\text{S.termsOfLink}}\left(\Lambda\right), c, s, c'\right)$ does not equal $0$ (denoted by $h$) and For any parameter $\gamma$, if $\gamma$ belongs to $\mathord{\text{S.termsOver}}\left(c, s, c'\right)$, then For any parameter $l$, $\mathord{\text{leadingMinor}}\left(\mathord{\text{S.frameProducts}}\left(\gamma\right), l\right)$ does not equal $0$ (denoted by $\mathord{\text{hs}}$), There exists parameter of type $\mathord{\text{Eˣ}}$ $t$, parameter of type $\mathord{\text{S.G}}\left(E\right)$ $\sigma$ such that There exists parameter $k$ such that ($\sigma$ belongs to $\mathord{\text{GT}}\left(\mathord{\text{𝔰.ϱ}}\right)$ and ($\mathord{\text{S.frameProducts}}\left(\sigma, \mathord{\text{𝔰.top}}, \mathord{\text{𝔰.top}}\right)$ equals $t$ and ((For any parameter $v$, $\mathord{\text{S.N}}^{2}$ is less than $\left\lVert \Phi\left(v, \mathord{\text{t.1}}\right) \right\rVert^{2}$) and ($\mathord{\text{S.reduction}}\left(k\right)$ equals $s$ and $\Lambda$ equals $\mathord{\text{link}}\left(\mathord{\text{weylElem}}\left(\mathord{\text{𝔰.ϱ}}, 1\right) \cdot \sigma\right)$)))) and (There exists parameter $L$ such that $\mathord{\text{HasSum}}\left(L, \mathord{\text{S.amplitudeSum}}\left(\mathord{\text{S.termsOfLink}}\left(\Lambda\right), c, s, c'\right)\right)$ holds and (For any parameter of type $\mathord{\text{Fin}}\left(\mathord{\text{𝔰.ϱ}}\right) \to \mathord{\text{\_}}$ $p$, $\mathord{\text{Filter.Tendsto}}\left(T \mapsto \mathord{\text{S.cosetAmplitude}}\left(T, c, s, c', \mathord{\text{weylElem}}\left(\mathord{\text{𝔰.ϱ}}, \mathord{\text{padTuple}}\left(p, t\right)\right) \cdot \sigma\right), \mathord{\text{.atTop}}, \mathord{\text{nhds}}\left(L\left(p\right)\right)\right)$ holds)).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{WeilData}}\left(E\right)\right],\; \left[\mathord{\text{S.IsAdmissible}}\right],\; \pi : \mathord{\text{Side}},\; c, s, c', \Lambda,\; h : \mathord{\text{S.amplitudeSum}}\left(\mathord{\text{S.termsOfLink}}\left(\Lambda\right), c, s, c'\right) \ne 0,\; \mathord{\text{hs}} : \forall\, \gamma,\quad \gamma \in \mathord{\text{S.termsOver}}\left(c, s, c'\right) \Longrightarrow \left(\forall\, l,\quad \mathord{\text{leadingMinor}}\left(\mathord{\text{S.frameProducts}}\left(\gamma\right), l\right) \ne 0\right), \\
\exists\, t : \mathord{\text{Eˣ}},\;\sigma : \mathord{\text{S.G}}\left(E\right),\quad \exists\, k,\quad \left(\sigma \in \mathord{\text{GT}}\left(\mathord{\text{𝔰.ϱ}}\right) \land \mathord{\text{S.frameProducts}}\left(\sigma, \mathord{\text{𝔰.top}}, \mathord{\text{𝔰.top}}\right) = t \land \left(\forall\, v,\quad \mathord{\text{S.N}}^{2} < \left\lVert \Phi\left(v, \mathord{\text{t.1}}\right) \right\rVert^{2}\right) \land \mathord{\text{S.reduction}}\left(k\right) = s \land \Lambda = \mathord{\text{link}}\left(\mathord{\text{weylElem}}\left(\mathord{\text{𝔰.ϱ}}, 1\right) \cdot \sigma\right)\right) \land \left(\exists\, L,\quad \mathord{\text{HasSum}}\left(L, \mathord{\text{S.amplitudeSum}}\left(\mathord{\text{S.termsOfLink}}\left(\Lambda\right), c, s, c'\right)\right) \land \left(\forall\, p : \mathord{\text{Fin}}\left(\mathord{\text{𝔰.ϱ}}\right) \to \mathord{\text{\_}},\quad \mathord{\text{Filter.Tendsto}}\left(T \mapsto \mathord{\text{S.cosetAmplitude}}\left(T, c, s, c', \mathord{\text{weylElem}}\left(\mathord{\text{𝔰.ϱ}}, \mathord{\text{padTuple}}\left(p, t\right)\right) \cdot \sigma\right), \mathord{\text{.atTop}}, \mathord{\text{nhds}}\left(L\left(p\right)\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 178)**

```lean
lemma exists_hasSum_cosetAmplitude [WeilData E] [S.IsAdmissible] {π : Side} {c s c' Λ} (h :
  S.amplitudeSum (S.termsOfLink Λ) c s c' ≠ 0) (hs : ∀ γ ∈ S.termsOver c s c', ∀ l, leadingMinor
  (S.frameProducts γ) l ≠ 0) : ∃ (t : Eˣ) (σ : S.G E), ∃ k, (σ ∈ GT 𝔰.ϱ ∧ S.frameProducts σ 𝔰.top
  𝔰.top = t ∧ (∀ v, S.N ^ 2 < ‖Φ v t.1‖ ^ 2) ∧ S.reduction k = s ∧ Λ = link (weylElem 𝔰.ϱ 1 * σ)) ∧
  ∃ L, HasSum L (S.amplitudeSum (S.termsOfLink Λ) c s c') ∧ ∀ p : Fin 𝔰.ϱ → _, Filter.Tendsto
  (fun T ↦ S.cosetAmplitude T c s c' (weylElem 𝔰.ϱ (padTuple p t) * σ)) .atTop (nhds (L p))
```

## `tailVector_evalPlaces`

**Lemma**

For any parameter $t$, parameter of type $\mathord{\text{𝔰.κ}} \to \mathord{\text{\_}}$ $x$, $\mathord{\text{tailVector}}\left(\mathord{\text{S.piBar.map}}\left(\mathord{\text{evalPlaces}}\left(T\right)\right), \mathord{\text{evalPlaces}}\left(T, t\right), \mathord{\text{evalPlaces}}\left(T\right) \circ x\right)$ equals $\mathord{\text{evalPlaces}}\left(T\right) \circ \mathord{\text{tailVector}}\left(\mathord{\text{S.piBar}}, t, x\right)$.

$$
\begin{gathered}
\forall\, t,\; x : \mathord{\text{𝔰.κ}} \to \mathord{\text{\_}}, \\
\mathord{\text{tailVector}}\left(\mathord{\text{S.piBar.map}}\left(\mathord{\text{evalPlaces}}\left(T\right)\right), \mathord{\text{evalPlaces}}\left(T, t\right), \mathord{\text{evalPlaces}}\left(T\right) \circ x\right) = \mathord{\text{evalPlaces}}\left(T\right) \circ \mathord{\text{tailVector}}\left(\mathord{\text{S.piBar}}, t, x\right)
\end{gathered}
$$

**Lean declaration (line 214)**

```lean
lemma tailVector_evalPlaces t (x : 𝔰.κ → _) : tailVector (S.piBar.map (evalPlaces T)) (evalPlaces T
  t) (evalPlaces T ∘ x) = evalPlaces T ∘ tailVector S.piBar t x
```

## `_root_.IntegralPlace.md_evalPlaces_rpow_half`

**Lemma**

For any parameter of type $\mathord{\text{Eˣ}}$ $x$, assuming $\uparrow x$ belongs to $\mathord{\text{ratIntegralOff}}\left(T\right)$ and $\uparrow x^{-1}$ belongs to $\mathord{\text{ratIntegralOff}}\left(T\right)$ (denoted by $h$), $\mathord{\text{P.md}}\left(\mathord{\text{evalPlaces}}\left(T, x\right)\right)^{\left(2^{-1} : \mathbb{R}\right)}$ equals $\left(\prod_{v} \left\lVert \Phi\left(v, \mathord{\text{x.1}}\right) \right\rVert\left(\mathord{\text{ₑ}}\right)\right)^{-1}$.

$$
\begin{gathered}
\forall\, x : \mathord{\text{Eˣ}},\; h : \uparrow x \in \mathord{\text{ratIntegralOff}}\left(T\right) \land \uparrow x^{-1} \in \mathord{\text{ratIntegralOff}}\left(T\right), \\
\mathord{\text{P.md}}\left(\mathord{\text{evalPlaces}}\left(T, x\right)\right)^{\left(2^{-1} : \mathbb{R}\right)} = \left(\prod_{v} \left\lVert \Phi\left(v, \mathord{\text{x.1}}\right) \right\rVert\left(\mathord{\text{ₑ}}\right)\right)^{-1}
\end{gathered}
$$

**Lean declaration (line 222)**

```lean
lemma _root_.IntegralPlace.md_evalPlaces_rpow_half {x : Eˣ} (h : ↑x ∈ ratIntegralOff T ∧
  ↑x⁻¹ ∈ ratIntegralOff T) : P.md (evalPlaces T x) ^ (2⁻¹ : ℝ) = (∏ v, ‖Φ v x.1‖ₑ)⁻¹
```

## `IsFillingLevel.mem_principalLevel_iff`

**Lemma**

$x$ belongs to $\mathord{\text{S.principalLevel}}$ if and only if ($\mathord{\text{S.IsIntegralOff}}\left(T, x\right)$ holds and $\mathord{\text{S.toPlaces}}\left(T, x\right)$ belongs to $\mathord{\text{F.congGroup}}$).

$$
x \in \mathord{\text{S.principalLevel}} \iff \mathord{\text{S.IsIntegralOff}}\left(T, x\right) \land \mathord{\text{S.toPlaces}}\left(T, x\right) \in \mathord{\text{F.congGroup}}
$$

**Lean declaration (line 231)**

```lean
lemma IsFillingLevel.mem_principalLevel_iff : x ∈ S.principalLevel ↔ S.IsIntegralOff T x ∧
  S.toPlaces T x ∈ F.congGroup
```

## `IsFillingLevel.reduction_eq_iff`

**Lemma**

$\mathord{\text{S.reduction}}\left(k\right)$ equals $\mathord{\text{S.reduction}}\left(l\right)$ if and only if $\mathord{\text{S.toPlaces}}\left(T, k\right)^{-1} \cdot \mathord{\text{S.toPlaces}}\left(T, l\right)$ belongs to $\mathord{\text{F.congGroup}}$.

$$
\mathord{\text{S.reduction}}\left(k\right) = \mathord{\text{S.reduction}}\left(l\right) \iff \mathord{\text{S.toPlaces}}\left(T, k\right)^{-1} \cdot \mathord{\text{S.toPlaces}}\left(T, l\right) \in \mathord{\text{F.congGroup}}
$$

**Lean declaration (line 235)**

```lean
lemma IsFillingLevel.reduction_eq_iff : S.reduction k = S.reduction l ↔
  (S.toPlaces T k)⁻¹ * S.toPlaces T l ∈ F.congGroup
```

## `IsFillingLevel.psi_simpleRootSum_eq_unipotentChar`

**Lemma**

For any parameter of type $\mathord{\text{S.IsIntegralOff}}\left(T, x\right)$ $h$, $\mathord{\text{P.ψ}}\left(\mathord{\text{F.g}}^{-1} \cdot \mathord{\text{simpleRootSum}}\left(\mathord{\text{S.toPlaces}}\left(T, x\right)\right)\right)$ equals $\mathord{\text{S.unipotentChar}}\left(x\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{S.IsIntegralOff}}\left(T, x\right), \\
\mathord{\text{P.ψ}}\left(\mathord{\text{F.g}}^{-1} \cdot \mathord{\text{simpleRootSum}}\left(\mathord{\text{S.toPlaces}}\left(T, x\right)\right)\right) = \mathord{\text{S.unipotentChar}}\left(x\right)
\end{gathered}
$$

**Lean declaration (line 240)**

```lean
lemma IsFillingLevel.psi_simpleRootSum_eq_unipotentChar (h : S.IsIntegralOff T x) :
  P.ψ (F.g⁻¹ * simpleRootSum (S.toPlaces T x)) = S.unipotentChar x
```

## `IsFillingLevel.md_g`

This declaration is shown in the original Lean. Expected ), found ∞.

**Lean declaration (line 245)**

```lean
lemma IsFillingLevel.md_g : P.md F.g = (S.g ^ numInfPlaces E : ℝ≥0∞)⁻¹ ^ 2 := by
  simpa [hF.g_eq, gIdele_val, ↓rpow_inv_rpow, ← ofReal_norm] using congr($(P.md_evalPlaces_rpow_half
    ⟨((mem_Ô_iff T).1 S.gIdele_mem).2, hT.1⟩) ^ (2 : ℝ))
```

## `IsFillingLevel.g_pow_mul_unipotentMass`

**Lemma**

$\mathord{\text{S.unipOrder}} \cdot \mathord{\text{F.unipotentMass}}$ equals $1$.

$$
\mathord{\text{S.unipOrder}} \cdot \mathord{\text{F.unipotentMass}} = 1
$$

**Lean declaration (line 249)**

```lean
lemma IsFillingLevel.g_pow_mul_unipotentMass : S.unipOrder * F.unipotentMass = 1
```

## `IsFillingLevel.card_reducedImage_mul`

> Let 1/g be integral off T, and let μ be s-finite, right invariant under the T-components of
> a subgroup B, and carried by T-components of elements of B integral off T. Then |image of B
> ∩ K in Gq|·μ(K(g)) = μ(K), both groups read at T.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 258)**

```lean
lemma IsFillingLevel.card_reducedImage_mul {B μ} [SFinite μ] (a : ∀ᵐ z ∂μ, ∃ x ∈ B, S.toPlaces T x =
  z ∧ S.IsIntegralOff T x) (r : ∀ x ∈ B, μ ∗ₘ .dirac (S.toPlaces T x) = μ) : Nat.card
  (S.reducedImage B) * μ F.congGroup = μ (unitaryLevel P.R 1 (S.latMiddle _).splitGram) := by
  choose k c b using fun s : S.reducedImage B ↦ s.2
  refine .trans ?_ ((measure_iUnion (fun s t n ↦ disjoint_left.2 fun z u v ↦ n (by
    ext1; simpa [← b, hF.reduction_eq_iff] using mul_mem (inv_mem u.out) v)) fun s ↦
    measurable_mul_const (S.toPlaces T (k s)) (P.measurableSet_unitaryLevel (g := F.g))).symm.trans
    (measure_congr (a.mono fun | _, ⟨x, a, rfl, o⟩ => propext (mem_iUnion.trans ⟨fun ⟨s, n⟩ ↦
    (mul_mem_cancel_right (mem_latStabilizer_iff.1 (k s).2).2).1 (P.unitaryLevel_le_unitaryLevel_one
    n), fun n ↦ ⟨_, by simpa using (hF.reduction_eq_iff ..).1 (b ⟨_,
    ⟨x, mem_latStabilizer_iff.2 ⟨o, n⟩⟩⁻¹, inv_mem a, rfl⟩).symm⟩⟩))))
  simp_all [← (measurableEmbedding_mulRight _).map_apply, ← μ.mconv_dirac, Nat.card_eq_fintype_card]
```

## `card_reducedImage_besselS`

> The image of the Bessel subgroup in the finite level group has order |image of
> H|·`unipOrder`.

**Lemma**

$\mathord{\text{.card}}\left(\mathord{\text{S.reducedImage}}\left(\mathord{\text{besselS}}\right)\right)$ equals $\mathord{\text{.card}}\left(\mathord{\text{S.reducedImage}}\left(\mathord{\text{besselH}}\right)\right) \cdot \mathord{\text{S.unipOrder}}$.

$$
\mathord{\text{.card}}\left(\mathord{\text{S.reducedImage}}\left(\mathord{\text{besselS}}\right)\right) = \mathord{\text{.card}}\left(\mathord{\text{S.reducedImage}}\left(\mathord{\text{besselH}}\right)\right) \cdot \mathord{\text{S.unipOrder}}
$$

**Lean declaration (line 275)**

```lean
lemma card_reducedImage_besselS : .card (S.reducedImage besselS) =
  .card (S.reducedImage besselH) * S.unipOrder
```

## `IsFillingLevel.correlation_smul_eq_cosetAmplitude`

> Unfolding: let σ fix all e_a, e*_a, γ = w_pσ, h_c⁻¹γh_c' and 1/g be integral off T, k ∈ K,
> k_T⁻¹ab⁻¹ ∈ K(g). Then entry (a,b) of `Level.correlation` at (h_c⁻¹σh_c')_T⁻¹, times the
> archimedean `besselCorrelation` at γ, equals κ_ϱ(p,1)·M(K(g))·`Filling.cosetAmplitude` over (c, k̄,
> c'), cut off at T.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 302)**

```lean
lemma IsFillingLevel.correlation_smul_eq_cosetAmplitude [S.IsAdmissible] [Side] {σ p c c'} {Z :
  F.IntermediateGroup} {k : S.latStabilizer} (u : σ ∈ GT 𝔰.ϱ) (o : S.IsIntegralOff T
  (S.termPosition c c' (weylElem 𝔰.ϱ p * σ))) {a b : Z.Cosets} (e : (S.toPlaces T k)⁻¹ * a.out.1 *
  b.out.1⁻¹ ∈ F.congGroup) : let q := Units.map (ratToPlaces T) ∘ p; let γ := weylElem 𝔰.ϱ p * σ
    F.correlation Z q (S.toPlaces T (S.termPosition c c' σ))⁻¹ (a, b) • besselCorrelation volume
      (.toLp 2 <| S.besselFn ·) (S.ratToInf γ) = (F.headDensity 𝔰.ϱ q 1).toReal •
      F.groupMeasure.real F.congGroup • S.cosetAmplitude T c (S.reduction k) c' γ := by
  intro q γ
  let δ (x : besselU × besselU) := x.1.1 * γ * x.2.1⁻¹
  let B c x u y :=
    ite (S.termPosition c c u * x ∈ S.principalLevel) (S.classCutoff c (S.ratToInf u * y)) 0
  have val {c} {u : besselU} {x} (t : S.IsIntegralOff T x) (h :
    S.termPosition c c u * x ∈ S.principalLevel) : P.phase F.g (S.toPlaces T x) =
    (S.unipotentChar (S.ratToFin u.1))⁻¹ := eq_inv_of_mul_eq_one_right (by
    obtain ⟨⟨d, h⟩, j⟩ := hF.mem_principalLevel_iff.1 h, u.2.termPosition_mem_besselU c
    rw [unipotentChar_eq_of_mem_principalLevel j (ratToFin_mem_besselU.2 u.2) c.out
      (by simp [termPosition, mul_assoc]), ← hF.psi_simpleRootSum_eq_unipotentChar
      ((mul_mem_cancel_right t).1 d), ← P.phase_besselU_mul (j.map_mem_unitriangularOn _),
      P.phase_eq (one_mem _) (by simpa using h)]; simp [simpleRootSum_eq_zero_of_mem_besselH])
  have ex {c x} (t : S.IsIntegralOff T x) (h : P.phase F.g (S.toPlaces T x) ≠ 0) y : ∑' u : besselU,
    B c x u.1 y = 1 := by
    have ⟨u, hu, h⟩ := P.exists_besselU_of_phase_ne_zero h; obtain ⟨u, rfl, s, d⟩ :=
      exists_toPlaces_eq u
    obtain ⟨v, hv, d, -⟩ := exists_rat_approx_unipotentChar_eq c (d.1 hu)
    erw [← tsum_classCutoff_eq_one c ((S.ratToInf v)⁻¹ * y), tsum_subtype _ (B c x · y),
      tsum_subtype _ (S.classCutoff c <|
      S.ratToInf · * _), ← (Equiv.mulRight v⁻¹).tsum_eq]; congr with w
    simp [indicator, B, classUnip, mul_mem_cancel_right, hv, termPosition, mul_assoc, ite_and, by
      simpa [termPosition, mul_assoc] using
        mul_mem_cancel_right (y := S.termPosition c c w) (mul_mem (inv_mem d)
      (by simp [hF.mem_principalLevel_iff, IsIntegralOff, mul_mem, *] : u⁻¹ * x ∈ _))]
  let Q x := S.IsIntegralOff T (S.termPosition c c x.1) ∧ δ x ∈ S.termsOver c (S.reduction k) c'
  let h x y := ite (Q x) ((S.classCutoff c y * S.classCutoff c' ((S.ratToInf (δ x))⁻¹ * y)).toReal •
    S.besselKernel (δ x) y) 0
  let g x := (((S.toPlaces T (S.termPosition c c x.1) * ·) ⁻¹' F.congGroup) ×ˢ univ).indicator
    fun w ↦ h x (S.ratToInf x.1 * w.2)
  rw [Level.correlation, show weylElem 𝔰.ϱ q * _ = S.toPlaces T (S.termPosition c c'
    γ) by simp [γ, termPosition_floorGroup_spec u c]; ext : 3; simp [toPlaces, U.map, weylElem,
    weylOn, apply_ite (evalPlaces T), -star_algebraMap_finAdele, -Units.val_inv_eq_inv_val]; rfl,
    PiLp.smul_apply, smul_assoc, cosetAmplitude, ← tsum_const_smul'',
    tsum_congr (g := (∫ w, g · w ∂F.groupMeasure.prod volume)) fun x ↦ by
    rw [integral_indicator ((measurable_const_mul _ P.measurableSet_unitaryLevel).prod .univ),
      ← Measure.restrict_prod_eq_prod_univ, integral_fun_snd (h x <| _ * ·),
      integral_mul_left_eq_self]; split <;> simp [h, Q, amplitude, δ, Measure.real, *]]
  congr 1 with i; rw [tsum_integral_apply fun x ↦ .indicator (by unfold h; split <;> fun_prop)
    ((measurable_const_mul _ P.measurableSet_unitaryLevel).prod .univ)]
  · simp [besselCorrelation]; rw [← integral_mul_right_eq_self _ a.out.1, ← integral_prod_mul]
    congr with ⟨z, y⟩; obtain ⟨x, rfl, t, -⟩ := exists_toPlaces_eq z
    let ξ := (S.termPosition c c' γ)⁻¹ * x * k
    have s : ξ.1 ∈ _ := mul_mem (mul_mem (inv_mem o) t) (mem_latStabilizer_iff.1 k.2).1
    have C w : S.toPlaces T (S.termPosition c c w.1) * S.toPlaces T x ∈ F.congGroup ∧ Q w ↔
      S.termPosition c c w.1 * x ∈ S.principalLevel ∧ S.termPosition c' c' w.2 * ξ ∈
      S.principalLevel := and_assoc.symm.trans (.trans (and_congr_left' (by
      simp [hF.mem_principalLevel_iff, mul_mem_cancel_right t, IsIntegralOff, and_comm]))
      (and_congr_right fun ⟨l, L⟩ ↦ by
      clear * - L
      use .imp' (·⁻¹ * l * k) ?_,
        .imp' (l * k * ·⁻¹) ?_ <;> simp_all [δ, ξ, termPosition, mul_assoc]))
    have j := P.phase_mul_of_mem_unitaryLevel (y := S.toPlaces T ξ) e
    set r : ℂ := _ * _; conv_lhs at j => simp [ξ, mul_assoc]
    rw [tsum_congr (g := fun w ↦
      (B c x w.1 y * B c' ξ w.2 ((S.ratToInf γ)⁻¹ * y)).toReal • r) fun w ↦ by
      simp [h, B, δ, indicator, ← ite_and, C, ↓ite_zero_mul_ite_zero]; split_ifs with q
      simp [↓besselKernel_besselU_mul, val t q.1, val s q.2, r,
        Level.IntermediateGroup.besselVector, j, besselKernel, mul_assoc, unipotentChar,
        inv_eq_conj]; simp]
    by_cases r = 0; simp [*]
    simp_all [↓tsum_toReal_smul_of_tsum_eq_one, r, Level.IntermediateGroup.besselVector, mul_assoc]
  grw [← mul_lt_top ((amplitudeAbs_lt_top_and_cut_le univ c _).1 c').2
    (hF.groupMeasure_ne_top P.unitaryLevel_le_unitaryLevel_one).lt_top, tsum_subtype,
    ← tsum_comp_le_tsum_of_injective fun _ _ e ↦ (big_cell_unique u e).2, ← ENNReal.tsum_mul_right]
  gcongr with x; simp [enorm_indicator_eq_indicator_enorm]
  grw [lintegral_indicator_le, ← Measure.prod_restrict, lintegral_prod_le]
  simp [lintegral_mul_left_eq_self (‖h x ·‖ₑ)]
  unfold h; split_ifs with q; grw [enorm_toReal_smul_le, indicator_of_mem q.2, amplitudeAbs]; simp
```

## Lean context

```lean
open Complex Subgroup Classical ComplexOrder ENNReal Function Matrix MeasureTheory SemilocalField
  Set Valued

namespace Filling

attribute [-instance] NumberField.IsCMField.of_isAbelianGalois

attribute [-simp] Filter.eventually_atTop splitGram_eq_ite_oppositeIndex coe_units_inv
  Nat.card_eq_fintype_card Nat.cast_mul
  Sum.forall Unitary.mul_star_self_of_mem inv_mul_cancel₀ star_ofNat

variable {E} [Field E] [CMType E] {𝔰} (S : Filling E 𝔰) (T : Finset (FinPlace E))

variable {𝔰 : Shape} (S : Filling E 𝔰) (T : Finset (FinPlace E)) [T.StarStable] (x :
  S.GFin)

variable {S : Filling E 𝔰} {T : Finset (FinPlace E)} [T.StarStable] {x : S.GFin}

attribute [local simp] classBasis coe_termPosition besselLatticeBasis frameGram entrywise
  toBesselH in

variable [P : IntegralPlace (LocProd T)] {F} [hF : S.IsFillingLevel T F] [hT :
  Fact (↑S.gIdele⁻¹ ∈ integralOff T)] (k l : S.latStabilizer)

variable [WeilData E]
```
