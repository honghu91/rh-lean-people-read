# Mathematical notes on `PairSumNegation.lean`

Source file `src/Lib/Weil/DualPair/PairSumNegation.lean`

Declarations identified: 33.
Declarations shown in the original Lean: 9.

See the Lean context at the end for file-level parameters and notation.

> Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
> result; see Lib.Weil.DualPair.KernelDecay).
> 
> Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
> result; see Lib.Weil.DualPair.PairSplitting).
> 
> This file: Finite-place action of a dual pair on data; explicit scalars at split places. Theta
> functional is canonical, transported by isometries, multiplicative on orthogonal sums. Theta kernels
> under orthogonal sums (seesaw factorisation) and negation of the form.

## `detOn_star`

This declaration is shown in the original Lean. Expected ), found '.

**Lean declaration (line 28)**

```lean
lemma detOn_star : detOn (star ⁻¹' A) g.1 = star (detOn A g.1)⁻¹ := by
  ext <;> simp [detOn, cutGL, star_idem, ← det_conjTranspose, inv_eq_left_inv g.2]
```

## `onHom_snd_inv_mulVec`

**Lemma**

For any parameter $x$, $\mathord{\text{onHom}}\left(p\right).2^{-1}.1.1 \cdot \mathord{\text{ᵥ}}\left(x\right)$ equals $\mathord{\text{matToVec}}\left(\mathord{\text{p.2.2}}^{-1}.1.1 \cdot \mathord{\text{vecToMat}}\left(x\right) \cdot \mathord{\text{p.1.2.1.1}}\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{onHom}}\left(p\right).2^{-1}.1.1 \cdot \mathord{\text{ᵥ}}\left(x\right) = \mathord{\text{matToVec}}\left(\mathord{\text{p.2.2}}^{-1}.1.1 \cdot \mathord{\text{vecToMat}}\left(x\right) \cdot \mathord{\text{p.1.2.1.1}}\right)
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
@[simp↓] lemma onHom_snd_inv_mulVec x : (onHom p).2⁻¹.1.1 *ᵥ x =
  matToVec (p.2.2⁻¹.1.1 * vecToMat x * p.1.2.1.1)
```

## `G.onHom_atPlace`

This declaration is shown in the original Lean. Unsupported symbol ⊗.

**Lean declaration (line 34)**

```lean
@[simp] lemma G.onHom_atPlace : ((onHom p).2.atPlace w).1 =
  (p.2.2.atPlace w).1 ⊗ₖ (p.1.2⁻¹.atPlace w).1ᵀ := rfl
```

## `G.onHom_mem_supportedOn`

**Lemma**

if $\mathord{\text{p.1.2}}$ belongs to $\mathord{\text{supportedOn}}\left(n, A\right)$ and $\mathord{\text{p.2.2}}$ belongs to $\mathord{\text{supportedOn}}\left(\mathord{\text{\_}}, A\right)$, then $\mathord{\text{onHom}}\left(p\right).2$ belongs to $\mathord{\text{supportedOn}}\left(\mathord{\text{\_}}, A\right)$.

$$
\begin{gathered}
\mathord{\text{p.1.2}} \in \mathord{\text{supportedOn}}\left(n, A\right)\;\Longrightarrow \\
\mathord{\text{p.2.2}} \in \mathord{\text{supportedOn}}\left(\mathord{\text{\_}}, A\right)\;\Longrightarrow \\
\mathord{\text{onHom}}\left(p\right).2 \in \mathord{\text{supportedOn}}\left(\mathord{\text{\_}}, A\right)
\end{gathered}
$$

**Lean declaration (line 37)**

```lean
@[simp↓] lemma G.onHom_mem_supportedOn : p.1.2 ∈ supportedOn n A → p.2.2 ∈ supportedOn _ A →
  (onHom p).2 ∈ supportedOn _ A
```

## `G.onHom_atPlace_mem`

**Lemma**

if $\mathord{\text{p.1.2.atPlace}}\left(w\right)$ belongs to $\mathord{\text{Kw}}\,\ldots$ and $\mathord{\text{p.2.2.atPlace}}\left(w\right)$ belongs to $\mathord{\text{Kw}}\,\ldots$, then $\mathord{\text{onHom}}\left(p\right).2.\mathord{\text{atPlace}}\left(w\right)$ belongs to $\mathord{\text{Kw}}\,\ldots$.

$$
\begin{gathered}
\mathord{\text{p.1.2.atPlace}}\left(w\right) \in \mathord{\text{Kw}}\,\ldots\;\Longrightarrow \\
\mathord{\text{p.2.2.atPlace}}\left(w\right) \in \mathord{\text{Kw}}\,\ldots\;\Longrightarrow \\
\mathord{\text{onHom}}\left(p\right).2.\mathord{\text{atPlace}}\left(w\right) \in \mathord{\text{Kw}}\,\ldots
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
@[simp] lemma G.onHom_atPlace_mem : p.1.2.atPlace w ∈ Kw .. → p.2.2.atPlace w ∈ Kw .. →
  (onHom p).2.atPlace w ∈ Kw ..
```

## `scalarFin`

> The homomorphism sending a norm-one finite adele to the corresponding scalar matrix in the
> finite adelic unitary group of rank n.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 45)**

```lean
noncomputable def scalarFin (n : Type) [Fintype n] : unitary (𝔸f E) →* Gf E n := .codRestrict
    (.comp (GeneralLinearGroup.scalar n) toUnits) _ (by simp [star_mul_self_of_mem, U])
```

## `commute_scalarFin`

**Lemma**

For any parameter $\nu$, $\mathord{\text{Commute}}\left(\mathord{\text{scalarFin}}\left(n, \nu\right), g\right)$ holds.

$$
\begin{gathered}
\forall\, \nu, \\
\mathord{\text{Commute}}\left(\mathord{\text{scalarFin}}\left(n, \nu\right), g\right)
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
lemma commute_scalarFin {ν} : Commute (scalarFin n ν) g
```

## `G.det_of_supportedOn`

**Lemma**

For any parameter of type $\mathord{\text{A.IsConjDisjoint}}$ $\mathord{\text{hA}}$, parameter $g$, assuming $g$ belongs to $\mathord{\text{supportedOn}}\left(n, A\right)$ (denoted by $\mathord{\text{hg}}$), $\mathord{\text{detFin}}\left(s, g\right)$ equals $\mathord{\text{divStar}}\left(\mathord{\text{detOn}}\left(A, \mathord{\text{g.1}}\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hA}} : \mathord{\text{A.IsConjDisjoint}},\; g,\; \mathord{\text{hg}} : g \in \mathord{\text{supportedOn}}\left(n, A\right), \\
\mathord{\text{detFin}}\left(s, g\right) = \mathord{\text{divStar}}\left(\mathord{\text{detOn}}\left(A, \mathord{\text{g.1}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 51)**

```lean
lemma G.det_of_supportedOn (hA : A.IsConjDisjoint) {g} (hg : g ∈ supportedOn n A) : detFin s g =
  divStar (detOn A g.1)
```

## `G.mat_scalarFin`

**Lemma**

For any parameter $\nu$, $\mathord{\text{mat}}\left(\left(s := s\right), \left(1, \mathord{\text{scalarFin}}\left(n, \nu\right)\right)\right)$ equals $\left(\left(1, \mathord{\text{ν.1}}\right) : \mathord{\text{𝔸}}\left(E\right)\right) \cdot 1$.

$$
\begin{gathered}
\forall\, \nu, \\
\mathord{\text{mat}}\left(\left(s := s\right), \left(1, \mathord{\text{scalarFin}}\left(n, \nu\right)\right)\right) = \left(\left(1, \mathord{\text{ν.1}}\right) : \mathord{\text{𝔸}}\left(E\right)\right) \cdot 1
\end{gathered}
$$

**Lean declaration (line 56)**

```lean
lemma G.mat_scalarFin ν : mat (s := s) (1, scalarFin n ν) =
  ((1, ν.1) : 𝔸 E) • 1
```

## `G.onHom_scalarFin`

**Lemma**

For any parameter $\nu$, $\mathord{\text{ν'}}$, $\left(\mathord{\text{onHom}}\left(\left(\left(1, \mathord{\text{scalarFin}}\left(n, \nu\right)\right), 1, \mathord{\text{scalarFin}}\left(\mathord{\text{\_}}, \mathord{\text{ν'}}\right)\right)\right) : G\left(E, \mathord{\text{homSigns}}\left(s, s'\right)\right)\right)$ equals $\left(1, \mathord{\text{scalarFin}}\left(\mathord{\text{\_}}, \frac{\mathord{\text{ν'}}}{\nu}\right)\right)$.

$$
\begin{gathered}
\forall\, \nu, \mathord{\text{ν'}}, \\
\left(\mathord{\text{onHom}}\left(\left(\left(1, \mathord{\text{scalarFin}}\left(n, \nu\right)\right), 1, \mathord{\text{scalarFin}}\left(\mathord{\text{\_}}, \mathord{\text{ν'}}\right)\right)\right) : G\left(E, \mathord{\text{homSigns}}\left(s, s'\right)\right)\right) = \left(1, \mathord{\text{scalarFin}}\left(\mathord{\text{\_}}, \frac{\mathord{\text{ν'}}}{\nu}\right)\right)
\end{gathered}
$$

**Lean declaration (line 59)**

```lean
lemma G.onHom_scalarFin ν ν' : (onHom ((1, scalarFin n ν), 1, scalarFin _ ν') : G E (homSigns s
  s')) = (1, scalarFin _ (ν' / ν))
```

## `finMultiplier_onHom_left`

> The finite multiplier Δ_f of (g, 1), acting on Hom(S,T) by x ↦ x g⁻¹, is Δ_f(g_f⁻¹)^(n'),
> where n' is the rank of the second space.

**Lemma**

For any parameter of type $G\left(E, s\right)$ $g$, $\mathord{\text{finMultiplier}}\left(\mathord{\text{onHom}}\left(\left(s' := s'\right), \left(g, 1\right)\right).2\right)$ equals $\mathord{\text{finMultiplier}}\left(\mathord{\text{g.2}}^{-1}\right)^{\mathord{\text{card}}\left(n'\right)}$.

$$
\begin{gathered}
\forall\, g : G\left(E, s\right), \\
\mathord{\text{finMultiplier}}\left(\mathord{\text{onHom}}\left(\left(s' := s'\right), \left(g, 1\right)\right).2\right) = \mathord{\text{finMultiplier}}\left(\mathord{\text{g.2}}^{-1}\right)^{\mathord{\text{card}}\left(n'\right)}
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma finMultiplier_onHom_left {g : G E s} : finMultiplier (onHom (s' := s') (g, 1)).2 =
  finMultiplier g.2⁻¹ ^ card n'
```

## `pairWeil_eq_smul_of_projOn_eq`

**Lemma**

For any parameter $A$, assuming $\mathord{\text{projOn}}\left(\mathord{\text{\_}}, A, f\right)$ equals $f$ (denoted by $\mathord{\text{hf}}$) and $g$ belongs to $\mathord{\text{Kf}}\,\ldots \sqcap \mathord{\text{supportedOn}}\left(n, A\right)$ (denoted by $\mathord{\text{hg}}$) and $h$ belongs to $\mathord{\text{Kf}}\,\ldots \sqcap \mathord{\text{supportedOn}}\left(\mathord{\text{\_}}, A\right)$ (denoted by $\mathord{\text{hh}}$), $\mathord{\text{pairWeil}}\left(S, T, a, b, \left(g, h\right), f\right)$ equals $\left(\mathord{\text{a.1}}\left(\mathord{\text{detFin}}\left(s', h\right)\right) \cdot \mathord{\text{b.1}}\left(\mathord{\text{detFin}}\left(s, g\right)\right)^{-1}\right).1 \cdot f$.

$$
\begin{gathered}
\forall\, A,\; \mathord{\text{hf}} : \mathord{\text{projOn}}\left(\mathord{\text{\_}}, A, f\right) = f,\; \mathord{\text{hg}} : g \in \mathord{\text{Kf}}\,\ldots \sqcap \mathord{\text{supportedOn}}\left(n, A\right),\; \mathord{\text{hh}} : h \in \mathord{\text{Kf}}\,\ldots \sqcap \mathord{\text{supportedOn}}\left(\mathord{\text{\_}}, A\right), \\
\mathord{\text{pairWeil}}\left(S, T, a, b, \left(g, h\right), f\right) = \left(\mathord{\text{a.1}}\left(\mathord{\text{detFin}}\left(s', h\right)\right) \cdot \mathord{\text{b.1}}\left(\mathord{\text{detFin}}\left(s, g\right)\right)^{-1}\right).1 \cdot f
\end{gathered}
$$

**Lean declaration (line 77)**

```lean
lemma pairWeil_eq_smul_of_projOn_eq A (hf : projOn _ A f = f) (hg : g ∈ Kf .. ⊓ supportedOn n A)
  (hh : h ∈ Kf .. ⊓ supportedOn _ A) : pairWeil S T a b (g, h) f = (a.1 (detFin s' h) *
  (b.1 (detFin s g))⁻¹).1 • f
```

## `projOn_pairWeil`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 81)**

```lean
lemma projOn_pairWeil (hf : projOn _ A f = f) p (h : ∀ w ∈ A, (onHom p).2.atPlace w ∈ Kw .. := by
  aesop) : projOn _ A (pairWeil S T a b p f) = pairWeil S T a b p f := by simp_all [← ω_projOn]
```

## `pairWeil_name_on`

> For A ∩ Ā = ∅, Ψ Schwartz–Bruhat above A, and finite g, h supported on A ∪ Ā:
> ω_{a,b}(g,h)(Ψ⊗f) = χ_S(det h_A) χ_T(det g_A)⁻¹ |det g_A|^{n′/2} |det h_A|^{−n/2} ·
> Ψ(h⁻¹·g)⊗f, with n = rk S, n′ = rk T, and χ_S, χ_T given by `AutChar.spaceChar`.

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 89)**

```lean
lemma pairWeil_name_on (hg : g ∈ supportedOn n A) (hh : h ∈ supportedOn n' A) f : pairWeil S T a b
  (g, h) (name _ A Ψ f) = ((a.spaceChar (card n)).1 (detOn A h.1) / (b.spaceChar (card n')).1
  (detOn A g.1) * √(ideleAbs (detOn A g.1)) ^ card n' / √(ideleAbs (detOn A h.1)) ^ card n : ℂ) •
  name _ A (Ψ <| matToVec <| h⁻¹.1.1 * vecToMat · * g.1.1) f := by
  rw [pairWeil_apply, onHom_fin, ω_name_on, smul_smul, eq_div_of_mul_eq'
    (by aesop : detOn A _ * detOn A g.1 ^ card n' = detOn A h.1 ^ card n)] <;>
    simp [det_of_supportedOn hA, AutChar.spaceChar, AutChar.baseChange_apply_coe_toFun, *]
  congr 1; simp [chiAdelic, mul_pow, field, ← Complex.inv_eq_conj]
```

## `pairWeil_name_of_mem`

> Let A ∩ Ā = ∅, Ψ be Schwartz–Bruhat above A, and g, h adelic with finite parts g_f, h_f
> integral at all finite places (in K₀). Then ω_{a,b}(g,h)(Ψ ⊗ f) = Ψ′ ⊗ ω_{a,b}(g,h)f, with
> Ψ′(x) = Ψ(h_f⁻¹xg_f).

**Lemma**

For any parameter $f$, assuming $\mathord{\text{g.2}}$ belongs to $\mathord{\text{Kf}}\,\ldots$ (denoted by $\mathord{\text{hg}}$) and $\mathord{\text{h.2}}$ belongs to $\mathord{\text{Kf}}\,\ldots$ (denoted by $\mathord{\text{hh}}$), $\mathord{\text{pairWeil}}\left(S, T, a, b, \left(g, h\right), \mathord{\text{name}}\left(\mathord{\text{\_}}, A, \Psi, f\right)\right)$ equals $\mathord{\text{name}}\left(\mathord{\text{\_}}, A, \left(\Psi \mathbin{<\!|} \mathord{\text{matToVec}} \mathbin{<\!|} \mathord{\text{h.2}}^{-1}.1.1 \cdot \mathord{\text{vecToMat}}\left(\mathord{\cdot}\right) \cdot \mathord{\text{g.2.1.1}}\right), \mathord{\text{pairWeil}}\left(S, T, a, b, \left(g, h\right), f\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hg}} : \mathord{\text{g.2}} \in \mathord{\text{Kf}}\,\ldots,\; \mathord{\text{hh}} : \mathord{\text{h.2}} \in \mathord{\text{Kf}}\,\ldots,\; f, \\
\mathord{\text{pairWeil}}\left(S, T, a, b, \left(g, h\right), \mathord{\text{name}}\left(\mathord{\text{\_}}, A, \Psi, f\right)\right) = \mathord{\text{name}}\left(\mathord{\text{\_}}, A, \left(\Psi \mathbin{<\!|} \mathord{\text{matToVec}} \mathbin{<\!|} \mathord{\text{h.2}}^{-1}.1.1 \cdot \mathord{\text{vecToMat}}\left(\mathord{\cdot}\right) \cdot \mathord{\text{g.2.1.1}}\right), \mathord{\text{pairWeil}}\left(S, T, a, b, \left(g, h\right), f\right)\right)
\end{gathered}
$$

**Lean declaration (line 101)**

```lean
lemma pairWeil_name_of_mem (hg : g.2 ∈ Kf ..) (hh : h.2 ∈ Kf ..) f : pairWeil S T a b (g, h)
    (name _ A Ψ f) = name _ A (Ψ <| matToVec <| h.2⁻¹.1.1 * vecToMat · * g.2.1.1) (pairWeil S T a b
  (g, h) f)
```

## `Std.exists_theta_omega_map`

> Let φ be a vacuum-preserving change of coordinates with twist σ, and let g send every x with
> φx rational for V₁ to a rational vector of V. Then some c of modulus one has θ_V(c ω(g) f^φ)
> = σ(θ_{V₁}(f)) for all f.

**Lemma**

For any parameter $V$, $g$, assuming an instance of $\mathord{\text{RingHomInvPair}}\left(\sigma, \sigma\right)$ is available and For any parameter $x$, if $\mathord{\text{D.φ}}\left(x\right)$ belongs to $\mathord{\text{Space.ratVectors}}\left(\mathord{\text{V₁}}\right)$, then $g \cdot x$ belongs to $\mathord{\text{Space.ratVectors}}\left(V\right)$ (denoted by $\mathord{\text{hΓ}}$), There exists parameter $c$ such that $\left\lVert c \right\rVert$ equals $1$ and (For any parameter $f$, $\mathord{\text{V₁.θ}}\left(f\right)$ equals $c \cdot \sigma\left(\mathord{\text{V.θ}}\left(\mathord{\text{V.ω}}\left(g, \mathord{\text{D.map}}\left(f\right)\right)\right)\right)$).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{RingHomInvPair}}\left(\sigma, \sigma\right)\right],\; V, g,\; \mathord{\text{hΓ}} : \forall\, x,\quad \mathord{\text{D.φ}}\left(x\right) \in \mathord{\text{Space.ratVectors}}\left(\mathord{\text{V₁}}\right) \Longrightarrow g \cdot x \in \mathord{\text{Space.ratVectors}}\left(V\right), \\
\exists\, c,\quad \left\lVert c \right\rVert = 1 \land \left(\forall\, f,\quad \mathord{\text{V₁.θ}}\left(f\right) = c \cdot \sigma\left(\mathord{\text{V.θ}}\left(\mathord{\text{V.ω}}\left(g, \mathord{\text{D.map}}\left(f\right)\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 115)**

```lean
lemma Std.exists_theta_omega_map [RingHomInvPair σ σ] V g (hΓ : ∀ x, D.φ x ∈ Space.ratVectors V₁ →
  g • x ∈ Space.ratVectors V) : ∃ c, ‖c‖ = 1 ∧ ∀ f, V₁.θ f = c * σ (V.θ (V.ω g (D.map f)))
```

## `Space.exists_mapsTo_ratVectors`

> For two spaces V, W with the same signs, some element g of the adelic unitary group G
> carries the rational vectors of V (in standard adelic coordinates) into those of W.

**Lemma**

There exists parameter of type $G\left(E, s\right)$ $g$ such that For any parameter $\gamma$, if $\gamma$ belongs to $\mathord{\text{V.ratVectors}}$, then $g \cdot \gamma$ belongs to $\mathord{\text{W.ratVectors}}$.

$$
\exists\, g : G\left(E, s\right),\quad \forall\, \gamma,\quad \gamma \in \mathord{\text{V.ratVectors}} \Longrightarrow g \cdot \gamma \in \mathord{\text{W.ratVectors}}
$$

**Lean declaration (line 129)**

```lean
lemma Space.exists_mapsTo_ratVectors : ∃ g : G E s, ∀ γ ∈ V.ratVectors, g • γ ∈ W.ratVectors
```

## `Space.theta_vacElem_eq_prod_lineTheta`

> If g carries the rational points of the sum of lines with signs s into those of V, then
> θ_V(ω(g)ϱ(x)vac) = ∏_i θ_i(ϱ(x_i)vac) for all adelic x, θ_i the chosen theta functional of
> the line of sign s_i.

**Lemma**

For any parameter $g$, parameter $x$, assuming For any parameter $\gamma$, if $\gamma$ belongs to $\mathord{\text{signedSpace}}\left(E, s\right).\mathord{\text{ratVectors}}$, then $g \cdot \gamma$ belongs to $\mathord{\text{V.ratVectors}}$ (denoted by $h$), $\mathord{\text{V.θ}}\left(\mathord{\text{V.ω}}\left(g, \mathord{\text{V.ϱ}}\left(x, \mathord{\text{V.vacElem}}\right)\right)\right)$ equals $\prod_{i} \mathord{\text{lineTheta}}\left(s\left(i\right), x\left(i\right)\right)$.

$$
\begin{gathered}
\forall\, g,\; h : \forall\, \gamma,\quad \gamma \in \mathord{\text{signedSpace}}\left(E, s\right).\mathord{\text{ratVectors}} \Longrightarrow g \cdot \gamma \in \mathord{\text{V.ratVectors}},\; x, \\
\mathord{\text{V.θ}}\left(\mathord{\text{V.ω}}\left(g, \mathord{\text{V.ϱ}}\left(x, \mathord{\text{V.vacElem}}\right)\right)\right) = \prod_{i} \mathord{\text{lineTheta}}\left(s\left(i\right), x\left(i\right)\right)
\end{gathered}
$$

**Lean declaration (line 136)**

```lean
lemma Space.theta_vacElem_eq_prod_lineTheta {g} (h : ∀ γ ∈ (signedSpace E s).ratVectors, g • γ ∈
  V.ratVectors) x : V.θ (V.ω g (V.ϱ x V.vacElem)) = ∏ i, lineTheta (s i) (x i)
```

## `Space.vacElem_apply_eq_prod_lineTheta`

**Lemma**

For any parameter $x$, assuming For any parameter $y$, $\mathord{\text{V.vecAtPoint}}\left(y\right)$ equals $\mathord{\text{signedSpace}}\left(E, s\right).\mathord{\text{vecAtPoint}}\left(y\right)$ (denoted by $h$), $\mathord{\text{V.vacElem}}\left(x\right)$ equals $\prod_{i} \mathord{\text{lineTheta}}\left(s\left(i\right), x\left(i\right)\right)$.

$$
\begin{gathered}
\forall\, h : \forall\, y,\quad \mathord{\text{V.vecAtPoint}}\left(y\right) = \mathord{\text{signedSpace}}\left(E, s\right).\mathord{\text{vecAtPoint}}\left(y\right),\; x, \\
\mathord{\text{V.vacElem}}\left(x\right) = \prod_{i} \mathord{\text{lineTheta}}\left(s\left(i\right), x\left(i\right)\right)
\end{gathered}
$$

**Lean declaration (line 144)**

```lean
lemma Space.vacElem_apply_eq_prod_lineTheta (h : ∀ y, V.vecAtPoint y =
  (signedSpace E s).vecAtPoint y) x : V.vacElem x = ∏ i,
  lineTheta (s i) (x i)
```

## `Space.theta_boxProd`

> Suppose the coordinates of V split into two parts with signs s₁, s₂ and the point of V is
> block diagonal with blocks the points of V₁, V₂. Then θ of the product of f₁ and f₂ is
> θ(f₁)θ(f₂).

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 151)**

```lean
lemma Space.theta_boxProd {e : n₁ ⊕ n₂ ≃ n} (hs : s ∘ e = s₁ ⊕ᵥ s₂) {V₁ V₂} (h : V.x.1.submatrix e
  e = fromBlocks V₁.x 0 0 V₂.x) f₁ f₂ : V.θ (V.boxProd hs f₁ f₂) = θ V₁ f₁ * θ V₂ f₂ := by
  obtain ⟨⟨g, a⟩, ⟨k, b⟩, _⟩ := V₁.exists_mapsTo_ratVectors, V₂.exists_mapsTo_ratVectors, id hs
  congrm($((V₁.ext_of_vacElem g fun _ ↦ V₂.ext_of_vacElem k fun _ ↦ ?_ :
    .postcomp _ V.θ ∘L boxProd _ = .smulRight V₁.θ _)) _ _); simp [-θ_apply]
  rw [theta_vacElem_eq_prod_lineTheta a, theta_vacElem_eq_prod_lineTheta b, ← omega_boxProd (g :=
    blockEmb hs (g, k)), boxProd_rho, boxProd_vacElem, theta_vacElem_eq_prod_lineTheta] <;> simp_all
    [mem_ratVectors_iff, reindex_equiv e, signedSpace, entrywise]
```

## `Space.mem_ratVectors_hom`

**Lemma**

For any parameter $x$, $x$ belongs to $\mathord{\text{S.hom}}\left(T\right).\mathord{\text{ratVectors}}$ if and only if $\mathord{\text{T.x.1}} \cdot \mathord{\text{vecToMat}}\left(x\right) \cdot \mathord{\text{S.x}}^{-1}.1$ belongs to $\mathord{\text{ratMatrices}}\,\ldots$.

$$
\begin{gathered}
\forall\, x, \\
x \in \mathord{\text{S.hom}}\left(T\right).\mathord{\text{ratVectors}} \iff \mathord{\text{T.x.1}} \cdot \mathord{\text{vecToMat}}\left(x\right) \cdot \mathord{\text{S.x}}^{-1}.1 \in \mathord{\text{ratMatrices}}\,\ldots
\end{gathered}
$$

**Lean declaration (line 172)**

```lean
lemma Space.mem_ratVectors_hom {x} : x ∈ (S.hom T).ratVectors ↔
  T.x.1 * vecToMat x * S.x⁻¹.1 ∈ ratMatrices ..
```

## `homSigns_sum_target`

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 182)**

```lean
lemma homSigns_sum_target (hs : s ∘ e = s₁ ⊕ᵥ s₂ := by exact signs_comp_refl) :
  homSigns s' s ∘ (sumProdDistrib ..).symm.trans
  (e.prodCongr (.refl _)) = homSigns s' s₁ ⊕ᵥ homSigns s' s₂ := by aesop
```

## `homSigns_sum_source`

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 187)**

```lean
lemma homSigns_sum_source : homSigns (s₁ ⊕ᵥ s₂) s' ∘ (prodSumDistrib ..).symm =
  homSigns s₁ s' ⊕ᵥ homSigns s₂ s' := by simp
```

## `normNegOne_inv`

**Lemma**

$\mathord{\text{normNegOne}}^{-1}.1.1$ equals $-\mathord{\text{star}}\left(\left(\mathord{\text{normNegOne.1.1}} : \mathord{\text{𝔸f}}\left(E\right)\right)\right)$.

$$
\mathord{\text{normNegOne}}^{-1}.1.1 = -\mathord{\text{star}}\left(\left(\mathord{\text{normNegOne.1.1}} : \mathord{\text{𝔸f}}\left(E\right)\right)\right)
$$

**Lean declaration (line 190)**

```lean
lemma normNegOne_inv : normNegOne⁻¹.1.1 = -star (normNegOne.1.1 : 𝔸f E)
```

## `negSource`

> The negation change of coordinates from Hom(S⁻,T) to Hom(S,T): x ↦ (1, c⁻¹)x, c the chosen
> element of Ô of norm −1; it conjugates β.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 194)**

```lean
noncomputable def negSource : Std E conj (homSigns s s') (homSigns (-s) s') := by
  use .mk' (.smul (normNegOneIdele E)⁻¹) ?_, .refl _, .mk' (.smul (normNegOne (E := E))⁻¹)
    (by simp) <;> simp [adelicSum, dotProduct, ↓Heisenberg.conj_β, neg_add_eq_sub, Units.smul_def,
    intVectors, mem_Ô, isUnit_Ô.1, Subring.smul_def, normNegOneIdele, mul_left_comm, realHeis,
    stdLattice, signMatrix, normNegOne_inv, mul_comm normNegOne.1.1, mul_assoc]
```

## `weilMultiplier_neg`

**Lemma**

For any parameter $t$, parameter of type $G\left(E, t\right)$ $\mathord{\text{g₁}}$, if $s$ equals $-t$ and $\mathord{\text{g.mat}}$ equals $\mathord{\text{g₁.mat}}$, then $\mathord{\text{conj}}\left(\mathord{\text{weilMultiplier}}\left(\mathord{\text{g₁}}\right)\right)$ equals $\mathord{\text{upsilonU1.1}}\left(\mathord{\text{g₁.det}}\right) \cdot \mathord{\text{weilMultiplier}}\left(g\right)$.

$$
\begin{gathered}
\forall\, t,\; \mathord{\text{g₁}} : G\left(E, t\right), \\
s = -t\;\Longrightarrow \\
\mathord{\text{g.mat}} = \mathord{\text{g₁.mat}}\;\Longrightarrow \\
\mathord{\text{conj}}\left(\mathord{\text{weilMultiplier}}\left(\mathord{\text{g₁}}\right)\right) = \mathord{\text{upsilonU1.1}}\left(\mathord{\text{g₁.det}}\right) \cdot \mathord{\text{weilMultiplier}}\left(g\right)
\end{gathered}
$$

**Lean declaration (line 200)**

```lean
lemma weilMultiplier_neg {t} {g₁ : G E t} : s = -t → g.mat = g₁.mat → conj (weilMultiplier g₁) =
  upsilonU1.1 g₁.det * weilMultiplier g
```

## `G.det_neg`

**Lemma**

$\mathord{\text{g.neg.det}}$ equals $\mathord{\text{g.det}}$.

$$
\mathord{\text{g.neg.det}} = \mathord{\text{g.det}}
$$

**Lean declaration (line 206)**

```lean
@[simp] lemma G.det_neg : g.neg.det = g.det
```

## `pairWeil_negSource`

> The negation map from data on Hom(S,T) to data on Hom(S⁻,T) carries ω_{a,b}(g,h) to ω_{a⁻¹υ^n,
> b⁻¹υ^(n')}(g.neg,h), with n, n' the ranks of S, T.

**Lemma**

For any parameter $h$, $f$, $\mathord{\text{pairWeil}}\left(\mathord{\text{S.neg}}, T, a^{-1} \cdot \mathord{\text{upsilonU1}}^{\mathord{\text{card}}\left(n\right)}, b^{-1} \cdot \mathord{\text{upsilonU1}}^{\mathord{\text{card}}\left(n'\right)}, \left(\mathord{\text{g.neg}}, h\right), \mathord{\text{negSource.map}}\left(f\right)\right)$ equals $\mathord{\text{negSource.map}}\left(\mathord{\text{pairWeil}}\left(S, T, a, b, \left(g, h\right), f\right)\right)$.

$$
\begin{gathered}
\forall\, h, f, \\
\mathord{\text{pairWeil}}\left(\mathord{\text{S.neg}}, T, a^{-1} \cdot \mathord{\text{upsilonU1}}^{\mathord{\text{card}}\left(n\right)}, b^{-1} \cdot \mathord{\text{upsilonU1}}^{\mathord{\text{card}}\left(n'\right)}, \left(\mathord{\text{g.neg}}, h\right), \mathord{\text{negSource.map}}\left(f\right)\right) = \mathord{\text{negSource.map}}\left(\mathord{\text{pairWeil}}\left(S, T, a, b, \left(g, h\right), f\right)\right)
\end{gathered}
$$

**Lean declaration (line 210)**

```lean
lemma pairWeil_negSource h f : pairWeil S.neg T (a⁻¹ * upsilonU1 ^ card n) (b⁻¹ * upsilonU1 ^ card
  n') (g.neg, h) (negSource.map f) = negSource.map (pairWeil S T a b (g, h) f)
```

## `exists_theta_negSource`

> There is a complex number c of modulus one such that, for every datum f on Hom(S,T), θ on
> Hom(S⁻,T) of c times the negation of f is the complex conjugate of θ(f).

**Lemma**

There exists complex number $c$ such that $\left\lVert c \right\rVert$ equals $1$ and (For any parameter $f$, $\mathord{\text{S.neg.hom}}\left(T\right).\theta\left(c \cdot \mathord{\text{negSource.map}}\left(f\right)\right)$ equals $\mathord{\text{conj}}\left(\mathord{\text{S.hom}}\left(T\right).\theta\left(f\right)\right)$).

$$
\exists\, c\in \mathbb{C},\quad \left\lVert c \right\rVert = 1 \land \left(\forall\, f,\quad \mathord{\text{S.neg.hom}}\left(T\right).\theta\left(c \cdot \mathord{\text{negSource.map}}\left(f\right)\right) = \mathord{\text{conj}}\left(\mathord{\text{S.hom}}\left(T\right).\theta\left(f\right)\right)\right)
$$

**Lean declaration (line 219)**

```lean
lemma exists_theta_negSource : ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ f, (S.neg.hom T).θ (c • negSource.map f) =
    conj ((S.hom T).θ f)
```

## `theta_boxProd_target`

> If the point of V is, along the splitting e of coordinates, the block diagonal sum of those
> of V₁ and V₂, then θ(f ⊠ f') on Hom(T,V) equals θ(f)θ(f') for data f, f' on Hom(T,V₁),
> Hom(T,V₂).

**Lemma**

For any parameter $f$, $f'$, assuming $\mathord{\text{V.x.1.submatrix}}\left(e, e\right)$ equals $\mathord{\text{fromBlocks}}\left(\mathord{\text{V₁.x}}, 0, 0, \mathord{\text{V₂.x}}\right)$ (denoted by $h$), $\mathord{\text{T.hom}}\left(V\right).\theta\left(\mathord{\text{boxProd}}\left(\mathord{\text{homSigns\_sum\_target}}\left(\mathord{\text{hs}}\right), f, f'\right)\right)$ equals $\mathord{\text{T.hom}}\left(\mathord{\text{V₁}}\right).\theta\left(f\right) \cdot \mathord{\text{T.hom}}\left(\mathord{\text{V₂}}\right).\theta\left(f'\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{V.x.1.submatrix}}\left(e, e\right) = \mathord{\text{fromBlocks}}\left(\mathord{\text{V₁.x}}, 0, 0, \mathord{\text{V₂.x}}\right),\; f, f', \\
\mathord{\text{T.hom}}\left(V\right).\theta\left(\mathord{\text{boxProd}}\left(\mathord{\text{homSigns\_sum\_target}}\left(\mathord{\text{hs}}\right), f, f'\right)\right) = \mathord{\text{T.hom}}\left(\mathord{\text{V₁}}\right).\theta\left(f\right) \cdot \mathord{\text{T.hom}}\left(\mathord{\text{V₂}}\right).\theta\left(f'\right)
\end{gathered}
$$

**Lean declaration (line 226)**

```lean
lemma theta_boxProd_target (h : V.x.1.submatrix e e = fromBlocks V₁.x 0 0 V₂.x) f f' :
  (T.hom V).θ (boxProd (homSigns_sum_target hs)
  f f') = (T.hom V₁).θ f * (T.hom V₂).θ f'
```

## `theta_boxProd_source`

> For data f on Hom(V₁,T) and f' on Hom(V₂,T), the theta functional of Hom(V₁ ⊕ V₂, T) at f ⊠
> f' equals θ(f)θ(f').

**Lemma**

For any parameter $f$, $f'$, $\mathord{\text{V₁.sum}}\left(\mathord{\text{V₂}}\right).\mathord{\text{hom}}\left(T\right).\theta\left(\mathord{\text{boxProd}}\left(\mathord{\text{homSigns\_sum\_source}}, f, f'\right)\right)$ equals $\mathord{\text{V₁.hom}}\left(T\right).\theta\left(f\right) \cdot \mathord{\text{V₂.hom}}\left(T\right).\theta\left(f'\right)$.

$$
\begin{gathered}
\forall\, f, f', \\
\mathord{\text{V₁.sum}}\left(\mathord{\text{V₂}}\right).\mathord{\text{hom}}\left(T\right).\theta\left(\mathord{\text{boxProd}}\left(\mathord{\text{homSigns\_sum\_source}}, f, f'\right)\right) = \mathord{\text{V₁.hom}}\left(T\right).\theta\left(f\right) \cdot \mathord{\text{V₂.hom}}\left(T\right).\theta\left(f'\right)
\end{gathered}
$$

**Lean declaration (line 232)**

```lean
lemma theta_boxProd_source f f' : ((V₁.sum V₂).hom T).θ (boxProd homSigns_sum_source f f') =
    (V₁.hom T).θ f * (V₂.hom T).θ f'
```

## `pairWeil_boxProd_source`

> The Weil action of a pair respects a sum in the first space: on Hom(V₁ ⊕ V₂, T),
> ω_{bb',a}(diag(g₁,g₂), h)(f ⊠ f') = ω_{b,a}(g₁,h)f ⊠ ω_{b',a}(g₂,h)f' for data f on
> Hom(V₁,T) and f' on Hom(V₂,T).

**Lemma**

For any parameter $h$, $f$, $f'$, $\mathord{\text{pairWeil}}\left(\mathord{\text{V₁.sum}}\left(\mathord{\text{V₂}}\right), T, b \cdot b', a, \left(\mathord{\text{.sum}}\left(\left(\mathord{\text{g₁}}, \mathord{\text{g₂}}\right)\right), h\right), \mathord{\text{boxProd}}\left(\mathord{\text{homSigns\_sum\_source}}, f, f'\right)\right)$ equals $\mathord{\text{boxProd}}\left(\mathord{\text{homSigns\_sum\_source}}, \mathord{\text{pairWeil}}\left(\mathord{\text{V₁}}, T, b, a, \left(\mathord{\text{g₁}}, h\right), f\right), \mathord{\text{pairWeil}}\left(\mathord{\text{V₂}}, T, b', a, \left(\mathord{\text{g₂}}, h\right), f'\right)\right)$.

$$
\begin{gathered}
\forall\, h, f, f', \\
\mathord{\text{pairWeil}}\left(\mathord{\text{V₁.sum}}\left(\mathord{\text{V₂}}\right), T, b \cdot b', a, \left(\mathord{\text{.sum}}\left(\left(\mathord{\text{g₁}}, \mathord{\text{g₂}}\right)\right), h\right), \mathord{\text{boxProd}}\left(\mathord{\text{homSigns\_sum\_source}}, f, f'\right)\right) = \mathord{\text{boxProd}}\left(\mathord{\text{homSigns\_sum\_source}}, \mathord{\text{pairWeil}}\left(\mathord{\text{V₁}}, T, b, a, \left(\mathord{\text{g₁}}, h\right), f\right), \mathord{\text{pairWeil}}\left(\mathord{\text{V₂}}, T, b', a, \left(\mathord{\text{g₂}}, h\right), f'\right)\right)
\end{gathered}
$$

**Lean declaration (line 238)**

```lean
lemma pairWeil_boxProd_source h f f' : pairWeil (V₁.sum V₂) T (b * b') a (.sum (g₁, g₂),
  h) (boxProd homSigns_sum_source f f') = boxProd homSigns_sum_source (pairWeil V₁ T
  b a (g₁, h) f) (pairWeil V₂ T b' a (g₂, h) f')
```

## `pairWeil_boxProd_target`

> If g is block diagonal with blocks g₁, g₂ along the splitting e of coordinates, then on
> Hom(T,V), ω_{a,bb'}(h,g)(f ⊠ f') = ω_{a,b}(h,g₁)f ⊠ ω_{a,b'}(h,g₂)f' for data f, f' on
> Hom(T,V₁), Hom(T,V₂).

**Lemma**

For any parameter $h$, $f$, $f'$, assuming $\mathord{\text{g.mat.submatrix}}\left(e, e\right)$ equals $\mathord{\text{fromBlocks}}\left(\mathord{\text{g₁.mat}}, 0, 0, \mathord{\text{g₂.mat}}\right)$ (denoted by $H$), $\mathord{\text{pairWeil}}\left(T, V, a, b \cdot b', \left(h, g\right), \mathord{\text{boxProd}}\left(\mathord{\text{homSigns\_sum\_target}}\left(\mathord{\text{hs}}\right), f, f'\right)\right)$ equals $\mathord{\text{boxProd}}\left(\mathord{\text{homSigns\_sum\_target}}\left(\mathord{\text{hs}}\right), \mathord{\text{pairWeil}}\left(T, \mathord{\text{V₁}}, a, b, \left(h, \mathord{\text{g₁}}\right), f\right), \mathord{\text{pairWeil}}\left(T, \mathord{\text{V₂}}, a, b', \left(h, \mathord{\text{g₂}}\right), f'\right)\right)$.

$$
\begin{gathered}
\forall\, H : \mathord{\text{g.mat.submatrix}}\left(e, e\right) = \mathord{\text{fromBlocks}}\left(\mathord{\text{g₁.mat}}, 0, 0, \mathord{\text{g₂.mat}}\right),\; h, f, f', \\
\mathord{\text{pairWeil}}\left(T, V, a, b \cdot b', \left(h, g\right), \mathord{\text{boxProd}}\left(\mathord{\text{homSigns\_sum\_target}}\left(\mathord{\text{hs}}\right), f, f'\right)\right) = \mathord{\text{boxProd}}\left(\mathord{\text{homSigns\_sum\_target}}\left(\mathord{\text{hs}}\right), \mathord{\text{pairWeil}}\left(T, \mathord{\text{V₁}}, a, b, \left(h, \mathord{\text{g₁}}\right), f\right), \mathord{\text{pairWeil}}\left(T, \mathord{\text{V₂}}, a, b', \left(h, \mathord{\text{g₂}}\right), f'\right)\right)
\end{gathered}
$$

**Lean declaration (line 246)**

```lean
lemma pairWeil_boxProd_target (H : g.mat.submatrix e e = fromBlocks g₁.mat 0 0 g₂.mat) h f f' :
  pairWeil T V a (b * b') (h, g) (boxProd (homSigns_sum_target hs) f f') = boxProd
  (homSigns_sum_target hs) (pairWeil T V₁ a b (h, g₁) f) (pairWeil T V₂ a b' (h, g₂) f')
```

## Lean context

```lean
section

open Fintype G Gf Kronecker Matrix NumberField Space Unitary

section

attribute [local simp] onHom_snd mem_Kf_iff pairWeil

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n' : Type} [Fintype n] [Fintype n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {A : Set (FinPlace E)} (hA : A.IsConjDisjoint)
  {Ψ : (n' × n → 𝔸f E) → ℂ} [hΨ : IsSchwartzBruhat (E := E) (n := n' × n) A Ψ]
  {p : G (n := n) E s × G (n := n') E s'} {w : FinPlace E} (g : Gf E n)

end

variable {E : Type*} [Field E] [CMType E] {n n' : Type} [Fintype n] [Fintype n'] {s : n → ℤˣ}
  {s' : n' → ℤˣ} {A : Set (FinPlace E)} (hA : A.IsConjDisjoint) {Ψ : (n' × n → 𝔸f E) → ℂ}
  [hΨ : IsSchwartzBruhat (E := E) (n := n' × n) A Ψ] {p : G (n := n) E s × G (n := n') E s'}
  {w : FinPlace E} (g : Gf E n) [WeilData E] {S : Space E n s} {T : Space E _ s'} {a : AutChar E}
  {b : AutChar E} {g : _} {h} {f : 𝒮 (S.hom T)}

include hA

end

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n₁ n₂ : Type _} [Fintype n] [Fintype n₁]
  [Fintype n₂] {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {σ : ℂ →+* ℂ} [RingHomIsometric σ]
  (D : Std (n₁ := n₁) E σ s₁ s) {W V : Space E n s} (V₁ : Space E n₁ s₁)

attribute [local simp] Function.comp_def blockEmb diagonal Space.vecAtPoint dotProduct funext_iff
  mem_ratVectors

end

attribute [-simp] map_zero

open NumberField Matrix WeilData Space Equiv Std Fintype G ComplexConjugate Weil Int

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n n' n₁ n₂ : Type} [Fintype n] [Fintype n'] [Fintype n₁] [Fintype n₂] {s : n → ℤˣ} {s' : n' → ℤˣ}
  {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {e : n₁ ⊕ n₂ ≃ n} (hs : s ∘ e = s₁ ⊕ᵥ s₂) {S V : Space E n s}
  {V₁ : Space E n₁ s₁} {V₂ : Space E n₂ s₂} {T : Space E n' s'} (a b b' : AutChar E) {g : G E s}
  {g₁ : G E s₁} {g₂ : G E s₂}

omit [WeilData E] in

attribute [local simp] funext_iff pairSign pairWeil mat_inv stdForm mem_ratVectors_hom
  weilMultiplier realMultiplier U.principalMinor_compl ContinuousAddEquiv.mk' Subtype.ext_iff

attribute [local simp ←] ext_iff Complex.inv_eq_conj AddChar.map_neg_eq_inv

omit [Fintype n] [Fintype n'] [Fintype n₁] [Fintype n₂] in

omit [Fintype n'] [Fintype n₁] [Fintype n₂] in

omit [WeilData E] in

variable (S T)
```
