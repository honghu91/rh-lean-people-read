# Mathematical notes on `Letters.lean`

Source file `src/Lib/PadicHodge/WachGamma/Letters.lean`

Declarations identified: 37.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Kisin modules, with the Galois action trivial modulo the variable and the Hodge–Tate weights
> read off. This is the analogue, for the Kisin module of one Kummer chart inside A_inf, of the known
> statements on Wach modules. It is stated per unramified embedding of the coefficients, and for the
> weights it gives only upper bounds by the multiplicity of each jump. Source: L. Berger, Limites de
> représentations cristallines, Compositio Math. 140 (2004), 1473–1498, §III; N. Wach, Représentations
> p-adiques potentiellement cristallines, Bull. SMF 124 (1996), 375–400.
> 
> Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
> Lib.PadicHodge.WachKisin.PeriodMatrixFrame).
> 
> This file: Functoriality of Kisin modules, projectors to embeddings, pole orders of invariant
> forms.

## `Hom.wittMap_smul`

**Lemma**

For any parameter $x$, $\mathord{\text{F.wittMap}}\left(m \cdot x\right)$ equals $m \cdot \mathord{\text{F.wittMap}}\left(x\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{F.wittMap}}\left(m \cdot x\right) = m \cdot \mathord{\text{F.wittMap}}\left(x\right)
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
@[simp] lemma Hom.wittMap_smul : ∀ x, F.wittMap (m • x) = m • F.wittMap x
```

## `wittMap_mem_ainfLattice`

**Lemma**

For any parameter $F$, if $x$ belongs to $\mathord{\text{L.ainfLattice}}$, then $\mathord{\text{L.wittMap}}\left(L', F, x\right)$ belongs to $\mathord{\text{L'.ainfLattice}}$.

$$
\begin{gathered}
\forall\, F, \\
x \in \mathord{\text{L.ainfLattice}}\;\Longrightarrow \\
\mathord{\text{L.wittMap}}\left(L', F, x\right) \in \mathord{\text{L'.ainfLattice}}
\end{gathered}
$$

**Lean declaration (line 33)**

```lean
lemma wittMap_mem_ainfLattice F : x ∈ L.ainfLattice → L.wittMap L' F x ∈ L'.ainfLattice
```

## `Hom.comp_wittMap_mem_forms`

**Lemma**

For any parameter $\mu$, if $\mu$ belongs to $\mathord{\text{L'.forms}}$, then $\mu \circ \mathord{\text{ₗ}}\left(\mathord{\text{F.wittMap}}\right)$ belongs to $\mathord{\text{L.forms}}$.

$$
\begin{gathered}
\forall\, \mu, \\
\mu \in \mathord{\text{L'.forms}}\;\Longrightarrow \\
\mu \circ \mathord{\text{ₗ}}\left(\mathord{\text{F.wittMap}}\right) \in \mathord{\text{L.forms}}
\end{gathered}
$$

**Lean declaration (line 36)**

```lean
lemma Hom.comp_wittMap_mem_forms {μ} : μ ∈ L'.forms →
  μ ∘ₗ F.wittMap ∈ L.forms
```

## `Hom.map_mem_kisinAinf`

**Lemma**

if $x$ belongs to $\mathord{\text{L.kisinAinf}}$, then $\mathord{\text{F.wittMap}}\left(x\right)$ belongs to $\mathord{\text{L'.kisinAinf}}$.

$$
\begin{gathered}
x \in \mathord{\text{L.kisinAinf}}\;\Longrightarrow \\
\mathord{\text{F.wittMap}}\left(x\right) \in \mathord{\text{L'.kisinAinf}}
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
lemma Hom.map_mem_kisinAinf : x ∈ L.kisinAinf → F.wittMap x ∈ L'.kisinAinf
```

## `Hom.wittMap_mem_frobKisinAinf`

**Lemma**

if $x$ belongs to $\mathord{\text{L.frobKisinAinf}}\left(l\right)$, then $\mathord{\text{F.wittMap}}\left(x\right)$ belongs to $\mathord{\text{L'.frobKisinAinf}}\left(l\right)$.

$$
\begin{gathered}
x \in \mathord{\text{L.frobKisinAinf}}\left(l\right)\;\Longrightarrow \\
\mathord{\text{F.wittMap}}\left(x\right) \in \mathord{\text{L'.frobKisinAinf}}\left(l\right)
\end{gathered}
$$

**Lean declaration (line 43)**

```lean
lemma Hom.wittMap_mem_frobKisinAinf : x ∈ L.frobKisinAinf l → F.wittMap x ∈ L'.frobKisinAinf l
```

## `letterOp_pow_mk`

**Lemma**

For any parameter $n$, $a$, $t$, $\left(\mathord{\text{L.letterOp}}\left(i\right)^{n}\right)\left(\mathord{\text{no\_index}}\left(\mathord{\text{.mk}}\left(a, t\right)\right)\right)$ equals $\mathord{\text{k.letterTeich}}\left(i^{-1}\right)^{n} \cdot \mathord{\text{.mk}}\left(a, \mathord{\text{O.ζ.1}}^{n} \cdot t\right)$.

$$
\begin{gathered}
\forall\, n, a, t, \\
\left(\mathord{\text{L.letterOp}}\left(i\right)^{n}\right)\left(\mathord{\text{no\_index}}\left(\mathord{\text{.mk}}\left(a, t\right)\right)\right) = \mathord{\text{k.letterTeich}}\left(i^{-1}\right)^{n} \cdot \mathord{\text{.mk}}\left(a, \mathord{\text{O.ζ.1}}^{n} \cdot t\right)
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
@[simp] lemma letterOp_pow_mk n a t : (L.letterOp i ^ n) (no_index (.mk a t)) =
  k.letterTeich i⁻¹ ^ n • .mk a
  (O.ζ.1 ^ n • t)
```

## `mem_letterPart_iff_mulZeta`

**Lemma**

$x$ belongs to $\mathord{\text{letterPart}}\left(i\right)$ if and only if $\mathord{\text{L.mulZeta.wittMap}}\left(x\right)$ equals $\mathord{\text{k.letterTeich}}\left(i\right) \cdot x$.

$$
x \in \mathord{\text{letterPart}}\left(i\right) \iff \mathord{\text{L.mulZeta.wittMap}}\left(x\right) = \mathord{\text{k.letterTeich}}\left(i\right) \cdot x
$$

**Lean declaration (line 50)**

```lean
lemma mem_letterPart_iff_mulZeta : x ∈ letterPart i ↔ L.mulZeta.wittMap x = k.letterTeich i • x
```

## `S_smul`

**Lemma**

For any parameter of type $\mathord{\text{k.S}}$ $s$, $s \cdot x$ equals $\mathord{\text{s.1}} \cdot x$.

$$
\begin{gathered}
\forall\, s : \mathord{\text{k.S}}, \\
s \cdot x = \mathord{\text{s.1}} \cdot x
\end{gathered}
$$

**Lean declaration (line 53)**

```lean
lemma S_smul (s : k.S) : s • x = s.1 • x
```

## `Hom.wittMap_letterProj`

**Lemma**

For any parameter $x$, $\mathord{\text{F.wittMap}}\left(\mathord{\text{L.letterProj}}\left(i, x\right)\right)$ equals $\mathord{\text{L'.letterProj}}\left(i, \mathord{\text{F.wittMap}}\left(x\right)\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{F.wittMap}}\left(\mathord{\text{L.letterProj}}\left(i, x\right)\right) = \mathord{\text{L'.letterProj}}\left(i, \mathord{\text{F.wittMap}}\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 55)**

```lean
@[simp] lemma Hom.wittMap_letterProj : ∀ x, F.wittMap (L.letterProj i x) =
  L'.letterProj i (F.wittMap x)
```

## `smul_letterProj`

**Lemma**

For any parameter of type $\mathord{\text{FrobGroup}}\left(\Gamma\right)$ $m$, assuming $m \cdot \mathord{\text{k.letterTeich}}\left(i^{-1}\right).1$ equals $\mathord{\text{k.letterTeich}}\left(i'^{-1}\right)$ (denoted by $h$), For any parameter $x$, $m \cdot \mathord{\text{L.letterProj}}\left(i, x\right)$ equals $\mathord{\text{L.letterProj}}\left(i', m \cdot x\right)$.

$$
\begin{gathered}
\forall\, m : \mathord{\text{FrobGroup}}\left(\Gamma\right),\; h : m \cdot \mathord{\text{k.letterTeich}}\left(i^{-1}\right).1 = \mathord{\text{k.letterTeich}}\left(i'^{-1}\right), \\
\forall\, x, \\
m \cdot \mathord{\text{L.letterProj}}\left(i, x\right) = \mathord{\text{L.letterProj}}\left(i', m \cdot x\right)
\end{gathered}
$$

**Lean declaration (line 58)**

```lean
lemma smul_letterProj {m : FrobGroup Γ} (h : m • (k.letterTeich i⁻¹).1 = k.letterTeich i'⁻¹) :
    ∀ x, m • L.letterProj i x = L.letterProj i' (m • x)
```

## `gal_smul_letterProj`

**Lemma**

For any parameter $x$, $\mathord{\text{g.1}} \cdot \mathord{\text{L.letterProj}}\left(i, x\right)$ equals $\mathord{\text{L.letterProj}}\left(i, \mathord{\text{g.1}} \cdot x\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{g.1}} \cdot \mathord{\text{L.letterProj}}\left(i, x\right) = \mathord{\text{L.letterProj}}\left(i, \mathord{\text{g.1}} \cdot x\right)
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
lemma gal_smul_letterProj : ∀ x, g.1 • L.letterProj i x = L.letterProj i (g.1 • x)
```

## `phi_pow_smul_letterTeich`

**Lemma**

$\varphi^{l} \cdot \mathord{\text{letterTeich}}\left(i^{-1}\right).1$ equals $\mathord{\text{letterTeich}}\left(\left(\mathord{\text{letterFrob}}^{l}\right)\left(i\right)^{-1}\right)$.

$$
\varphi^{l} \cdot \mathord{\text{letterTeich}}\left(i^{-1}\right).1 = \mathord{\text{letterTeich}}\left(\left(\mathord{\text{letterFrob}}^{l}\right)\left(i\right)^{-1}\right)
$$

**Lean declaration (line 65)**

```lean
lemma phi_pow_smul_letterTeich : φ ^ l • (letterTeich i⁻¹).1 =
  letterTeich ((letterFrob ^ l) i)⁻¹
```

## `letterProj_mem_letterPart`

**Lemma**

$\mathord{\text{L.letterProj}}\left(i, x\right)$ belongs to $\mathord{\text{letterPart}}\left(i\right)$.

$$
\mathord{\text{L.letterProj}}\left(i, x\right) \in \mathord{\text{letterPart}}\left(i\right)
$$

**Lean declaration (line 69)**

```lean
lemma letterProj_mem_letterPart : L.letterProj i x ∈ letterPart i
```

## `mem_letterPart_iff_letterProj`

**Lemma**

$x$ belongs to $\mathord{\text{letterPart}}\left(i\right)$ if and only if $\mathord{\text{L.letterProj}}\left(i, x\right)$ equals $x$.

$$
x \in \mathord{\text{letterPart}}\left(i\right) \iff \mathord{\text{L.letterProj}}\left(i, x\right) = x
$$

**Lean declaration (line 73)**

```lean
lemma mem_letterPart_iff_letterProj : x ∈ letterPart i ↔ L.letterProj i x = x
```

## `gal_smul_mem_letterPart`

**Lemma**

$g \cdot x$ belongs to $\mathord{\text{letterPart}}\left(i\right)$ if and only if $x$ belongs to $\mathord{\text{letterPart}}\left(i\right)$.

$$
g \cdot x \in \mathord{\text{letterPart}}\left(i\right) \iff x \in \mathord{\text{letterPart}}\left(i\right)
$$

**Lean declaration (line 76)**

```lean
lemma gal_smul_mem_letterPart : g • x ∈ letterPart i ↔ x ∈ letterPart i
```

## `phi_pow_smul_mem_letterPart_iff`

**Lemma**

$\varphi^{a} \cdot x$ belongs to $\mathord{\text{letterPart}}\left(i\right)$ if and only if $x$ belongs to $\mathord{\text{letterPart}}\left(\mathord{\text{i.stepBack}}\left(a\right)\right)$.

$$
\varphi^{a} \cdot x \in \mathord{\text{letterPart}}\left(i\right) \iff x \in \mathord{\text{letterPart}}\left(\mathord{\text{i.stepBack}}\left(a\right)\right)
$$

**Lean declaration (line 80)**

```lean
lemma phi_pow_smul_mem_letterPart_iff : φ ^ a • x ∈ letterPart i ↔
  x ∈ letterPart (i.stepBack a)
```

## `frobKisinAinf_zero`

**Lemma**

$\mathord{\text{L.frobKisinAinf}}\left(0\right)$ equals $\mathord{\text{kisinAinf}}$.

$$
\mathord{\text{L.frobKisinAinf}}\left(0\right) = \mathord{\text{kisinAinf}}
$$

**Lean declaration (line 84)**

```lean
lemma frobKisinAinf_zero : L.frobKisinAinf 0 = kisinAinf
```

## `frobEUnit_pow_smul`

**Lemma**

For any parameter $n$, $\mathord{\text{k.frobEUnit}}\left(a\right)^{n} \cdot x$ equals $\mathord{\text{k.frobE}}\left(a\right).1^{n} \cdot x$.

$$
\begin{gathered}
\forall\, n, \\
\mathord{\text{k.frobEUnit}}\left(a\right)^{n} \cdot x = \mathord{\text{k.frobE}}\left(a\right).1^{n} \cdot x
\end{gathered}
$$

**Lean declaration (line 86)**

```lean
lemma frobEUnit_pow_smul n : k.frobEUnit a ^ n • x =
  (k.frobE a).1 ^ n • x
```

## `finrank_wittFq`

**Lemma**

For any parameter $f$, assuming an instance of $\mathord{\text{ThePrime}}\left(b\right)$ is available, $\mathord{\text{finrank}}\left(\mathord{\text{ℤ\_}}\left[b\right], \mathord{\text{WittFq}}\left(f\right)\right)$ equals $f$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{ThePrime}}\left(b\right)\right],\; f, \\
\mathord{\text{finrank}}\left(\mathord{\text{ℤ\_}}\left[b\right], \mathord{\text{WittFq}}\left(f\right)\right) = f
\end{gathered}
$$

**Lean declaration (line 89)**

```lean
lemma finrank_wittFq [ThePrime b] {f} : finrank ℤ_[b] (WittFq f) = f
```

## `zTauUnit_smul`

**Lemma**

$\mathord{\text{k.zTauUnit}} \cdot x$ equals $\mathord{\text{k.zTau}} \cdot x$.

$$
\mathord{\text{k.zTauUnit}} \cdot x = \mathord{\text{k.zTau}} \cdot x
$$

**Lean declaration (line 93)**

```lean
lemma zTauUnit_smul : k.zTauUnit • x = k.zTau • x
```

## `frobEUnit_smul`

**Lemma**

$\mathord{\text{k.frobEUnit}}\left(a\right) \cdot x$ equals $\mathord{\text{k.frobE}}\left(a\right).1 \cdot x$.

$$
\mathord{\text{k.frobEUnit}}\left(a\right) \cdot x = \mathord{\text{k.frobE}}\left(a\right).1 \cdot x
$$

**Lean declaration (line 95)**

```lean
@[simp] lemma frobEUnit_smul : k.frobEUnit a • x = (k.frobE a).1 • x
```

## `basisValues`

> The B_dR-linear map sending μ: W(C^♭) ⊗ L → B_dR to the vector of its values μ(1 ⊗ e_l) on a
> chosen Z_p-basis (e_l) of L.

**Definition**

define $\mathord{\text{basisValues}}$ as $\mathord{\text{.pi}}\left(l \mapsto \mathord{\text{.applyₗ'}}\left(\mathord{\text{\_}}, \mathord{\text{.mk}}\left(1, \mathord{\text{finBasis}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, l\right)\right)\right)\right)$ with values of type $\mathord{\text{L.Functional}} \mathbin{\text{→ₗ}_{\mathord{\text{BdR}}}} \mathord{\text{Fin}}\left(\mathord{\text{finrank}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{L.Carrier}}\right)\right) \to \mathord{\text{BdR}}$.

$$
\mathord{\text{basisValues}} = \mathord{\text{.pi}}\left(l \mapsto \mathord{\text{.applyₗ'}}\left(\mathord{\text{\_}}, \mathord{\text{.mk}}\left(1, \mathord{\text{finBasis}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, l\right)\right)\right)\right)
$$

**Lean declaration (line 99)**

```lean
noncomputable def basisValues : L.Functional →ₗ[BdR] Fin (finrank ℤ_[p] L.Carrier) → BdR :=
  .pi fun l ↦ .applyₗ' _ (.mk 1 (finBasis _ _ l))
```

## `ainfLattice_eq_span_basis`

**Lemma**

$\mathord{\text{L.ainfLattice}}$ equals $\mathord{\text{span}}\left(\mathord{\text{\_}}, \mathord{\text{.range}}\left(\mathord{\text{DiagTensor.mk}}\left(1\right) \circ \mathord{\text{finBasis}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{\_}}\right)\right)\right)$.

$$
\mathord{\text{L.ainfLattice}} = \mathord{\text{span}}\left(\mathord{\text{\_}}, \mathord{\text{.range}}\left(\mathord{\text{DiagTensor.mk}}\left(1\right) \circ \mathord{\text{finBasis}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{\_}}\right)\right)\right)
$$

**Lean declaration (line 102)**

```lean
lemma ainfLattice_eq_span_basis : L.ainfLattice = span _ (.range (DiagTensor.mk 1 ∘ finBasis ℤ_[p]
  _))
```

## `apply_eq_of_mem_fracSpan`

**Lemma**

For any parameter of type $\mathord{\text{L.Functional}}$ $f$, $f'$, assuming $\mathord{\text{basisValues}}\left(f\right)$ equals $\mathord{\text{basisValues}}\left(f'\right)$ (denoted by $h$), if $x$ belongs to $\mathord{\text{fracSpan}}$, then $f\left(x\right)$ equals $f'\left(x\right)$.

$$
\begin{gathered}
\forall\, f, f' : \mathord{\text{L.Functional}},\; h : \mathord{\text{basisValues}}\left(f\right) = \mathord{\text{basisValues}}\left(f'\right), \\
x \in \mathord{\text{fracSpan}}\;\Longrightarrow \\
f\left(x\right) = f'\left(x\right)
\end{gathered}
$$

**Lean declaration (line 105)**

```lean
lemma apply_eq_of_mem_fracSpan (f f' : L.Functional) (h : basisValues f = basisValues f') :
  x ∈ fracSpan → f x = f' x
```

## `inr_smul`

**Lemma**

For any parameter of type $\mathord{\text{Ainf}}$ $r$, parameter of type $\Gamma$ $g$, $\mathord{\text{inr}}\left(g\right) \cdot r$ equals $\mathord{\text{toGp}}\left(g\right) \cdot r$.

$$
\begin{gathered}
\forall\, r : \mathord{\text{Ainf}},\; g : \Gamma, \\
\mathord{\text{inr}}\left(g\right) \cdot r = \mathord{\text{toGp}}\left(g\right) \cdot r
\end{gathered}
$$

**Lean declaration (line 110)**

```lean
@[simp] lemma inr_smul {r : Ainf} (g : Γ) : inr g • r = toGp g • r
```

## `conjForm`

> The conjugate of an A_inf-linear map μ: W(C^♭) ⊗ L → B_dR by g in Γ, namely x ↦
> j(g)⁻¹·μ(gx).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 114)**

```lean
@[simps] noncomputable def conjForm (μ : L.Functional) (g : Γ) :
    L.Functional := ⟨⟨fun x ↦ (toGp g)⁻¹ • μ (inr g • x), by simp⟩, by simp [smul_distrib_smul]⟩
```

## `form_gal_smul`

**Lemma**

assuming $\mu$ belongs to $\mathord{\text{L.forms}}$ (denoted by $\mathord{\text{hμ}}$) and $x$ belongs to $\mathord{\text{fracSpan}}$ (denoted by $\mathord{\text{hx}}$), $\mu\left(g \cdot x\right)$ equals $g \cdot \mu\left(x\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hμ}} : \mu \in \mathord{\text{L.forms}},\; \mathord{\text{hx}} : x \in \mathord{\text{fracSpan}}, \\
\mu\left(g \cdot x\right) = g \cdot \mu\left(x\right)
\end{gathered}
$$

**Lean declaration (line 117)**

```lean
lemma form_gal_smul (hμ : μ ∈ L.forms) (hx : x ∈ fracSpan) : μ (g • x) =
  g • μ x
```

## `smul_mem_ainfLattice`

**Lemma**

if $x$ belongs to $\mathord{\text{ainfLattice}}$, then $m \cdot x$ belongs to $\mathord{\text{ainfLattice}}$.

$$
\begin{gathered}
x \in \mathord{\text{ainfLattice}}\;\Longrightarrow \\
m \cdot x \in \mathord{\text{ainfLattice}}
\end{gathered}
$$

**Lean declaration (line 122)**

```lean
lemma smul_mem_ainfLattice : x ∈ ainfLattice → m • x ∈ ainfLattice
```

## `smul_mem_fracSpan`

**Lemma**

if $x$ belongs to $\mathord{\text{fracSpan}}$, then $m \cdot x$ belongs to $\mathord{\text{fracSpan}}$.

$$
\begin{gathered}
x \in \mathord{\text{fracSpan}}\;\Longrightarrow \\
m \cdot x \in \mathord{\text{fracSpan}}
\end{gathered}
$$

**Lean declaration (line 125)**

```lean
lemma smul_mem_fracSpan : x ∈ fracSpan → m • x ∈ fracSpan
```

## `valueAt_frobEUnit_zpow_smul`

**Lemma**

For any parameter $x$, $\mathord{\text{valueAt}}\left(a, \mu, \mathord{\text{k.frobEUnit}}\left(b\right)^{n} \cdot x\right)$ equals $\mathord{\text{phiInvToBdR}}\left(a, \mathord{\text{k.frobE}}\left(b\right)\right)^{n} \cdot \mathord{\text{valueAt}}\left(a, \mu, x\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{valueAt}}\left(a, \mu, \mathord{\text{k.frobEUnit}}\left(b\right)^{n} \cdot x\right) = \mathord{\text{phiInvToBdR}}\left(a, \mathord{\text{k.frobE}}\left(b\right)\right)^{n} \cdot \mathord{\text{valueAt}}\left(a, \mu, x\right)
\end{gathered}
$$

**Lean declaration (line 128)**

```lean
lemma valueAt_frobEUnit_zpow_smul : ∀ x, valueAt a μ (k.frobEUnit b ^ n • x) =
  phiInvToBdR a (k.frobE b) ^ n * valueAt a μ x
```

## `mk_one_mem_ainfLattice`

**Lemma**

For any parameter $t$, $\mathord{\text{no\_index}}\left(\mathord{\text{.mk}}\left(1, t\right)\right)$ belongs to $\mathord{\text{L.ainfLattice}}$.

$$
\begin{gathered}
\forall\, t, \\
\mathord{\text{no\_index}}\left(\mathord{\text{.mk}}\left(1, t\right)\right) \in \mathord{\text{L.ainfLattice}}
\end{gathered}
$$

**Lean declaration (line 132)**

```lean
lemma mk_one_mem_ainfLattice t : no_index (.mk 1 t) ∈ L.ainfLattice
```

## `letterProj_mk_mem_ainfLattice`

**Lemma**

For any parameter $t$, $\mathord{\text{L.letterProj}}\left(i, \mathord{\text{.mk}}\left(1, t\right)\right)$ belongs to $\mathord{\text{ainfLattice}}$.

$$
\begin{gathered}
\forall\, t, \\
\mathord{\text{L.letterProj}}\left(i, \mathord{\text{.mk}}\left(1, t\right)\right) \in \mathord{\text{ainfLattice}}
\end{gathered}
$$

**Lean declaration (line 134)**

```lean
lemma letterProj_mk_mem_ainfLattice t : L.letterProj i (.mk 1 t) ∈ ainfLattice
```

## `comp_letterProj_mem_forms`

**Lemma**

assuming $\mu$ belongs to $\mathord{\text{L.forms}}$ (denoted by $h$), $\mu \circ \mathord{\text{ₗ}}\left(\mathord{\text{L.letterProj}}, i\right)$ belongs to $\mathord{\text{L.forms}}$.

$$
\begin{gathered}
\forall\, h : \mu \in \mathord{\text{L.forms}}, \\
\mu \circ \mathord{\text{ₗ}}\left(\mathord{\text{L.letterProj}}, i\right) \in \mathord{\text{L.forms}}
\end{gathered}
$$

**Lean declaration (line 137)**

```lean
lemma comp_letterProj_mem_forms (h : μ ∈ L.forms) : μ ∘ₗ L.letterProj i ∈ L.forms
```

## `valueAt_comp_wittMap`

**Lemma**

For any parameter $\mu$, $\mathord{\text{valueAt}}\left(a, \mu \circ \mathord{\text{ₗ}}\left(\mathord{\text{F.wittMap}}\right), x\right)$ equals $\mathord{\text{valueAt}}\left(a, \mu, \mathord{\text{F.wittMap}}\left(x\right)\right)$.

$$
\begin{gathered}
\forall\, \mu, \\
\mathord{\text{valueAt}}\left(a, \mu \circ \mathord{\text{ₗ}}\left(\mathord{\text{F.wittMap}}\right), x\right) = \mathord{\text{valueAt}}\left(a, \mu, \mathord{\text{F.wittMap}}\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 141)**

```lean
lemma valueAt_comp_wittMap {μ} : valueAt a (μ ∘ₗ F.wittMap) x =
  valueAt a μ (F.wittMap x)
```

## `sum_letterProj`

**Lemma**

For any parameter $x$, $\sum_{i} \mathord{\text{L.letterProj}}\left(i, x\right)$ equals $x$.

$$
\begin{gathered}
\forall\, x, \\
\sum_{i} \mathord{\text{L.letterProj}}\left(i, x\right) = x
\end{gathered}
$$

**Lean declaration (line 144)**

```lean
lemma sum_letterProj x : ∑ i, L.letterProj i x = x
```

## `exists_span_formsOfType_mod_pred`

> Let O be a domain and L potentially crystalline. The forms of type u at the letter i
> (`Lift.KummerChart.JumpLattice.formsOfType`) are spanned over Q̄_p, modulo those of type u − 1, by
> at most Σ jump_γ(u) of them, summed over the γ with γ(ζ) = θ(ω(i)).
> 
> Known result: Kisin modules: Galois action trivial modulo the variable, Hodge–Tate weights read
> off.

**Lemma**

For any parameter $i$, $u$, There exists parameter $r$ such that $r$ is less than or equal to $\mathord{\text{L.jumpMultiplicity}}\left(i, u\right)$ and (There exists parameter of type $\mathord{\text{Fin}}\left(r\right) \to \mathord{\text{L.formsOfType}}\left(i, u\right)$ $\nu$ such that For any parameter $\mu$, if $\mu$ belongs to $\mathord{\text{L.formsOfType}}\left(i, u\right)$, then There exists parameter of type $\mathord{\text{\_}} \to \mathord{\text{PadicAlgCl}}\left(p\right)$ $c$ such that $\mu - \sum_{m} c\left(m\right) \cdot \nu\left(m\right).1$ belongs to $\mathord{\text{formsOfType}}\left(i, u - 1\right)$).

$$
\begin{gathered}
\forall\, i, u, \\
\exists\, r,\quad r \le \mathord{\text{L.jumpMultiplicity}}\left(i, u\right) \land \left(\exists\, \nu : \mathord{\text{Fin}}\left(r\right) \to \mathord{\text{L.formsOfType}}\left(i, u\right),\quad \forall\, \mu,\quad \mu \in \mathord{\text{L.formsOfType}}\left(i, u\right) \Longrightarrow \left(\exists\, c : \mathord{\text{\_}} \to \mathord{\text{PadicAlgCl}}\left(p\right),\quad \mu - \sum_{m} c\left(m\right) \cdot \nu\left(m\right).1 \in \mathord{\text{formsOfType}}\left(i, u - 1\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 157)**

```lean
lemma exists_span_formsOfType_mod_pred i u : ∃ r ≤ L.jumpMultiplicity i u, ∃ ν : Fin r →
  L.formsOfType i u, ∀ μ ∈ L.formsOfType i u, ∃ c :
  _ → PadicAlgCl p, μ - ∑ m, c m • (ν m).1 ∈ formsOfType i (u - 1)
```

## `formsOfType_subset_pred_of_notMem`

> If n is not in the set U_i of allowed jumps, every invariant form with pole order at most n
> on the part of L at the letter i has pole order at most n − 1 there.

**Lemma**

assuming $n$ does not belong to $\mathord{\text{L.U}}\left(i\right)$ (denoted by $h$), $\mathord{\text{L.formsOfType}}\left(i, n\right)$ is contained in $\mathord{\text{L.formsOfType}}\left(i, n - 1\right)$.

$$
\begin{gathered}
\forall\, h : n \notin \mathord{\text{L.U}}\left(i\right), \\
\mathord{\text{L.formsOfType}}\left(i, n\right) \subseteq \mathord{\text{L.formsOfType}}\left(i, n - 1\right)
\end{gathered}
$$

**Lean declaration (line 185)**

```lean
lemma formsOfType_subset_pred_of_notMem (h : n ∉ L.U i) :
  L.formsOfType i n ⊆ L.formsOfType i (n - 1)
```

## Lean context

```lean
open Finset Algebra Module Set Submodule WittVector Lift.FrobGroup

variable {p} [ThePrime p] [Γ : GroupOverGp p] {k : Lift.KummerChart Γ} {O} {L L' :
  Lift.KummerChart.JumpLattice O} {l a b : ℕ} {i i' : Lift.KummerChart.Letter} {n : ℤ} {x :
  L.Ambient} (g : k.galMonoid) (F : L.Hom L') (m : Lift.FrobGroup Γ) {μ : L.Functional}

namespace Lift.KummerChart.JumpLattice

attribute [-instance] NormedAlgebra.toAlgebra NormedSpace.toModule

attribute [-simp] Algebra.toRingHom_ofId map_one pow_eq_one_iff smul_right_inj

attribute [local simp] frobGroup_smul_smul Nat.cast_smul_eq_nsmul invOf_smul_eq_iff smul_pow
```
