# Mathematical notes on `HodgeExpansion.lean`

Source file `src/New/Lift/HodgeExpansion.lean`

Declarations identified: 20.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Cokernel bounds and vanishing cup products for Kisin modules (see New.Lift.LongGap).
> 
> This file: Galois operators (g-1)/zτ deepen Kisin module elements at explicit cost in p. Exponent
> lattices: Frobenius shift, standard exponents give Frobenius pullbacks, exponents add under
> pairings.

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{Module}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{L.kisinLoc}}\right)$.

$$
\mathord{\text{Module}}\left(\mathord{\text{ℤ\_}}\left[p\right], \mathord{\text{L.kisinLoc}}\right)
$$

**Lean declaration (line 19)**

```lean
instance : Module ℤ_[p] L.kisinLoc
```

## `locKisinPart`

> For an A_inf-submodule Q of W(C^♭)⊗L, the Z_p-submodule of B =
> `Lift.KummerChart.JumpLattice.kisinLoc` of the elements that lie in Q.

**Abbreviation**

define $\mathord{\text{locKisinPart}}$ as $\mathord{\text{Q.restrictScalars}}\left(\mathord{\text{ℤ\_}}\left[p\right]\right).\mathord{\text{comap}}\left(\mathord{\text{L.kisinLoc.subtype.restrictScalars}}\left(\mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{locKisinPart}} = \mathord{\text{Q.restrictScalars}}\left(\mathord{\text{ℤ\_}}\left[p\right]\right).\mathord{\text{comap}}\left(\mathord{\text{L.kisinLoc.subtype.restrictScalars}}\left(\mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 23)**

```lean
abbrev locKisinPart := (Q.restrictScalars ℤ_[p]).comap (L.kisinLoc.subtype.restrictScalars _)
```

## `invariantsMod`

> The Z_p-module of the x in W(C^♭) ⊗ L that are invariant modulo Q: gx − x lies in Q for all
> g in Γ'.

This declaration is shown in the original Lean. Unsupported term ⨅.

**Lean declaration (line 27)**

```lean
def invariantsMod := (⨅ g : k.galMonoid, (Q.restrictScalars ℤ_[p]).comap
  (toLinearMap _ _ g - 1)).copy {x | ∀ g : k.galMonoid, g • x - x ∈ Q} (by aesop)
```

## `cost_le_of_isUnramified`

**Lemma**

For any parameter of type $\mathord{\text{IsUnramified}}$ $\mathord{\text{hk}}$, if (if $\uparrow p$ divides $n$, then $n$ equals $0$), then $\mathord{\text{k.cost}}\left(a, n\right)$ is less than or equal to $3 \cdot a$.

$$
\begin{gathered}
\forall\, \mathord{\text{hk}} : \mathord{\text{IsUnramified}}, \\
\left(\uparrow p \mid n \Longrightarrow n = 0\right)\;\Longrightarrow \\
\mathord{\text{k.cost}}\left(a, n\right) \le 3 \cdot a
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma cost_le_of_isUnramified (hk : IsUnramified) : (↑p ∣ n → n = 0) →
  k.cost a n ≤ 3 * a
```

## `improvedExponent`

> The exponents hi(a, u) where lo(a, u) > 0 and min(hi(a, u), 0) elsewhere; an element of 𝒩
> with exponents lo and deep for hi has them.

**Abbreviation**

Given parameter of type $\mathbb{N} \to \mathbb{Z} \to \mathbb{Z}$ $\mathord{\text{lo}}$, $\mathord{\text{hi}}$, parameter $a$, $u$, define $\mathord{\text{improvedExponent}}\left(\mathord{\text{lo}}, \mathord{\text{hi}}, a, u\right)$ as $\mathord{\text{min}}\left(\mathord{\text{hi}}\left(a, u\right), \mathord{\text{ite}}\left(0 < \mathord{\text{lo}}\left(a, u\right), \mathord{\text{hi}}\left(a, u\right), 0\right)\right)$.

$$
\mathord{\text{improvedExponent}}\left(\mathord{\text{lo}}, \mathord{\text{hi}}, a, u\right) = \mathord{\text{min}}\left(\mathord{\text{hi}}\left(a, u\right), \mathord{\text{ite}}\left(0 < \mathord{\text{lo}}\left(a, u\right), \mathord{\text{hi}}\left(a, u\right), 0\right)\right)
$$

**Lean declaration (line 35)**

```lean
@[simp] abbrev improvedExponent (lo hi : ℕ → ℤ → ℤ) a u :=
  min (hi a u) (ite (0 < lo a u) (hi a u) 0)
```

## `mem_withExponents_of_deep`

> If x has exponents lo at the letter i (`Lift.KummerChart.JumpLattice.withExponents`) and gx − x
> has exponents hi for all g in Γ', then x has exponents hi(a, u) where lo(a, u) > 0 and min(hi(a, u),
> 0) elsewhere.

**Lemma**

For any parameter $\mathord{\text{lo}}$, $\mathord{\text{hi}}$, assuming $x$ belongs to $\mathord{\text{withExponents}}\left(i, \mathord{\text{lo}}\right)$ (denoted by $\mathord{\text{hx}}$) and $x$ belongs to $\mathord{\text{invariantsMod}}\left(\mathord{\text{withExponents}}\left(i, \mathord{\text{hi}}\right)\right)$ (denoted by $H$), $x$ belongs to $\mathord{\text{withExponents}}\left(i, \mathord{\text{improvedExponent}}\left(\mathord{\text{lo}}, \mathord{\text{hi}}\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{lo}}, \mathord{\text{hi}},\; \mathord{\text{hx}} : x \in \mathord{\text{withExponents}}\left(i, \mathord{\text{lo}}\right),\; H : x \in \mathord{\text{invariantsMod}}\left(\mathord{\text{withExponents}}\left(i, \mathord{\text{hi}}\right)\right), \\
x \in \mathord{\text{withExponents}}\left(i, \mathord{\text{improvedExponent}}\left(\mathord{\text{lo}}, \mathord{\text{hi}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 41)**

```lean
lemma mem_withExponents_of_deep {lo hi} (hx : x ∈ withExponents i lo) (H :
  x ∈ invariantsMod (withExponents i hi)) : x ∈ withExponents i (improvedExponent lo hi)
```

## `galMonoid_smul_localFieldOf`

**Lemma**

For any parameter of type $\mathord{\text{localFieldOf}}\left(\mathord{\text{k.Γ'}}\right)$ $c$, For any parameter of type $\mathord{\text{k.galMonoid}}$ $g$, $g \cdot \left(c : \mathord{\text{BdR}}\right)$ equals $c$.

$$
\begin{gathered}
\forall\, c : \mathord{\text{localFieldOf}}\left(\mathord{\text{k.Γ'}}\right), \\
\forall\, g : \mathord{\text{k.galMonoid}}, \\
g \cdot \left(c : \mathord{\text{BdR}}\right) = c
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
lemma galMonoid_smul_localFieldOf (c : localFieldOf k.Γ') : ∀ g : k.galMonoid, g • (c : BdR) = c
```

## `exists_reaches_depth_succ`

> For all a, n there are t_1, …, t_m in Γ' and υ in A_inf such that, for x in 𝒩 and forms μ,
> if μ(φ^{−a}x) is in K' modulo t^n, then μφ^{−a} of p^c x + υΣ(t_l − 1)x/(zτ) is in K' modulo
> t^{n+1}, c = v_p(n) + d + 3a.

**Lemma**

For any parameter $a$, $n$, There exists parameter $m$ such that There exists parameter of type $\mathord{\text{Fin}}\left(m\right) \to \mathord{\text{galMonoid}}$ $t$ such that There exists parameter of type $\mathord{\text{Ainf}}$ $\mathord{\text{υ}}$ such that For any parameter $x$, if $x$ belongs to $\mathord{\text{kisinLoc}}$, then For any parameter $\mu$, if $\mu$ belongs to $\mathord{\text{L.forms}}$ and (There exists parameter of type $\mathord{\text{localFieldOf}}\left(\mathord{\text{Γ'}}\right)$ $c$ such that $\mathord{\text{valueAt}}\left(a, \mu, x\right) - c$ belongs to $\mathord{\text{hodgeFil}}\left(n\right)$), then There exists parameter of type $\mathord{\text{localFieldOf}}\left(\mathord{\text{Γ'}}\right)$ $c$ such that $\mathord{\text{valueAt}}\left(a, \mu, p^{\mathord{\text{cost}}\left(a, n\right)} \cdot x + \sum_{l} \mathord{\text{υ}} \cdot \mathord{\text{zTauUnit}}^{-1} \cdot \left(t\left(l\right) \cdot x - x\right)\right) - c$ belongs to $\mathord{\text{hodgeFil}}\left(n + 1\right)$.

$$
\begin{gathered}
\forall\, a, n, \\
\exists\, m,\quad \exists\, t : \mathord{\text{Fin}}\left(m\right) \to \mathord{\text{galMonoid}},\quad \exists\, \mathord{\text{υ}} : \mathord{\text{Ainf}},\quad \forall\, x,\quad x \in \mathord{\text{kisinLoc}} \Longrightarrow \left(\forall\, \mu,\quad \mu \in \mathord{\text{L.forms}} \Longrightarrow \left(\exists\, c : \mathord{\text{localFieldOf}}\left(\mathord{\text{Γ'}}\right),\quad \mathord{\text{valueAt}}\left(a, \mu, x\right) - c \in \mathord{\text{hodgeFil}}\left(n\right)\right) \Longrightarrow \left(\exists\, c : \mathord{\text{localFieldOf}}\left(\mathord{\text{Γ'}}\right),\quad \mathord{\text{valueAt}}\left(a, \mu, p^{\mathord{\text{cost}}\left(a, n\right)} \cdot x + \sum_{l} \mathord{\text{υ}} \cdot \mathord{\text{zTauUnit}}^{-1} \cdot \left(t\left(l\right) \cdot x - x\right)\right) - c \in \mathord{\text{hodgeFil}}\left(n + 1\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
lemma exists_reaches_depth_succ a n : ∃ m, ∃ t : Fin m → galMonoid, ∃ υ : Ainf, ∀ x ∈ kisinLoc,
  ∀ μ ∈ L.forms, (∃ c : localFieldOf Γ', valueAt a μ x - c ∈ hodgeFil n) → ∃ c : localFieldOf Γ',
  valueAt a μ (p ^ cost a n • x + ∑ l, υ • zTauUnit⁻¹ • (t l • x - x)) - c ∈ hodgeFil (n + 1)
```

## `wittPairing`

> For an O-bilinear map b: A × L → C of lattices, its W(C^♭)-bilinear extension (W(C^♭)⊗A) ×
> (W(C^♭)⊗L) → W(C^♭)⊗C, tensor products over Z_p.

**Abbreviation**

define $\mathord{\text{wittPairing}}$ as $\mathord{\text{DiagTensor.pair}}\left(\mathord{\text{b.restrictScalars₁₂}}\,\ldots\right)$ with values of type $\mathord{\text{A.Ambient}} \mathbin{\text{→ₗ}_{\mathord{\text{WittCFlat}}}} \mathord{\text{L.Ambient}} \mathbin{\text{→ₗ}_{\mathord{\text{WittCFlat}}}} \mathord{\text{C.Ambient}}$.

$$
\mathord{\text{wittPairing}} = \mathord{\text{DiagTensor.pair}}\left(\mathord{\text{b.restrictScalars₁₂}}\,\ldots\right)
$$

**Lean declaration (line 82)**

```lean
abbrev wittPairing : A.Ambient →ₗ[WittCFlat] L.Ambient →ₗ[WittCFlat] C.Ambient :=
  DiagTensor.pair (b.restrictScalars₁₂ ..)
```

## `wittPairing_letterProj_left`

**Lemma**

For any parameter $x$, $y$, $\mathord{\text{wittPairing}}\left(b, \mathord{\text{A.letterProj}}\left(i, y\right), x\right)$ equals $\mathord{\text{C.letterProj}}\left(i, \mathord{\text{wittPairing}}\left(b, y, x\right)\right)$.

$$
\begin{gathered}
\forall\, x, y, \\
\mathord{\text{wittPairing}}\left(b, \mathord{\text{A.letterProj}}\left(i, y\right), x\right) = \mathord{\text{C.letterProj}}\left(i, \mathord{\text{wittPairing}}\left(b, y, x\right)\right)
\end{gathered}
$$

**Lean declaration (line 87)**

```lean
lemma wittPairing_letterProj_left : ∀ x y, wittPairing b (A.letterProj i y) x = C.letterProj i
  (wittPairing b y x)
```

## `wittPairing_mem_saturateBy`

**Lemma**

For any parameter $T$, $s$, $t$, parameter of type $\mathord{\text{Submodule}}\left(\mathord{\text{Ainf}}, \mathord{\text{\_}}\right)$ $Q$, if $y$ belongs to $\mathord{\text{saturateBy}}\left(T, s\right)$ and $x$ belongs to $\mathord{\text{saturateBy}}\left(T, t\right)$ and (For any parameter $y$, $x$, if $y$ belongs to $s$ and $x$ belongs to $t$, then $\mathord{\text{wittPairing}}\left(b, y, x\right)$ belongs to $Q$), then $\mathord{\text{wittPairing}}\left(b, y, x\right)$ belongs to $\mathord{\text{saturateBy}}\left(T, Q\right)$.

$$
\begin{gathered}
\forall\, T, s, t,\; Q : \mathord{\text{Submodule}}\left(\mathord{\text{Ainf}}, \mathord{\text{\_}}\right), \\
y \in \mathord{\text{saturateBy}}\left(T, s\right)\;\Longrightarrow \\
x \in \mathord{\text{saturateBy}}\left(T, t\right)\;\Longrightarrow \\
\left(\forall\, y, x,\quad y \in s \Longrightarrow x \in t \Longrightarrow \mathord{\text{wittPairing}}\left(b, y, x\right) \in Q\right)\;\Longrightarrow \\
\mathord{\text{wittPairing}}\left(b, y, x\right) \in \mathord{\text{saturateBy}}\left(T, Q\right)
\end{gathered}
$$

**Lean declaration (line 90)**

```lean
lemma wittPairing_mem_saturateBy {T s t} {Q : Submodule Ainf _} : y ∈ saturateBy T s →
  x ∈ saturateBy T t → (∀ {y x}, y ∈ s → x ∈ t → wittPairing b y x ∈ Q) → wittPairing b y x ∈
  saturateBy T Q
```

## `frobExponent`

> The family of exponents c shifted by l levels: the value at (a, u) is n for a < l and c(a −
> l, u) for a ≥ l.

This declaration is shown in the original Lean. Unsupported symbol in.

**Lean declaration (line 96)**

```lean
@[simp] abbrev frobExponent l (n : ℤ) (c : ℕ → ℤ → ℤ) a u := ite (a < l) n (c (a - l) u)

seal Finset.univ Finset.sum Finset.prod in
```

## `mem_hodgeFil_of_hodge_basis`

> For x in Frac(A_inf) ⊗ L: μ(x) ∈ tⁿB_dR^+ provided D(μ)ν(x) ∈ tⁿB_dR^+ for all κ, all ν of type
> κ at i, and all Γ'-equivariant B_dR-linear maps D on functionals with D(μ') ∈ t^{m+κ}B_dR^+ whenever
> μ'(1 ⊗ L) ⊂ t^mB_dR^+.

**Lemma**

assuming $x$ belongs to $\mathord{\text{fracSpan}}$ (denoted by $\mathord{\text{hx}}$) and For any parameter $\kappa$, For any parameter $\nu$, if $\nu$ belongs to $\mathord{\text{L.formsOfType}}\left(i, \kappa\right)$, then For any parameter of type $\mathord{\text{L.Functional}} \mathbin{\text{→ₗ}_{\mathord{\text{BdR}}}} \mathord{\text{\_}}$ $D$, if (For any parameter $\mu$, $n$, if (For any parameter $t$, $\mu\left(\mathord{\text{.mk}}\left(1, t\right)\right)$ belongs to $\mathord{\text{hodgeFil}}\left(n\right)$), then $D\left(\mu\right)$ belongs to $\mathord{\text{hodgeFil}}\left(n + \kappa\right)$) and (For any parameter $\mu$, $\mathord{\text{μ'}}$, parameter of type $\mathord{\text{k.Γ'}}$ $g$, if (For any parameter $t$, $\mathord{\text{μ'}}\left(\mathord{\text{.mk}}\left(1, \mathord{\text{L.ρ}}\left(g, t\right)\right)\right)$ equals $\mathord{\text{toGp}}\left(g\right) \cdot \mu\left(\mathord{\text{.mk}}\left(1, t\right)\right)$), then $D\left(\mathord{\text{μ'}}\right)$ equals $\mathord{\text{toGp}}\left(g\right) \cdot D\left(\mu\right)$), then $D\left(\mu\right) \cdot \nu\left(x\right)$ belongs to $\mathord{\text{hodgeFil}}\left(n\right)$ (denoted by $H$), $\mu\left(x\right)$ belongs to $\mathord{\text{hodgeFil}}\left(n\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hx}} : x \in \mathord{\text{fracSpan}},\; H : \forall\, \kappa,\quad \forall\, \nu,\quad \nu \in \mathord{\text{L.formsOfType}}\left(i, \kappa\right) \Longrightarrow \left(\forall\, D : \mathord{\text{L.Functional}} \mathbin{\text{→ₗ}_{\mathord{\text{BdR}}}} \mathord{\text{\_}},\quad \left(\forall\, \mu, n,\quad \left(\forall\, t,\quad \mu\left(\mathord{\text{.mk}}\left(1, t\right)\right) \in \mathord{\text{hodgeFil}}\left(n\right)\right) \Longrightarrow D\left(\mu\right) \in \mathord{\text{hodgeFil}}\left(n + \kappa\right)\right) \Longrightarrow \left(\forall\, \mu, \mathord{\text{μ'}},\;g : \mathord{\text{k.Γ'}},\quad \left(\forall\, t,\quad \mathord{\text{μ'}}\left(\mathord{\text{.mk}}\left(1, \mathord{\text{L.ρ}}\left(g, t\right)\right)\right) = \mathord{\text{toGp}}\left(g\right) \cdot \mu\left(\mathord{\text{.mk}}\left(1, t\right)\right)\right) \Longrightarrow D\left(\mathord{\text{μ'}}\right) = \mathord{\text{toGp}}\left(g\right) \cdot D\left(\mu\right)\right) \Longrightarrow D\left(\mu\right) \cdot \nu\left(x\right) \in \mathord{\text{hodgeFil}}\left(n\right)\right), \\
\mu\left(x\right) \in \mathord{\text{hodgeFil}}\left(n\right)
\end{gathered}
$$

**Lean declaration (line 102)**

```lean
lemma mem_hodgeFil_of_hodge_basis (hx : x ∈ fracSpan) (H : ∀ κ, ∀ ν ∈ L.formsOfType i κ, ∀ D :
  L.Functional →ₗ[BdR] _, (∀ μ n, (∀ t, μ (.mk 1 t) ∈ hodgeFil n) → D μ ∈ hodgeFil (n + κ)) →
  (∀ μ μ' (g : k.Γ'), (∀ t, μ' (.mk 1 (L.ρ g t))
  = toGp g • μ (.mk 1 t)) → D μ' = toGp g • D μ) → D μ * ν x ∈ hodgeFil n) : μ x ∈ hodgeFil n
```

## `valueAt_coordRetract_sub_mem_hodgeFil`

**Lemma**

For any parameter of type $\mathord{\text{L.kisinLocAinf}}$ $y$, parameter $v$, assuming $\mu$ belongs to $\mathord{\text{forms}}$ (denoted by $\mathord{\text{hμ}}$) and $v$ belongs to $\mathord{\text{valueField}}\left(l\right)$ (denoted by $\mathord{\text{hv}}$), if $\mathord{\text{valueAt}}\left(l, \mu, y\right) - v$ belongs to $\mathord{\text{hodgeFil}}\left(n\right)$, then $\mathord{\text{valueAt}}\left(l, \mu, \mathord{\text{coordRetract}}\left(y\right)\right) - v$ belongs to $\mathord{\text{hodgeFil}}\left(n\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hμ}} : \mu \in \mathord{\text{forms}},\; y : \mathord{\text{L.kisinLocAinf}},\; v,\; \mathord{\text{hv}} : v \in \mathord{\text{valueField}}\left(l\right), \\
\mathord{\text{valueAt}}\left(l, \mu, y\right) - v \in \mathord{\text{hodgeFil}}\left(n\right)\;\Longrightarrow \\
\mathord{\text{valueAt}}\left(l, \mu, \mathord{\text{coordRetract}}\left(y\right)\right) - v \in \mathord{\text{hodgeFil}}\left(n\right)
\end{gathered}
$$

**Lean declaration (line 120)**

```lean
lemma valueAt_coordRetract_sub_mem_hodgeFil (hμ : μ ∈ forms) (y : L.kisinLocAinf) {v} (hv :
  v ∈ valueField l) : valueAt l μ y - v ∈ hodgeFil n → valueAt l μ (coordRetract y) - v ∈ hodgeFil
  n
```

## `coordRetract_mem_withExponents`

**Lemma**

For any parameter $y$, assuming $\mathord{\text{y.1}}$ belongs to $\mathord{\text{L.withExponents}}\left(i, c\right)$ (denoted by $e$), $\mathord{\text{coordRetract}}\left(y\right).1$ belongs to $\mathord{\text{L.withExponents}}\left(i, c\right)$.

$$
\begin{gathered}
\forall\, y,\; e : \mathord{\text{y.1}} \in \mathord{\text{L.withExponents}}\left(i, c\right), \\
\mathord{\text{coordRetract}}\left(y\right).1 \in \mathord{\text{L.withExponents}}\left(i, c\right)
\end{gathered}
$$

**Lean declaration (line 127)**

```lean
lemma coordRetract_mem_withExponents y (e : y.1 ∈ L.withExponents i c) :
  (coordRetract y).1 ∈ L.withExponents i c
```

## `phi_pow_mem_withExponents`

**Lemma**

assuming $x$ belongs to $\mathord{\text{withExponents}}\left(\mathord{\text{i.stepBack}}\left(l\right), c\right)$ (denoted by $\mathord{\text{hx}}$), $\varphi^{l} \cdot x$ belongs to $\mathord{\text{withExponents}}\left(i, \mathord{\text{frobExponent}}\left(l, 0, c\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hx}} : x \in \mathord{\text{withExponents}}\left(\mathord{\text{i.stepBack}}\left(l\right), c\right), \\
\varphi^{l} \cdot x \in \mathord{\text{withExponents}}\left(i, \mathord{\text{frobExponent}}\left(l, 0, c\right)\right)
\end{gathered}
$$

**Lean declaration (line 134)**

```lean
lemma phi_pow_mem_withExponents (hx : x ∈ withExponents (i.stepBack l) c) :
  φ ^ l • x ∈ withExponents i (frobExponent l 0 c)
```

## `mem_withExponents_stdExponent_iff`

> An element x of W(C^♭) ⊗ L lies in `kisinLocAinf` at the letter i with the standard exponents
> (0 at φ^a E for a < l, −u for a ≥ l) if and only if x lies in `frobKisinAinf` l and in the part
> at i.

**Lemma**

$x$ belongs to $\mathord{\text{withExponents}}\left(i, \mathord{\text{stdExponent}}\left(l\right)\right)$ if and only if ($x$ belongs to $\mathord{\text{frobKisinAinf}}\left(l\right)$ and $x$ belongs to $\mathord{\text{letterPart}}\left(i\right)$).

$$
x \in \mathord{\text{withExponents}}\left(i, \mathord{\text{stdExponent}}\left(l\right)\right) \iff x \in \mathord{\text{frobKisinAinf}}\left(l\right) \land x \in \mathord{\text{letterPart}}\left(i\right)
$$

**Lean declaration (line 148)**

```lean
lemma mem_withExponents_stdExponent_iff : x ∈ withExponents i (stdExponent l) ↔
  x ∈ frobKisinAinf l ∧ x ∈ letterPart i
```

## `letterProj_mem_withExponents`

**Lemma**

assuming $x$ belongs to $\mathord{\text{frobKisinAinf}}\left(l\right)$ (denoted by $H$), $\mathord{\text{L.letterProj}}\left(i, x\right)$ belongs to $\mathord{\text{withExponents}}\left(i, \mathord{\text{stdExponent}}\left(l\right)\right)$.

$$
\begin{gathered}
\forall\, H : x \in \mathord{\text{frobKisinAinf}}\left(l\right), \\
\mathord{\text{L.letterProj}}\left(i, x\right) \in \mathord{\text{withExponents}}\left(i, \mathord{\text{stdExponent}}\left(l\right)\right)
\end{gathered}
$$

**Lean declaration (line 176)**

```lean
lemma letterProj_mem_withExponents (H : x ∈ frobKisinAinf l) : L.letterProj i x ∈ withExponents i
  (stdExponent l)
```

## `letterProj_mem_of_valueFieldPoints`

**Lemma**

assuming $x$ belongs to $\mathord{\text{L.valueFieldPoints}}\left(\mathord{\text{frobKisinAinf}}\left(l\right)\right)$ (denoted by $H$), $\mathord{\text{L.letterProj}}\left(i, x\right)$ belongs to $\mathord{\text{locLetterPart}}\left(l, i\right)$.

$$
\begin{gathered}
\forall\, H : x \in \mathord{\text{L.valueFieldPoints}}\left(\mathord{\text{frobKisinAinf}}\left(l\right)\right), \\
\mathord{\text{L.letterProj}}\left(i, x\right) \in \mathord{\text{locLetterPart}}\left(l, i\right)
\end{gathered}
$$

**Lean declaration (line 181)**

```lean
lemma letterProj_mem_of_valueFieldPoints (H : x ∈ L.valueFieldPoints (frobKisinAinf l)) :
    L.letterProj i x ∈ locLetterPart l i
```

## `wittPairing_mem_withExponents`

> Exponents add: for an equivariant O-bilinear b: A × L → C, if y, x have exponents c', c at
> the letter i and c''_a(v) ≤ c'_a(u) + c_a(u') for allowed jumps with u + u' ≤ v, then b(y,
> x) has exponents c''.

**Lemma**

For any parameter of type $\mathord{\text{L.Ambient}}$ $x$, parameter of type $\mathord{\text{A.Carrier}} \mathbin{\text{→ₗ}_{O}} \mathord{\text{L.Carrier}} \mathbin{\text{→ₗ}_{O}} \mathord{\text{C.Carrier}}$ $b$, parameter of type $\mathord{\text{A.Ambient}}$ $y$, parameter $c'$, $c''$, assuming For any parameter $g$, $y$, $x$, $b\left(\mathord{\text{A.ρ}}\left(g, y\right), \mathord{\text{L.ρ}}\left(g, x\right)\right)$ equals $\mathord{\text{C.ρ}}\left(g, b\left(y, x\right)\right)$ (denoted by $\mathord{\text{hb}}$) and $y$ belongs to $\mathord{\text{A.withExponents}}\left(i, c'\right)$ (denoted by $\mathord{\text{hy}}$) and $x$ belongs to $\mathord{\text{L.withExponents}}\left(i, c\right)$ (denoted by $\mathord{\text{hx}}$) and For any parameter $a$, For any parameter $u$, if $u$ belongs to $\mathord{\text{A.U}}\left(\mathord{\text{i.stepBack}}\left(a\right)\right)$, then For any parameter $u'$, if $u'$ belongs to $\mathord{\text{L.U}}\left(\mathord{\text{i.stepBack}}\left(a\right)\right)$, then For any parameter $v$, if $v$ belongs to $\mathord{\text{C.U}}\left(\mathord{\text{i.stepBack}}\left(a\right)\right)$ and $u + u'$ is less than or equal to $v$, then $c''\left(a, v\right)$ is less than or equal to $c\left(a, u'\right) + c'\left(a, u\right)$ (denoted by $H$), $\mathord{\text{wittPairing}}\left(b, y, x\right)$ belongs to $\mathord{\text{C.withExponents}}\left(i, c''\right)$.

$$
\begin{gathered}
\forall\, x : \mathord{\text{L.Ambient}},\; b : \mathord{\text{A.Carrier}} \mathbin{\text{→ₗ}_{O}} \mathord{\text{L.Carrier}} \mathbin{\text{→ₗ}_{O}} \mathord{\text{C.Carrier}},\; y : \mathord{\text{A.Ambient}},\; \mathord{\text{hb}} : \forall\, g, y, x,\quad b\left(\mathord{\text{A.ρ}}\left(g, y\right), \mathord{\text{L.ρ}}\left(g, x\right)\right) = \mathord{\text{C.ρ}}\left(g, b\left(y, x\right)\right),\; c', c'',\; \mathord{\text{hy}} : y \in \mathord{\text{A.withExponents}}\left(i, c'\right),\; \mathord{\text{hx}} : x \in \mathord{\text{L.withExponents}}\left(i, c\right),\; H : \forall\, a,\quad \forall\, u,\quad u \in \mathord{\text{A.U}}\left(\mathord{\text{i.stepBack}}\left(a\right)\right) \Longrightarrow \left(\forall\, u',\quad u' \in \mathord{\text{L.U}}\left(\mathord{\text{i.stepBack}}\left(a\right)\right) \Longrightarrow \left(\forall\, v,\quad v \in \mathord{\text{C.U}}\left(\mathord{\text{i.stepBack}}\left(a\right)\right) \Longrightarrow u + u' \le v \Longrightarrow c''\left(a, v\right) \le c\left(a, u'\right) + c'\left(a, u\right)\right)\right), \\
\mathord{\text{wittPairing}}\left(b, y, x\right) \in \mathord{\text{C.withExponents}}\left(i, c''\right)
\end{gathered}
$$

**Lean declaration (line 188)**

```lean
lemma wittPairing_mem_withExponents {x : L.Ambient} {b : A.Carrier →ₗ[O] L.Carrier →ₗ[O] C.Carrier}
  {y : A.Ambient} (hb : ∀ g y x, b (A.ρ g y) (L.ρ g x) = C.ρ g (b y x)) {c' c''} (hy :
  y ∈ A.withExponents i c') (hx : x ∈ L.withExponents i c) (H : ∀ a, ∀ u ∈ A.U (i.stepBack a),
  ∀ u' ∈ L.U (i.stepBack a), ∀ v ∈ C.U (i.stepBack a), u + u' ≤ v → c'' a v ≤ c a u' + c' a u) :
  wittPairing b y x ∈ C.withExponents i c''
```

## Lean context

```lean
noncomputable section

attribute [-simp] map_smul smul_algebraMap_eq_algebraMap_smul

namespace Lift.KummerChart.JumpLattice

open Submodule DistribSMul algebraMap Module Matrix Set FrobGroup

variable {p} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} {L :
  JumpLattice O} {a : ℕ} {i : Letter} {n : ℤ} {x : L.Ambient} (Q : Submodule Ainf L.Ambient)

variable {p : _} [ThePrime p] [Γ : GroupOverGp p] {k : Lift.KummerChart Γ} {O : _} {L A C :
  Lift.KummerChart.JumpLattice O} (b
  : A.Carrier →ₗ[O] L.Carrier →ₗ[O] C.Carrier) {x : L.Ambient} {y : A.Ambient}

variable {b} {i : Letter} {n : ℤ} {μ : L.Functional} {l : ℕ} {c : ℕ → ℤ → ℤ}
```
