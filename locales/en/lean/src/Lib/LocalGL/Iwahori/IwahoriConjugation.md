# Mathematical notes on `IwahoriConjugation.lean`

Source file `src/Lib/LocalGL/Iwahori/IwahoriConjugation.lean`

Declarations identified: 6.

See the Lean context at the end for file-level parameters and notation.

> Part of: Exponents, U-operators and spherical vectors at pro-p Iwahori level; conjugacy in I t I
> (known result; see Lib.LocalGL.Tadic.ChainLemma).
> 
> This file: Elements of I t I, t strictly dominant, are twisted-conjugate into the torus.

## `iwahoriDoubleCoset`

> The double coset I₁ diag(t) I₁ in GL_n(F), where I₁ = `proIwahori` is the pro-p Iwahori subgroup
> and t a family of nonzero elements of F.

**Abbreviation**

Given parameter of type $\mathord{\text{Fin}}\left(N\right) \to \mathord{\text{Fˣ}}$ $t$, define $\mathord{\text{iwahoriDoubleCoset}}\left(t\right)$ as $\mathord{\text{doubleCoset}}\left(\mathord{\text{diagGL}}\left(t\right), \mathord{\text{SetLike.coe}}\left(\mathord{\text{proIwahori}}\right), \mathord{\text{SetLike.coe}}\left(\mathord{\text{proIwahori}}\right)\right)$.

$$
\mathord{\text{iwahoriDoubleCoset}}\left(t\right) = \mathord{\text{doubleCoset}}\left(\mathord{\text{diagGL}}\left(t\right), \mathord{\text{SetLike.coe}}\left(\mathord{\text{proIwahori}}\right), \mathord{\text{SetLike.coe}}\left(\mathord{\text{proIwahori}}\right)\right)
$$

**Lean declaration (line 18)**

```lean
abbrev iwahoriDoubleCoset (t : Fin N → Fˣ) :=
  doubleCoset (diagGL t) (SetLike.coe proIwahori) (SetLike.coe proIwahori)
```

## `diagGL_mem_proIwahori`

**Lemma**

$\mathord{\text{diagGL}}\left(t\right)$ belongs to $\mathord{\text{proIwahori}}$ if and only if (For any parameter $i$, $v\left(t\left(i\right).1 - 1\right)$ is less than $1$).

$$
\mathord{\text{diagGL}}\left(t\right) \in \mathord{\text{proIwahori}} \iff \left(\forall\, i,\quad v\left(t\left(i\right).1 - 1\right) < 1\right)
$$

**Lean declaration (line 21)**

```lean
lemma diagGL_mem_proIwahori : diagGL t ∈ proIwahori ↔ ∀ i, v ((t i).1 - 1) < 1
```

## `map_mem_proIwahori_iff_of_isEquiv`

**Lemma**

For any parameter of type $F \mathbin{\text{→+*}} F'$ $\iota$, parameter of type $\mathord{\text{v.comap}}\left(\iota\right).\mathord{\text{IsEquiv}}\left(v\right)$ $h$, $\mathord{\text{g.map}}\left(\iota\right)$ belongs to $\mathord{\text{proIwahori}}$ if and only if $g$ belongs to $\mathord{\text{proIwahori}}$.

$$
\begin{gathered}
\forall\, \iota : F \mathbin{\text{→+*}} F',\; h : \mathord{\text{v.comap}}\left(\iota\right).\mathord{\text{IsEquiv}}\left(v\right), \\
\mathord{\text{g.map}}\left(\iota\right) \in \mathord{\text{proIwahori}} \iff g \in \mathord{\text{proIwahori}}
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
lemma map_mem_proIwahori_iff_of_isEquiv {ι : F →+* F'} (h : (v.comap ι).IsEquiv v) :
  g.map ι ∈ proIwahori ↔ g ∈ proIwahori
```

## `eventually_v_mul_pow_le_one`

**Lemma**

For any parameter of type $\mathord{\text{\_}} \to \mathord{\text{\_}} \to F$ $a$, For any parameter $\mathord{\text{ᶠ}}$, $k$, $\mathord{\text{in}}$, $\mathord{\text{atTop}}$, For any parameter $i$, $j$, if $i$ is less than $j$, then $v\left(\frac{t\left(i\right)^{k}}{t\left(j\right)^{k}} \cdot a\left(i, j\right)\right)$ is less than or equal to $1$.

$$
\begin{gathered}
\forall\, a : \mathord{\text{\_}} \to \mathord{\text{\_}} \to F, \\
\forall\, \mathord{\text{ᶠ}}, k, \mathord{\text{in}}, \mathord{\text{atTop}}, \\
\forall\, i, j, \\
i < j\;\Longrightarrow \\
v\left(\frac{t\left(i\right)^{k}}{t\left(j\right)^{k}} \cdot a\left(i, j\right)\right) \le 1
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
lemma eventually_v_mul_pow_le_one (a : _ → _ → F) : ∀ᶠ k in atTop, ∀ i j, i < j →
    v (t i ^ k / t j ^ k * a i j) ≤ 1
```

## `eventually_pow_mul_mem_dominantTorus`

**Lemma**

For any parameter $s$, For any parameter $\mathord{\text{ᶠ}}$, $k$, $\mathord{\text{in}}$, $\mathord{\text{atTop}}$, $t^{k} \cdot s$ belongs to $\mathord{\text{dominantTorus}}$.

$$
\begin{gathered}
\forall\, s, \\
\forall\, \mathord{\text{ᶠ}}, k, \mathord{\text{in}}, \mathord{\text{atTop}}, \\
t^{k} \cdot s \in \mathord{\text{dominantTorus}}
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma eventually_pow_mul_mem_dominantTorus s : ∀ᶠ k in atTop, t ^ k * s ∈ dominantTorus
```

## `exists_twisted_conj_diag`

> Let σ be a continuous isometric endomorphism of the local field F, surjective on GL_n(F),
> and t diagonal with strictly increasing absolute values. Every g in I₁tI₁ (I₁ the pro-p
> Iwahori subgroup) satisfies k⁻¹gσ(k) = td with k, d in I₁, d diagonal.

**Lemma**

For any parameter of type $F \mathbin{\text{→+*}} F$ $\sigma$, parameter of type $\mathord{\text{Continuous}}\left(\sigma\right)$ $\mathord{\text{cont}}$, parameter of type $\Uparrow \mathord{\text{map}}\left(\left(n := \mathord{\text{Fin}}\left(N\right)\right), \sigma\right).\mathord{\text{Surjective}}$ $\mathord{\text{sur}}$, assuming an instance of $\mathord{\text{CompactSpace}}\left(\mathord{\text{𝒪}}\left[F\right]\right)$ is available and For any parameter $x$, $v\left(\sigma\left(x\right)\right)$ equals $v\left(x\right)$ (denoted by $\mathord{\text{hσ}}$) and $g$ belongs to $\mathord{\text{iwahoriDoubleCoset}}\left(t\right)$ (denoted by $\mathord{\text{hg}}$), There exists parameter $k$ such that $k$ belongs to $\mathord{\text{proIwahori}}$ and (There exists parameter $d$ such that $\mathord{\text{diagGL}}\left(d\right)$ belongs to $\mathord{\text{proIwahori}}$ and $k^{-1} \cdot g \cdot \mathord{\text{k.map}}\left(\sigma\right)$ equals $\mathord{\text{diagGL}}\left(t \cdot d\right)$).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{CompactSpace}}\left(\mathord{\text{𝒪}}\left[F\right]\right)\right],\; \sigma : F \mathbin{\text{→+*}} F,\; \mathord{\text{hσ}} : \forall\, x,\quad v\left(\sigma\left(x\right)\right) = v\left(x\right),\; \mathord{\text{cont}} : \mathord{\text{Continuous}}\left(\sigma\right),\; \mathord{\text{sur}} : \Uparrow \mathord{\text{map}}\left(\left(n := \mathord{\text{Fin}}\left(N\right)\right), \sigma\right).\mathord{\text{Surjective}},\; \mathord{\text{hg}} : g \in \mathord{\text{iwahoriDoubleCoset}}\left(t\right), \\
\exists\, k,\quad k \in \mathord{\text{proIwahori}} \land \left(\exists\, d,\quad \mathord{\text{diagGL}}\left(d\right) \in \mathord{\text{proIwahori}} \land k^{-1} \cdot g \cdot \mathord{\text{k.map}}\left(\sigma\right) = \mathord{\text{diagGL}}\left(t \cdot d\right)\right)
\end{gathered}
$$

**Lean declaration (line 42)**

```lean
lemma exists_twisted_conj_diag [CompactSpace 𝒪[F]]
    (σ : F →+* F) (hσ : ∀ x, v (σ x) = v x) (cont : Continuous σ) (sur :
  (⇑(map (n := Fin N) σ)).Surjective) (hg : g ∈ iwahoriDoubleCoset t) : ∃ k ∈ proIwahori, ∃ d,
  diagGL d ∈ proIwahori ∧ k⁻¹ * g * k.map σ = diagGL (t * d)
```

## Lean context

```lean
open Matrix WithZero Valued GeneralLinearGroup DoubleCoset Filter

attribute [local simp] zero_lt_iff mul_assoc zpow_ne_zero _root_.zpow_add mem_proIwahori

attribute [local simp ←] map_zpow

variable {F F' N} [Field F] [Valued F ℤᵐ⁰] [Field F'] [Valued F' ℤᵐ⁰]
  {g : GL (Fin N) F} {t : Fin N → Fˣ} (ht : StrictMono (v <| t · |>.1))

include ht
```
