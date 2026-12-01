# Mathematical notes on `IntegralAway.lean`

Source file `src/New/Seesaw/IntegralAway.lean`

Declarations identified: 4.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: size bookkeeping for the data of this proof.
> 
> Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM field
> (known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).
> 
> Part of: Congruence subgroups and level structures of adelic groups (known result; see
> Lib.Adelic.Unitary.CongruenceLevel).
> 
> This file: Integrality away from q of quotients; at elements integral above l, the Weil factor and
> characters of the determinant are l-adic units.

## `div_mem_integralAway`

**Lemma**

assuming $c$ divides $d \cdot q^{k}$ (denoted by $h$), $\left(\frac{d}{c} : \mathbb{C}\right)$ belongs to $\mathord{\text{integralAway}}\left(q\right)$.

$$
\begin{gathered}
\forall\, h : c \mid d \cdot q^{k}, \\
\left(\frac{d}{c} : \mathbb{C}\right) \in \mathord{\text{integralAway}}\left(q\right)
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma div_mem_integralAway (h : c ∣ d * q ^ k) : (d / c : ℂ) ∈ integralAway q
```

## `localLevel_le_integralAbove_of_coprime`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 26)**

```lean
lemma localLevel_le_integralAbove_of_coprime (hl : l.Coprime q) : localLevel n {w : FinPlace E
  | ↑q ∉ w.1} ≤ integralAbove n l := fun _ h w ↦ h w ∘ w.2.notMem_of_isCoprime_of_mem hl.cast
```

## `Parameters.norm_finMultiplier_eq_one`

**Lemma**

assuming an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available and $g$ belongs to $\mathord{\text{integralAbove}}\left(n, l\right)$ (denoted by $\mathord{\text{hg}}$), $\left\lVert \iota\left(\mathord{\text{finMultiplier}}\left(g\right)\right) \right\rVert$ equals $1$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{WeilData}}\left(E\right)\right],\; \mathord{\text{hg}} : g \in \mathord{\text{integralAbove}}\left(n, l\right), \\
\left\lVert \iota\left(\mathord{\text{finMultiplier}}\left(g\right)\right) \right\rVert = 1
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
lemma Parameters.norm_finMultiplier_eq_one [WeilData E] (hg : g ∈ integralAbove n l) : ‖ι
  (finMultiplier g)‖ = 1
```

## `AutChar.HasWeight.norm_padic_det`

**Lemma**

For any parameter of type $\mathord{\text{AutChar}}\left(E\right)$ $a$, parameter $e$, $\psi$, $s$, assuming an instance of $\mathord{\text{a.HasWeight}}\left(e, \psi\right)$ is available and $g$ belongs to $\mathord{\text{integralAbove}}\left(n, l\right)$ (denoted by $\mathord{\text{hg}}$), $\left\lVert \iota\left(\mathord{\text{a.1}}\left(\mathord{\text{detFin}}\left(s, g\right)\right)\right) \right\rVert$ equals $1$.

$$
\begin{gathered}
\forall\, a : \mathord{\text{AutChar}}\left(E\right),\; e, \psi, s,\; \left[\mathord{\text{ha}} : \mathord{\text{a.HasWeight}}\left(e, \psi\right)\right],\; \mathord{\text{hg}} : g \in \mathord{\text{integralAbove}}\left(n, l\right), \\
\left\lVert \iota\left(\mathord{\text{a.1}}\left(\mathord{\text{detFin}}\left(s, g\right)\right)\right) \right\rVert = 1
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma AutChar.HasWeight.norm_padic_det {a : AutChar E} {e ψ s} [ha : a.HasWeight e ψ] (hg :
  g ∈ integralAbove n l) : ‖ι (a.1 (detFin s g))‖ = 1
```

## Lean context

```lean
variable {E} [Field E] [CMType E] {q l c d k : ℕ} {n} [Fintype n] [Fact l.Prime] {ι : ℂ →+* ℂ_[l]}
  {g : Gf E n}

omit [Fact l.Prime] in
```
