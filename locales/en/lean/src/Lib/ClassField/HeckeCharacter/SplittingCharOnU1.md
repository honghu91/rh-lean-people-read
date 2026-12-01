# Mathematical notes on `SplittingCharOnU1.lean`

Source file `src/Lib/ClassField/HeckeCharacter/SplittingCharOnU1.lean`

Declarations identified: 11.

See the Lean context at the end for file-level parameters and notation.

> Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM
> field (known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).
> 
> This file: Local values of base change; weight, powers and algebraicity of the splitting
> character.

## `AutChar.HasWeight.of_weight_eq`

**Lemma**

For any parameter of type $\mathord{\text{μ.HasWeight}}\left(e, \psi\right)$ $h$, parameter $e'$, if $e$ equals $e'$, then $\mathord{\text{μ.HasWeight}}\left(e', \psi\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{μ.HasWeight}}\left(e, \psi\right),\; e', \\
e = e'\;\Longrightarrow \\
\mathord{\text{μ.HasWeight}}\left(e', \psi\right)
\end{gathered}
$$

**Lean declaration (line 16)**

```lean
lemma AutChar.HasWeight.of_weight_eq (h : μ.HasWeight e ψ) {e'} : e = e' → μ.HasWeight e' ψ
```

## `AutChar.HasWeight.exists_baseChange_finPart_locIdele`

> Let μ have tame part ψ with ψ trivial at w̄; let x ∈ E_w^×, a local unit if w̄ ≠ w, be
> viewed as an idele at w. Then x/x̄ has integral finite part, and μ(x/x̄) = ψ_w(x/x̄ mod w).

**Lemma**

For any parameter of type $\mathord{\text{μ.HasWeight}}\left(e, \psi\right)$ $h$, parameter $x$, assuming $\psi\left(\mathord{\text{star}}\left(w\right)\right)$ equals $1$ (denoted by $h'$) and if $\mathord{\text{w.IsSplit}}$ holds, then $v\left(\mathord{\text{x.1}}\right)$ equals $1$ (denoted by $\mathord{\text{hx}}$), There exists parameter $k$ such that $\mathord{\text{μ.baseChange.finPart}}\left(\mathord{\text{locIdele}}\left(w, x\right)\right)$ equals $\psi\left(w, \mathord{\text{reduceAt}}\left(w, \left\langle \mathord{\text{divStar}}\left(\mathord{\text{locFullIdele}}\left(w, x\right)\right).1.2, k \right\rangle\right)\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{μ.HasWeight}}\left(e, \psi\right),\; h' : \psi\left(\mathord{\text{star}}\left(w\right)\right) = 1,\; x,\; \mathord{\text{hx}} : \mathord{\text{w.IsSplit}} \to v\left(\mathord{\text{x.1}}\right) = 1, \\
\exists\, k,\quad \mathord{\text{μ.baseChange.finPart}}\left(\mathord{\text{locIdele}}\left(w, x\right)\right) = \psi\left(w, \mathord{\text{reduceAt}}\left(w, \left\langle \mathord{\text{divStar}}\left(\mathord{\text{locFullIdele}}\left(w, x\right)\right).1.2, k \right\rangle\right)\right)
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma AutChar.HasWeight.exists_baseChange_finPart_locIdele (h : μ.HasWeight e ψ) (h' :
  ψ (star w) = 1) x (hx : w.IsSplit → v x.1 = 1) : ∃ k, μ.baseChange.finPart (locIdele w x) =
  ψ w (reduceAt w ⟨(divStar (locFullIdele w x)).1.2, k⟩)
```

## `AutChar.HasWeight.baseChange_finPart_locIdele`

> Let μ have weight e and tame part ψ, and let w be a finite place with w̄ ≠ w and ψ_{w̄}
> trivial. Then the base change y ↦ μ(y/ȳ), at a local unit x placed at w, equals ψ_w(x mod
> w).

**Lemma**

For any parameter of type $\mathord{\text{μ.HasWeight}}\left(e, \psi\right)$ $h$, parameter of type $\mathord{\text{w.IsSplit}}$ $\mathord{\text{hw}}$, parameter $x$, assuming $\psi\left(\mathord{\text{star}}\left(w\right)\right)$ equals $1$ (denoted by $h'$) and $v\left(\mathord{\text{x.1}}\right)$ equals $1$ (denoted by $\mathord{\text{hx}}$), $\mathord{\text{μ.baseChange.finPart}}\left(\mathord{\text{locIdele}}\left(w, x\right)\right)$ equals $\psi\left(w, \mathord{\text{IsLocalRing.residue}}\left(\mathord{\text{\_}}, \left\langle x, \mathord{\text{hx.le}} \right\rangle\right)\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{μ.HasWeight}}\left(e, \psi\right),\; \mathord{\text{hw}} : \mathord{\text{w.IsSplit}},\; h' : \psi\left(\mathord{\text{star}}\left(w\right)\right) = 1,\; x,\; \mathord{\text{hx}} : v\left(\mathord{\text{x.1}}\right) = 1, \\
\mathord{\text{μ.baseChange.finPart}}\left(\mathord{\text{locIdele}}\left(w, x\right)\right) = \psi\left(w, \mathord{\text{IsLocalRing.residue}}\left(\mathord{\text{\_}}, \left\langle x, \mathord{\text{hx.le}} \right\rangle\right)\right)
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma AutChar.HasWeight.baseChange_finPart_locIdele (h : μ.HasWeight e ψ) (hw : w.IsSplit) (h' :
  ψ (star w) = 1) {x} (hx : v x.1 = 1) :
  μ.baseChange.finPart (locIdele w x) = ψ w (IsLocalRing.residue _ ⟨x, hx.le⟩)
```

## `upsilonU1_hasWeight`

**Typeclass instance**

provide an instance of $\mathord{\text{upsilonU1.HasWeight}}\left(\left(E := E\right), 1, 1\right)$.

$$
\mathord{\text{upsilonU1.HasWeight}}\left(\left(E := E\right), 1, 1\right)
$$

**Lean declaration (line 43)**

```lean
instance upsilonU1_hasWeight : upsilonU1.HasWeight (E := E) 1 1
```

## `hasWeight_upsilonU1_zpow`

**Typeclass instance**

Given parameter $z$, provide an instance of $\left(\mathord{\text{upsilonU1}}^{z} : \mathord{\text{AutChar}}\left(E\right)\right).\mathord{\text{HasWeight}}\left(\mathord{\text{\_}} \mapsto z, 1\right)$.

$$
\left(\mathord{\text{upsilonU1}}^{z} : \mathord{\text{AutChar}}\left(E\right)\right).\mathord{\text{HasWeight}}\left(\mathord{\text{\_}} \mapsto z, 1\right)
$$

**Lean declaration (line 46)**

```lean
instance hasWeight_upsilonU1_zpow z :
  (upsilonU1 ^ z : AutChar E).HasWeight (fun _ ↦ z) 1
```

## `hasWeight_upsilonU1_pow`

**Typeclass instance**

Given natural number $n$, provide an instance of $\left(\mathord{\text{upsilonU1}}^{n} : \mathord{\text{AutChar}}\left(E\right)\right).\mathord{\text{HasWeight}}\left(\mathord{\text{\_}} \mapsto n, 1\right)$.

$$
\left(\mathord{\text{upsilonU1}}^{n} : \mathord{\text{AutChar}}\left(E\right)\right).\mathord{\text{HasWeight}}\left(\mathord{\text{\_}} \mapsto n, 1\right)
$$

**Lean declaration (line 49)**

```lean
instance hasWeight_upsilonU1_pow (n : ℕ) : (upsilonU1 ^ n : AutChar E).HasWeight (fun _ ↦ n) 1
```

## `_root_.AutChar.HasWeight.mul_upsilonU1_pow`

**Typeclass instance**

Given an instance of $\mathord{\text{μ.HasWeight}}\left(e, \psi\right)$ is available, natural number $n$, provide an instance of $\left(\mu \cdot \mathord{\text{upsilonU1}}^{n}\right).\mathord{\text{HasWeight}}\left(\left(n + e\left(\mathord{\cdot}\right)\right), \psi\right)$.

$$
\left(\mu \cdot \mathord{\text{upsilonU1}}^{n}\right).\mathord{\text{HasWeight}}\left(\left(n + e\left(\mathord{\cdot}\right)\right), \psi\right)
$$

**Lean declaration (line 52)**

```lean
instance _root_.AutChar.HasWeight.mul_upsilonU1_pow [h : μ.HasWeight e ψ] (n : ℕ) : (μ * upsilonU1 ^
  n).HasWeight (n + e ·) ψ
```

## `_root_.AutChar.HasWeight.hasWeight_rankTwist`

> The twist `rankTwist μ n` of μ by a power of υ restricted to U(1) has the weight of `μ` raised
> by `⌊card n / 2⌋` and the tame part of `μ`.

**Typeclass instance**

Given an instance of $\mathord{\text{μ.HasWeight}}\left(e, \psi\right)$ is available, parameter $n$, $n$ is a finite type, provide an instance of $\mathord{\text{\_root\_.rankTwist}}\left(\mu, n\right).\mathord{\text{HasWeight}}\left(\left(\left(\frac{\mathord{\text{Fintype.card}}\left(n\right)}{2} : \mathbb{N}\right) + e\left(\mathord{\cdot}\right)\right), \psi\right)$.

$$
\mathord{\text{\_root\_.rankTwist}}\left(\mu, n\right).\mathord{\text{HasWeight}}\left(\left(\left(\frac{\mathord{\text{Fintype.card}}\left(n\right)}{2} : \mathbb{N}\right) + e\left(\mathord{\cdot}\right)\right), \psi\right)
$$

**Lean declaration (line 57)**

```lean
instance _root_.AutChar.HasWeight.hasWeight_rankTwist [h : μ.HasWeight e ψ] {n} [Fintype n] :
    (_root_.rankTwist μ n).HasWeight ((Fintype.card n / 2 : ℕ) + e ·) ψ
```

## `baseChange_upsilonU1`

> The base change x ↦ υ(x/x̄) of the restriction of the splitting character υ to U(1)(𝔸)
> equals the Hecke character υ².

**Lemma**

$\mathord{\text{upsilonU1.baseChange}}$ equals $\mathord{\text{υ}}\left(\left(E := E\right)\right)^{2}$.

$$
\mathord{\text{upsilonU1.baseChange}} = \mathord{\text{υ}}\left(\left(E := E\right)\right)^{2}
$$

**Lean declaration (line 62)**

```lean
@[simp] lemma baseChange_upsilonU1 : upsilonU1.baseChange = υ (E := E) ^ 2
```

## `exists_chiFin_pow_eq_prod`

> For Weil data on E and a finite idele x, there are n > 0 and y ∈ E^× such that xⁿ and y have
> the same valuation at every finite place and (υ(x)|x|^(−1/2))ⁿ = ∏_v Φ_v(ȳ), over the
> embeddings Φ_v of the CM type.

**Lemma**

There exists parameter $n$ such that $n$ is greater than $0$ and (There exists parameter $y$ such that (For any parameter $w$, $v\left(\left(x^{n}\right).1\left(w\right)\right)$ equals $v\left(\mathord{\text{principalIdele}}\left(y\right).1\left(w\right)\right)$) and $\mathord{\text{chiFin}}\left(x\right)^{n}$ equals $\prod_{v} \Phi\left(v, \mathord{\text{starRingEnd}}\left(E, y\right)\right)$).

$$
\exists\, n,\quad n > 0 \land \left(\exists\, y,\quad \left(\forall\, w,\quad v\left(\left(x^{n}\right).1\left(w\right)\right) = v\left(\mathord{\text{principalIdele}}\left(y\right).1\left(w\right)\right)\right) \land \mathord{\text{chiFin}}\left(x\right)^{n} = \prod_{v} \Phi\left(v, \mathord{\text{starRingEnd}}\left(E, y\right)\right)\right)
$$

**Lean declaration (line 70)**

```lean
lemma exists_chiFin_pow_eq_prod : ∃ n > 0, ∃ y,
  (∀ w, v ((x ^ n).1 w) = v ((principalIdele y).1 w)) ∧ chiFin x ^ n = ∏ v, Φ v (starRingEnd E y)
```

## `norm_map_chiFin`

**Lemma**

$\left\lVert \iota\left(\mathord{\text{chiFin}}\left(x\right)\right) \right\rVert$ equals $\prod_{v} \left\lVert \mathord{\text{adeleExtension}}\left(\mathord{\text{weightEmbedding}}\left(\iota, v\right), \mathord{\text{x.1}}\right) \right\rVert$.

$$
\left\lVert \iota\left(\mathord{\text{chiFin}}\left(x\right)\right) \right\rVert = \prod_{v} \left\lVert \mathord{\text{adeleExtension}}\left(\mathord{\text{weightEmbedding}}\left(\iota, v\right), \mathord{\text{x.1}}\right) \right\rVert
$$

**Lean declaration (line 79)**

```lean
lemma norm_map_chiFin : ‖ι (chiFin x)‖ = ∏ v, ‖adeleExtension (weightEmbedding ι v)
  x.1‖
```

## Lean context

```lean
open NumberField Finset Valued Complex OneMemClass

attribute [local simp] RingHom.codRestrict coe_divStar star_singleAdele MulChar.one_apply chiAdelic

variable {E : Type*} [Field E] [CMType E] {w : FinPlace E} {μ : AutChar E} {e ψ}

namespace WeilData

variable [WeilData E]

variable {p} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (x : (𝔸f E)ˣ)
```
