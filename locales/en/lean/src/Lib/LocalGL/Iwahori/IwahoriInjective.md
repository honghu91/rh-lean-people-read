# Mathematical notes on `IwahoriInjective.lean`

Source file `src/Lib/LocalGL/Iwahori/IwahoriInjective.lean`

Declarations identified: 13.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Exponents, U-operators and spherical vectors at pro-p Iwahori level; conjugacy in I t I
> (known result; see Lib.LocalGL.Tadic.ChainLemma).
> 
> This file: Conjugation of parahorics by monomial matrices; quadratic relation of the Iwahori Hecke
> algebra. Some strictly dominant U-operator is injective; values of exponents on monomial
> translates.

## `mem_blockParahoric`

**Lemma**

For any parameter of type $\mathbb{N} \to \mathbb{N}$ $c$, $g$ belongs to $\mathord{\text{blockParahoric}}\left(c\right)$ if and only if ($g$ belongs to $\mathord{\text{intGL}}\left(\mathord{\text{\_}}, \mathord{\text{𝒪}}\left[F\right]\right)$ and (For any parameter $i$, $j$, if $c\left(\mathord{\text{j.1}}\right)$ is less than $c\left(\mathord{\text{i.1}}\right)$, then $v\left(g\left(i, j\right)\right)$ is less than $1$)).

$$
\begin{gathered}
\forall\, c : \mathbb{N} \to \mathbb{N}, \\
g \in \mathord{\text{blockParahoric}}\left(c\right) \iff g \in \mathord{\text{intGL}}\left(\mathord{\text{\_}}, \mathord{\text{𝒪}}\left[F\right]\right) \land \left(\forall\, i, j,\quad c\left(\mathord{\text{j.1}}\right) < c\left(\mathord{\text{i.1}}\right) \Longrightarrow v\left(g\left(i, j\right)\right) < 1\right)
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
@[grind] lemma mem_blockParahoric {c : ℕ → ℕ} : g ∈ blockParahoric c ↔ g ∈ intGL _ 𝒪[F] ∧
  ∀ i j, c j.1 < c i.1 → v (g i j) < 1
```

## `mem_proIwahori_iff_blockParahoric`

**Lemma**

$g$ belongs to $\mathord{\text{proIwahori}}$ if and only if ($g$ belongs to $\mathord{\text{blockParahoric}}\left(\mathord{\text{id}}\right)$ and (For any parameter $i$, $g\left(i, i\right)$ belongs to $\left\{ x \;\middle|\; v\left(x - 1\right) < 1 \right\}$)).

$$
g \in \mathord{\text{proIwahori}} \iff g \in \mathord{\text{blockParahoric}}\left(\mathord{\text{id}}\right) \land \left(\forall\, i,\quad g\left(i, i\right) \in \left\{ x \;\middle|\; v\left(x - 1\right) < 1 \right\}\right)
$$

**Lean declaration (line 24)**

```lean
lemma mem_proIwahori_iff_blockParahoric : g ∈ proIwahori ↔ g ∈ blockParahoric id ∧ ∀ i,
  g i i ∈ {x | v (x - 1) < 1}
```

## `conj_monomial_mem_blockParahoric`

> Let g lie in the parahoric of d, with diagonal entries in S, and h = σ·diag(t). If g_{σa,σb}
> ≠ 0 implies log|t_b| + [c(b)<c(a)] ≤ log|t_a| + [d(σb)<d(σa)] (integer logarithms), then
> h⁻¹gh lies in the parahoric of c, with diagonal entries in S.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 31)**

```lean
lemma conj_monomial_mem_blockParahoric {c d : ℕ → ℕ} t (σ : Equiv.Perm (Fin N)) (S : Set F) (hk :
  g ∈ blockParahoric d ∧ ∀ i, g i i ∈ S) (h : ∀ a b, g (σ a) (σ b) = 0 ∨
  log (v (t b).1) + ite (c b < c a) 1 0 ≤ log (v (t a).1) + ite (d (σ b) < d (σ a)) 1 0) : let k :=
    (permGL σ * diagGL t)⁻¹ * g * (permGL σ * diagGL t); k ∈ blockParahoric c ∧ ∀ i, k i i ∈ S := by
  simp_all only [mem_blockParahoric, mem_intGL_iff_det]; erw [det_units_conj']
  simp [← map_inv, mul_apply, symm_apply_eq, diagonal, mul_assoc]; grind [ne_zero, one_pos,
    =_ log_le_log, =_ log_lt_log, map_eq_zero, log_mul, log_inv, mul_eq_zero]
```

## `transvectionGL_apply_permGL_inv`

**Lemma**

For any parameter $\sigma$, parameter of type $\rho$ $x$, parameter $c$, assuming $x$ belongs to $\mathord{\text{levelSpace}}\left(\mathord{\text{ρ.ρ}}, \mathord{\text{proIwahori}}\right)$ (denoted by $\mathord{\text{hx}}$) and $\sigma\left(a\right)$ is less than $\sigma\left(b\right)$ (denoted by $e$) and $v\left(c\right)$ is less than or equal to $1$ (denoted by $\mathord{\text{hc}}$), $\rho\left(\mathord{\text{transvectionGL}}\left(h', c\right), \rho\left(\mathord{\text{permGL}}\left(\sigma^{-1}\right), x\right)\right)$ equals $\rho\left(\mathord{\text{permGL}}\left(\sigma^{-1}\right), x\right)$.

$$
\begin{gathered}
\forall\, \sigma,\; x : \rho,\; \mathord{\text{hx}} : x \in \mathord{\text{levelSpace}}\left(\mathord{\text{ρ.ρ}}, \mathord{\text{proIwahori}}\right),\; e : \sigma\left(a\right) < \sigma\left(b\right),\; c,\; \mathord{\text{hc}} : v\left(c\right) \le 1, \\
\rho\left(\mathord{\text{transvectionGL}}\left(h', c\right), \rho\left(\mathord{\text{permGL}}\left(\sigma^{-1}\right), x\right)\right) = \rho\left(\mathord{\text{permGL}}\left(\sigma^{-1}\right), x\right)
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
lemma transvectionGL_apply_permGL_inv {σ} {x : ρ} (hx : x ∈ levelSpace ρ.ρ proIwahori) (e :
  σ a < σ b) c (hc : v c ≤ 1) : ρ (transvectionGL h' c) (ρ (permGL σ⁻¹) x) = ρ (permGL σ⁻¹) x
```

## `proIwahori_le_blockParahoric`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 45)**

```lean
lemma proIwahori_le_blockParahoric {c : ℕ → ℕ} (h : ∀ i j, c j < c i → j < i := by grind) :
    proIwahori ≤ @blockParahoric F _ _ N c := fun _ ↦ by grind [mem_proIwahori_iff_blockParahoric]
```

## `swap_mul_transvectionGL`

**Lemma**

For any parameter of type $\mathord{\text{Fˣ}}$ $u$, assuming $a$ does not equal $b$ (denoted by $h$), $\mathord{\text{permGL}}\left(\mathord{\text{swap}}\left(a, b\right)\right) \cdot \mathord{\text{transvectionGL}}\left(h, \mathord{\text{u.1}}\right)$ equals $\mathord{\text{transvectionGL}}\left(h, \mathord{\text{u.1}}^{-1}\right) \cdot \mathord{\text{diagGL}}\left(\mathord{\text{Pi.mulSingle}}\left(a, -u^{-1}\right) \cdot \mathord{\text{Pi.mulSingle}}\left(b, u\right)\right) \cdot \mathord{\text{transvectionGL}}\left(\mathord{\text{h.symm}}, \mathord{\text{u.1}}^{-1}\right)$.

$$
\begin{gathered}
\forall\, h : a \ne b,\; u : \mathord{\text{Fˣ}}, \\
\mathord{\text{permGL}}\left(\mathord{\text{swap}}\left(a, b\right)\right) \cdot \mathord{\text{transvectionGL}}\left(h, \mathord{\text{u.1}}\right) = \mathord{\text{transvectionGL}}\left(h, \mathord{\text{u.1}}^{-1}\right) \cdot \mathord{\text{diagGL}}\left(\mathord{\text{Pi.mulSingle}}\left(a, -u^{-1}\right) \cdot \mathord{\text{Pi.mulSingle}}\left(b, u\right)\right) \cdot \mathord{\text{transvectionGL}}\left(\mathord{\text{h.symm}}, \mathord{\text{u.1}}^{-1}\right)
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
@[local simp] lemma swap_mul_transvectionGL (h : a ≠ b) (u : Fˣ) : permGL (swap a b) *
  transvectionGL h u.1 = transvectionGL h u.1⁻¹ * diagGL (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b
  u) * transvectionGL h.symm u.1⁻¹
```

## `exists_swap_conj_mem_proIwahori`

**Lemma**

assuming $g$ belongs to $\mathord{\text{proIwahori}}$ (denoted by $\mathord{\text{hg}}$), There exists parameter of type $\mathord{\text{𝒪}}\left[F\right]$ $c$ such that $\mathord{\text{MulAut.conj}}\left(\mathord{\text{permGL}}\left(\mathord{\text{swap}}\left(a, b\right)\right), g \cdot \mathord{\text{transvectionGL}}\left(\mathord{\text{h.ne}}, \mathord{\text{c.1}}\right)\right)$ belongs to $\mathord{\text{proIwahori}}$.

$$
\begin{gathered}
\forall\, \mathord{\text{hg}} : g \in \mathord{\text{proIwahori}}, \\
\exists\, c : \mathord{\text{𝒪}}\left[F\right],\quad \mathord{\text{MulAut.conj}}\left(\mathord{\text{permGL}}\left(\mathord{\text{swap}}\left(a, b\right)\right), g \cdot \mathord{\text{transvectionGL}}\left(\mathord{\text{h.ne}}, \mathord{\text{c.1}}\right)\right) \in \mathord{\text{proIwahori}}
\end{gathered}
$$

**Lean declaration (line 55)**

```lean
lemma exists_swap_conj_mem_proIwahori (hg : g ∈ proIwahori) : ∃ c : 𝒪[F],
  MulAut.conj (permGL (swap a b)) (g * transvectionGL h.ne c.1) ∈ proIwahori
```

## `quadratic_relation`

> Quadratic relation: b = a+1, s the transposition (a b), φ invariant under I₁, 1 + 𝒪E_{ba}
> fixing y, φ(ρ(d)y) = c for d with −u⁻¹ at a, u at b, 1 elsewhere, u any unit. Then qφ(s·mean
> of y over I₁) = φ(sy) + (q−1)c.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 66)**

```lean
lemma quadratic_relation c (hφ : ∀ k ∈ proIwahori, ∀ z, φ (ρ k z) = φ z) (hx : ∀ c, v c ≤ 1 →
  ρ (transvectionGL h.ne' c) x = x)
  (hc : ∀ u, v u.1 = 1 → letI t := Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u
  (∀ i, v (t i).1 = 1) → φ (ρ (diagGL t) x) = c) : letI s := ρ (permGL (swap a b))
  Nat.card 𝓀[F] • φ (s (compactMean ρ.ρ proIwahori x)) = φ (s x) + (.card 𝓀[F] - 1) • c := by
  have A (k : proIwahori) {w} (o : v w ≤ 1) : φ (ρ (k.1 * (permGL (swap a b) * transvectionGL h.ne
    w)) x) = ite (v w < 1) (φ (ρ (permGL (swap a b)) x)) c := by
    cases h; cases o.lt_or_eq
    simp_all [permGL_mul_transvectionGL]
    lift w to Fˣ <;> aesop
  simpa [h.1, ← v.mem_integer_iff] using (map_compactMean_of_const (φ ∘ₗ _) fun _ k ↦
    (exists_swap_conj_mem_proIwahori h k).rec
    fun z o ↦ by simpa [h.ne, ↓← residue_eq_zero_iff_lt, sum_ite, mul_assoc, ← map_sum,
    (Units.ext (transvection_mul_transvection_same ..) : transvectionGL .. * transvectionGL .. =
    transvectionGL ..), surjInv_eq,
    filter_ne', card_filter] using congr(∑ r, $(A ⟨_, o⟩ (surjInv residue_surjective r - z).2)) :)
```

## `exists_iwahoriHeckeHom_injective`

> For F with a uniformiser and a smooth representation of GL_N(F), there is a strictly
> dominant t such that U_t is injective on the vectors fixed by the pro-p Iwahori subgroup I₁.

**Lemma**

For any parameter of type $\mathord{\text{Rep}}\left(\mathbb{C}, \mathord{\text{GL}}\left(\mathord{\text{Fin}}\left(N\right), F\right)\right)$ $\rho$, assuming an instance of $\mathord{\text{IsSmoothRep}}\left(\mathord{\text{ρ.ρ}}\right)$ is available and $v\left(\mathord{\text{ϖ.1}}\right)$ equals $\mathord{\text{exp}}\left(-1\right)$ (denoted by $\mathord{\text{hϖ}}$), There exists parameter $t$ such that There exists parameter of type $\mathord{\text{StrictMono}}\left(\mathord{\text{\_}}\right)$ $h$ such that $\mathord{\text{Injective}}\left(\mathord{\text{iwahoriHeckeHom}}\left(\rho, \left\langle t, \mathord{\text{h.monotone}} \right\rangle\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \rho : \mathord{\text{Rep}}\left(\mathbb{C}, \mathord{\text{GL}}\left(\mathord{\text{Fin}}\left(N\right), F\right)\right),\; \left[\mathord{\text{IsSmoothRep}}\left(\mathord{\text{ρ.ρ}}\right)\right],\; \mathord{\text{hϖ}} : v\left(\mathord{\text{ϖ.1}}\right) = \mathord{\text{exp}}\left(-1\right), \\
\exists\, t,\quad \exists\, h : \mathord{\text{StrictMono}}\left(\mathord{\text{\_}}\right),\quad \mathord{\text{Injective}}\left(\mathord{\text{iwahoriHeckeHom}}\left(\rho, \left\langle t, \mathord{\text{h.monotone}} \right\rangle\right)\right)
\end{gathered}
$$

**Lean declaration (line 85)**

```lean
lemma exists_iwahoriHeckeHom_injective (ρ : Rep ℂ (GL (Fin N) F)) [IsSmoothRep ρ.ρ] (hϖ : v ϖ.1 =
  exp (-1)) : ∃ t, ∃ h :
  StrictMono _, Injective (iwahoriHeckeHom ρ ⟨t, h.monotone⟩)
```

## `IsExponent.apply_compactMean`

**Lemma**

For any parameter of type $\mathord{\text{IsExponent}}\left(\rho, \xi, l\right)$ $\mathord{\text{hl}}$, $l\left(\mathord{\text{compactMean}}\left(\mathord{\text{ρ.ρ}}, \mathord{\text{proIwahori}}, z\right)\right)$ equals $l\left(z\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hl}} : \mathord{\text{IsExponent}}\left(\rho, \xi, l\right), \\
l\left(\mathord{\text{compactMean}}\left(\mathord{\text{ρ.ρ}}, \mathord{\text{proIwahori}}, z\right)\right) = l\left(z\right)
\end{gathered}
$$

**Lean declaration (line 103)**

```lean
lemma IsExponent.apply_compactMean (hl : IsExponent ρ ξ l) : l (compactMean ρ.ρ proIwahori z) =
  l z
```

## `IsExponent.apply_proIwahori`

**Lemma**

For any parameter of type $\mathord{\text{IsExponent}}\left(\rho, \xi, l\right)$ $\mathord{\text{hl}}$, parameter $k$, parameter $z$, assuming $k$ belongs to $\mathord{\text{proIwahori}}$ (denoted by $\mathord{\text{hk}}$), $l\left(\rho\left(k, z\right)\right)$ equals $l\left(z\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hl}} : \mathord{\text{IsExponent}}\left(\rho, \xi, l\right),\; k,\; \mathord{\text{hk}} : k \in \mathord{\text{proIwahori}},\; z, \\
l\left(\rho\left(k, z\right)\right) = l\left(z\right)
\end{gathered}
$$

**Lean declaration (line 106)**

```lean
lemma IsExponent.apply_proIwahori (hl : IsExponent ρ ξ l) k (hk : k ∈ proIwahori) z : l (ρ k z) =
  l z
```

## `IsExponent.apply_diagGL_unit`

**Lemma**

For any parameter $z$, assuming For any parameter $a$, $v\left(t\left(a\right).1\right)$ equals $1$ (denoted by $\mathord{\text{ht}}$), $l\left(\rho\left(\mathord{\text{diagGL}}\left(t\right), z\right)\right)$ equals $\xi\left(t\right) \cdot l\left(z\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{ht}} : \forall\, a,\quad v\left(t\left(a\right).1\right) = 1,\; z, \\
l\left(\rho\left(\mathord{\text{diagGL}}\left(t\right), z\right)\right) = \xi\left(t\right) \cdot l\left(z\right)
\end{gathered}
$$

**Lean declaration (line 110)**

```lean
lemma IsExponent.apply_diagGL_unit (ht : ∀ a, v (t a).1 = 1) z : l (ρ (diagGL t) z) =
  ξ t * l z
```

## `IsExponent.apply_monomial_translate`

> Let (ξ, l) be an exponent, y fixed by a group containing the elements of the parahoric of c
> with diagonal ≡ 1 mod ϖ. Then l(ρ(t)ρ(σ)y) = ξ(t) l(ρ(σ)y) if σb < σa implies |t_{σb}| ≤
> |t_{σa}|, or c(a) ≤ c(b) and |ϖt_{σb}| ≤ |t_{σa}|.

**Lemma**

For any parameter of type $\mathord{\text{Rep}}\left(\mathbb{C}, \mathord{\text{GL}}\left(\mathord{\text{Fin}}\left(N\right), F\right)\right)$ $\rho$, parameter $y$, $\xi$, $l$, $t$, $K$, $c$, parameter of type $\mathord{\text{IsExponent}}\left(\rho, \xi, l\right)$ $\mathord{\text{hl}}$, parameter $\sigma$, assuming an instance of $\mathord{\text{IsSmoothRep}}\left(\mathord{\text{ρ.ρ}}\right)$ is available and $v\left(\mathord{\text{ϖ.1}}\right)$ equals $\mathord{\text{exp}}\left(-1\right)$ (denoted by $\mathord{\text{hϖ}}$) and $y$ belongs to $\mathord{\text{levelSpace}}\left(\mathord{\text{ρ.ρ}}, K\right)$ (denoted by $\mathord{\text{hz}}$) and For any parameter $g$, if ($g$ belongs to $\mathord{\text{blockParahoric}}\left(c\right)$ and (For any parameter $i$, $v\left(g\left(i, i\right) - 1\right)$ is less than $1$)), then $g$ belongs to $K$ (denoted by $o$) and For any parameter $a$, $b$, if $\sigma\left(b\right)$ is less than $\sigma\left(a\right)$, then $v\left(t\left(\sigma\left(b\right)\right).1\right)$ is less than or equal to $v\left(t\left(\sigma\left(a\right)\right).1\right)$ or ($c\left(\mathord{\text{a.1}}\right)$ is less than or equal to $c\left(\mathord{\text{b.1}}\right)$ and $v\left(t\left(\sigma\left(b\right)\right).1\right)$ is less than or equal to $v\left(t\left(\sigma\left(a\right)\right).1\right) \cdot \mathord{\text{exp}}\left(1\right)$) (denoted by $H$), $l\left(\rho\left(\mathord{\text{diagGL}}\left(t\right) \cdot \mathord{\text{permGL}}\left(\sigma\right), y\right)\right)$ equals $\xi\left(t\right) \cdot l\left(\rho\left(\mathord{\text{permGL}}\left(\sigma\right), y\right)\right)$.

$$
\begin{gathered}
\forall\, \rho : \mathord{\text{Rep}}\left(\mathbb{C}, \mathord{\text{GL}}\left(\mathord{\text{Fin}}\left(N\right), F\right)\right),\; \left[\mathord{\text{IsSmoothRep}}\left(\mathord{\text{ρ.ρ}}\right)\right],\; \mathord{\text{hϖ}} : v\left(\mathord{\text{ϖ.1}}\right) = \mathord{\text{exp}}\left(-1\right),\; y, \xi, l, t, K, c,\; \mathord{\text{hl}} : \mathord{\text{IsExponent}}\left(\rho, \xi, l\right),\; \mathord{\text{hz}} : y \in \mathord{\text{levelSpace}}\left(\mathord{\text{ρ.ρ}}, K\right),\; o : \forall\, g,\quad g \in \mathord{\text{blockParahoric}}\left(c\right) \land \left(\forall\, i,\quad v\left(g\left(i, i\right) - 1\right) < 1\right) \Longrightarrow g \in K,\; \sigma,\; H : \forall\, a, b,\quad \sigma\left(b\right) < \sigma\left(a\right) \Longrightarrow v\left(t\left(\sigma\left(b\right)\right).1\right) \le v\left(t\left(\sigma\left(a\right)\right).1\right) \lor c\left(\mathord{\text{a.1}}\right) \le c\left(\mathord{\text{b.1}}\right) \land v\left(t\left(\sigma\left(b\right)\right).1\right) \le v\left(t\left(\sigma\left(a\right)\right).1\right) \cdot \mathord{\text{exp}}\left(1\right), \\
l\left(\rho\left(\mathord{\text{diagGL}}\left(t\right) \cdot \mathord{\text{permGL}}\left(\sigma\right), y\right)\right) = \xi\left(t\right) \cdot l\left(\rho\left(\mathord{\text{permGL}}\left(\sigma\right), y\right)\right)
\end{gathered}
$$

**Lean declaration (line 117)**

```lean
lemma IsExponent.apply_monomial_translate {ρ : Rep ℂ (GL (Fin N) F)} [IsSmoothRep ρ.ρ] (hϖ : v ϖ.1 =
  exp (-1)) {y ξ l t K c} (hl : IsExponent ρ ξ l) (hz : y ∈ levelSpace ρ.ρ K) (o : ∀ {g},
  g ∈ blockParahoric c ∧ (∀ i, v (g i i - 1) < 1) → g ∈
  K) σ (H : ∀ a b, σ b < σ a → v (t (σ b)).1 ≤ v (t (σ a)).1 ∨ c a.1 ≤ c b.1 ∧ v (t (σ b)).1 ≤ v
  (t (σ a)).1 * exp 1) : l (ρ (diagGL t * permGL σ) y) = ξ t * l (ρ (permGL σ) y)
```

## Lean context

```lean
open Finset Equiv Fint Function IsLocalRing Matrix OrderDual Units Valued WithZero

attribute [local simp] Pi.mulSingle_apply transvectionGL_mem_proIwahori

variable {F W} [Field F] [Valued F ℤᵐ⁰] [CompactSpace 𝒪[F]] [AddCommGroup W] [Module ℂ W] {N} {ρ :
  Rep ℂ (GL (Fin N) F)} [IsSmoothRep ρ.ρ] {x c d} {g : GL (Fin N) F} {a b : Fin N} {φ : ρ →ₗ[ℂ] W}
  (h : a ⋖ b) {h' : a ≠ b} {ϖ : Fˣ} (hϖ : v ϖ.1 = exp (-1)) {y z ξ l t K} (hl : IsExponent ρ ξ l)

omit [CompactSpace 𝒪[F]] in

omit [CompactSpace 𝒪[F]] in

omit [CompactSpace 𝒪[F]] in

omit [CompactSpace 𝒪[F]] [IsSmoothRep ρ.ρ] in

omit [CompactSpace 𝒪[F]] in

omit [Valued F ℤᵐ⁰] [CompactSpace 𝒪[F]] in

omit [CompactSpace 𝒪[F]] in

include hl in
```
