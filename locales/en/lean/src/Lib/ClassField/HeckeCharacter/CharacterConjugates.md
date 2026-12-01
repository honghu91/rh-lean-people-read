# Mathematical notes on `CharacterConjugates.lean`

Source file `src/Lib/ClassField/HeckeCharacter/CharacterConjugates.lean`

Declarations identified: 20.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM
> field (known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).
> 
> This file: Existence, finiteness and algebraicity of tame algebraic characters of the norm-one
> torus. p-adic absolute value of an algebraic Hecke character is given by its weights. Conjugates of
> algebraic characters: modulus one, permuted weight, conjugated tame part.

## `isUnit_reduceAt_unitary`

**Lemma**

For any parameter $h$, $w$, $\mathord{\text{IsUnit}}\left(\mathord{\text{reduceAt}}\left(w, \left\langle \mathord{\text{u.1.2}}, h \right\rangle\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h, w, \\
\mathord{\text{IsUnit}}\left(\mathord{\text{reduceAt}}\left(w, \left\langle \mathord{\text{u.1.2}}, h \right\rangle\right)\right)
\end{gathered}
$$

**Lean declaration (line 18)**

```lean
@[simp↓] lemma isUnit_reduceAt_unitary h w : IsUnit (reduceAt w ⟨u.1.2, h⟩)
```

## `norm_map_unitary`

**Lemma**

$\left\lVert \varphi\left(\gamma\right) \right\rVert$ equals $1$.

$$
\left\lVert \varphi\left(\gamma\right) \right\rVert = 1
$$

**Lean declaration (line 21)**

```lean
lemma norm_map_unitary : ‖φ γ‖ = 1
```

## `norm_unitary_fst`

**Lemma**

For any parameter $v$, $\left\lVert \mathord{\text{u.1.1}}\left(v\right) \right\rVert$ equals $1$.

$$
\begin{gathered}
\forall\, v, \\
\left\lVert \mathord{\text{u.1.1}}\left(v\right) \right\rVert = 1
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
@[simp] lemma norm_unitary_fst v : ‖u.1.1 v‖ = 1
```

## `pow_torsionOrder_eq_one`

> Kronecker's theorem in a CM field E: an algebraic integer γ of E with γγ̄ = 1 satisfies γⁿ =
> 1, n the number of roots of unity in E.

**Lemma**

For any parameter of type $\mathord{\text{IsIntegral}}\left(\mathbb{Z}, \mathord{\text{γ.1}}\right)$ $h$, $\mathord{\text{γ.1}}^{\mathord{\text{torsionOrder}}\left(E\right)}$ equals $1$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsIntegral}}\left(\mathbb{Z}, \mathord{\text{γ.1}}\right), \\
\mathord{\text{γ.1}}^{\mathord{\text{torsionOrder}}\left(E\right)} = 1
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
lemma pow_torsionOrder_eq_one (h : IsIntegral ℤ γ.1) : γ.1 ^ torsionOrder E = 1
```

## `finprod_tame_eq_prod_reduceU1`

This declaration is shown in the original Lean. Complex summation or product index.

**Lean declaration (line 32)**

```lean
lemma finprod_tame_eq_prod_reduceU1 (hS : ∀ w ∉ S, ψ w = 1) h : ∏ᶠ w, ψ w (reduceAt w ⟨_, h⟩) =
  ∏ w ∈ S, ψ w (reduceU1 w ⟨u, h,
  nofun⟩) := finprod_eq_prod_of_mulSupport_subset _ (by simp_all [not_imp_comm, MulChar.one_apply])
```

## `exists_unitary_of_mem_rationalU1`

**Lemma**

For any parameter $u$, if $u$ belongs to $\mathord{\text{rationalU1}}$, then There exists parameter of type $\mathord{\text{unitary}}\left(E\right)$ $y$ such that $\mathord{\text{toAdele}}\left(\left(y : E\right)\right)$ equals $\mathord{\text{u.1}}$.

$$
\begin{gathered}
\forall\, u, \\
u \in \mathord{\text{rationalU1}}\;\Longrightarrow \\
\exists\, y : \mathord{\text{unitary}}\left(E\right),\quad \mathord{\text{toAdele}}\left(\left(y : E\right)\right) = \mathord{\text{u.1}}
\end{gathered}
$$

**Lean declaration (line 42)**

```lean
lemma exists_unitary_of_mem_rationalU1 {u} : u ∈ rationalU1 → ∃ y : unitary E, toAdele (y : E) =
  u.1
```

## `eq_of_mem_integralU1`

This declaration is shown in the original Lean. Complex summation or product index.

**Lean declaration (line 48)**

```lean
lemma eq_of_mem_integralU1 {f g : _ → ℂ} (hS : ∀ w ∉ S, ψ w = 1) (k : ∀ u a, f u = g u * ∏ᶠ w,
  ψ w (reduceAt w ⟨u.1.2, a⟩)) u (a : u ∈ integralU1 S) : f u =
  g u := by simp_all [a.1, finprod_tame_eq_prod_reduceU1 _ hS, reduceU1, a.2]
```

## `HasWeight.one`

**Typeclass instance**

provide an instance of $\mathord{\text{HasWeight}}\left(\left(E := E\right), 1, 0, 1\right)$.

$$
\mathord{\text{HasWeight}}\left(\left(E := E\right), 1, 0, 1\right)
$$

**Lean declaration (line 52)**

```lean
instance HasWeight.one : HasWeight (E := E) 1 0 1
```

## `HasWeight.mul`

**Lemma**

if $\mathord{\text{μ.HasWeight}}\left(e, \psi\right)$ holds and $\mathord{\text{ν.HasWeight}}\left(e', \mathord{\text{ψ'}}\right)$ holds, then $\left(\mu \cdot \nu\right).\mathord{\text{HasWeight}}\left(e + e', \psi \cdot \mathord{\text{ψ'}}\right)$ holds.

$$
\begin{gathered}
\mathord{\text{μ.HasWeight}}\left(e, \psi\right)\;\Longrightarrow \\
\mathord{\text{ν.HasWeight}}\left(e', \mathord{\text{ψ'}}\right)\;\Longrightarrow \\
\left(\mu \cdot \nu\right).\mathord{\text{HasWeight}}\left(e + e', \psi \cdot \mathord{\text{ψ'}}\right)
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
lemma HasWeight.mul : μ.HasWeight e ψ → ν.HasWeight e' ψ' → (μ * ν).HasWeight (e + e') (ψ * ψ')
```

## `HasWeight.inv`

**Typeclass instance**

Given an instance of $\mathord{\text{μ.HasWeight}}\left(e, \psi\right)$ is available, provide an instance of $\mu^{-1}.\mathord{\text{HasWeight}}\left(-e, \psi^{-1}\right)$.

$$
\mu^{-1}.\mathord{\text{HasWeight}}\left(-e, \psi^{-1}\right)
$$

**Lean declaration (line 58)**

```lean
instance HasWeight.inv [h : μ.HasWeight e ψ] : μ⁻¹.HasWeight (-e) ψ⁻¹
```

## `HasWeight.zpow`

**Lemma**

For any parameter of type $\mathord{\text{μ.HasWeight}}\left(e, \psi\right)$ $h$, integer $n$, $\left(\mu^{n}\right).\mathord{\text{HasWeight}}\left(n \cdot e, \psi^{n}\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{μ.HasWeight}}\left(e, \psi\right),\; n\in \mathbb{Z}, \\
\left(\mu^{n}\right).\mathord{\text{HasWeight}}\left(n \cdot e, \psi^{n}\right)
\end{gathered}
$$

**Lean declaration (line 61)**

```lean
lemma HasWeight.zpow (h : μ.HasWeight e ψ) (n : ℤ) : (μ ^ n).HasWeight (n • e) (ψ ^ n)
```

## `exists_hasWeight`

> Let ψ be trivial off a finite set. A homomorphism χ : U(1)(𝔸) → ℂ, trivial on rational
> points and equal to ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) on integral u, is a continuous unitary
> character of weight e and tame part ψ.

This declaration is shown in the original Lean. Complex summation or product index.

**Lean declaration (line 67)**

```lean
lemma exists_hasWeight (χ : _ →* ℂ) (h : rationalU1 ≤ χ.ker) (hS : ∀ w ∉ S, ψ w = 1) (k : ∀ u a, χ u
  = (∏ v, u.1.1 v ^ e v) * ∏ᶠ w, ψ w (reduceAt w ⟨u.1.2, a⟩)) : ∃ μ, HasWeight μ e ψ ∧ ∀ u, μ.1 u =
  χ u := ⟨⟨⟨χ.codRestrict _ fun u ↦ mem_sphere_zero_iff_norm.2 (((lift (rationalU1 ⊔ integralU1 S)
  (normHom.toMonoidHom.comp χ) (by simp_all [LE.le, eq_of_mem_integralU1 hS k])).isOfFinOrder
  (isOfFinOrder_of_finite ↑u)).eq_one (by simp)), .subtype_mk (continuous_of_continuousAt_one _
  (.congr (by fun_prop (disch := simp)) (.symm (.mono ((isOpen_integralU1 S).mem_nhds (by simp))
  (eq_of_mem_integralU1 hS k))))) _⟩, (ext <| @h · ·)⟩,
  ⟨S.finite_toSet.subset (by grind), k⟩, by tauto⟩
```

## `exists_hasWeight_of_prod_eq_one`

> Let ψ be trivial off a finite set S. If ∏_v Φ_v(u)^{e(v)} · ∏_{w∈S} ψ_w(u mod w) = 1 for
> every integer u of E with uū = 1, then some character of U(1)(𝔸), trivial on rational
> points, has weight e and tame part ψ.
> 
> Known result: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM
> field.

**Lemma**

assuming For any parameter $w$, if $w$ does not belong to $S$, then $\psi\left(w\right)$ equals $1$ (denoted by $\mathord{\text{hS}}$) and For any parameter of type $\mathord{\text{unitary}}\left(E\right)$ $u$, parameter $a$, $\left(\prod_{v} \Phi\left(v, \uparrow u\right)^{e\left(v\right)}\right) \cdot \left(\prod_{w \in S} \psi\left(w, \mathord{\text{reduceAt}}\left(w, \left\langle u, a \right\rangle\right)\right)\right)$ equals $1$ (denoted by $h$), There exists parameter $\mu$ such that $\mathord{\text{HasWeight}}\left(\mu, e, \psi\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hS}} : \forall\, w,\quad w \notin S \Longrightarrow \psi\left(w\right) = 1,\; h : \forall\, u : \mathord{\text{unitary}}\left(E\right),\;a,\quad \left(\prod_{v} \Phi\left(v, \uparrow u\right)^{e\left(v\right)}\right) \cdot \left(\prod_{w \in S} \psi\left(w, \mathord{\text{reduceAt}}\left(w, \left\langle u, a \right\rangle\right)\right)\right) = 1, \\
\exists\, \mu,\quad \mathord{\text{HasWeight}}\left(\mu, e, \psi\right)
\end{gathered}
$$

**Lean declaration (line 82)**

```lean
lemma exists_hasWeight_of_prod_eq_one (hS : ∀ w ∉ S, ψ w = 1) (h : ∀ (u : unitary E) a,
  (∏ v, Φ v ↑u ^ e v) * ∏ w ∈ S, ψ w (reduceAt w ⟨u, a⟩) = 1) : ∃ μ, HasWeight μ e ψ
```

## `tameChars`

> For a finite set S of finite places, the group of pairs (μ, ψ): μ a character of U(1)(𝔸) of
> weight 0 with tame part ψ, and ψ trivial outside S.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 92)**

```lean
noncomputable def tameChars (S : Finset (FinPlace E)) := ofDiv {μ : _ × _ | HasWeight μ.1 0 μ.2 ∧
  ∀ w ∉ S, μ.2 w = 1} ⟨1, .one, by simp⟩ fun _ a _ b ↦ ⟨a.1.mul b.1.inv, by simp_all⟩
```

## `exists_mem_tameChars`

> Every complex character of the class group of U(1) of tame level S, pulled back to U(1)(𝔸), is a
> character of weight 0 with tame part trivial outside S.

This declaration is shown in the original Lean. Unsupported symbol ⧸.

**Lean declaration (line 97)**

```lean
lemma exists_mem_tameChars (χ : _ ⧸ rationalU1 ⊔ integralU1 S →* ℂ) : ∃ μ : tameChars S, ∀ u,
  μ.1.1.1 u = χ u := by apply ((reindex_equiv (Pi.monoidHomMulEquiv ..).symm).2.1.1
  (exists_monoidHom_extend (.pi fun w : S ↦ reduceU1 w.1)
  ((χ.toHomUnits.comp _).domRestrict _) ⊥ fun u a ↦ ext (le_comap_mk' _ χ.ker (mem_sup_right
  ⟨u.2.1, (congr($a ⟨·, ·⟩))⟩)))).elim fun φ H ↦ (exists_hasWeight (ψ := updateFinset 1 S
  (.ofUnitHom <| φ ·)) (χ.comp _) (le_sup_left.trans (le_comap_mk' _ χ.ker)) ?h (congr($(H.2 ⟨·, ·,
  nofun⟩).1).symm.trans ?_)).elim fun _ ⟨h, k⟩ ↦ ⟨⟨(_, _), h, ?h⟩, k⟩ <;> simp_all
  [finprod_tame_eq_prod_reduceU1 (S := S), updateFinset, ← S.prod_attach, Pi.monoidHomMulEquiv]
```

## `finite_tameChars`

> There are finitely many characters of weight `0` and given tame level.

**Typeclass instance**

provide an instance of $\mathord{\text{Finite}}\left(\mathord{\text{tameChars}}\left(S\right)\right)$.

$$
\mathord{\text{Finite}}\left(\mathord{\text{tameChars}}\left(S\right)\right)
$$

**Lean declaration (line 107)**

```lean
instance finite_tameChars : Finite (tameChars S)
```

## `HasWeight.exists_pow_eq_prod`

> Let μ have weight e and tame part ψ, and let u ∈ U(1)(𝔸) have archimedean component 1. Then
> there are n > 0 and γ ∈ E with γγ̄ = 1, uⁿγ integral at all finite places, and μ(u)ⁿ = ∏_v
> Φ_v(γ)^{e(v)}.

**Lemma**

For any parameter of type $\mathord{\text{μ.HasWeight}}\left(e, \psi\right)$ $h$, assuming $\mathord{\text{u.1.1}}$ equals $1$ (denoted by $\mathord{\text{hu}}$), There exists parameter $n$ such that $n$ is greater than $0$ and (There exists parameter of type $\mathord{\text{unitary}}\left(E\right)$ $\gamma$ such that (For any parameter $w$, $\mathord{\text{Valued.v}}\left(\left(\mathord{\text{u.1.2}}^{n} \cdot \uparrow \gamma\right)\left(w\right)\right)$ equals $1$) and $\mathord{\text{μ.1}}\left(u\right)^{n}$ equals $\prod_{v} \Phi\left(v, \uparrow \gamma\right)^{e\left(v\right)}$).

$$
\begin{gathered}
\forall\, h : \mathord{\text{μ.HasWeight}}\left(e, \psi\right),\; \mathord{\text{hu}} : \mathord{\text{u.1.1}} = 1, \\
\exists\, n,\quad n > 0 \land \left(\exists\, \gamma : \mathord{\text{unitary}}\left(E\right),\quad \left(\forall\, w,\quad \mathord{\text{Valued.v}}\left(\left(\mathord{\text{u.1.2}}^{n} \cdot \uparrow \gamma\right)\left(w\right)\right) = 1\right) \land \mathord{\text{μ.1}}\left(u\right)^{n} = \prod_{v} \Phi\left(v, \uparrow \gamma\right)^{e\left(v\right)}\right)
\end{gathered}
$$

**Lean declaration (line 115)**

```lean
lemma HasWeight.exists_pow_eq_prod (h : μ.HasWeight e ψ) (hu : u.1.1 = 1) : ∃ n > 0, ∃ γ :
  unitary E, (∀ w, Valued.v ((u.1.2 ^ n * ↑γ) w) = 1) ∧ μ.1 u ^ n = ∏ v, Φ v ↑γ ^ e v
```

## `AutChar.HasWeight.norm_padic_eq_prod`

> If μ has weight e and a tame part, then for ι : ℂ → ℂ_p and every norm-one adele u trivial
> at infinity, |ι μ(u)| = ∏_τ |u_τ|^{−e(τ)}, u_τ the image of u at the prime induced by ι∘τ.

**Lemma**

For any parameter $E$, parameter of type $\mathord{\text{AutChar}}\left(E\right)$ $\mu$, parameter $e$, $\psi$, $p$, parameter of type $\mathord{\text{μ.HasWeight}}\left(e, \psi\right)$ $h$, parameter of type $\mathbb{C} \mathbin{\text{→+*}} \mathord{\text{ℂ\_}}\left[p\right]$ $\iota$, parameter $u$, assuming $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available and an instance of $\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)$ is available, if $\mathord{\text{u.1.1}}$ equals $1$, then $\left\lVert \iota\left(\mathord{\text{μ.1}}\left(u\right)\right) \right\rVert$ equals $\prod_{\tau} \left\lVert \mathord{\text{adeleExtension}}\left(\mathord{\text{ι.comp}}\left(\Phi\left(\tau\right)\right), \mathord{\text{u.1.2}}\right) \right\rVert^{-e\left(\tau\right)}$.

$$
\begin{gathered}
\forall\, E,\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; \mu : \mathord{\text{AutChar}}\left(E\right),\; e, \psi, p,\; \left[\mathord{\text{Fact}}\left(\mathord{\text{p.Prime}}\right)\right],\; h : \mathord{\text{μ.HasWeight}}\left(e, \psi\right),\; \iota : \mathbb{C} \mathbin{\text{→+*}} \mathord{\text{ℂ\_}}\left[p\right],\; u, \\
\mathord{\text{u.1.1}} = 1\;\Longrightarrow \\
\left\lVert \iota\left(\mathord{\text{μ.1}}\left(u\right)\right) \right\rVert = \prod_{\tau} \left\lVert \mathord{\text{adeleExtension}}\left(\mathord{\text{ι.comp}}\left(\Phi\left(\tau\right)\right), \mathord{\text{u.1.2}}\right) \right\rVert^{-e\left(\tau\right)}
\end{gathered}
$$

**Lean declaration (line 127)**

```lean
lemma AutChar.HasWeight.norm_padic_eq_prod {E} [Field E] [CMType E] {μ : AutChar E} {e ψ p}
  [Fact p.Prime] (h : μ.HasWeight e ψ) (ι : ℂ →+* ℂ_[p]) u : u.1.1 = 1 → ‖ι (μ.1 u)‖ = ∏ τ,
  ‖adeleExtension (ι.comp (Φ τ)) u.1.2‖ ^ (-e τ)
```

## `AutChar.HasWeight.norm_map_eq_one`

> Let μ have weight e and tame part ψ. If u ∈ U(1)(𝔸) has archimedean component 1, then
> |σ(μ(u))| = 1 for every ring homomorphism σ : ℂ → ℂ.

**Lemma**

For any parameter $u$, parameter $F$, parameter of type $F$ $\sigma$, assuming an instance of $\mathord{\text{μ.HasWeight}}\left(e, \psi\right)$ is available and $\mathord{\text{u.1.1}}$ equals $1$ (denoted by $\mathord{\text{hu}}$) and an instance of $\mathord{\text{FunLike}}\left(F, \mathbb{C}, \mathbb{C}\right)$ is available and an instance of $\mathord{\text{RingHomClass}}\left(F, \mathbb{C}, \mathbb{C}\right)$ is available, $\left\lVert \sigma\left(\mathord{\text{μ.1}}\left(u\right)\right) \right\rVert$ equals $1$.

$$
\begin{gathered}
\forall\, \left[h : \mathord{\text{μ.HasWeight}}\left(e, \psi\right)\right],\; u,\; \mathord{\text{hu}} : \mathord{\text{u.1.1}} = 1,\; F,\; \left[\mathord{\text{FunLike}}\left(F, \mathbb{C}, \mathbb{C}\right)\right],\; \left[\mathord{\text{RingHomClass}}\left(F, \mathbb{C}, \mathbb{C}\right)\right],\; \sigma : F, \\
\left\lVert \sigma\left(\mathord{\text{μ.1}}\left(u\right)\right) \right\rVert = 1
\end{gathered}
$$

**Lean declaration (line 140)**

```lean
lemma AutChar.HasWeight.norm_map_eq_one [h : μ.HasWeight e ψ] u (hu : u.1.1 = 1) {F} [FunLike F ℂ ℂ]
  [RingHomClass F ℂ ℂ] (σ : F) : ‖σ (μ.1 u)‖ = 1
```

## `AutChar.HasWeight.exists_conj`

> Let μ have weight e and tame part ψ, and let σ ∈ Aut ℂ permute the CM type: σ∘Φ_v =
> Φ_{p(v)}. Then some ν has weight e∘p⁻¹, tame part σ∘ψ, and ν(u) = σ(μ(u)) whenever u has
> archimedean component 1.

**Lemma**

For any parameter of type $\mathord{\text{μ.HasWeight}}\left(e, \psi\right)$ $h$, parameter of type $\mathbb{C} \mathbin{\text{≃+*}} \mathbb{C}$ $\sigma$, parameter of type $\mathord{\text{\_}} \simeq \mathord{\text{\_}}$ $p$, assuming For any parameter $v$, $x$, $\sigma\left(\Phi\left(v, x\right)\right)$ equals $\Phi\left(p\left(v\right), x\right)$ (denoted by $\mathord{\text{he}}$), There exists parameter $\nu$ such that $\mathord{\text{HasWeight}}\left(\nu, e \circ \mathord{\text{p.symm}}, \left(\psi\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.ringHomComp}}\left(\sigma\right)\right)\right)$ holds and (For any parameter $u$, if $\mathord{\text{u.1.1}}$ equals $1$, then $\mathord{\text{ν.1}}\left(u\right)$ equals $\sigma\left(\mathord{\text{μ.1}}\left(u\right)\right)$).

$$
\begin{gathered}
\forall\, h : \mathord{\text{μ.HasWeight}}\left(e, \psi\right),\; \sigma : \mathbb{C} \mathbin{\text{≃+*}} \mathbb{C},\; p : \mathord{\text{\_}} \simeq \mathord{\text{\_}},\; \mathord{\text{he}} : \forall\, v, x,\quad \sigma\left(\Phi\left(v, x\right)\right) = \Phi\left(p\left(v\right), x\right), \\
\exists\, \nu,\quad \mathord{\text{HasWeight}}\left(\nu, e \circ \mathord{\text{p.symm}}, \left(\psi\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.ringHomComp}}\left(\sigma\right)\right)\right) \land \left(\forall\, u,\quad \mathord{\text{u.1.1}} = 1 \Longrightarrow \mathord{\text{ν.1}}\left(u\right) = \sigma\left(\mathord{\text{μ.1}}\left(u\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 148)**

```lean
lemma AutChar.HasWeight.exists_conj (h : μ.HasWeight e ψ) {σ : ℂ ≃+* ℂ} {p : _ ≃ _} (he : ∀ v x,
  σ (Φ v x) = Φ (p v) x) : ∃ ν, HasWeight ν (e ∘ p.symm) (ψ · |>.ringHomComp σ) ∧ ∀ u, u.1.1 = 1 →
  ν.1 u = σ (μ.1 u)
```

## Lean context

```lean
open NumberField Units QuotientGroup Unitary Subgroup Circle CStarRing Function

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ψ ψ' : ∀ w : FinPlace E, MulChar
  (ResField w) ℂ} (u : unitary (𝔸 E)) (φ : E →+* ℂ) (γ : unitary E) {S : Finset (FinPlace E)}

end

variable {E : Type*} [Field E] [CMType E] {ψ ψ' : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
  (u : unitary (𝔸 E)) (φ : E →+* ℂ) (γ : unitary E) {S : Finset (FinPlace E)} {μ ν : AutChar E}
  {e : NumberField.InfinitePlace E → ℤ} {e' : NumberField.InfinitePlace E → ℤ}

namespace AutChar

end AutChar

variable {E : Type _} [Field E] [CMType E] {μ : AutChar E} {e : NumberField.InfinitePlace E → ℤ}
  {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
```
