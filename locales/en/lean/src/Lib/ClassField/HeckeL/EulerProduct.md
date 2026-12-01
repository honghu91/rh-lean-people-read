# Mathematical notes on `EulerProduct.lean`

Source file `src/Lib/ClassField/HeckeL/EulerProduct.lean`

Declarations identified: 42.
Declarations shown in the original Lean: 14.

See the Lean context at the end for file-level parameters and notation.

> Part of: Hecke L-functions: Euler product, continuation to s = 1, non-vanishing, prime densities
> (known result; see Lib.ClassField.HeckeL.HeckeContinuation).
> 
> Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes (known
> result; see Lib.ClassField.Places.LocalFrobenius).
> 
> This file: Finite ideles: principal, local, S-ideles, openness, compactness, almost-everywhere
> unramified characters. Euler products over primes of a number field, Dirichlet density, Dirichlet
> series identity.

## `principalIdele`

> The diagonal homomorphism from K^× to the finite ideles of K.

**Abbreviation**

define $\mathord{\text{principalIdele}}$ as $\mathord{\text{map}}\left(\mathord{\text{algebraMap}}\left(K, \mathord{\text{𝔸f}}\left(K\right)\right).1\right)$.

$$
\mathord{\text{principalIdele}} = \mathord{\text{map}}\left(\mathord{\text{algebraMap}}\left(K, \mathord{\text{𝔸f}}\left(K\right)\right).1\right)
$$

**Lean declaration (line 21)**

```lean
abbrev principalIdele := map (algebraMap K (𝔸f K)).1
```

## `locIdele`

> The homomorphism sending x ∈ K_v^× to the finite idele with component x at v and 1
> elsewhere.

**Definition**

define $\mathord{\text{locIdele}}$ as $\mathord{\text{unitsMapNonUnital}}\left(\mathord{\text{singleAdele}}\left(v\right)\right)$ with values of type $\mathord{\text{LocField}}\left(v, \mathord{\text{ˣ}}\right) \mathbin{\text{→*}} \mathord{\text{𝔸f}}\left(K, \mathord{\text{ˣ}}\right)$.

$$
\mathord{\text{locIdele}} = \mathord{\text{unitsMapNonUnital}}\left(\mathord{\text{singleAdele}}\left(v\right)\right)
$$

**Lean declaration (line 27)**

```lean
def locIdele : (LocField v)ˣ →* (𝔸f K)ˣ := unitsMapNonUnital (singleAdele v)
```

## `finIdeleIncl`

> The homomorphism from the finite ideles of K to the units of `𝔸` K sending a to (1, a),
> with component 1 at every infinite place.

**Abbreviation**

define $\mathord{\text{finIdeleIncl}}$ as $\mathord{\text{map}}\left(\mathord{\text{.inr}}\,\ldots\right)$ with values of type $\mathord{\text{𝔸f}}\left(K, \mathord{\text{ˣ}}\right) \mathbin{\text{→*}} \mathord{\text{𝔸}}\left(K, \mathord{\text{ˣ}}\right)$.

$$
\mathord{\text{finIdeleIncl}} = \mathord{\text{map}}\left(\mathord{\text{.inr}}\,\ldots\right)
$$

**Lean declaration (line 31)**

```lean
abbrev finIdeleIncl : (𝔸f K)ˣ →* (𝔸 K)ˣ := map (.inr ..)
```

## `locFullIdele`

> For a finite place v of K, the homomorphism from K_v^× to the ideles of K placing x at v and
> 1 at all other places, finite and infinite.

**Definition**

define $\mathord{\text{locFullIdele}}$ as $\mathord{\text{finIdeleIncl.comp}}\left(\mathord{\text{unitsMapNonUnital}}\left(\mathord{\text{singleAdele}}\left(v\right)\right)\right)$.

$$
\mathord{\text{locFullIdele}} = \mathord{\text{finIdeleIncl.comp}}\left(\mathord{\text{unitsMapNonUnital}}\left(\mathord{\text{singleAdele}}\left(v\right)\right)\right)
$$

**Lean declaration (line 35)**

```lean
def locFullIdele := finIdeleIncl.comp (unitsMapNonUnital (singleAdele v))
```

## `ideleAt`

> The homomorphism sending a finite idele to its component in K_v^×.

**Definition**

define $\mathord{\text{ideleAt}}$ as $\mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(v\right).1\right)$.

$$
\mathord{\text{ideleAt}} = \mathord{\text{map}}\left(\mathord{\text{evalAt}}\left(v\right).1\right)
$$

**Lean declaration (line 38)**

```lean
def ideleAt := map (evalAt v).1
```

## `idelesUnitOff`

> The group of finite ideles of K whose components at all places outside S are units.

This declaration is shown in the original Lean. Unsupported term ⨅.

**Lean declaration (line 41)**

```lean
def idelesUnitOff := ⨅ v ∉ S, ((map Valued.v.toMonoidHom).comp (ideleAt v)).ker
```

## `locIdele_same`

**Lemma**

For any parameter $x$, $\mathord{\text{locIdele}}\left(v, x\right).1\left(v\right)$ equals $x$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{locIdele}}\left(v, x\right).1\left(v\right) = x
\end{gathered}
$$

**Lean declaration (line 43)**

```lean
@[simp] lemma locIdele_same x : (locIdele v x).1 v = x
```

## `ideleAt_locIdele`

**Lemma**

For any parameter $x$, $\mathord{\text{ideleAt}}\left(v, \mathord{\text{locIdele}}\left(v, x\right)\right)$ equals $x$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{ideleAt}}\left(v, \mathord{\text{locIdele}}\left(v, x\right)\right) = x
\end{gathered}
$$

**Lean declaration (line 45)**

```lean
@[simp] lemma ideleAt_locIdele x : ideleAt v (locIdele v x) = x
```

## `continuous_ideleAt`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{ideleAt}}\left(v\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{ideleAt}}\left(v\right)\right)
$$

**Lean declaration (line 47)**

```lean
@[fun_prop] lemma continuous_ideleAt : Continuous (ideleAt v)
```

## `finite_idele_val_ne_one`

**Lemma**

$\left\{ v \;\middle|\; \mathord{\text{Valued.v}}\left(\mathord{\text{a.1}}\left(v\right)\right) \ne 1 \right\}.\mathord{\text{Finite}}$ holds.

$$
\left\{ v \;\middle|\; \mathord{\text{Valued.v}}\left(\mathord{\text{a.1}}\left(v\right)\right) \ne 1 \right\}.\mathord{\text{Finite}}
$$

**Lean declaration (line 49)**

```lean
lemma finite_idele_val_ne_one : {v | Valued.v (a.1 v) ≠ 1}.Finite
```

## `coe_idelesUnitOff_empty`

This declaration is shown in the original Lean. Unsupported symbol ∅.

**Lean declaration (line 52)**

```lean
lemma coe_idelesUnitOff_empty : idelesUnitOff ∅ = (Ô K).units := by ext; simp [idelesUnitOff, mem_Ô,
                    forall_and, (Ô K).mem_units_iff, ← mabs_le_one, mabs_le', ← map_inv]; rfl
```

## `isOpen_idelesUnitOff`

**Lemma**

$\mathord{\text{idelesUnitOff}}\left(S\right).\mathord{\text{IsOpen}}$ holds.

$$
\mathord{\text{idelesUnitOff}}\left(S\right).\mathord{\text{IsOpen}}
$$

**Lean declaration (line 55)**

```lean
lemma isOpen_idelesUnitOff : (idelesUnitOff S).IsOpen
```

## `locIdele_of_ne`

**Lemma**

For any parameter $x$, assuming $w$ does not equal $v$ (denoted by $h$), $\mathord{\text{locIdele}}\left(v, x\right).1\left(w\right)$ equals $1$.

$$
\begin{gathered}
\forall\, h : w \ne v,\; x, \\
\mathord{\text{locIdele}}\left(v, x\right).1\left(w\right) = 1
\end{gathered}
$$

**Lean declaration (line 60)**

```lean
@[simp] lemma locIdele_of_ne (h : w ≠ v) x : (locIdele v x).1 w = 1
```

## `ideleAt_locIdele_of_ne`

**Lemma**

For any parameter $x$, assuming $w$ does not equal $v$ (denoted by $h$), $\mathord{\text{ideleAt}}\left(w, \mathord{\text{locIdele}}\left(v, x\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, h : w \ne v,\; x, \\
\mathord{\text{ideleAt}}\left(w, \mathord{\text{locIdele}}\left(v, x\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
@[simp] lemma ideleAt_locIdele_of_ne (h : w ≠ v) x : ideleAt w (locIdele v x) = 1
```

## `mem_idelesUnitOff`

**Lemma**

$a$ belongs to $\mathord{\text{idelesUnitOff}}\left(S\right)$ if and only if (For any parameter $v$, if $v$ does not belong to $S$, then $\mathord{\text{Valued.v}}\left(\mathord{\text{a.1}}\left(v\right)\right)$ equals $1$).

$$
a \in \mathord{\text{idelesUnitOff}}\left(S\right) \iff \left(\forall\, v,\quad v \notin S \Longrightarrow \mathord{\text{Valued.v}}\left(\mathord{\text{a.1}}\left(v\right)\right) = 1\right)
$$

**Lean declaration (line 65)**

```lean
@[simp] lemma mem_idelesUnitOff : a ∈ idelesUnitOff S ↔ ∀ v ∉ S, Valued.v (a.1 v) = 1
```

## `idelesUnitOff_mono`

**Lemma**

For any parameter $T$, if $S$ is contained in $T$, then $\mathord{\text{idelesUnitOff}}\left(S\right)$ is less than or equal to $\mathord{\text{idelesUnitOff}}\left(T\right)$.

$$
\begin{gathered}
\forall\, T, \\
S \subseteq T\;\Longrightarrow \\
\mathord{\text{idelesUnitOff}}\left(S\right) \le \mathord{\text{idelesUnitOff}}\left(T\right)
\end{gathered}
$$

**Lean declaration (line 68)**

```lean
lemma idelesUnitOff_mono {T} : S ⊆ T → idelesUnitOff S ≤ idelesUnitOff T
```

## `isCompact_idelesUnitOff_empty`

This declaration is shown in the original Lean. Expected ), found ∅.

**Lean declaration (line 70)**

```lean
lemma isCompact_idelesUnitOff_empty : IsCompact (SetLike.coe (@idelesUnitOff K _ _ ∅)) :=
  coe_idelesUnitOff_empty.substr ((Ô K).units_isCompact isCompact_Ô)
```

## `principalIdele_mem_idelesUnitOff`

**Lemma**

For any parameter $x$, $\mathord{\text{principalIdele}}\left(x\right)$ belongs to $\mathord{\text{idelesUnitOff}}\left(S\right)$ if and only if $x$ belongs to $\mathord{\text{S.unit}}\left(K\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{principalIdele}}\left(x\right) \in \mathord{\text{idelesUnitOff}}\left(S\right) \iff x \in \mathord{\text{S.unit}}\left(K\right)
\end{gathered}
$$

**Lean declaration (line 73)**

```lean
lemma principalIdele_mem_idelesUnitOff {x} : principalIdele x ∈ idelesUnitOff S ↔
  x ∈ S.unit K
```

## `exists_finset_cover_mulSupport_ideleAt`

This declaration is shown in the original Lean. Expected ), found ∅.

**Lean declaration (line 76)**

```lean
lemma exists_finset_cover_mulSupport_ideleAt {U} (h : IsOpen U) (e : 1 ∈ U) : ∃ T :
  Finset (FinPlace K), (idelesUnitOff ∅).carrier \ U ⊆ ⋃ v ∈ T, (ideleAt v).ker.carrierᶜ :=
  (isCompact_idelesUnitOff_empty.diff h).elim_finite_subcover _
  (continuous_ideleAt · |>.isOpen_mulSupport) fun a b ↦ by
  simpa [ideleAt, ← val_inj, DFunLike.ext_iff] using (by grind : a ≠ 1)
```

## `mem_of_locIdele_mem`

> A closed subgroup H of the finite ideles contains a as soon as it contains, for every place
> v, the idele with component a_v at v and 1 elsewhere.

**Lemma**

For any parameter of type $\mathord{\text{Subgroup}}\left(\mathord{\text{\_}}\right)$ $H$, parameter of type $\mathord{\text{IsClosed}}\left(\mathord{\text{H.carrier}}\right)$ $h$, assuming For any parameter $v$, $\mathord{\text{locIdele}}\left(v, \mathord{\text{ideleAt}}\left(v, a\right)\right)$ belongs to $H$ (denoted by $\mathord{\text{ha}}$), $a$ belongs to $H$.

$$
\begin{gathered}
\forall\, H : \mathord{\text{Subgroup}}\left(\mathord{\text{\_}}\right),\; h : \mathord{\text{IsClosed}}\left(\mathord{\text{H.carrier}}\right),\; \mathord{\text{ha}} : \forall\, v,\quad \mathord{\text{locIdele}}\left(v, \mathord{\text{ideleAt}}\left(v, a\right)\right) \in H, \\
a \in H
\end{gathered}
$$

**Lean declaration (line 84)**

```lean
lemma mem_of_locIdele_mem {H : Subgroup _} (h : IsClosed H.carrier) (ha : ∀ v,
  locIdele v (ideleAt v a) ∈ H) : a ∈ H
```

## `locIdele_mem_idelesUnitOff`

**Lemma**

For any parameter $x$, parameter $S$, assuming $\mathord{\text{Valued.v}}\left(\mathord{\text{x.1}}\right)$ equals $1$ (denoted by $h$), $\mathord{\text{locIdele}}\left(v, x\right)$ belongs to $\mathord{\text{idelesUnitOff}}\left(S\right)$.

$$
\begin{gathered}
\forall\, x,\; h : \mathord{\text{Valued.v}}\left(\mathord{\text{x.1}}\right) = 1,\; S, \\
\mathord{\text{locIdele}}\left(v, x\right) \in \mathord{\text{idelesUnitOff}}\left(S\right)
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
lemma locIdele_mem_idelesUnitOff {x} (h : Valued.v x.1 = 1) {S} :
  locIdele v x ∈ idelesUnitOff S
```

## `IsTotallyPositive`

> Property of an element x of a field K: φ(x) > 0 for every ring homomorphism φ: K → ℝ.

**Definition of the proposition**

For any parameter $x$, For any parameter of type $K \mathbin{\text{→+*}} \mathbb{R}$ $\varphi$, $0$ is less than $\varphi\left(x\right)$.

$$
\begin{gathered}
\forall\, x, \\
\forall\, \varphi : K \mathbin{\text{→+*}} \mathbb{R}, \\
0 < \varphi\left(x\right)
\end{gathered}
$$

**Lean declaration (line 95)**

```lean
def IsTotallyPositive x := ∀ φ : K →+* ℝ, 0 < φ x
```

## `eventually_unramified`

> A homomorphism ψ with open kernel from the finite ideles of K to a commutative group is
> trivial on the local units at all but finitely many finite places.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 99)**

```lean
lemma eventually_unramified {C} [CommGroup C] (ψ : (𝔸f K)ˣ →* C) (h : ψ.ker.IsOpen) :
    ∀ᶠ v in .cofinite, ∀ x, Valued.v x.1 = 1 → ψ (locIdele v x) = 1 :=
  (exists_finset_cover_mulSupport_ideleAt h ψ.map_one).rec (·.finite_toSet.subset ∘ by
  simp [subset_def, -mem_idelesUnitOff]; grind [locIdele_mem_idelesUnitOff, ideleAt_locIdele_of_ne])
```

## `IsHeckeOfType`

> The character ψ of the finite ideles is the finite part of a Hecke character of type n: its
> kernel is open and ψ(x) ∏_w (Φ_w(x)/|Φ_w(x)|)^{n_w} = 1 on K^×.

**Definition of the proposition**

assuming an instance of $\mathord{\text{PlaceEmbedding}}\left(K\right)$ is available, $\mathord{\text{ψ.ker.IsOpen}}$ holds and (For any parameter $x$, $\psi\left(\mathord{\text{principalIdele}}\left(x\right)\right) \cdot \left(\prod_{w} \frac{\Phi\left(w, \mathord{\text{x.1}}\right)}{\left\lVert \Phi\left(w, x\right) \right\rVert}^{n\left(w\right)}\right)$ equals $1$).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{PlaceEmbedding}}\left(K\right)\right], \\
\mathord{\text{ψ.ker.IsOpen}} \land \left(\forall\, x,\quad \psi\left(\mathord{\text{principalIdele}}\left(x\right)\right) \cdot \left(\prod_{w} \frac{\Phi\left(w, \mathord{\text{x.1}}\right)}{\left\lVert \Phi\left(w, x\right) \right\rVert}^{n\left(w\right)}\right) = 1\right)
\end{gathered}
$$

**Lean declaration (line 111)**

```lean
def IsHeckeOfType [PlaceEmbedding K] := ψ.ker.IsOpen ∧ ∀ x, ψ (principalIdele x) * ∏ w,
  (Φ w x.1 / ‖Φ w x‖) ^ n w = 1
```

## `CharUnramifiedAt`

> The condition that the finite idele character ψ is trivial on the local units at the finite
> place v.

**Definition of the proposition**

For any parameter $v$, For any parameter $u$, if $\mathord{\text{Valued.v}}\left(\mathord{\text{u.1}}\right)$ equals $1$, then $\psi\left(\mathord{\text{locIdele}}\left(v, u\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, v, \\
\forall\, u, \\
\mathord{\text{Valued.v}}\left(\mathord{\text{u.1}}\right) = 1\;\Longrightarrow \\
\psi\left(\mathord{\text{locIdele}}\left(v, u\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 116)**

```lean
def CharUnramifiedAt v := ∀ u, Valued.v u.1 = 1 → ψ (locIdele v u) = 1
```

## `heckeCoeff`

> The function on finite places sending v outside S to the value of ψ at the local idele of
> the chosen uniformiser at v, and v in S to 0.

**Definition**

Given parameter $S$, define $\mathord{\text{heckeCoeff}}\left(S\right)$ as $\mathord{\text{indicator}}\left(\mathord{\text{Sᶜ}}, v \mapsto \psi\left(\mathord{\text{locIdele}}\left(v, \mathord{\text{uniformizer}}\left(v\right)\right)\right).1\right)$.

$$
\mathord{\text{heckeCoeff}}\left(S\right) = \mathord{\text{indicator}}\left(\mathord{\text{Sᶜ}}, v \mapsto \psi\left(\mathord{\text{locIdele}}\left(v, \mathord{\text{uniformizer}}\left(v\right)\right)\right).1\right)
$$

**Lean declaration (line 120)**

```lean
def heckeCoeff S := indicator Sᶜ fun v ↦ (ψ (locIdele v (uniformizer v))).1
```

## `eulerProd`

> The Euler product exp(−∑_v log(1 − a_v q_v^{−s})) over the primes of K, a function of real s
> > 1, extended to s = 1 by the limit from the right.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 124)**

```lean
def eulerProd := extendFrom (.Ioi 1) fun s : ℝ ↦ (-∑' v, (1 + -(a v * v.q ^ (-s : ℂ))).log).exp
```

## `HasPrimeDensity`

> The family a has density l over primes of degree one: ∑ a_v q_v^{−s}, over v of prime norm,
> converges and equals −l log(s − 1) + O(1) as s ↓ 1.

This declaration is shown in the original Lean. Unsupported term >.

**Lean declaration (line 128)**

```lean
def HasPrimeDensity l := ∃ x, x =O[𝓝[>] 1] (1 : ℝ → ℝ) ∧ ∀ᶠ s : ℝ in 𝓝[>] 1,
  HasSum (fun v ↦ ite v.q.Prime (a v) 0 * v.q ^ (-s : ℂ)) (x s - l * (s - 1).log)
```

## `sum_inv_minFac_sq_le_finrank`

> For any finite set u of primes of K, the sum over v ∈ u of p_v⁻², with p_v the least prime
> factor of q_v, is at most [K : ℚ].

**Lemma**

For any parameter of type $\mathord{\text{Finset}}\left(\mathord{\text{FinPlace}}\left(K\right)\right)$ $u$, $\sum_{v \in u} \left(\mathord{\text{v.q.minFac}}^{2} : \mathbb{R}\right)^{-1}$ is less than or equal to $\mathord{\text{finrank}}\left(\mathbb{Q}, K\right)$.

$$
\begin{gathered}
\forall\, u : \mathord{\text{Finset}}\left(\mathord{\text{FinPlace}}\left(K\right)\right), \\
\sum_{v \in u} \left(\mathord{\text{v.q.minFac}}^{2} : \mathbb{R}\right)^{-1} \le \mathord{\text{finrank}}\left(\mathbb{Q}, K\right)
\end{gathered}
$$

**Lean declaration (line 136)**

```lean
lemma sum_inv_minFac_sq_le_finrank (u : Finset (FinPlace K)) : ∑ v ∈ u, (v.q.minFac ^ 2 : ℝ)⁻¹ ≤
  finrank ℚ K
```

## `summable_absNorm_rpow`

**Lemma**

assuming $1$ is less than $s$ (denoted by $\mathord{\text{hs}}$), $\mathord{\text{Summable}}\left(\left(\left(\mathord{\text{absNorm}}\left(\mathord{\cdot}\right)^{-s} : \mathord{\text{Ideal}}\left(\mathord{\text{𝓞}}\left(K\right)\right) \to \mathbb{R}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hs}} : 1 < s, \\
\mathord{\text{Summable}}\left(\left(\left(\mathord{\text{absNorm}}\left(\mathord{\cdot}\right)^{-s} : \mathord{\text{Ideal}}\left(\mathord{\text{𝓞}}\left(K\right)\right) \to \mathbb{R}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 155)**

```lean
lemma summable_absNorm_rpow (hs : 1 < s) : Summable (absNorm · ^ (-s) : Ideal (𝓞 K) → ℝ)
```

## `log_euler_factor_bounds`

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 164)**

```lean
lemma log_euler_factor_bounds {σ} (hσ : 1 ≤ σ) (hs : σ ≤
  s) v : let w := -(a v * v.q ^ (-s : ℂ)); ‖log (1 + w) - ite v.q.Prime w 0‖ ≤ 2 /
    v.q.minFac ^ 2 ∧ 1 + w ∈ slitPlane ∧ ‖log (1 + w)‖ ≤ 2 * v.q ^ (-σ) := by
  intro w
  have H {t} (h : t ≤ s) : ‖w‖ ≤ v.q ^ (-t) := by simp [w]; grw [ha, h] <;> bound
  have g := by simpa using H (hσ.trans hs)
  have h := g.trans (inv_anti₀ two_pos (mod_cast v.one_lt_q))
  refine ⟨?_, by grind [mem_slitPlane_of_norm_lt_one, norm_log_one_add_half_le_self, norm_nonneg]⟩
  split <;> [grw [norm_log_one_add_sub_self_le, g, h]; grw [sub_zero, norm_log_one_add_half_le_self,
    g, ← v.q.minFac_sq_le_self]] <;> simp [field, *] <;> bound
```

## `eulerProd_eq_exp`

> If |a_v| ≤ 1 and s > 1, the series ∑_v log(1 − a_v q_v^{−s}) converges, its sum is
> continuous at s, and `eulerProd` at s is the exponential of minus this sum.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 177)**

```lean
@[local simp] lemma eulerProd_eq_exp (hs : 1 <
  s) : let l (s : ℝ) v := log (1 + -(a v * v.q ^ (-s : ℂ)))
  eulerProd a s = exp (-∑' v, l s v) ∧ Summable (l s) ∧ ContinuousAt (-∑' v, l · v) s := by
  have ⟨σ, h, h'⟩ := exists_between hs
  choose _ A B using (log_euler_factor_bounds (s := ·) ha h.le)
  refine (fun C ↦ ⟨extendFrom_eq (subset_closure hs) (tendsto_inf_left C.cexp), .of_norm_bounded ?S
    (B s h'.le), C⟩) (tendsto_tsum_of_dominated_convergence ?S
    (clog (by fun_prop (disch := simp)) <| A s h'.le ·) (.mono (le_mem_nhds h') B)).neg
  apply ((summable_absNorm_rpow h).comp_injective asIdeal_injective).mul_left
```

## `hasProd_eulerProd`

> If |a_v| ≤ 1 for all primes v of K and s > 1 is real, the Euler product ∏_v (1 − a_v
> q_v^{−s})^{−1} converges unconditionally to the value of `eulerProd` for a at s.

**Lemma**

assuming $1$ is less than $s$ (denoted by $\mathord{\text{hs}}$), $\mathord{\text{HasProd}}\left(v \mapsto \left(1 - a\left(v\right) \cdot \mathord{\text{v.q}}^{\left(-s : \mathbb{C}\right)}\right)^{-1}, \mathord{\text{eulerProd}}\left(a, s\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hs}} : 1 < s, \\
\mathord{\text{HasProd}}\left(v \mapsto \left(1 - a\left(v\right) \cdot \mathord{\text{v.q}}^{\left(-s : \mathbb{C}\right)}\right)^{-1}, \mathord{\text{eulerProd}}\left(a, s\right)\right)
\end{gathered}
$$

**Lean declaration (line 189)**

```lean
lemma hasProd_eulerProd (hs : 1 < s) : HasProd (fun v ↦ (1 - a v * v.q ^ (-s : ℂ))⁻¹)
  (eulerProd a s)
```

## `eulerProd_erase`

> For |a_v| ≤ 1, Q finite and P(s) = ∏_{w∈Q}(1 − a_w q_w^{−s}): P is analytic at the real
> point 1, P(1) ≠ 0, and for real s > 1 putting the coefficients at Q to zero multiplies the
> Euler product by P(s).

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 196)**

```lean
lemma eulerProd_erase Q : let P s := ∏ w ∈ Q, (1 - a w * w.q ^ (-s))
  AnalyticAt ℝ (P ∘ ofReal) 1 ∧ P 1 ≠ 0 ∧ ∀ s > 1, eulerProd (indicator Qᶜ a) s = eulerProd a s * P
    s := ⟨.comp (.restrictScalars (𝕜' := ℂ) (by fun_prop (disch := simp))) (ofRealCLM.analyticAt 1),
  prod_ne_zero_iff.2 fun w _ ↦ slitPlane_ne_zero (log_euler_factor_bounds ha le_rfl le_rfl w).2.1,
  fun s hs ↦ ((hasProd_eulerProd (by simp [indicator]; bound) hs).unique
  ((hasProd_eulerProd ha hs).congr_cofinite₀ (s := Q) (by simp [sub_eq_add_neg,
  log_euler_factor_bounds ha hs.le, -cpow_neg]) (by aesop))).trans (by aesop)⟩
```

## `hasPrimeDensity_of_tendsto`

> If |a_v| ≤ 1 and (s − 1)^l times the Euler product of a tends to some c ≠ 0 as real s ↓ 1, then
> a has density l over the primes of degree one.

This declaration is shown in the original Lean. Unsupported term >.

**Lean declaration (line 206)**

```lean
lemma hasPrimeDensity_of_tendsto {c} (hc : c ≠ 0) (h : Tendsto (fun s ↦ (s - 1) ^ l * eulerProd a s)
  (𝓝[>] 1) (𝓝 c)) : HasPrimeDensity a l := let Q s := (s - 1).log * l + -∑' v, _
  have h := (tendsto_nhdsWithin_congr (g := exp ∘ Q) (by simp_all
    [Q, exp_add, cpow_def, ne_of_gt, ofReal_log, le_of_lt]) h).div_const c
  have ⟨b, r, H⟩ := ((nhdsGT_basis_Ioc 1).1 _).1 (h (isOpen_slitPlane.mem_nhds (by aesop)))
  have C : ContinuousOn Q (.Ioc 1 b) := .add (by fun_prop (disch := grind)) fun _ h ↦
    tendsto_inf_left (eulerProd_eq_exp ha h.1).2.2
  have S := (summable_of_sum_le (by aesop_cat) sum_inv_minFac_sq_le_finrank).mul_left _
  ⟨_, (IsBoundedUnder.isBigO_one ℝ ⟨_, eventually_nhdsWithin_of_forall fun s h ↦
  tsum_of_norm_bounded S.hasSum (log_euler_factor_bounds ha le_rfl h.le · |>.1)⟩).add (((h.clog
    (by aesop)).const_add (Q b - ((Q b).exp / c).log)).isBigO_one ℝ), .mono (Ioc_mem_nhdsGT r) fun s
    h ↦ by grind [(S.of_norm_bounded (log_euler_factor_bounds ha le_rfl h.1.le · |>.1)).hasSum.sub
    (eulerProd_eq_exp ha _).2.1.hasSum, isCoveringMap_exp.constOn_of_comp isPreconnected_Ioc
    (C.fun_sub (.clog (by fun_prop) H)) (by simp [*, exp_sub, exp_log])]⟩
```

## `abs_log_norm_eulerProd_le`

> If |a_v| ≤ 1 for all v and s ≥ σ ≥ 2 are real, the Euler product with coefficients a is
> non-zero at s, and the logarithm of its modulus has absolute value at most 2[K:ℚ]·2^{2−σ}.

**Lemma**

For any parameter $\sigma$, assuming $2$ is less than or equal to $\sigma$ (denoted by $\mathord{\text{hσ}}$) and $\sigma$ is less than or equal to $s$ (denoted by $\mathord{\text{hs}}$), $\mathord{\text{eulerProd}}\left(a, s\right)$ does not equal $0$ and $\left\lvert \left\lVert \mathord{\text{eulerProd}}\left(a, s\right) \right\rVert.\mathord{\text{log}} \right\rvert$ is less than or equal to $2 \cdot \mathord{\text{finrank}}\left(\mathbb{Q}, K\right) \cdot 2^{2 - \sigma}$.

$$
\begin{gathered}
\forall\, \sigma,\; \mathord{\text{hσ}} : 2 \le \sigma,\; \mathord{\text{hs}} : \sigma \le s, \\
\mathord{\text{eulerProd}}\left(a, s\right) \ne 0 \land \left\lvert \left\lVert \mathord{\text{eulerProd}}\left(a, s\right) \right\rVert.\mathord{\text{log}} \right\rvert \le 2 \cdot \mathord{\text{finrank}}\left(\mathbb{Q}, K\right) \cdot 2^{2 - \sigma}
\end{gathered}
$$

**Lean declaration (line 225)**

```lean
lemma abs_log_norm_eulerProd_le {σ} (hσ : 2 ≤ σ) (hs : σ ≤ s) :
    eulerProd a s ≠ 0 ∧ |‖eulerProd a s‖.log| ≤ 2 * finrank ℚ K * 2 ^ (2 - σ)
```

## `hasSum_eulerProd`

> Euler product: for χ multiplicative on the ideals of 𝓞_K with |χ| ≤ 1 and real s > 1, the
> series ∑ χ(I) N(I)^{−s} converges to the Euler product with coefficients χ(v).

**Lemma**

For any parameter of type $\mathord{\text{Ideal}}\left(\mathord{\text{𝓞}}\left(K\right)\right) \mathbin{\text{→*}} \mathbb{C}$ $\chi$, assuming For any parameter $I$, $\left\lVert \chi\left(I\right) \right\rVert$ is less than or equal to $1$ (denoted by $\mathord{\text{hχ}}$) and $1$ is less than $s$ (denoted by $\mathord{\text{hs}}$), $\mathord{\text{HasSum}}\left(I \mapsto \chi\left(I\right) \cdot \mathord{\text{I.absNorm}}^{\left(-s : \mathbb{C}\right)}, \left(\mathord{\text{eulerProd}}\left(\left(\chi\left(\mathord{\cdot}.1\right)\right), s\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \chi : \mathord{\text{Ideal}}\left(\mathord{\text{𝓞}}\left(K\right)\right) \mathbin{\text{→*}} \mathbb{C},\; \mathord{\text{hχ}} : \forall\, I,\quad \left\lVert \chi\left(I\right) \right\rVert \le 1,\; \mathord{\text{hs}} : 1 < s, \\
\mathord{\text{HasSum}}\left(I \mapsto \chi\left(I\right) \cdot \mathord{\text{I.absNorm}}^{\left(-s : \mathbb{C}\right)}, \left(\mathord{\text{eulerProd}}\left(\left(\chi\left(\mathord{\cdot}.1\right)\right), s\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 237)**

```lean
lemma hasSum_eulerProd (χ : Ideal (𝓞 K) →* ℂ) (hχ : ∀ I, ‖χ I‖ ≤ 1) (hs : 1 < s) :
    HasSum (fun I ↦ χ I * I.absNorm ^ (-s : ℂ)) (eulerProd (χ ·.1) s)
```

## `HasPrimeDensity.sum`

**Lemma**

For any parameter $\iota$, parameter of type $\iota \to \mathord{\text{FinPlace}}\left(K\right) \to \mathbb{C}$ $a$, parameter of type $\iota \to \mathbb{C}$ $w$, parameter of type $\iota \to \mathbb{C}$ $l$, parameter of type $\forall\, i,\quad \mathord{\text{HasPrimeDensity}}\left(a\left(i\right), l\left(i\right)\right)$ $h$, assuming $\iota$ is a finite type, $\mathord{\text{HasPrimeDensity}}\left(\left(\sum_{i} w\left(i\right) \cdot a\left(i, \mathord{\cdot}\right)\right), \sum_{i} w\left(i\right) \cdot l\left(i\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \iota,\; \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; a : \iota \to \mathord{\text{FinPlace}}\left(K\right) \to \mathbb{C},\; w : \iota \to \mathbb{C},\; l : \iota \to \mathbb{C},\; h : \forall\, i,\quad \mathord{\text{HasPrimeDensity}}\left(a\left(i\right), l\left(i\right)\right), \\
\mathord{\text{HasPrimeDensity}}\left(\left(\sum_{i} w\left(i\right) \cdot a\left(i, \mathord{\cdot}\right)\right), \sum_{i} w\left(i\right) \cdot l\left(i\right)\right)
\end{gathered}
$$

**Lean declaration (line 253)**

```lean
lemma HasPrimeDensity.sum {ι} [Fintype ι] {a : ι → FinPlace K → ℂ} (w : ι → ℂ) {l : ι → ℂ} (h : ∀ i,
  HasPrimeDensity (a i) (l i)) : HasPrimeDensity (∑ i, w i * a i ·) (∑ i, w i * l i)
```

## `HasPrimeDensity.re_le_re`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 258)**

```lean
lemma HasPrimeDensity.re_le_re : HasPrimeDensity a l → HasPrimeDensity b l' → (∀ᶠ v in cofinite,
  v.q.Prime → (a v).re ≤ (b v).re) → l.re ≤ l'.re | ⟨_, X, h⟩, ⟨_, Y, k⟩, e => not_lt.1 (fun H ↦
  not_isBoundedUnder_of_tendsto_atTop (.add_atTop (continuousWithinAt (by fun_prop (disch := simp)))
  ((tendsto_log_nhdsGT_zero.comp (sub_self (1 : ℝ) ▸ map_subRight_nhdsGT.le)).const_mul_atBot_of_neg
  (sub_neg.2 H))) ((Y.sub X).isBoundedUnder_le.mono_le (h.mp (k.mono fun _ k h ↦ (add_left_mono
  (sum_le_hasSum e.toFinset (by simp [cpow_ofReal, e.mem_toFinset, -ite_mul]; bound)
  (hasSum_re (k.sub h)))).trans (.trans (by simp; bound) (re_le_norm _))))))
```

## `hasPrimeDensity_const`

**Lemma**

For any parameter $c$, $\mathord{\text{HasPrimeDensity}}\left(\mathord{\text{\_}} : \mathord{\text{FinPlace}}\left(K\right) \mapsto c, c\right)$ holds.

$$
\begin{gathered}
\forall\, c, \\
\mathord{\text{HasPrimeDensity}}\left(\mathord{\text{\_}} : \mathord{\text{FinPlace}}\left(K\right) \mapsto c, c\right)
\end{gathered}
$$

**Lean declaration (line 266)**

```lean
lemma hasPrimeDensity_const c : HasPrimeDensity (fun _ : FinPlace K ↦ c) c
```

## `frequently_prime_q`

> A number field K has infinitely many primes of degree one, that is, finite places w whose
> absolute norm q_w is a prime number.

This declaration is shown in the original Lean. Unsupported symbol in.

**Lean declaration (line 274)**

```lean
lemma frequently_prime_q : ∃ᶠ w : FinPlace K in cofinite, w.q.Prime :=
  ((hasPrimeDensity_const 1).re_le_re (hasPrimeDensity_const 0) <| ·.mp (by simp)).mt (by simp)
```

## `hasPrimeDensity_card_degree_one`

> For an extension L/K of number fields and c ∈ ℂ, the family v ↦ c·#{w above v : q_w = q_v}
> has density c over the primes of degree one of K, in the sense of `HasPrimeDensity`.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 279)**

```lean
lemma hasPrimeDensity_card_degree_one L [Field L] [NumberField L] [Algebra K L] c :
    HasPrimeDensity (fun v ↦ c * {w : FinPlace L | w.below K = v ∧ w.q = v.q}.ncard) c := by
  peel 3 @hasPrimeDensity_const L ..
  convert! this.tsum_fiberwise (·.below K)
  erw [← ite_zero_mul, mul_right_comm, ← nsmul_eq_mul', ← tsum_const, tsum_congr,
    (inclusion_injective _).tsum_eq]; simp; rintro w ⟨⟩ p -
  use rfl, .symm (p.pow_eq_iff.1 (absNorm_pow_inertiaDeg (under ..) _)).1
  repeat grind
```

## Lean context

```lean
noncomputable section

open IsDedekindDomain Set Units FiniteAdeleRing

variable {K} [Field K] [NumberField K]

variable (S : Set (FinPlace K)) (a : (𝔸f K)ˣ) (v : FinPlace K)

variable {S a v w}

open NumberField IsDedekindDomain.HeightOneSpectrum Filter Topology Complex Finset Ideal Module
  ContinuousAt

variable {K : _} [Field K] [NumberField K] (ψ : (𝔸f K)ˣ →* ℂˣ) (n : _ → ℤ) (a b :
  FinPlace K → ℂ) {s : ℝ}

attribute [local simp] Nat.minFac_pos slitPlane_ne_zero dedekindZeta_residue_ne_zero
  LSeries.term_of_ne_zero' ne_zero_of_one_lt_re Real.rpow_neg cpow_neg

variable {a b} (ha : ∀ v, ‖a v‖ ≤ 1) {l l'}

include ha

open Real

omit ha
```
