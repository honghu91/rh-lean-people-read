# Mathematical notes on `IdeleHilbert90.lean`

Source file `src/Lib/Adelic/Adeles/IdeleHilbert90.lean`

Declarations identified: 26.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> Known result: base change, discreteness and compact quotient, and the modulus for the adeles of
> a number field. Base change is proved for finite adeles only, and the full adeles are those of
> totally complex fields with chosen embeddings. The measure is normalised so that the field has
> covolume one. Source: J. W. S. Cassels, Global Fields, in Cassels-Fröhlich, Algebraic Number Theory,
> 1967, ch. II §§14-16; A. Weil, Basic Number Theory, ch. IV.
> 
> This file: A minor of a generic matrix is a non-zero polynomial. Gauss q-binomial theorem as a sum
> over subspaces of a finite vector space. Functoriality of places and finite adeles under field maps
> and complex conjugation. Base change of finite adeles as topological modules; Galois invariants of
> finite adeles. Hilbert 90 for finite ideles under a cyclic Galois action.

## `letterMinor`

> The minor det(x_{τ,i(a),j(b)})_{a,b∈l} of the variable matrix at τ, in rows i and columns j.

**Definition**

define $\mathord{\text{letterMinor}}$ as $\mathord{\text{Matrix.of}}\left(a, b \mapsto \mathord{@}\mathord{\text{MvPolynomial.X}}\left(\mathbb{C}, \mathord{\text{\_}}, \mathord{\text{\_}}, \left(\tau, i\left(a\right), j\left(b\right)\right)\right)\right).\mathord{\text{det}}$.

$$
\mathord{\text{letterMinor}} = \mathord{\text{Matrix.of}}\left(a, b \mapsto \mathord{@}\mathord{\text{MvPolynomial.X}}\left(\mathbb{C}, \mathord{\text{\_}}, \mathord{\text{\_}}, \left(\tau, i\left(a\right), j\left(b\right)\right)\right)\right).\mathord{\text{det}}
$$

**Lean declaration (line 21)**

```lean
noncomputable def letterMinor := (Matrix.of fun a b ↦ @MvPolynomial.X ℂ _ _ (τ, i a, j b)).det
```

## `letterMinor_ne_zero`

**Lemma**

For any parameter of type $\mathord{\text{i.Injective}}$ $\mathord{\text{hi}}$, parameter of type $\mathord{\text{j.Injective}}$ $\mathord{\text{hc}}$, $\mathord{\text{letterMinor}}\left(\tau, i, j\right)$ does not equal $0$.

$$
\begin{gathered}
\forall\, \mathord{\text{hi}} : \mathord{\text{i.Injective}},\; \mathord{\text{hc}} : \mathord{\text{j.Injective}}, \\
\mathord{\text{letterMinor}}\left(\tau, i, j\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
@[simp↓] lemma letterMinor_ne_zero (hi : i.Injective) (hc : j.Injective) : letterMinor τ i j ≠
  0
```

## `trivialHecke`

> For natural numbers q, m and a complex number X, the product of 1 − q^l·X over 0 ≤ l < m.

**Abbreviation**

Given natural number $q$, $m$, complex number $X$, define $\mathord{\text{trivialHecke}}\left(q, m, X\right)$ as $\prod_{l \in \mathord{\text{range}}\left(m\right)} \left(1 - q^{l} \cdot X\right)$.

$$
\mathord{\text{trivialHecke}}\left(q, m, X\right) = \prod_{l \in \mathord{\text{range}}\left(m\right)} \left(1 - q^{l} \cdot X\right)
$$

**Lean declaration (line 28)**

```lean
@[simp] noncomputable abbrev trivialHecke (q m : ℕ) (X : ℂ) := ∏ l ∈ range m, (1 - q ^ l * X)
```

## `heckePolyCoeff`

> The number (−X)^d q^{d(d−1)/2} attached to a subspace U of k^n of dimension d, with q the
> number of elements of the field k (0 if k is infinite).

**Abbreviation**

Given parameter $n$, $k$, $k$ is a field, complex number $X$, parameter of type $\mathord{\text{Submodule}}\left(k, n \to k\right)$ $U$, define $\mathord{\text{heckePolyCoeff}}\left(n, k, X, U\right)$ as $\left(-X\right)^{\mathord{\text{finrank}}\left(k, U\right)} \cdot \mathord{\text{Nat.card}}\left(k\right)^{\mathord{\text{finrank}}\left(k, U\right).\mathord{\text{choose}}\left(2\right)}$.

$$
\mathord{\text{heckePolyCoeff}}\left(n, k, X, U\right) = \left(-X\right)^{\mathord{\text{finrank}}\left(k, U\right)} \cdot \mathord{\text{Nat.card}}\left(k\right)^{\mathord{\text{finrank}}\left(k, U\right).\mathord{\text{choose}}\left(2\right)}
$$

**Lean declaration (line 32)**

```lean
noncomputable abbrev heckePolyCoeff {n k} [Field k] (X : ℂ) (U : Submodule k (n → k)) :=
  (-X) ^ finrank k U * Nat.card k ^ (finrank k U).choose 2
```

## `q_binomial_submodule`

> The q-binomial theorem for subspaces: for a subspace W of a finite vector space over a field
> with q elements, ∑_{U ⊆ W} (−X)^{dim U} q^{binom(dim U, 2)} = ∏_{l < dim W} (1 − q^l X) for
> X ∈ ℂ.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 38)**

```lean
lemma q_binomial_submodule n k [Finite n] [Field k] [Finite k] (W : Submodule k (n → k)) X :
    ∑ U with U ≤ W, heckePolyCoeff X U = trivialHecke (.card k) (finrank k W) X :=
  ((@le_iff_reflTransGen_covBy _ _
  Fintype.toLocallyFiniteOrder ⊥ W).1 bot_le).rec (by simp [filter_eq', heckePolyCoeff]) @fun H W _
  ⟨⟨l, n⟩, h⟩ ih ↦ have m U {v} (a : U ≤ W) (c : v ∈ U ∧ v ∉ U ⊓ H) : U ⊓ H ⊔ k ∙ v = U := by rw [
    inf_sup_assoc_of_le, eq_of_le_of_not_lt _ (h (left_lt_sup.2 _))] <;> aesop
  by rw [← sum_sdiff, ih, sum_congr rfl, (fun t ↦ @sum_comm' _ _ _ _ _ t (t W) ({U | U ≤ W ∧ · ∈
    U})) (fun U ↦ Set.toFinset (U \ ↑(U ⊓ H))) (by simp; tauto), sum_congr rfl fun v _ ↦ (sum_nbij'
    (· ⊓ H) (· ⊔ k ∙ v) _ _ _ _ (by tauto)).trans (ih ▸ mul_sum _ _ (-X / (Nat.card k - 1))).symm]
    <;> intros <;> simp_all [(disjoint_span_singleton_of_notMem _).symm.eq_bot,
    l.trans', -Submodule.coe_inf,
    prod_range_succ, heckePolyCoeff, Nat.choose, fun U a b ↦ have ⟨_, c⟩ := Set.not_subset.1 b
    m U a c ▸ finrank_sup_span_singleton c.2, congr(finrank k $(inf_of_le_right l)),
    sup_inf_assoc_of_le, ↓@card_eq_pow_finrank k (Set.Elem _), cast_card_sdiff,
    Submodule.mem_sup_right, subset_iff] <;> field [Fintype.one_lt_card.ne']
```

## `exists_ideal_pow_eq_span_singleton`

> Every ideal of the ring of integers of a number field has a positive power that is
> principal.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 56)**

```lean
lemma exists_ideal_pow_eq_span_singleton {F} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ∃ n ≠ 0,
  ∃ y, I ^ n = .span {y} := ⟨_, by simp, by_cases (fun h ↦ ((ClassGroup.mk0_eq_one_iff _).1
  ((map_pow _ ⟨I, h⟩ _).trans pow_card_eq_one)).1) fun _ ↦ ⟨0, by simp_all⟩⟩
```

## `exists_pow_eq_span_inv_lt`

> If w is an ideal of norm > 1 in the ring of integers of a number field K and r > 0, some
> power of w is generated by a non-unit a with 1/|σ(a)| < r for every complex embedding σ.

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 62)**

```lean
lemma exists_pow_eq_span_inv_lt {w r} (h : 1 < absNorm w) (r0 : 0 < r) : ∃ a :
    𝓞 K, (∃ k, w ^ k = Ideal.span {a}) ∧ ¬IsUnit a ∧ ∀ σ : K →+* ℂ, ‖σ a‖⁻¹ < r := by
  have ⟨R, R0, hR⟩ := (isBounded_normLeOne K).exists_pos_norm_lt
  simp [norm_eq_sup'_normAtPlace, -Prod.forall] at hR
  have ⟨_, c, a, ha⟩ := exists_ideal_pow_eq_span_singleton (w ^ ⌈|R / r| ^ finrank ℚ K⌉₊)
  have hM := (Nat.lt_pow_self (one_lt_pow₀ h c)).trans_eq (by
    rw [pow_right_comm, ← map_pow, ← map_pow, ha])
  have ⟨u, hu⟩ := exists_unit_smul_mem (x := mixedEmbedding K a⁻¹) (by aesop)
  exact ⟨_, ⟨_, by rwa [span_singleton_mul_left_unit u⁻¹.isUnit, pow_mul]⟩, hM.not_ge ∘ by
    simp_all [span_singleton_eq_top.2, ne_of_gt], by simpa [normAtPlace_smul, *, field, abs_of_pos]
    using (hR _ (smul_mem_of_mem hu (div_pos R0 r0).ne') (by simpa [mixedEmbedding.norm_smul, ←
   (coe_norm_int a), Algebra.norm_inv] using mul_inv_le_one_of_le₀ (Nat.ceil_le.1 hM.le)) <| .mk ·)⟩
```

## `FinPlace.mem_comap`

**Lemma**

For any parameter $w$, $x$, $x$ belongs to $\mathord{\text{comap}}\left(f, w\right).1$ if and only if $\mathord{\text{.mapRingHom}}\left(f, x\right)$ belongs to $\mathord{\text{w.1}}$.

$$
\begin{gathered}
\forall\, w, x, \\
x \in \mathord{\text{comap}}\left(f, w\right).1 \iff \mathord{\text{.mapRingHom}}\left(f, x\right) \in \mathord{\text{w.1}}
\end{gathered}
$$

**Lean declaration (line 76)**

```lean
@[simp] lemma FinPlace.mem_comap {w x} : x ∈ (comap f w).1 ↔ .mapRingHom f x ∈ w.1
```

## `adeleMap_adeleMap`

**Lemma**

assuming an instance of $\mathord{\text{NumberField}}\left(L\right)$ is available, For any parameter $x$, $\mathord{\text{adeleMap}}\left(g, \mathord{\text{adeleMap}}\left(f, x\right)\right)$ equals $\mathord{\text{adeleMap}}\left(\mathord{\text{g.comp}}\left(f\right), x\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{NumberField}}\left(L\right)\right], \\
\forall\, x, \\
\mathord{\text{adeleMap}}\left(g, \mathord{\text{adeleMap}}\left(f, x\right)\right) = \mathord{\text{adeleMap}}\left(\mathord{\text{g.comp}}\left(f\right), x\right)
\end{gathered}
$$

**Lean declaration (line 78)**

```lean
@[simp] lemma adeleMap_adeleMap [NumberField L] :
    ∀ x, adeleMap g (adeleMap f x) = adeleMap (g.comp f) x
```

## `adeleMap_id`

**Lemma**

For any parameter $x$, $\mathord{\text{adeleMap}}\left(\mathord{\text{.id}}\left(K\right), x\right)$ equals $x$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{adeleMap}}\left(\mathord{\text{.id}}\left(K\right), x\right) = x
\end{gathered}
$$

**Lean declaration (line 82)**

```lean
@[simp] lemma adeleMap_id : ∀ x, adeleMap (.id K) x = x
```

## `FinPlace.comap_surjective`

**Lemma**

$\mathord{\text{comap}}\left(f\right).\mathord{\text{Surjective}}$ holds.

$$
\mathord{\text{comap}}\left(f\right).\mathord{\text{Surjective}}
$$

**Lean declaration (line 85)**

```lean
lemma FinPlace.comap_surjective : (comap f).Surjective
```

## `FinPlace.exists_gal_comap_eq`

**Lemma**

assuming an instance of $\mathord{\text{Algebra}}\left(K, M\right)$ is available and an instance of $\mathord{\text{IsGalois}}\left(K, M\right)$ is available and $\mathord{\text{u.below}}\left(K\right)$ equals $\mathord{\text{v.below}}\left(K\right)$ (denoted by $h$), There exists parameter of type $\mathord{\text{Gal}}\left(\frac{M}{K}\right)$ $g$ such that $\mathord{\text{u.comap}}\left(g\right)$ equals $v$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Algebra}}\left(K, M\right)\right],\; \left[\mathord{\text{IsGalois}}\left(K, M\right)\right],\; h : \mathord{\text{u.below}}\left(K\right) = \mathord{\text{v.below}}\left(K\right), \\
\exists\, g : \mathord{\text{Gal}}\left(\frac{M}{K}\right),\quad \mathord{\text{u.comap}}\left(g\right) = v
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
lemma FinPlace.exists_gal_comap_eq [Algebra K M] [IsGalois K M] (h : u.below K = v.below K) : ∃ g :
    Gal(M/K), u.comap g = v
```

## `adeleMap_mem_Ohat`

**Lemma**

For any parameter $x$, assuming an instance of $\mathord{\text{NumberField}}\left(L\right)$ is available, $\mathord{\text{adeleMap}}\left(f, x\right)$ belongs to $\mathord{\text{Ô}}\left(L\right)$ if and only if $x$ belongs to $\mathord{\text{Ô}}\left(K\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{NumberField}}\left(L\right)\right],\; x, \\
\mathord{\text{adeleMap}}\left(f, x\right) \in \mathord{\text{Ô}}\left(L\right) \iff x \in \mathord{\text{Ô}}\left(K\right)
\end{gathered}
$$

**Lean declaration (line 92)**

```lean
@[simp] lemma adeleMap_mem_Ohat [NumberField L] {x} : adeleMap f x ∈ Ô L ↔ x ∈ Ô K
```

## `star_eq_adeleMap`

**Lemma**

For any parameter $x$, assuming an instance of $\mathord{\text{IsCMField}}\left(K\right)$ is available, $\mathord{\text{star}}\left(x\right)$ equals $\mathord{\text{adeleMap}}\left(\mathord{\text{starRingEnd}}\left(K\right), x\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsCMField}}\left(K\right)\right],\; x, \\
\mathord{\text{star}}\left(x\right) = \mathord{\text{adeleMap}}\left(\mathord{\text{starRingEnd}}\left(K\right), x\right)
\end{gathered}
$$

**Lean declaration (line 99)**

```lean
lemma star_eq_adeleMap [IsCMField K] x : star x = adeleMap (starRingEnd K) x
```

## `below_star`

**Lemma**

For any parameter of type $\mathord{\text{FinPlace}}\left(L\right)$ $u$, assuming an instance of $\mathord{\text{IsCMField}}\left(K\right)$ is available and an instance of $\mathord{\text{IsCMField}}\left(L\right)$ is available, $\mathord{\text{star}}\left(u\right).\mathord{\text{below}}\left(K\right)$ equals $\mathord{\text{star}}\left(\mathord{\text{u.below}}\left(K\right)\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsCMField}}\left(K\right)\right],\; \left[\mathord{\text{IsCMField}}\left(L\right)\right],\; u : \mathord{\text{FinPlace}}\left(L\right), \\
\mathord{\text{star}}\left(u\right).\mathord{\text{below}}\left(K\right) = \mathord{\text{star}}\left(\mathord{\text{u.below}}\left(K\right)\right)
\end{gathered}
$$

**Lean declaration (line 101)**

```lean
lemma below_star [IsCMField K] [IsCMField L] (u : FinPlace L) : (star u).below K =
  star (u.below K)
```

## `adeleMap_star`

**Lemma**

assuming an instance of $\mathord{\text{IsCMField}}\left(M\right)$ is available and an instance of $\mathord{\text{IsCMField}}\left(L\right)$ is available, For any parameter $x$, $\mathord{\text{adeleMap}}\left(f, \mathord{\text{star}}\left(x\right)\right)$ equals $\mathord{\text{star}}\left(\mathord{\text{adeleMap}}\left(f, x\right)\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsCMField}}\left(M\right)\right],\; \left[\mathord{\text{IsCMField}}\left(L\right)\right], \\
\forall\, x, \\
\mathord{\text{adeleMap}}\left(f, \mathord{\text{star}}\left(x\right)\right) = \mathord{\text{star}}\left(\mathord{\text{adeleMap}}\left(f, x\right)\right)
\end{gathered}
$$

**Lean declaration (line 104)**

```lean
lemma adeleMap_star [IsCMField M] [IsCMField L] : ∀ x, adeleMap f (star x) = star (adeleMap f x)
```

## `adeleMap_injective`

**Lemma**

$\Uparrow \mathord{\text{adeleMap}}\left(f\right).\mathord{\text{Injective}}$ holds.

$$
\Uparrow \mathord{\text{adeleMap}}\left(f\right).\mathord{\text{Injective}}
$$

**Lean declaration (line 107)**

```lean
lemma adeleMap_injective : (⇑(adeleMap f)).Injective
```

## `Instance 1`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 110)**

```lean
noncomputable instance (priority := low) adeleAlgebra : Algebra (𝔸f K) (𝔸f L) :=
  (finAdeleIncl ..).toAlgebra
```

## `algebraMap_eq_finAdeleIncl`

**Lemma**

$\mathord{\text{algebraMap}}\,\ldots$ equals $\mathord{\text{finAdeleIncl}}\left(K, L\right)$.

$$
\mathord{\text{algebraMap}}\,\ldots = \mathord{\text{finAdeleIncl}}\left(K, L\right)
$$

**Lean declaration (line 113)**

```lean
@[local simp] lemma algebraMap_eq_finAdeleIncl : algebraMap .. = finAdeleIncl K L
```

## `adeleCombination`

> For a finite basis b of L over K, the linear map sending a family (a_i) of finite adeles of
> K to the finite adele ∑ a_i b_i of L.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 117)**

```lean
noncomputable abbrev adeleCombination := Fintype.linearCombination (𝔸f K) ((↑) ∘ b : _ → 𝔸f L)
```

## `adeleCombination_repr`

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 119)**

```lean
lemma adeleCombination_repr x : adeleCombination b (Pi.map (fun _ ↦ (↑)) (b.repr x)) = x := .trans
    (by simp [Algebra.smul_def, Fintype.linearCombination]) congr($(b.sum_repr x))
```

## `isHomeomorph_adeleCombination`

> Base change of finite adeles: for a K-basis b of L, (a_i) ↦ ∑ a_i b_i is a homeomorphism onto 𝔸f
> L.

**Lemma**

$\mathord{\text{IsHomeomorph}}\left(\mathord{\text{adeleCombination}}\left(b\right)\right)$ holds.

$$
\mathord{\text{IsHomeomorph}}\left(\mathord{\text{adeleCombination}}\left(b\right)\right)
$$

**Lean declaration (line 127)**

```lean
lemma isHomeomorph_adeleCombination : IsHomeomorph (adeleCombination b)
```

## `adeleBasis`

> A finite basis of L over K, viewed as a basis of the finite adeles of L over the finite
> adeles of K.

**Definition**

define $\mathord{\text{adeleBasis}}$ as $\mathord{\text{Basis.ofEquivFun}}\left(\mathord{\text{.symm}}\left(\mathord{\text{.ofBijective}}\left(\mathord{\text{\_}}, \mathord{\text{isHomeomorph\_adeleCombination}}\left(b\right).3\right)\right)\right)$.

$$
\mathord{\text{adeleBasis}} = \mathord{\text{Basis.ofEquivFun}}\left(\mathord{\text{.symm}}\left(\mathord{\text{.ofBijective}}\left(\mathord{\text{\_}}, \mathord{\text{isHomeomorph\_adeleCombination}}\left(b\right).3\right)\right)\right)
$$

**Lean declaration (line 145)**

```lean
noncomputable def adeleBasis :=
  Basis.ofEquivFun (.symm (.ofBijective _ (isHomeomorph_adeleCombination b).3))
```

## `mem_range_finAdeleIncl_iff`

> Galois descent for finite adeles: if L/K is Galois, a finite adele y of L comes from a
> finite adele of K exactly when every σ in Gal(L/K) fixes y.

**Lemma**

For any parameter $y$, assuming an instance of $\mathord{\text{IsGalois}}\left(K, L\right)$ is available, $y$ belongs to $\mathord{\text{finAdeleIncl}}\left(K, L\right).\mathord{\text{range}}$ if and only if (For any parameter of type $\mathord{\text{Gal}}\left(\frac{L}{K}\right)$ $\sigma$, $\mathord{\text{adeleMap}}\left(\sigma, y\right)$ equals $y$).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsGalois}}\left(K, L\right)\right],\; y, \\
y \in \mathord{\text{finAdeleIncl}}\left(K, L\right).\mathord{\text{range}} \iff \left(\forall\, \sigma : \mathord{\text{Gal}}\left(\frac{L}{K}\right),\quad \mathord{\text{adeleMap}}\left(\sigma, y\right) = y\right)
\end{gathered}
$$

**Lean declaration (line 150)**

```lean
lemma mem_range_finAdeleIncl_iff [IsGalois K L] {y} : y ∈ (finAdeleIncl K L).range ↔ ∀ σ : Gal(L/K),
  adeleMap σ y = y
```

## `adeleMap_gal_pow`

**Lemma**

For any parameter $i$, $\mathord{\text{adeleMap}}\left(\left(\sigma : L \mathbin{\text{→+*}} L\right)\right)^{i}$ equals $\mathord{\text{adeleMap}}\left(\uparrow \left(\sigma^{i}\right)\right)$.

$$
\begin{gathered}
\forall\, i, \\
\mathord{\text{adeleMap}}\left(\left(\sigma : L \mathbin{\text{→+*}} L\right)\right)^{i} = \mathord{\text{adeleMap}}\left(\uparrow \left(\sigma^{i}\right)\right)
\end{gathered}
$$

**Lean declaration (line 161)**

```lean
lemma adeleMap_gal_pow i : adeleMap (σ : L →+* L) ^ i = adeleMap ↑(σ ^ i)
```

## `hilbert90_finite_idele`

> Hilbert's Theorem 90 for finite ideles: if σ ∈ Gal(L/K) has finite order n and a finite
> adele u of L has ∏_{i<n} σ^i(u) = 1, then u·σ(c) = c for some invertible finite adele c.

**Lemma**

For any parameter of type $\mathord{\text{𝔸f}}\left(L\right)$ $u$, assuming an instance of $\mathord{\text{NumberField}}\left(K\right)$ is available and $\prod_{i \in \mathord{\text{.range}}\left(\mathord{\text{orderOf}}\left(\sigma\right)\right)} \mathord{\text{adeleMap}}\left(\sigma^{i}, u\right)$ equals $\left(1 : \mathord{\text{𝔸f}}\left(L\right)\right)$ (denoted by $\mathord{\text{hu}}$), There exists parameter $c$ such that $\mathord{\text{IsUnit}}\left(c\right)$ holds and $u \cdot \mathord{\text{adeleMap}}\left(\sigma, c\right)$ equals $c$.

$$
\begin{gathered}
\forall\, u : \mathord{\text{𝔸f}}\left(L\right),\; \left[\mathord{\text{NumberField}}\left(K\right)\right],\; \mathord{\text{hu}} : \prod_{i \in \mathord{\text{.range}}\left(\mathord{\text{orderOf}}\left(\sigma\right)\right)} \mathord{\text{adeleMap}}\left(\sigma^{i}, u\right) = \left(1 : \mathord{\text{𝔸f}}\left(L\right)\right), \\
\exists\, c,\quad \mathord{\text{IsUnit}}\left(c\right) \land u \cdot \mathord{\text{adeleMap}}\left(\sigma, c\right) = c
\end{gathered}
$$

**Lean declaration (line 166)**

```lean
lemma hilbert90_finite_idele {u : 𝔸f L} [NumberField K] (hu : ∏ i ∈ .range (orderOf σ),
  adeleMap (σ ^ i) u = (1 : 𝔸f L)) : ∃ c, IsUnit c ∧ u * adeleMap σ c = c
```

## Lean context

```lean
open Algebra Ideal Finset Fint IsTopologicalAddGroup Module NumberField Submodule mixedEmbedding
  fundamentalCone

variable {K L M} [Field K] [NumberField K] [Field L] [Field M] [NumberField M] (g :
  L →+* M) (f : K →+* L) {Φ l n n'} [Fintype l] (τ : Φ) (i : l → n') (j : l → n) {u v : FinPlace M}

omit [NumberField K] in

omit [NumberField K] in

variable [NumberField L]

variable [Algebra K L] {ι} [Fintype ι] (b : Basis ι K L) (f : M →+* L) {σ : Gal(L/K)}

attribute [local instance] IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace
  rightUniformSpace isUniformAddGroup_of_addCommGroup

omit [NumberField K]
```
