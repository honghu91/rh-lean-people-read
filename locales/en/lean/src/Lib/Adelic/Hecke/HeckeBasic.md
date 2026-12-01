# Mathematical notes on `HeckeBasic.lean`

Source file `src/Lib/Adelic/Hecke/HeckeBasic.lean`

Declarations identified: 13.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Part of: Abstract Hecke operators of a pair (G,K), level eigenspaces, weighted class sums (known
> result; see Lib.Adelic.Hecke.ClassMean).
> 
> This file: Abstract Hecke operators of (G,K): coset sums, functoriality, composition as
> convolution.

## `HasFiniteCosets`

> The function f on G is nonzero at the chosen representatives of only finitely many cosets
> gK.

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 16)**

```lean
abbrev HasFiniteCosets := (@support (G ⧸ K) A _ (f ·.out)).Finite
```

## `IsBiInvariant`

> The function f on G is left and right K-invariant and supported on finitely many cosets gK.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 19)**

```lean
abbrev IsBiInvariant := HasFiniteCosets K f ∧ ∀ᵉ (g) (k ∈ K), f (g * k) = f g ∧ f (k * g) = f g
```

## `heckeFun_sum`

**Lemma**

For any parameter $v$, $\mathord{\text{heckeFun}}\left(\pi, K, f, v\right)$ equals $\sum_{q \in \mathord{\text{h.toFinset}}} f\left(\mathord{\text{q.out}}\right) \cdot \pi\left(\mathord{\text{q.out}}, v\right)$.

$$
\begin{gathered}
\forall\, v, \\
\mathord{\text{heckeFun}}\left(\pi, K, f, v\right) = \sum_{q \in \mathord{\text{h.toFinset}}} f\left(\mathord{\text{q.out}}\right) \cdot \pi\left(\mathord{\text{q.out}}, v\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
lemma heckeFun_sum v : heckeFun π K f v = ∑ q ∈ h.toFinset, f q.out • π q.out v
```

## `map_heckeFun`

**Lemma**

if (For any parameter $g$, $L\left(\pi\left(g, v\right)\right)$ equals $\mathord{\text{π'}}\left(g, L\left(v\right)\right)$), then $L\left(\mathord{\text{heckeFun}}\left(\pi, K, f, v\right)\right)$ equals $\mathord{\text{heckeFun}}\left(\mathord{\text{π'}}, K, f, L\left(v\right)\right)$.

$$
\begin{gathered}
\left(\forall\, g,\quad L\left(\pi\left(g, v\right)\right) = \mathord{\text{π'}}\left(g, L\left(v\right)\right)\right)\;\Longrightarrow \\
L\left(\mathord{\text{heckeFun}}\left(\pi, K, f, v\right)\right) = \mathord{\text{heckeFun}}\left(\mathord{\text{π'}}, K, f, L\left(v\right)\right)
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
lemma map_heckeFun : (∀ g, L (π g v) = π' g (L v)) →
    L (heckeFun π K f v) = heckeFun π' K f (L v)
```

## `levelSpace_anti`

**Lemma**

if $K$ is less than or equal to $K'$, then $\mathord{\text{levelSpace}}\left(\pi, K'\right)$ is less than or equal to $\mathord{\text{levelSpace}}\left(\pi, K\right)$.

$$
\begin{gathered}
K \le K'\;\Longrightarrow \\
\mathord{\text{levelSpace}}\left(\pi, K'\right) \le \mathord{\text{levelSpace}}\left(\pi, K\right)
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma levelSpace_anti : K ≤ K' → levelSpace π K' ≤ levelSpace π K
```

## `isBiInvariant_doubleCoset`

> For a compact open subgroup K of a topological group G and g in G, the indicator function of
> KgK is K-invariant on both sides and supported on finitely many cosets hK.

**Lemma**

For any parameter of type $\mathord{@}\mathord{\text{IsOpen}}\left(G, \mathord{\text{\_}}, K\right)$ $\mathord{\text{hK}}$, parameter $g$, assuming an instance of $\mathord{\text{TopologicalSpace}}\left(G\right)$ is available and an instance of $\mathord{\text{IsTopologicalGroup}}\left(G\right)$ is available and an instance of $\mathord{\text{CompactSpace}}\left(K\right)$ is available, $\mathord{\text{IsBiInvariant}}\left(K, \mathord{@}\mathord{\text{indicator}}\left(\mathord{\text{\_}}, A, \mathord{\text{\_}}, \mathord{\text{doubleCoset}}\left(g, K, K\right), 1\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{TopologicalSpace}}\left(G\right)\right],\; \left[\mathord{\text{IsTopologicalGroup}}\left(G\right)\right],\; \mathord{\text{hK}} : \mathord{@}\mathord{\text{IsOpen}}\left(G, \mathord{\text{\_}}, K\right),\; \left[\mathord{\text{CompactSpace}}\left(K\right)\right],\; g, \\
\mathord{\text{IsBiInvariant}}\left(K, \mathord{@}\mathord{\text{indicator}}\left(\mathord{\text{\_}}, A, \mathord{\text{\_}}, \mathord{\text{doubleCoset}}\left(g, K, K\right), 1\right)\right)
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
lemma isBiInvariant_doubleCoset [TopologicalSpace G] [IsTopologicalGroup G] (hK :
  @IsOpen G _ K) [CompactSpace K] g : IsBiInvariant K (@indicator _ A _ (doubleCoset g K K) 1)
```

## `heckeFun_eq_sum`

> Let f(gk) = f(g) for k in K, and v be fixed by K. If the cosets r_iK, i in a finite set s, are
> distinct and cover the support of f, then f lives on finitely many cosets and acts on v as ∑_{i∈s}
> f(r_i)π(r_i)v.
> 
> Known result: Abstract Hecke operators of a pair (G,K), level eigenspaces, weighted class sums.

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 54)**

```lean
lemma heckeFun_eq_sum {ι s} {r : ι → G} (hr : InjOn (@mk _ _ K <| r ·) (SetLike.coe s))
    (hs : ∀ g, f g ≠ 0 → ∃ i ∈ s, (r i : G ⧸ K) = g) : HasFiniteCosets K f ∧ heckeFun π K f v =
  ∑ i ∈ s, f (r i) • π (r i) v := have H := (out_eq' · ▸ mem_image.2 ∘ hs _)
  ⟨(toFinite _).subset H, (axiomOfChoice (mk_out_eq_mul K)).rec (by simp_all [heckeFun,
    finsum_eq_sum_of_support_subset _ (H · ∘ left_ne_zero_of_smul)])⟩
```

## `heckeFun_eq_sum_pullback`

> Let f(gk) = f(g) for k in K, v fixed by K, and θ : G' → G induce an injection G'/J → G/K
> covering the support of f. If f(θq) = 0 off a finite set s of cosets, f lives on finitely many
> cosets and sends v to ∑_{q∈s} f(θq)π(θq)v.

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 63)**

```lean
lemma heckeFun_eq_sum_pullback s (θ : _ → G) (hθ : ∀ g, f g ≠ 0 → ∃ x, (θ x : G ⧸ K) = g)
    (H : ∀ a b, (θ a)⁻¹ * θ b ∈ K ↔ a⁻¹ * b ∈ J) (hs : ∀ q ∉ s, f (θ (q : _ ⧸ J).out) = 0) :
    HasFiniteCosets K f ∧ heckeFun π K f v = ∑ q ∈ s, f (θ q.out) • π (θ q.out) v := by
  apply heckeFun_eq_sum hf <;> simp_all [← QuotientGroup.eq, exists_mk]; peel hθ
  grind [@QuotientGroup.eq _ _ K, mul_inv_cancel_left, Quotient.out_eq]
```

## `heckeFun_comp`

> Let a : G' → G be surjective, a⁻¹(K) = J, f(gk) = f(g) and π(k)v = v for k in K, and F = f∘a
> nonzero on finitely many cosets gJ. If ρ(g)v = π(a(g))v, then F via ρ and f via π send v to the same
> vector.

**Lemma**

For any parameter of type $\mathord{\text{HasFiniteCosets}}\left(J, F\right)$ $\mathord{\text{hF}}$, parameter of type $\mathord{\text{Surjective}}\left(a\right)$ $\mathord{\text{ha}}$, parameter $\rho$, assuming For any parameter $g$, $a\left(g\right)$ belongs to $K$ if and only if $g$ belongs to $J$ (denoted by $\mathord{\text{hK}}$) and For any parameter $g$, $\rho\left(g, v\right)$ equals $\pi\left(a\left(g\right), v\right)$ (denoted by $\mathord{\text{hρ}}$) and For any parameter $g$, $F\left(g\right)$ equals $f\left(a\left(g\right)\right)$ (denoted by $e$), $\mathord{\text{heckeFun}}\left(\rho, J, F, v\right)$ equals $\mathord{\text{heckeFun}}\left(\pi, K, f, v\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hF}} : \mathord{\text{HasFiniteCosets}}\left(J, F\right),\; \mathord{\text{ha}} : \mathord{\text{Surjective}}\left(a\right),\; \mathord{\text{hK}} : \forall\, g,\quad a\left(g\right) \in K \iff g \in J,\; \rho,\; \mathord{\text{hρ}} : \forall\, g,\quad \rho\left(g, v\right) = \pi\left(a\left(g\right), v\right),\; e : \forall\, g,\quad F\left(g\right) = f\left(a\left(g\right)\right), \\
\mathord{\text{heckeFun}}\left(\rho, J, F, v\right) = \mathord{\text{heckeFun}}\left(\pi, K, f, v\right)
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma heckeFun_comp (hF : HasFiniteCosets J F) (ha : Surjective a) (hK : ∀ g, a g ∈ K ↔ g ∈ J) {ρ}
    (hρ : ∀ g, ρ g v = π (a g) v) (e : ∀ g, F g = f (a g)) : heckeFun ρ J F v = heckeFun π K f v
```

## `apply_heckeFun`

**Lemma**

For any parameter $x$, $\mathord{\text{HasFiniteCosets}}\left(K, \left(f \mathbin{<\!|} x^{-1} \cdot \mathord{\cdot}\right)\right)$ holds and $\mathord{\text{heckeFun}}\left(\pi, K, \left(f \mathbin{<\!|} x^{-1} \cdot \mathord{\cdot}\right), v\right)$ equals $\pi\left(x, \mathord{\text{heckeFun}}\left(\pi, K, f, v\right)\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{HasFiniteCosets}}\left(K, \left(f \mathbin{<\!|} x^{-1} \cdot \mathord{\cdot}\right)\right) \land \mathord{\text{heckeFun}}\left(\pi, K, \left(f \mathbin{<\!|} x^{-1} \cdot \mathord{\cdot}\right), v\right) = \pi\left(x, \mathord{\text{heckeFun}}\left(\pi, K, f, v\right)\right)
\end{gathered}
$$

**Lean declaration (line 78)**

```lean
lemma apply_heckeFun x : HasFiniteCosets K (f <| x⁻¹ * ·) ∧ heckeFun π K (f <| x⁻¹ * ·) v = π x
  (heckeFun π K f v)
```

## `heckeFun_heckeFun`

> Let f, f' be nonzero at finitely many representatives of G/K, f right K-invariant, v fixed
> by K. Then f'(fv) = (f' ∗ f)v for the action `heckeFun`, where (f' ∗ f)(x) = ∑
> f'(g)f(g⁻¹x) over the representatives g.
> 
> Known result: Abstract Hecke operators of a pair (G,K), level eigenspaces, weighted class sums.

**Lemma**

For any parameter $f'$, parameter of type $\mathord{\text{HasFiniteCosets}}\left(K, f'\right)$ $h'$, $\mathord{\text{heckeFun}}\left(\pi, K, f', \mathord{\text{heckeFun}}\left(\pi, K, f, v\right)\right)$ equals $\mathord{\text{heckeFun}}\left(\pi, K, x \mapsto \sum_{q \in \mathord{\text{h'.toFinset}}} f'\left(\mathord{\text{q.out}}\right) \cdot f\left(\mathord{\text{q.out}}^{-1} \cdot x\right), v\right)$.

$$
\begin{gathered}
\forall\, f',\; h' : \mathord{\text{HasFiniteCosets}}\left(K, f'\right), \\
\mathord{\text{heckeFun}}\left(\pi, K, f', \mathord{\text{heckeFun}}\left(\pi, K, f, v\right)\right) = \mathord{\text{heckeFun}}\left(\pi, K, x \mapsto \sum_{q \in \mathord{\text{h'.toFinset}}} f'\left(\mathord{\text{q.out}}\right) \cdot f\left(\mathord{\text{q.out}}^{-1} \cdot x\right), v\right)
\end{gathered}
$$

**Lean declaration (line 87)**

```lean
lemma heckeFun_heckeFun {f'} (h' : HasFiniteCosets K f') : heckeFun π K f' (heckeFun π K f v) =
  heckeFun π K
  (fun x ↦ ∑ q ∈ h'.toFinset, f' q.out * f (q.out⁻¹ * x)) v
```

## `heckeFun_mem_levelSpace`

**Lemma**

$\mathord{\text{heckeFun}}\left(\pi, K, f, v\right)$ belongs to $\mathord{\text{levelSpace}}\left(\pi, \mathord{\text{\_}}, \mathord{\text{χ'}}\right)$.

$$
\mathord{\text{heckeFun}}\left(\pi, K, f, v\right) \in \mathord{\text{levelSpace}}\left(\pi, \mathord{\text{\_}}, \mathord{\text{χ'}}\right)
$$

**Lean declaration (line 95)**

```lean
lemma heckeFun_mem_levelSpace : heckeFun π K f v ∈ levelSpace π _ χ'
```

## `IsBiInvariant.heckeFun_mem`

**Lemma**

For any parameter of type $\mathord{\text{IsBiInvariant}}\left(K, f\right)$ $\mathord{\text{hb}}$, $\mathord{\text{heckeFun}}\left(\pi, K, f, v\right)$ belongs to $\mathord{\text{levelSpace}}\left(\pi, K\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hb}} : \mathord{\text{IsBiInvariant}}\left(K, f\right), \\
\mathord{\text{heckeFun}}\left(\pi, K, f, v\right) \in \mathord{\text{levelSpace}}\left(\pi, K\right)
\end{gathered}
$$

**Lean declaration (line 100)**

```lean
lemma IsBiInvariant.heckeFun_mem (hb : IsBiInvariant K f) :
  heckeFun π K f v ∈ levelSpace π K
```

## Lean context

```lean
open Set Classical Function HasFiniteSupport DoubleCoset QuotientGroup Finset

variable {A G W W'} [Group G] [CommSemiring A] [AddCommMonoid W] [Module A W] [AddCommMonoid W']
  [Module A W'] {π} (K K' : Subgroup G) {χ' : K' →* A} (f : G → A) {v : W} {G'} [Group G']

variable {K K' f} {J : Subgroup G'} {F} (a : G' →* G) (L : W →ₗ[A] W') (h :
  HasFiniteCosets K f) {π'} (hf : ∀ g (k : K), f (g * k) = f g) (hf' : ∀ g k, χ' k * f (k * g) =
  f g) (h1 : v ∈ levelSpace (A := A) π K)

attribute [local simp] indicator heckeFun_sum mem_doubleCoset

include h in

attribute [local simp ←] mul_assoc smul_finsum' smul_smul

include hf h1

include h

include hf'

omit h hf hf'
```
