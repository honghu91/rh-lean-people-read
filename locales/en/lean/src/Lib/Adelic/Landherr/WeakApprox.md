# Mathematical notes on `WeakApprox.lean`

Source file `src/Lib/Adelic/Landherr/WeakApprox.lean`

Declarations identified: 4.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Landherr's Hasse principle for hermitian forms; weak approximation for unitary groups
> (known result; see Lib.Adelic.Landherr.Landherr).
> 
> This file: Weak approximation for unitary groups over CM fields by a Cayley-type transform.

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{Infinite}}\left(\mathord{\text{unitary}}\left(E\right)\right)$.

$$
\mathord{\text{Infinite}}\left(\mathord{\text{unitary}}\left(E\right)\right)
$$

**Lean declaration (line 14)**

```lean
instance : Infinite (unitary E)
```

## `cayleyMap`

> A Cayley-type map: for c c̄ = 1 and A over E, the image in G of the J-unitary matrix A +
> (c⁻¹−A)(1−Q⁻¹N), where N = (c−Aᴴ)J, Q = N + (c/2)(AᴴJA−J), and Q⁻¹ = 0 for singular Q.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 19)**

```lean
noncomputable def cayleyMap (c : unitary E) A := let N := (c.1 • 1 - Aᴴ) * V.J
  let Q := N + (c.1 / 2) • (Aᴴ * V.J * A - V.J)
  V.ratEmbed (U.of V.isUnit_J (A + (c.1⁻¹ • 1 - A) * (1 - Q⁻¹ * N)) (by
    have k : c.1 • ((Q * Q⁻¹)ᴴ - 1) * Q⁻¹ = 0 := by cases Q.nonsing_inv_cancel_or_zero <;> aesop
    linear_combination (norm := simp [Q, N, conjTranspose_J]) congr(Nᴴ * ($k + $kᴴ) * N)
    noncomm_ring; match_scalars <;> clear * - <;> grind [c.2.1]))
```

## `eventually_tendsto_cayleyMap`

**Lemma**

For any parameter $g$, $e$, parameter $K$, parameter of type $\mathord{\text{\_}} \mathbin{\text{→+*}} K$ $f$, parameter of type $\mathord{\text{Continuous}}\left(f\right)$ $t$, assuming an instance of $\mathord{\text{NormedField}}\left(K\right)$ is available and $f\left(e\right)$ equals $0$ and $f\left(\mathord{\text{star}}\left(e\right)\right)$ equals $0$ (denoted by $h$), For any parameter $\mathord{\text{ᶠ}}$, $c$, $\mathord{\text{in}}$, $\mathord{\text{cofinite}}$, $\mathord{\text{Tendsto}}\left(\left(\mathord{\text{V.cayleyMap}}\left(c, \mathord{\cdot}.1\right) \mathbin{|\!>} \mathord{\text{.mat.map}}\left(f\right)\right), \mathord{\text{comap}}\left(p \mapsto \mathord{\text{p.1.map}}\left(\mathord{\text{toAdele}}\right) + e \cdot \mathord{\text{Prod.snd}}\left(p\right), \mathord{\text{𝓝}}\left(\mathord{\text{V.toRatCoords}}\left(g\right)\right)\right), \mathord{\text{𝓝}}\left(\mathord{\text{g.mat.map}}\left(f\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, g, e,\; K,\; \left[\mathord{\text{NormedField}}\left(K\right)\right],\; f : \mathord{\text{\_}} \mathbin{\text{→+*}} K,\; t : \mathord{\text{Continuous}}\left(f\right),\; h : f\left(e\right) = 0 \land f\left(\mathord{\text{star}}\left(e\right)\right) = 0, \\
\forall\, \mathord{\text{ᶠ}}, c, \mathord{\text{in}}, \mathord{\text{cofinite}}, \\
\mathord{\text{Tendsto}}\left(\left(\mathord{\text{V.cayleyMap}}\left(c, \mathord{\cdot}.1\right) \mathbin{|\!>} \mathord{\text{.mat.map}}\left(f\right)\right), \mathord{\text{comap}}\left(p \mapsto \mathord{\text{p.1.map}}\left(\mathord{\text{toAdele}}\right) + e \cdot \mathord{\text{Prod.snd}}\left(p\right), \mathord{\text{𝓝}}\left(\mathord{\text{V.toRatCoords}}\left(g\right)\right)\right), \mathord{\text{𝓝}}\left(\mathord{\text{g.mat.map}}\left(f\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
lemma eventually_tendsto_cayleyMap g e {K} [NormedField K] (f : _ →+* K) (t : Continuous f) (h :
  f e = 0 ∧ f (star e) = 0) : ∀ᶠ c in cofinite, Tendsto (V.cayleyMap c ·.1 |>.mat.map f)
  (comap (fun p ↦ p.1.map toAdele + e • Prod.snd p) (𝓝 (V.toRatCoords g)))
  (𝓝 (g.mat.map f))
```

## `weak_approximation`

> Weak approximation for U(J): for a finite set S of finite places, a neighbourhood O of 1 in
> G and g in G, some rational γ has γg = hu with u in O and h in G_f trivial at S.
> 
> Known result: Landherr's Hasse principle for hermitian forms; weak approximation for unitary
> groups.

**Lemma**

For any parameter $S$, parameter of type $\mathord{\text{S.Finite}}$ $\mathord{\text{hS}}$, $\mathord{\text{DenseRange}}\left(p : \mathord{\text{V.Γ}} \times \mathord{\text{trivialOn}}\left(n, S\right) \mapsto \mathord{\text{p.1.1}} \cdot \left(1, \mathord{\text{p.2.1}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, S,\; \mathord{\text{hS}} : \mathord{\text{S.Finite}}, \\
\mathord{\text{DenseRange}}\left(p : \mathord{\text{V.Γ}} \times \mathord{\text{trivialOn}}\left(n, S\right) \mapsto \mathord{\text{p.1.1}} \cdot \left(1, \mathord{\text{p.2.1}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma weak_approximation {S} (hS : S.Finite) : DenseRange fun p : V.Γ × trivialOn n S ↦ p.1.1 * (1,
  p.2.1)
```

## Lean context

```lean
namespace Space

open Matrix Topology Filter G Function Gf RingHom Algebra

variable {E n : Type*} [Field E] [CMType E] [Fintype n] {s} (V : Space E n s)
```
