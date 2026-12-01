# Mathematical notes on `TameDescent.lean`

Source file `src/Lib/GaloisRep/Hilbert90/TameDescent.lean`

Declarations identified: 16.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Known result: Hilbert 90 for GL_n and norm surjectivity on units, for a cyclic action at
> congruence level. The results are stated over Artinian, finite or profinite rings, and also for
> finite ideles. The action need only be free away from an invariant element m and have an element of
> trace one modulo m, and the cocycles, coboundaries and units are congruent to 1 modulo m. Source: A.
> Speiser 1919; J.-P. Serre, Corps locaux, 1962, Ch. X §1 Prop. 3 and Ch. V §2; S. Chase, D. Harrison,
> A. Rosenberg, Galois theory and Galois cohomology of commutative rings, Mem. AMS 52, 1965; for the
> norm on O[γ], P. Scholze, The Langlands-Kottwitz approach for some simple Shimura varieties, 2013,
> Lemma 2.2.

## `isFixedPt_prod_range`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 21)**

```lean
@[to_additive fixed_sum] lemma isFixedPt_prod_range {M} [CommMonoid M] (τ : M →* M) (a : ℕ → M)
  (hp : a p = a 0) (ha : ∀ i, a (i + 1) = τ (a i) := by simp [↓iterate_succ']) : τ ((range p).prod
  a) = (range p).prod a := by cases p with simp_all [↓map_prod, prod_range_add, prod_range_succ' a]
```

## `iterate_mul_apply`

This declaration is shown in the original Lean. Unsupported term [.

**Lean declaration (line 25)**

```lean
lemma iterate_mul_apply : ∀ x, (m * σ ·)^[p] x = (range p).prod (σ ^ · <| m) * (σ ^ p) x := by
  induction p <;> simp [*, prod_range_add]
```

## `isTameAtLevel_gal`

> If Gal(L/K) is finite, every K-automorphism σ of the field L is tame (`IsTameAtLevel`) at level
> 1, with exponent the order of σ.

**Lemma**

For any parameter $K$, $L$, parameter of type $\mathord{\text{Gal}}\left(\frac{L}{K}\right)$ $\sigma$, assuming $K$ is a field and $L$ is a field and an instance of $\mathord{\text{Algebra}}\left(K, L\right)$ is available and an instance of $\mathord{\text{Finite}}\left(\mathord{\text{Gal}}, \frac{L}{K}\right)$ is available, $\mathord{@}\mathord{\text{IsTameAtLevel}}\left(L, \mathord{\text{\_}}, \sigma, \mathord{\text{orderOf}}\left(\sigma\right), 1\right)$ holds.

$$
\begin{gathered}
\forall\, K, L,\; \left[\mathord{\text{Field}}\left(K\right)\right],\; \left[\mathord{\text{Field}}\left(L\right)\right],\; \left[\mathord{\text{Algebra}}\left(K, L\right)\right],\; \sigma : \mathord{\text{Gal}}\left(\frac{L}{K}\right),\; \left[\mathord{\text{Finite}}\left(\mathord{\text{Gal}}, \frac{L}{K}\right)\right], \\
\mathord{@}\mathord{\text{IsTameAtLevel}}\left(L, \mathord{\text{\_}}, \sigma, \mathord{\text{orderOf}}\left(\sigma\right), 1\right)
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma isTameAtLevel_gal {K L} [Field K] [Field L] [Algebra K L] (σ : Gal(L/K)) [Finite Gal(L/K)] :
    @IsTameAtLevel L _ σ (orderOf σ) 1
```

## `isTameAtLevel_one`

**Lemma**

$\mathord{\text{IsTameAtLevel}}\left(1, 1, m\right)$ holds.

$$
\mathord{\text{IsTameAtLevel}}\left(1, 1, m\right)
$$

**Lean declaration (line 35)**

```lean
lemma isTameAtLevel_one : IsTameAtLevel 1 1 m
```

## `IsTameAtLevel.of_skew`

> If a ring endomorphism σ of a commutative ring R has σ² = 1, some x − σ(x) is a unit, and
> σ(m) = m, then σ acts tamely at level m with p = 2 (`IsTameAtLevel`).

**Lemma**

For any parameter of type $\mathord{\text{IsUnit}}\left(x - \sigma\left(x\right)\right)$ $u$, assuming $\sigma^{2}$ equals $1$ (denoted by $h$), if $\sigma\left(m\right)$ equals $m$, then $\mathord{\text{IsTameAtLevel}}\left(\sigma, 2, m\right)$ holds.

$$
\begin{gathered}
\forall\, h : \sigma^{2} = 1,\; u : \mathord{\text{IsUnit}}\left(x - \sigma\left(x\right)\right), \\
\sigma\left(m\right) = m\;\Longrightarrow \\
\mathord{\text{IsTameAtLevel}}\left(\sigma, 2, m\right)
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
lemma IsTameAtLevel.of_skew (h : σ ^ 2 = 1) (u : IsUnit (x - σ x)) : σ m = m → IsTameAtLevel σ 2
  m
```

## `isFixedPt_norm`

**Lemma**

assuming $\sigma^{p}$ equals $1$ (denoted by $e$), $\mathord{\text{IsFixedPt}}\left(\sigma, \prod_{i \in \mathord{\text{range}}\left(p\right)} \left(\sigma^{i}\right)\left(x\right)\right)$ holds.

$$
\begin{gathered}
\forall\, e : \sigma^{p} = 1, \\
\mathord{\text{IsFixedPt}}\left(\sigma, \prod_{i \in \mathord{\text{range}}\left(p\right)} \left(\sigma^{i}\right)\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 43)**

```lean
lemma isFixedPt_norm (e : σ ^ p = 1) : IsFixedPt σ (∏ i ∈ range p, (σ ^ i) x)
```

## `isProfiniteRing_intAdeles`

> The ring of integral finite adeles of a number field E satisfies the profiniteness condition
> `IsProfiniteRing`.

**Lemma**

For any parameter $E$, assuming $E$ is a field and an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available, $\mathord{\text{IsProfiniteRing}}\left(\mathord{\text{Ô}}\left(E\right)\right)$ holds.

$$
\begin{gathered}
\forall\, E,\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{NumberField}}\left(E\right)\right], \\
\mathord{\text{IsProfiniteRing}}\left(\mathord{\text{Ô}}\left(E\right)\right)
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
lemma isProfiniteRing_intAdeles {E} [Field E] [NumberField E] : IsProfiniteRing (Ô E)
```

## `IsProfiniteRing.of_retract`

**Lemma**

For any parameter of type $\mathord{\text{IsProfiniteRing}}\left(R\right)$ $o$, parameter of type $B \mathbin{\text{→+}} R$ $i$, parameter of type $\mathord{\text{\_}} \mathbin{\text{→+}} B$ $r$, assuming For any parameter $x$, $r\left(i\left(x\right)\right)$ equals $x$ (denoted by $e$), $\mathord{\text{IsProfiniteRing}}\left(B\right)$ holds.

$$
\begin{gathered}
\forall\, o : \mathord{\text{IsProfiniteRing}}\left(R\right),\; i : B \mathbin{\text{→+}} R,\; r : \mathord{\text{\_}} \mathbin{\text{→+}} B,\; e : \forall\, x,\quad r\left(i\left(x\right)\right) = x, \\
\mathord{\text{IsProfiniteRing}}\left(B\right)
\end{gathered}
$$

**Lean declaration (line 56)**

```lean
lemma IsProfiniteRing.of_retract (o : IsProfiniteRing R) (i : B →+ R) (r : _ →+ B) (e : ∀ x, r (i
  x) = x) : IsProfiniteRing B
```

## `IsProfiniteRing.of_addEquiv_pi`

**Lemma**

For any parameter of type $\mathord{\text{IsProfiniteRing}}\left(R\right)$ $o$, parameter of type $B \mathbin{\text{≃+}} n \to R$ $b$, $\mathord{\text{IsProfiniteRing}}\left(B\right)$ holds.

$$
\begin{gathered}
\forall\, o : \mathord{\text{IsProfiniteRing}}\left(R\right),\; b : B \mathbin{\text{≃+}} n \to R, \\
\mathord{\text{IsProfiniteRing}}\left(B\right)
\end{gathered}
$$

**Lean declaration (line 61)**

```lean
lemma IsProfiniteRing.of_addEquiv_pi (o : IsProfiniteRing R) (b : B ≃+ (n → R)) :
  IsProfiniteRing B
```

## `IsProfiniteRing.eqLocus`

> If σ^p = 1, some element of R has σ-trace 1 and R is profinite (`IsProfiniteRing`), then the
> subring fixed by σ is profinite.

**Lemma**

For any parameter of type $\mathord{\text{IsProfiniteRing}}\left(R\right)$ $o$, if $\mathord{\text{IsTameAtLevel}}\left(\sigma, p, 0\right)$ holds, then $\mathord{\text{IsProfiniteRing}}\left(\mathord{\text{σ.eqLocus}}\left(1\right)\right)$ holds.

$$
\begin{gathered}
\forall\, o : \mathord{\text{IsProfiniteRing}}\left(R\right), \\
\mathord{\text{IsTameAtLevel}}\left(\sigma, p, 0\right)\;\Longrightarrow \\
\mathord{\text{IsProfiniteRing}}\left(\mathord{\text{σ.eqLocus}}\left(1\right)\right)
\end{gathered}
$$

**Lean declaration (line 68)**

```lean
lemma IsProfiniteRing.eqLocus (o : IsProfiniteRing R) : IsTameAtLevel σ p 0 →
  IsProfiniteRing (σ.eqLocus 1)
```

## `of_map`

**Lemma**

For any parameter of type $R \mathbin{\text{→+*}} B$ $f$, parameter of type $\mathord{\text{Semiconj}}\left(f, \sigma, \theta\right)$ $\mathord{\text{hf}}$, if $\theta^{p}$ equals $1$, then $\mathord{\text{IsTameAtLevel}}\left(\theta, p, f\left(m\right)\right)$ holds.

$$
\begin{gathered}
\forall\, f : R \mathbin{\text{→+*}} B,\; \mathord{\text{hf}} : \mathord{\text{Semiconj}}\left(f, \sigma, \theta\right), \\
\theta^{p} = 1\;\Longrightarrow \\
\mathord{\text{IsTameAtLevel}}\left(\theta, p, f\left(m\right)\right)
\end{gathered}
$$

**Lean declaration (line 77)**

```lean
lemma of_map (f : R →+* B) (hf : Semiconj f σ θ) : θ ^ p = 1 → IsTameAtLevel θ p (f m)
```

## `exists_algHom_of_finite_quotients`

> For R profinite (`IsProfiniteRing`) and σ tame at level m, each R/N! is finite and the
> endomorphism induced by σ is tame there; some R-algebra map ∏_N R/N! → R intertwines the induced
> endomorphisms with σ.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 84)**

```lean
lemma exists_algHom_of_finite_quotients (o : IsProfiniteRing R) : let I N := span {↑N}
  let q N := quotientMap (I N) σ (by aesop)
  ∃ Λ : _ →ₐ[R] R, Semiconj Λ (Pi.map (q · !)) σ ∧ ∀ N, Finite (R ⧸ I N !) ∧
    IsTameAtLevel (q N !) p m := by
   intro I q; simp [IsProfiniteRing, ← eq_zero_iff_dvd] at o
   choose Λ a u using fun x : ∀ N, R ⧸ I N ! ↦ o (out ∘' x)
   have H {F} (G : ∀ M, _) (e : ∀ {M}, Semiconj₂ (mk _) F (G M))
     x y : Λ (fun N ↦ G _ (x N) (y N)) = F (Λ x) (Λ y) := .symm (u _ _ fun M h ↦ by
     filter_upwards [a x M h, a y M h, hyperfilter_le_atTop (mem_atTop M)] with N d d' l
     grw [e.eq, ← d, ← d', ← e.eq, mk_span_eq_iff_dvd_sub, dvd_factorial (by lia)
       l]; simp [e.eq, I, ← eq_zero_iff_dvd])
   have c a := H (fun _ _ _ ↦ mk _ a) (by tauto) 0 0
   use ⟨.mk' ⟨⟨Λ, c 1⟩, H _ (map_mul _)⟩ (H _ (map_add _)), c⟩, (H (const _ <| q ·) (by tauto) 0 :),
     fun N ↦ ⟨.of_not_infinite fun i ↦ ((Set.toFinite {_}).preimage_embedding _).notMem_hyperfilter
     (by simpa using! (o (out ∘ i.natEmbedding _)).choose_spec.1 N ! (by simp)), t.of_map _
     (by tauto) (by ext x; apply IsPeriodicPt.map congr($(t.2.2.1) x); tauto)⟩
```

## `exists_smul_mem_span_fixedPoints`

> Galois descent at a prime: if σ is tame at level m and τ is σ-semilinear on V with τ^p = 1,
> then for each prime P not containing m some r ∉ P multiplies V into the span of the τ-fixed
> vectors.

This declaration is shown in the original Lean. Unsupported term [.

**Lean declaration (line 104)**

```lean
lemma exists_smul_mem_span_fixedPoints (hτ : ∀ v, τ^[p] v = v) P [i : IsPrime P] (hm : m ∉ P) :
    ∃ r ∉ P, ∀ v, r • v ∈ Submodule.span R (fixedPoints τ) := by
  choose! u w using (not_forall.1 <| hm ∘ t.2.2.2.2 · · P)
  refine ⟨_, ?_, fun v ↦ ((∑ z ∈ range p, (LinearMap.proj z).smulRight (τ^[z] v)).map_span_le ..).2
    ?_ ⟨_, (adjoin_eq_span ..).le (prod_mem (by aesop) : ∏ x ∈ Ioo 0 p, ((σ ^ x) (u x) • 1 - (σ ^ ·
    <| u x)) ∈ adjoin R (RingHom.pi (σ ^ ·)).range), (LinearMap.sum_apply ..).trans (sum_eq_single 0
    (by simp_all [prod_eq_zero (i := ·), zero_lt_iff]) ?_)⟩⟩ <;> simp_all [IsTameAtLevel,
    i.prod_mem_iff]
  exact fun _ ↦ Submodule.subset_span (fixed_sum (τ : V →+ V) _ (by aesop))
```

## `hilbert90_gl`

> Hilbert 90 for GL_n at level m: if R is Artinian or profinite, σ^p = 1 with p > 0 and σ is
> tame at m, every invertible c ≡ 1 mod m with cσ(c)⋯σ^{p−1}(c) = 1 is kσ(k)⁻¹ for an
> invertible k ≡ 1 mod m.
> 
> Known result: Hilbert 90 for GL_n and norm surjectivity on units, cyclic action, congruence
> level.

**Lemma**

For any parameter of type $\mathord{\text{GL}}\left(n, R\right)$ $c$, parameter $Y$, assuming $\mathord{\text{IsArtinianRing}}\left(R\right)$ holds or $\mathord{\text{IsProfiniteRing}}\left(R\right)$ holds (denoted by $h$) and $\mathord{\text{c.1}}$ equals $1 + m \cdot Y$ (denoted by $\mathord{\text{hY}}$) and $\mathord{\text{twistedNorm}}\left(\mathord{\text{.map}}\left(\sigma\right), p, c\right)$ equals $1$ (denoted by $\mathord{\text{hc}}$), There exists parameter of type $\mathord{\text{GL}}\left(n, R\right)$ $k$ such that There exists parameter $W$ such that $c \cdot \mathord{\text{k.1.map}}\left(\sigma\right)$ equals $k$ and $\mathord{\text{k.1}}$ equals $1 + m \cdot W$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsArtinianRing}}\left(R\right) \lor \mathord{\text{IsProfiniteRing}}\left(R\right),\; c : \mathord{\text{GL}}\left(n, R\right),\; Y,\; \mathord{\text{hY}} : \mathord{\text{c.1}} = 1 + m \cdot Y,\; \mathord{\text{hc}} : \mathord{\text{twistedNorm}}\left(\mathord{\text{.map}}\left(\sigma\right), p, c\right) = 1, \\
\exists\, k : \mathord{\text{GL}}\left(n, R\right),\quad \exists\, W,\quad c \cdot \mathord{\text{k.1.map}}\left(\sigma\right) = k \land \mathord{\text{k.1}} = 1 + m \cdot W
\end{gathered}
$$

**Lean declaration (line 120)**

```lean
lemma hilbert90_gl (h : IsArtinianRing R ∨ IsProfiniteRing R) (c : GL n R) {Y} (hY :
  c.1 = 1 + m • Y)
  (hc : twistedNorm (.map σ) p c = 1) : ∃ k : GL n R, ∃ W, c * k.1.map σ = k ∧ k.1 = 1 + m • W
```

## `hilbert90_unit`

> Hilbert 90 for units at level m: if R is Artinian or profinite, σ^p = 1 with p > 0 and σ is
> tame at m, every unit x ≡ 1 mod m of norm 1 is g/σ(g) for a unit g ≡ 1 mod m.

**Lemma**

For any parameter of type $\mathord{\text{IsUnit}}\left(x\right)$ $u$, assuming $m$ divides $x - 1$ (denoted by $\mathord{\text{h₁}}$) and $\prod_{i \in \mathord{\text{range}}\left(p\right)} \left(\sigma^{i}\right)\left(x\right)$ equals $1$ (denoted by $\mathord{\text{hc}}$), There exists parameter of type $\mathord{\text{Rˣ}}$ $g$ such that $m$ divides $g - 1$ and $x \cdot \sigma\left(g\right)$ equals $g$.

$$
\begin{gathered}
\forall\, u : \mathord{\text{IsUnit}}\left(x\right),\; \mathord{\text{h₁}} : m \mid x - 1,\; \mathord{\text{hc}} : \prod_{i \in \mathord{\text{range}}\left(p\right)} \left(\sigma^{i}\right)\left(x\right) = 1, \\
\exists\, g : \mathord{\text{Rˣ}},\quad m \mid g - 1 \land x \cdot \sigma\left(g\right) = g
\end{gathered}
$$

**Lean declaration (line 161)**

```lean
lemma hilbert90_unit (u : IsUnit x) (h₁ : m ∣ x - 1) (hc : ∏ i ∈ range p, (σ ^ i) x = 1) : ∃ g :
    Rˣ, m ∣ g - 1 ∧ x * σ g = g
```

## `exists_norm`

> If R is finite or profinite, σ^p = 1 with p > 0 and σ is tame at m, every σ-fixed unit x ≡ 1
> mod m is the norm zσ(z)⋯σ^{p−1}(z) of a unit z with z, z⁻¹ ≡ 1 mod m.
> 
> Known result: Hilbert 90 for GL_n and norm surjectivity on units, cyclic action, congruence
> level.

**Lemma**

For any parameter of type $\mathord{\text{IsUnit}}\left(x\right)$ $\mathord{\text{hu}}$, assuming $\mathord{\text{Finite}}\left(R\right)$ holds or $\mathord{\text{IsProfiniteRing}}\left(R\right)$ holds (denoted by $h$) and $\sigma\left(x\right)$ equals $x$ (denoted by $\mathord{\text{hf}}$) and $m$ divides $x - 1$ (denoted by $\mathord{\text{h₁}}$), There exists parameter of type $\mathord{\text{Rˣ}}$ $z$ such that $m$ divides $z - 1$ and ($m$ divides $z^{-1} - 1$ and $\prod_{i \in \mathord{\text{range}}\left(p\right)} \left(\sigma^{i}\right)\left(z\right)$ equals $x$).

$$
\begin{gathered}
\forall\, h : \mathord{\text{Finite}}\left(R\right) \lor \mathord{\text{IsProfiniteRing}}\left(R\right),\; \mathord{\text{hu}} : \mathord{\text{IsUnit}}\left(x\right),\; \mathord{\text{hf}} : \sigma\left(x\right) = x,\; \mathord{\text{h₁}} : m \mid x - 1, \\
\exists\, z : \mathord{\text{Rˣ}},\quad m \mid z - 1 \land m \mid z^{-1} - 1 \land \prod_{i \in \mathord{\text{range}}\left(p\right)} \left(\sigma^{i}\right)\left(z\right) = x
\end{gathered}
$$

**Lean declaration (line 170)**

```lean
lemma exists_norm (h : Finite R ∨ IsProfiniteRing R) (hu : IsUnit x) (hf : σ x = x) (h₁ :
  m ∣ x - 1) : ∃ z : Rˣ, m ∣ z - 1 ∧ m ∣ z⁻¹ - 1 ∧ ∏ i ∈ range p, (σ ^ i) z = x
```

## Lean context

```lean
open Algebra Nat Quotient Filter Finset Function Ideal Matrix MulEquiv Subgroup Ideal.Quotient

attribute [local simp] map_smul' RingHom.ext_iff add_assoc mul_assoc

variable {R n B V} [CommRing R] [CommRing B] [Fintype n] {σ p} {m x : R} (o :
  IsProfiniteRing R) {θ : B →+* B} (t : IsTameAtLevel σ p m) (h : IsArtinianRing R ∨
  IsProfiniteRing R) [AddCommGroup V] [Module R V] (τ : V →ₛₗ[σ] V)

namespace IsTameAtLevel

include t

include h in
```
