# Mathematical notes on `BaseChangePlaces.lean`

Source file `src/Lib/GaloisRep/BaseChange/BaseChangePlaces.lean`

Declarations identified: 27.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic number theory (textbook or folklore).
> 
> Part of: Cyclic base change of prime degree for definite unitary groups (weak lift, local matching)
> (known result; see Lib.GaloisRep.BaseChange.BaseChangeEigenchar).
> 
> This file: A totally complex number field with a conjugation for all embeddings is CM. E[X]/P is CM
> when roots have constant modulus; its finite adeles as polynomials. Cyclic prime-degree CM extension
> with test character; compatible CM types; matched places. Base change map and Galois action on
> finite adelic points of unitary groups. Places above a set, adelic matched pairs, basic
> compatibilities of base change maps.

## `isCMField_of_forall_exists_conj`

> Let L be a number field extending a totally complex field E. If every x ∈ L has a y ∈ L with
> φ(y) equal to the complex conjugate of φ(x) for all embeddings φ : L → ℂ, then L is a CM
> field.

**Lemma**

For any parameter $E$, parameter $L$, assuming $E$ is a field and an instance of $\mathord{\text{IsTotallyComplex}}\left(E\right)$ is available and $L$ is a field and an instance of $\mathord{\text{Algebra}}\left(E, L\right)$ is available and an instance of $\mathord{\text{NumberField}}\left(L\right)$ is available and For any parameter $x$, There exists parameter $y$ such that For any parameter of type $L \mathbin{\text{→+*}} \mathbb{C}$ $\varphi$, $\varphi\left(y\right)$ equals $\mathord{\text{star}}\left(\varphi\left(x\right)\right)$ (denoted by $H$), $\mathord{\text{IsCMField}}\left(L\right)$ holds.

$$
\begin{gathered}
\forall\, E,\; L,\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{IsTotallyComplex}}\left(E\right)\right],\; \left[\mathord{\text{Field}}\left(L\right)\right],\; \left[\mathord{\text{Algebra}}\left(E, L\right)\right],\; \left[\mathord{\text{NumberField}}\left(L\right)\right],\; H : \forall\, x,\quad \exists\, y,\quad \forall\, \varphi : L \mathbin{\text{→+*}} \mathbb{C},\quad \varphi\left(y\right) = \mathord{\text{star}}\left(\varphi\left(x\right)\right), \\
\mathord{\text{IsCMField}}\left(L\right)
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma isCMField_of_forall_exists_conj E {L} [Field E] [IsTotallyComplex E] [Field L] [Algebra E L]
    [NumberField L] (H : ∀ x, ∃ y, ∀ φ : L →+* ℂ, φ y = star (φ x)) : IsCMField L
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{NumberField}}\left(\mathord{\text{AdjoinRoot}}\left(P\right)\right)$.

$$
\mathord{\text{NumberField}}\left(\mathord{\text{AdjoinRoot}}\left(P\right)\right)
$$

**Lean declaration (line 31)**

```lean
instance : NumberField (AdjoinRoot P)
```

## `adjoinRoot_cm_presentation`

> Let P be monic irreducible over the CM field E, all complex roots satisfying r r̄ = ν ∈ ℚ. Then
> L = E[X]/(P) is CM, θθ̄ = ν, and X ↦ θ presents 𝔸_{L,f} as 𝔸_{E,f}[X]/(P), compatibly with L and
> conjugation.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 37)**

```lean
lemma adjoinRoot_cm_presentation (hm : P.Monic) (ν : ℚ) (hν : ∀ᵉ (σ) (r ∈ (P.map σ).roots),
  r * star r = (ν : ℂ)) {ε} (hε : ε = aeval (root P : 𝔸f (AdjoinRoot P))) {j} (hj : j =
  algebraMap E (𝔸f E)) : ∃ _ : IsCMField (AdjoinRoot P), root P * star (root P) = ν ∧
  (⇑ε).Surjective ∧ (∀ q, ε q = 0 ↔ P.map j ∣ q) ∧ (∀ q, ε (q.map j) = AdjoinRoot.mk P q) ∧ ∀ c q,
  AdjoinRoot.mk P c = star (root P) → ε ((q.map conj).comp (c.map j)) = star (ε q) := hε ▸
  have hr φ := hν (.comp φ (of P)) (φ (root P)) (by simp [← map_map, hm.ne_zero, eval_map])
  have := isCMField_of_forall_exists_conj E (induction_on P · (⟨·.map conj |>.aeval (ν / root P), by
    simp [← aeval_eq, aeval_eq_sum_range, smul_def]
    congr! 3; apply map_star_complex (.comp ..); grind [starRingEnd_apply]⟩))
  have f q := by simp [*, ← aeval_eq, aeval_eq_sum_range, smul_def, algebraMap_eq_finAdeleIncl]
  let A := IsAdjoinRootMonic.mkOfAdjoinEqTop' (PowerBasis.adjoin_gen_eq_top ⟨_, _, adeleBasis
    (powerBasis' hm).3, by simp [adeleBasis]⟩)
  ⟨this, canonicalEmbedding_injective _ (by aesop), A.1.2, (eq_of_monic_of_dvd_of_natDegree_le A.2
    (hm.map j) (A.mem_ker_map.1 (by aesop)) (by simp [↓PowerBasis.natDegree_minpoly])).substr
    @A.mem_ker_map, f, fun _ ↦ (·.induction_on' (by aesop)
    (by simp_all [algebraMap_eq_finAdeleIncl, ← adeleMap_star]; tauto))⟩
```

## `IsStep`

> A step: E stably unramified, E' CM and Galois of prime degree over E with an integer of
> trace 1, μ of open kernel, trivial on E^×, with μ(zz̄) = 1 iff z ∈ E^×·Nm(finite ideles of
> E').

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 60)**

```lean
class IsStep extends StablyUnram E, NumberField E', IsCMField E', IsGalois E E',
    Fact (Module.finrank E E').Prime where
  isOpen_ker : μ.ker.IsOpen
  apply_principal x : μ (principalIdele x) = 1
  apply_norm_eq_one_iff z : μ (z * star z) = 1 ↔ ∃ x y, z =
    principalIdele x * .map (adeleNorm E E') y
  exists_trace_eq_one : ∃ c : 𝓞 E', Algebra.trace E E' c = 1
```

## `CMOver`

> A CM type of L that restricts to the given CM type of K: the embedding chosen at a place
> extends the one chosen at the place below.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 70)**

```lean
class CMOver K L [Field K] [Field L] [Algebra K L] [PlaceEmbedding K] extends CMType L where
  mem_type_iff σ : σ = Φ (.mk σ) ↔ σ.comp (algebraMap K L) =
    PlaceEmbedding.Φ (.comap (.mk σ) (algebraMap ..))
```

## `normKer`

> The group of finite ideles of E' whose norm to E is killed by μ.

**Abbreviation**

define $\mathord{\text{normKer}}$ as $\mathord{\text{μ.comp}}\left(\mathord{\text{Units.map}}\left(\mathord{\text{adeleNorm}}\left(E, E'\right)\right)\right).\mathord{\text{ker}}$.

$$
\mathord{\text{normKer}} = \mathord{\text{μ.comp}}\left(\mathord{\text{Units.map}}\left(\mathord{\text{adeleNorm}}\left(E, E'\right)\right)\right).\mathord{\text{ker}}
$$

**Lean declaration (line 75)**

```lean
noncomputable abbrev normKer := (μ.comp (Units.map (adeleNorm E E'))).ker
```

## `IsMatched`

> Matched place: μ is trivial on E_w^×, and every place of E' above w has the norm of w and is
> moved by every σ ≠ 1.

**Definition of the proposition**

For any parameter $w$, (For any parameter $x$, $\mu\left(\mathord{\text{locIdele}}\left(w, x\right)\right)$ equals $1$) and (For any parameter of type $\mathord{\text{FinPlace}}\left(E'\right)$ $u$, if $\mathord{\text{u.below}}\left(E\right)$ equals $w$, then $\mathord{\text{u.q}}$ equals $\mathord{\text{w.q}}$ and (For any parameter $\sigma$, if $\sigma$ does not equal $\left(1 : \mathord{\text{Gal}}\left(\frac{E'}{E}\right)\right)$, then $\mathord{\text{u.comap}}\left(\sigma\right)$ does not equal $u$)).

$$
\begin{gathered}
\forall\, w, \\
\left(\forall\, x,\quad \mu\left(\mathord{\text{locIdele}}\left(w, x\right)\right) = 1\right) \land \left(\forall\, u : \mathord{\text{FinPlace}}\left(E'\right),\quad \mathord{\text{u.below}}\left(E\right) = w \Longrightarrow \mathord{\text{u.q}} = \mathord{\text{w.q}} \land \left(\forall\, \sigma,\quad \sigma \ne \left(1 : \mathord{\text{Gal}}\left(\frac{E'}{E}\right)\right) \Longrightarrow \mathord{\text{u.comap}}\left(\sigma\right) \ne u\right)\right)
\end{gathered}
$$

**Lean declaration (line 79)**

```lean
def IsMatched w := (∀ x, μ (locIdele w x) = 1) ∧ ∀ u :
    FinPlace E', u.below E = w → u.q = w.q ∧ ∀ σ ≠ (1 : Gal(E'/E)), u.comap σ ≠ u
```

## `below_comap`

**Lemma**

For any parameter of type $\mathord{\text{FinPlace}}\left(E'\right)$ $u$, $\left(\mathord{\text{u.comap}}\left(\sigma\right) : \mathord{\text{FinPlace}}\left(E'\right)\right).\mathord{\text{below}}\left(E\right)$ equals $\mathord{\text{u.below}}\left(E\right)$.

$$
\begin{gathered}
\forall\, u : \mathord{\text{FinPlace}}\left(E'\right), \\
\left(\mathord{\text{u.comap}}\left(\sigma\right) : \mathord{\text{FinPlace}}\left(E'\right)\right).\mathord{\text{below}}\left(E\right) = \mathord{\text{u.below}}\left(E\right)
\end{gathered}
$$

**Lean declaration (line 86)**

```lean
@[simp] lemma below_comap (u : FinPlace E') :
    (u.comap σ : FinPlace E').below E = u.below E
```

## `bijective_pow_gal`

**Lemma**

For any parameter $\sigma$, assuming an instance of $\mathord{\text{IsGalois}}\left(E, E'\right)$ is available and an instance of $\mathord{\text{Fact}}\left(\mathord{\text{Module.finrank}}\left(E, E'\right).\mathord{\text{Prime}}\right)$ is available, if $\sigma$ does not equal $1$, then $\mathord{\text{Function.Bijective}}\left(\left(\left(\sigma^{\mathord{\cdot}.1} : \mathord{\text{Fin}}\left(\mathord{\text{Module.finrank}}\left(E, E'\right)\right) \to \mathord{\text{Gal}}\left(\frac{E'}{E}\right)\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsGalois}}\left(E, E'\right)\right],\; \left[h : \mathord{\text{Fact}}\left(\mathord{\text{Module.finrank}}\left(E, E'\right).\mathord{\text{Prime}}\right)\right],\; \sigma, \\
\sigma \ne 1\;\Longrightarrow \\
\mathord{\text{Function.Bijective}}\left(\left(\left(\sigma^{\mathord{\cdot}.1} : \mathord{\text{Fin}}\left(\mathord{\text{Module.finrank}}\left(E, E'\right)\right) \to \mathord{\text{Gal}}\left(\frac{E'}{E}\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 90)**

```lean
lemma bijective_pow_gal [IsGalois E E'] [h : Fact (Module.finrank E E').Prime] {σ} :
    σ ≠ 1 → Function.Bijective (σ ^ ·.1 : Fin (Module.finrank E E') → Gal(E'/E))
```

## `baseChangeGf`

> The homomorphism from the finite adelic unitary group over E to the one over E' induced by
> the inclusion of finite adeles.

**Definition**

Given an instance of $\mathord{\text{NumberField.IsCMField}}\left(E\right)$ is available, define $\mathord{\text{baseChangeGf}}$ as $\mathord{\text{U.map}}\left(\mathord{\text{\_}}, \mathord{\text{adeleMap\_star}}\left(\mathord{\text{algebraMap}}\,\ldots\right)\right)$ with values of type $\mathord{\text{Gf}}\left(E, n\right) \mathbin{\text{→*}} \mathord{\text{Gf}}\left(E', n\right)$.

$$
\mathord{\text{baseChangeGf}} = \mathord{\text{U.map}}\left(\mathord{\text{\_}}, \mathord{\text{adeleMap\_star}}\left(\mathord{\text{algebraMap}}\,\ldots\right)\right)
$$

**Lean declaration (line 97)**

```lean
noncomputable def baseChangeGf [NumberField.IsCMField E] :
    Gf E n →* Gf E' n := U.map _ (adeleMap_star (algebraMap ..))
```

## `galoisGf`

> The action of σ in Gal(E'/E) on the finite adelic unitary group over E', entry by entry.

**Abbreviation**

define $\mathord{\text{galoisGf}}$ as $\mathord{\text{U.mapEnd}}\left(\mathord{\text{adeleMap\_star}}\left(\sigma\right)\right)$ with values of type $\mathord{\text{Gf}}\left(E', n\right) \mathbin{\text{→*}} \mathord{\text{Gf}}\left(E', n\right)$.

$$
\mathord{\text{galoisGf}} = \mathord{\text{U.mapEnd}}\left(\mathord{\text{adeleMap\_star}}\left(\sigma\right)\right)
$$

**Lean declaration (line 101)**

```lean
noncomputable abbrev galoisGf : Gf E' n →* Gf E' n := U.mapEnd (adeleMap_star σ)
```

## `placesAbove`

> The set of finite places of E' lying above a place of S or above the complex conjugate of a
> place of S.

This declaration is shown in the original Lean. Unsupported symbol '.

**Lean declaration (line 111)**

```lean
def placesAbove := .below (L := E') E ⁻¹' S.conjClosure
```

## `atPlace_galoisGf`

**Lemma**

For any parameter of type $\mathord{\text{Gf}}\left(\mathord{\text{\_}}, n\right)$ $g$, parameter $v$, parameter $h$, $\mathord{\text{galoisGf}}\left(\sigma, g\right).\mathord{\text{atPlace}}\left(u\right)$ equals $\mathord{\text{.map}}\left(\mathord{\text{locMap}}\left(\sigma, h\right), \mathord{\text{g.atPlace}}\left(v\right)\right)$.

$$
\begin{gathered}
\forall\, g : \mathord{\text{Gf}}\left(\mathord{\text{\_}}, n\right),\; v,\; h, \\
\mathord{\text{galoisGf}}\left(\sigma, g\right).\mathord{\text{atPlace}}\left(u\right) = \mathord{\text{.map}}\left(\mathord{\text{locMap}}\left(\sigma, h\right), \mathord{\text{g.atPlace}}\left(v\right)\right)
\end{gathered}
$$

**Lean declaration (line 114)**

```lean
lemma atPlace_galoisGf (g : Gf _ n) {v} h : (galoisGf σ g).atPlace u =
  .map (locMap σ h) (g.atPlace v)
```

## `IsMatchingPairAbove`

> The condition `IsMatchingPair` for σ on the finite adeles of E', degree [E':E], the idempotent
> of the places above S ∪ S̄, and the ideles killed by μ∘Nm.

**Abbreviation**

define $\mathord{\text{IsMatchingPairAbove}}$ as $\mathord{\text{IsMatchingPair}}\left(\mathord{\text{adeleMap\_star}}\left(\sigma\right), \mathord{\text{finrank}}\left(E, E'\right), \mathord{\text{idem}}\left(\mathord{\text{placesAbove}}\left(\mathord{\text{\_}}, S\right)\right), \mathord{\text{normKer}}\left(E', \mu\right), \left(\mathord{\text{baseChangeGf}} : \mathord{\text{Gf}}\left(E, n\right) \to \mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{IsMatchingPairAbove}} = \mathord{\text{IsMatchingPair}}\left(\mathord{\text{adeleMap\_star}}\left(\sigma\right), \mathord{\text{finrank}}\left(E, E'\right), \mathord{\text{idem}}\left(\mathord{\text{placesAbove}}\left(\mathord{\text{\_}}, S\right)\right), \mathord{\text{normKer}}\left(E', \mu\right), \left(\mathord{\text{baseChangeGf}} : \mathord{\text{Gf}}\left(E, n\right) \to \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 119)**

```lean
abbrev IsMatchingPairAbove := IsMatchingPair (adeleMap_star σ) (finrank E E')
  (idem (placesAbove _ S)) (normKer E' μ) (baseChangeGf : Gf E n → _)
```

## `continuous_baseChangeGf`

**Lemma**

$\mathord{\text{Continuous}}\left(\left(\mathord{\text{baseChangeGf}} : \mathord{\text{Gf}}\left(E, n\right) \to \mathord{\text{Gf}}\left(E', n\right)\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\left(\mathord{\text{baseChangeGf}} : \mathord{\text{Gf}}\left(E, n\right) \to \mathord{\text{Gf}}\left(E', n\right)\right)\right)
$$

**Lean declaration (line 122)**

```lean
lemma continuous_baseChangeGf : Continuous (baseChangeGf : Gf E n → Gf E' n)
```

## `atPlace_baseChangeGf`

**Lemma**

$\mathord{\text{baseChangeGf}}\left(g\right).\mathord{\text{atPlace}}\left(u\right)$ equals $\mathord{\text{.map}}\left(\mathord{\text{locMap}}\left(\mathord{\text{\_}}, \mathord{\text{rfl}}\right), \mathord{\text{g.atPlace}}\left(\mathord{\text{u.below}}\left(E\right)\right)\right)$.

$$
\mathord{\text{baseChangeGf}}\left(g\right).\mathord{\text{atPlace}}\left(u\right) = \mathord{\text{.map}}\left(\mathord{\text{locMap}}\left(\mathord{\text{\_}}, \mathord{\text{rfl}}\right), \mathord{\text{g.atPlace}}\left(\mathord{\text{u.below}}\left(E\right)\right)\right)
$$

**Lean declaration (line 124)**

```lean
lemma atPlace_baseChangeGf : (baseChangeGf g).atPlace u =
  .map (locMap _ rfl) (g.atPlace (u.below E))
```

## `atPlace_sub_one_apply`

**Lemma**

For any parameter $i$, $j$, $\left(\mathord{\text{g.atPlace}}\left(w\right).1 - 1\right)\left(i, j\right)$ equals $\left(\mathord{\text{g.1.1}} - 1\right)\left(i, j, w\right)$.

$$
\begin{gathered}
\forall\, i, j, \\
\left(\mathord{\text{g.atPlace}}\left(w\right).1 - 1\right)\left(i, j\right) = \left(\mathord{\text{g.1.1}} - 1\right)\left(i, j, w\right)
\end{gathered}
$$

**Lean declaration (line 127)**

```lean
lemma atPlace_sub_one_apply i j : ((g.atPlace w).1 - 1) i j = (g.1.1 - 1) i j w
```

## `star_mem_placesAbove`

**Lemma**

$\mathord{\text{star}}\left(u\right)$ belongs to $\mathord{\text{placesAbove}}\left(\mathord{\text{\_}}, S\right)$ if and only if $u$ belongs to $\mathord{\text{placesAbove}}\left(\mathord{\text{\_}}, S\right)$.

$$
\mathord{\text{star}}\left(u\right) \in \mathord{\text{placesAbove}}\left(\mathord{\text{\_}}, S\right) \iff u \in \mathord{\text{placesAbove}}\left(\mathord{\text{\_}}, S\right)
$$

**Lean declaration (line 131)**

```lean
@[simp] lemma star_mem_placesAbove : star u ∈ placesAbove _ S ↔
  u ∈ placesAbove _ S
```

## `locMap_mem_Kw`

**Lemma**

For any parameter $f$, parameter $g$, assuming $\mathord{\text{u.comap}}\left(f\right)$ equals $w$ (denoted by $h$), $\mathord{\text{.map}}\left(\mathord{\text{locMap}}\left(f, h\right), g\right)$ belongs to $\mathord{\text{intGL}}\left(n, \mathord{\text{v.integer}}\right)$ if and only if $g$ belongs to $\mathord{\text{intGL}}\left(n, \mathord{\text{v.integer}}\right)$.

$$
\begin{gathered}
\forall\, f,\; h : \mathord{\text{u.comap}}\left(f\right) = w,\; g, \\
\mathord{\text{.map}}\left(\mathord{\text{locMap}}\left(f, h\right), g\right) \in \mathord{\text{intGL}}\left(n, \mathord{\text{v.integer}}\right) \iff g \in \mathord{\text{intGL}}\left(n, \mathord{\text{v.integer}}\right)
\end{gathered}
$$

**Lean declaration (line 135)**

```lean
lemma locMap_mem_Kw {f} (h : u.comap f = w) {g} : .map (locMap f h) g ∈ intGL n v.integer
    ↔ g ∈ intGL n v.integer
```

## `baseChangeGf_mem_Kf`

**Lemma**

$\mathord{\text{baseChangeGf}}\left(g\right)$ belongs to $\mathord{\text{Kf}}\left(E', n\right)$ if and only if $g$ belongs to $\mathord{\text{Kf}}\,\ldots$.

$$
\mathord{\text{baseChangeGf}}\left(g\right) \in \mathord{\text{Kf}}\left(E', n\right) \iff g \in \mathord{\text{Kf}}\,\ldots
$$

**Lean declaration (line 138)**

```lean
lemma baseChangeGf_mem_Kf : baseChangeGf g ∈ Kf E' n ↔
  g ∈ Kf ..
```

## `baseChangeGf_mem_supportedOn`

**Lemma**

if $g$ belongs to $\mathord{\text{supportedOn}}\left(n, S\right)$, then $\mathord{\text{baseChangeGf}}\left(g\right)$ belongs to $\mathord{\text{supportedOn}}\left(n, \mathord{\text{placesAbove}}\left(E', S\right)\right)$.

$$
\begin{gathered}
g \in \mathord{\text{supportedOn}}\left(n, S\right)\;\Longrightarrow \\
\mathord{\text{baseChangeGf}}\left(g\right) \in \mathord{\text{supportedOn}}\left(n, \mathord{\text{placesAbove}}\left(E', S\right)\right)
\end{gathered}
$$

**Lean declaration (line 141)**

```lean
lemma baseChangeGf_mem_supportedOn : g ∈ supportedOn n S → baseChangeGf g ∈ supportedOn n
  (placesAbove E' S)
```

## `idem_smul_eq_iff_mem_trivialOn`

**Lemma**

$\mathord{\text{idem}}\left(S\right) \cdot \mathord{\text{g.1.1}}$ equals $\mathord{\text{idem}}\left(S\right) \cdot 1$ if and only if $g$ belongs to $\mathord{\text{trivialOn}}\left(n, S\right)$.

$$
\mathord{\text{idem}}\left(S\right) \cdot \mathord{\text{g.1.1}} = \mathord{\text{idem}}\left(S\right) \cdot 1 \iff g \in \mathord{\text{trivialOn}}\left(n, S\right)
$$

**Lean declaration (line 144)**

```lean
lemma idem_smul_eq_iff_mem_trivialOn : idem S • g.1.1 = idem S • 1 ↔
  g ∈ trivialOn n S
```

## `trivialOn_le_localLevel`

**Lemma**

For any parameter $K$, $\mathord{\text{trivialOn}}\left(n, S\right)$ is less than or equal to $\mathord{\text{localLevel}}\left(n, S, K\right)$.

$$
\begin{gathered}
\forall\, K, \\
\mathord{\text{trivialOn}}\left(n, S\right) \le \mathord{\text{localLevel}}\left(n, S, K\right)
\end{gathered}
$$

**Lean declaration (line 148)**

```lean
lemma trivialOn_le_localLevel {K} : trivialOn n S ≤ localLevel n S K
```

## `adeleMap_idem_placesAbove`

**Lemma**

$\mathord{\text{adeleMap}}\left(\sigma, \mathord{\text{idem}}\left(\mathord{\text{placesAbove}}\left(E', S\right)\right)\right)$ equals $\mathord{\text{idem}}\left(\mathord{\text{placesAbove}}\left(E', S\right)\right)$.

$$
\mathord{\text{adeleMap}}\left(\sigma, \mathord{\text{idem}}\left(\mathord{\text{placesAbove}}\left(E', S\right)\right)\right) = \mathord{\text{idem}}\left(\mathord{\text{placesAbove}}\left(E', S\right)\right)
$$

**Lean declaration (line 150)**

```lean
lemma adeleMap_idem_placesAbove : adeleMap σ (idem (placesAbove E' S)) =
  idem (placesAbove E' S)
```

## `IsStep.isClopen_normKer`

**Lemma**

For any parameter of type $\mathord{\text{IsStep}}\left(E', \mu\right)$ $\mathord{\text{hμ}}$, $\mathord{\text{IsClopen}}\left(\mathord{\text{normKer}}\left(E', \mu\right).\mathord{\text{carrier}}\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hμ}} : \mathord{\text{IsStep}}\left(E', \mu\right), \\
\mathord{\text{IsClopen}}\left(\mathord{\text{normKer}}\left(E', \mu\right).\mathord{\text{carrier}}\right)
\end{gathered}
$$

**Lean declaration (line 154)**

```lean
lemma IsStep.isClopen_normKer (hμ : IsStep E' μ) : IsClopen (normKer E' μ).carrier
```

## `IsStep.exists_gal_ne_one`

**Lemma**

For any parameter of type $\mathord{\text{IsStep}}\left(E', \mu\right)$ $\mathord{\text{hμ}}$, There exists parameter of type $\mathord{\text{Gal}}\left(\frac{E'}{E}\right)$ $\sigma$ such that $\sigma$ does not equal $1$.

$$
\begin{gathered}
\forall\, \mathord{\text{hμ}} : \mathord{\text{IsStep}}\left(E', \mu\right), \\
\exists\, \sigma : \mathord{\text{Gal}}\left(\frac{E'}{E}\right),\quad \sigma \ne 1
\end{gathered}
$$

**Lean declaration (line 158)**

```lean
lemma IsStep.exists_gal_ne_one (hμ : IsStep E' μ) : ∃ σ : Gal(E'/E), σ ≠ 1
```

## `adeleMap_pow_finrank_eq_one`

**Lemma**

assuming an instance of $\mathord{\text{IsGalois}}\left(E, E'\right)$ is available, $\mathord{\text{adeleMap}}\left(\left(\sigma : E' \mathbin{\text{→+*}} E'\right)\right)^{\mathord{\text{finrank}}\left(E, E'\right)}$ equals $1$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsGalois}}\left(E, E'\right)\right], \\
\mathord{\text{adeleMap}}\left(\left(\sigma : E' \mathbin{\text{→+*}} E'\right)\right)^{\mathord{\text{finrank}}\left(E, E'\right)} = 1
\end{gathered}
$$

**Lean declaration (line 161)**

```lean
lemma adeleMap_pow_finrank_eq_one [IsGalois E E'] : adeleMap (σ : E' →+* E') ^ finrank E
  E' = 1
```

## Lean context

```lean
open NumberField InfinitePlace Module Fintype Polynomial AdjoinRoot Algebra ComplexConjugate

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {P : E[X]} [h : Fact (Irreducible P)]

variable {E : Type} (E' : Type) [Field E] [NumberField E] [IsCMField E] [Field E'] [NumberField E']
  [Algebra E E'] (μ : outParam ((𝔸f E)ˣ →* ℂˣ))

variable {E E' : _} [Field E] [NumberField E] [Field E'] [NumberField E']
  [NumberField.IsCMField E'] [Algebra E E'] {n} [Fintype n] (σ : Gal(E'/E))

omit [NumberField E] [NumberField E'] [NumberField.IsCMField E'] in

omit [NumberField.IsCMField E'] in

open Matrix Valued Gf IsGalois

variable {E E' n : _} [Field E] [CMType E] [Field E'] [CMType E'] [Algebra E E'] [Fintype n] (σ :
  Gal(E'/E)) (μ : (𝔸f E)ˣ →* ℂˣ) {w : FinPlace E} {u : FinPlace E'} (S : Set (FinPlace E)) (g :
  Gf E n)

variable (E') in

omit [CMType E] in

variable {σ μ S g}

omit [Algebra E E'] in

omit [CMType E'] in

omit [CMType E'] in
```
