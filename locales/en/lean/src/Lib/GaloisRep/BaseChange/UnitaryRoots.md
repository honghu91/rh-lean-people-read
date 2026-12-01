# Mathematical notes on `UnitaryRoots.lean`

Source file `src/Lib/GaloisRep/BaseChange/UnitaryRoots.lean`

Declarations identified: 13.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Cyclic base change of prime degree for definite unitary groups (weak lift, local
> matching) (known result; see Lib.GaloisRep.BaseChange.BaseChangeEigenchar).
> 
> Part of: Landherr's Hasse principle for hermitian forms; weak approximation for unitary groups
> (known result; see Lib.Adelic.Landherr.Landherr).
> 
> This file: Hasse principle for norms in one CM field via reciprocity and Hasse's norm theorem.
> Adelically split unitary cocycles split rationally (Landherr); normal matrices are semisimple.
> Polynomial roots inverting the norm map; products of local matching pairs.

## `exists_star_principalIdele_mul_eq`

**Lemma**

For any parameter of type $L$ $x$, parameter of type $\mathord{\text{𝔸f}}\left(L\right)$ $w$, assuming $w$ equals $x \cdot \mathord{\text{star}}\left(w\right)$ (denoted by $h$), There exists parameter $y$ such that $\mathord{\text{IsSelfAdjoint}}\left(\mathord{\text{principalIdele}}\left(y\right).1 \cdot w\right)$ holds.

$$
\begin{gathered}
\forall\, x : L,\; w : \mathord{\text{𝔸f}}\left(L\right),\; h : w = x \cdot \mathord{\text{star}}\left(w\right), \\
\exists\, y,\quad \mathord{\text{IsSelfAdjoint}}\left(\mathord{\text{principalIdele}}\left(y\right).1 \cdot w\right)
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
lemma exists_star_principalIdele_mul_eq (x : L) {w : 𝔸f L} (h : w = x * star w) : ∃ y, IsSelfAdjoint
  ((principalIdele y).1 * w)
```

## `IsStep.exists_selfAdjoint_of_norm`

> Hasse principle for a step E'/E and a CM field L = E'(x), xx̄ = 1, g any element of Gal(L/E)
> fixing x (its norm N runs over orderOf g steps): an idele u with μ(N_{L/E}u) = 1 whose g-norm N
> satisfies N = xN̄ has c̄·z·u·g(c) = s, z in L, c invertible, s̄ = s.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 27)**

```lean
lemma IsStep.exists_selfAdjoint_of_norm [NumberField E] [IsCMField E] [Algebra E E'] [Algebra E' L]
  [IsScalarTower E E' L] {μ} (hμ : IsStep (E := E) E' μ) {g : Gal(L/E)} {x} (hx : g x = x) (hL :
  E'[x] = ⊤) u (hu : u ∈ normKer L μ) (hN : let N := (u.1 * adeleMap g ·)^[orderOf g] 1; N =
    x • star N) :
  ∃ z c, IsUnit c ∧ IsSelfAdjoint (star c * ((principalIdele z * u).1 * adeleMap g c)) := by
  let K := fixedField (zpowers g)
  algebraize [Ω.fieldEmb L, (Ω.fieldEmb L).comp (algebraMap E L),
    (Ω.fieldEmb L).comp (algebraMap E' L)]
  lift x to K using (smul_eq_self_of_mem_zpowers ·.2 hx)
  rcases IsScalarTower.to₁₂₄ E E' L Ω, @id (IsGalois K L) (of_fixed_field ..),
    (subgroupEquivAlgEquiv _).isCyclic.1 (isCyclic_zpowers g), isCMField_of_forall_exists_conj E
    fun y : K ↦ ⟨⟨_, fun a ↦ (map_star_CM a.1.toRingHom y).trans (congrArg _ (y.2 a))⟩,
    (by simp [← lift_algebraMap_apply L ·])⟩
  have nm w := (finAdeleIncl_adeleNorm K L w).trans (((finEquivZPowers
    (isOfFinOrder_of_finite g)).trans (subgroupEquivAlgEquiv _).1).prod_comp _).symm
  obtain ⟨⟨y, a, w, -, e⟩, ⟨χ, i⟩, ψ, j⟩ := (exists_star_principalIdele_mul_eq x (adeleMap_injective
    _ ((nm u).trans (by simpa [adeleMap_star, nm, iterate_mul_apply, adeleMap_gal_pow,
    prod_range] using! hN)))).imp ((@exists_eq_principalIdele_mul_norm K _ {}).1 (t :=
    principalIdele · * u.map _) · 1 (by simp)), exists_char_of_isCyclic (isCyclic_of_prime_card
    (card_aut_eq_finrank E E')), exists_char_of_isCyclic ‹_›
  obtain ⟨c, s, -, ⟨⟩⟩ := (char_artinMap_eq_one_iff ψ w).1 ((artinMap _ w).exists_rep.elim
    fun f r ↦ r ▸ eq_fixingSubgroup_of_isProGalois (J := j).1.ge fun ⟨_, _, rfl⟩ ↦ hL.ge.trans
    (AlgHom.adjoin_le_equalizer ⟨f.toRingHom.comp _, (eq_fixingSubgroup_of_isProGalois (J := i).1.le
    (artinMap_adeleNorm (g := f.restrictScalars E) r.symm 1 (by tauto) ▸ (char_artinMap_eq_one_iff
    ..).2 (by simpa [← (((adeleNorm E K).comp (adeleNorm K L)).ext adeleNorm_adeleNorm),
    isTotallyPositive_of_isTotallyComplex, ← hμ.apply_norm_eq_one_iff, hμ.apply_principal,
    map_adeleNorm_principalIdele, units_map_adeleNorm_star, eq_inv_mul_of_mul_eq e] using
    hu)) ⟨_, ·, rfl⟩)⟩ (algHom ..) (forall_eq.2 (f.4 x))) ⟨⟩)
  have ⟨k, H⟩ : (s * star s / u).map (adeleNorm ..) ∈ principalIdele.range :=
    ⟨y / (a * c * star c), by simp [div_eq_div_iff_mul_eq_mul, e, Units.ext_iff]; ring⟩
  obtain ⟨z, rfl⟩ :=
    hasse_norm k (congr($H.1 ·) ▸ adeleNorm_mem_closure) (isTotallyPositive_of_isTotallyComplex _)
  exact ⟨z, (hilbert90_finite_idele (u := ↑(principalIdele z / _)) (by
    erw [prod_range, ← nm, ← Units.coe_map, map_div, ← H, map_adeleNorm_principalIdele]; simp)).imp
    fun _ ↦ .imp_right (by nth_rw 1 [← ·]; simp [IsSelfAdjoint, division_def]; ring)⟩
```

## `aeval_radical_charpoly`

> A normal matrix over a CM field (one commuting with its conjugate transpose) is killed by
> the radical of its characteristic polynomial.

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(n, n, E\right)$ $M$, assuming an instance of $\mathord{\text{IsCMField}}\left(E\right)$ is available and an instance of $\mathord{\text{IsStarNormal}}\left(M\right)$ is available, $\mathord{\text{aeval}}\left(M, \mathord{\text{radical}}\left(\mathord{\text{M.charpoly}}\right)\right)$ equals $0$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsCMField}}\left(E\right)\right],\; M : \mathord{\text{Matrix}}\left(n, n, E\right),\; \left[\mathord{\text{IsStarNormal}}\left(M\right)\right], \\
\mathord{\text{aeval}}\left(M, \mathord{\text{radical}}\left(\mathord{\text{M.charpoly}}\right)\right) = 0
\end{gathered}
$$

**Lean declaration (line 70)**

```lean
@[simp] lemma aeval_radical_charpoly [IsCMField E]
    {M : Matrix n n E} [IsStarNormal M] : aeval M (radical
  M.charpoly) = 0
```

## `galois_descent_prime`

> For E'/E Galois of prime degree and σ ≠ 1 in its Galois group, every element of E' fixed by
> σ lies in E.

**Lemma**

For any parameter $x$, assuming $\sigma\left(x\right)$ equals $x$ (denoted by $h$), $x$ belongs to $\mathord{\text{algebraMap}}\left(E, \mathord{\text{\_}}\right).\mathord{\text{range}}$.

$$
\begin{gathered}
\forall\, x,\; h : \sigma\left(x\right) = x, \\
x \in \mathord{\text{algebraMap}}\left(E, \mathord{\text{\_}}\right).\mathord{\text{range}}
\end{gathered}
$$

**Lean declaration (line 83)**

```lean
lemma galois_descent_prime ⦃x⦄ (h : σ x = x) : x ∈ (algebraMap E _).range
```

## `adeleMap_galois_descent`

> For E'/E Galois of prime degree and σ ≠ 1 in its Galois group, every finite adele of E'
> fixed by σ comes from a finite adele of E.

**Lemma**

For any parameter $x$, assuming $\mathord{\text{adeleMap}}\left(\sigma, x\right)$ equals $x$ (denoted by $h$), $x$ belongs to $\mathord{\text{finAdeleIncl}}\left(E, E'\right).\mathord{\text{range}}$.

$$
\begin{gathered}
\forall\, x,\; h : \mathord{\text{adeleMap}}\left(\sigma, x\right) = x, \\
x \in \mathord{\text{finAdeleIncl}}\left(E, E'\right).\mathord{\text{range}}
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
lemma adeleMap_galois_descent ⦃x⦄ (h : adeleMap σ x = x) : x ∈ (finAdeleIncl E E').range
```

## `U.hasse_principle_coboundary`

> Hasse principle for cocycles: for E stably unramified, E'/E Galois of prime degree, σ ≠ 1, a
> rational point s of the standard definite U(n) over E' with twisted norm 1 that equals
> uσ(u)⁻¹ over the finite adeles equals gσ(g)⁻¹ with g rational.

**Lemma**

For any type $E$, parameter of type $\mathord{\text{Gal}}\left(\frac{E'}{E}\right)$ $\sigma$, parameter $s$, parameter of type $\mathord{\text{Gf}}\left(\mathord{\text{\_}}, n\right)$ $u$, assuming an instance of $\mathord{\text{IsCMField}}\left(E'\right)$ is available and $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(E, E'\right)$ is available and an instance of $\mathord{\text{IsGalois}}\left(E, E'\right)$ is available and $\sigma$ does not equal $1$ (denoted by $\mathord{\text{hσ}}$) and an instance of $\mathord{\text{Fact}}\left(\mathord{\text{finrank}}\left(E, E'\right).\mathord{\text{Prime}}\right)$ is available and an instance of $\mathord{\text{StablyUnram}}\left(E\right)$ is available and $\mathord{\text{map}}\left(\mathord{\text{algebraMap}}\left(E', \mathord{\text{\_}}\right), s\right)$ equals $u \cdot \mathord{\text{galoisGf}}\left(\sigma, u\right)^{-1}$ (denoted by $\mathord{\text{hs}}$) and $\mathord{\text{twistedNorm}}\left(\mathord{\text{mapEnd}}\left(\mathord{\text{map\_star\_CM}}\left(\sigma\right)\right), \mathord{\text{finrank}}\left(E, E'\right), s\right)$ equals $1$ (denoted by $\mathord{\text{hN}}$), There exists parameter $g$ such that $\mathord{\text{mapEnd}}\left(\mathord{\text{map\_star\_CM}}\left(\sigma\right), g\right)$ equals $s^{-1} \cdot g$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsCMField}}\left(E'\right)\right],\; E : \mathord{\text{Type}},\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; \left[\mathord{\text{Algebra}}\left(E, E'\right)\right],\; \left[\mathord{\text{IsGalois}}\left(E, E'\right)\right],\; \sigma : \mathord{\text{Gal}}\left(\frac{E'}{E}\right),\; \mathord{\text{hσ}} : \sigma \ne 1,\; \left[\mathord{\text{Fact}}\left(\mathord{\text{finrank}}\left(E, E'\right).\mathord{\text{Prime}}\right)\right],\; \left[\mathord{\text{StablyUnram}}\left(E\right)\right],\; s,\; u : \mathord{\text{Gf}}\left(\mathord{\text{\_}}, n\right),\; \mathord{\text{hs}} : \mathord{\text{map}}\left(\mathord{\text{algebraMap}}\left(E', \mathord{\text{\_}}\right), s\right) = u \cdot \mathord{\text{galoisGf}}\left(\sigma, u\right)^{-1},\; \mathord{\text{hN}} : \mathord{\text{twistedNorm}}\left(\mathord{\text{mapEnd}}\left(\mathord{\text{map\_star\_CM}}\left(\sigma\right)\right), \mathord{\text{finrank}}\left(E, E'\right), s\right) = 1, \\
\exists\, g,\quad \mathord{\text{mapEnd}}\left(\mathord{\text{map\_star\_CM}}\left(\sigma\right), g\right) = s^{-1} \cdot g
\end{gathered}
$$

**Lean declaration (line 96)**

```lean
lemma U.hasse_principle_coboundary [IsCMField E']
    {E : Type} [Field E] [CMType E] [Algebra E E'] [IsGalois E E']
    {σ : Gal(E'/E)} (hσ : σ ≠ 1) [Fact (finrank E E').Prime] [StablyUnram E] {s} (u : Gf _ n) (hs :
  (map (algebraMap E' _)) s = u * (galoisGf σ u)⁻¹) (hN : twistedNorm (mapEnd (map_star_CM σ))
  (finrank E E') s = 1) : ∃ g, mapEnd (map_star_CM σ) g = s⁻¹ * g
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{IsStarNormal}}\left(\mathord{\text{γ.1.1}}\right)$.

$$
\mathord{\text{IsStarNormal}}\left(\mathord{\text{γ.1.1}}\right)
$$

**Lean declaration (line 125)**

```lean
instance : IsStarNormal γ.1.1
```

## `U.isRootQuotient_conj`

**Lemma**

assuming $\gamma \cdot c$ equals $c \cdot \mathord{\text{γ'}}$ (denoted by $h$), if $\mathord{\text{IsRootQuotient}}\left(\mathord{\text{γ'}}, z, a\right)$ holds, then $\mathord{\text{IsRootQuotient}}\left(\gamma, z, \uparrow \left(c \cdot a \cdot c^{-1}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \gamma \cdot c = c \cdot \mathord{\text{γ'}}, \\
\mathord{\text{IsRootQuotient}}\left(\mathord{\text{γ'}}, z, a\right)\;\Longrightarrow \\
\mathord{\text{IsRootQuotient}}\left(\gamma, z, \uparrow \left(c \cdot a \cdot c^{-1}\right)\right)
\end{gathered}
$$

**Lean declaration (line 129)**

```lean
lemma U.isRootQuotient_conj (h : γ * c = c * γ') : IsRootQuotient γ' z a → IsRootQuotient γ z
  ↑(c * a * c⁻¹)
```

## `U.isRootQuotient_map`

**Lemma**

For any parameter of type $R \mathbin{\text{→+*}} S$ $f$, parameter $\mathord{\text{hf}}$, parameter of type $\mathord{\text{IsRootQuotient}}\left(\gamma, z, a\right)$ $h$, $\mathord{\text{IsRootQuotient}}\left(\mathord{\text{map}}\left(f, \mathord{\text{hf}}, \gamma\right), \mathord{\text{z.map}}\left(f\right), \left(\mathord{\text{map}}\left(f, \mathord{\text{hf}}, a\right) : U\left(1\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, f : R \mathbin{\text{→+*}} S,\; \mathord{\text{hf}},\; h : \mathord{\text{IsRootQuotient}}\left(\gamma, z, a\right), \\
\mathord{\text{IsRootQuotient}}\left(\mathord{\text{map}}\left(f, \mathord{\text{hf}}, \gamma\right), \mathord{\text{z.map}}\left(f\right), \left(\mathord{\text{map}}\left(f, \mathord{\text{hf}}, a\right) : U\left(1\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 133)**

```lean
lemma U.isRootQuotient_map {f : R →+* S} hf (h : IsRootQuotient γ z a) : IsRootQuotient ((map f hf)
  γ) (z.map f) ((map f hf) a : U 1)
```

## `U.existsUnique_isRootQuotient`

**Lemma**

For any parameter of type $\mathord{\text{IsUnit}}\left(\mathord{\text{aeval}}\left(\mathord{\text{γ.1.1}}, z\right)\right)$ $h$, There is a unique parameter of type $U\left(1\right)$ $a$ such that $\mathord{\text{IsRootQuotient}}\left(\gamma, z, \mathord{\text{a.1.1}}\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsUnit}}\left(\mathord{\text{aeval}}\left(\mathord{\text{γ.1.1}}, z\right)\right), \\
\exists!\, a : U\left(1\right),\quad \mathord{\text{IsRootQuotient}}\left(\gamma, z, \mathord{\text{a.1.1}}\right)
\end{gathered}
$$

**Lean declaration (line 136)**

```lean
lemma U.existsUnique_isRootQuotient (h : IsUnit (aeval γ.1.1 z)) : ∃! a : U 1,
  IsRootQuotient γ z a.1.1
```

## `IsRootQuotient.mul`

**Lemma**

if $\mathord{\text{IsRootQuotient}}\left(\gamma, z, x\right)$ holds and $\mathord{\text{IsRootQuotient}}\left(\gamma, w, y\right)$ holds, then $\mathord{\text{IsRootQuotient}}\left(\gamma, z \cdot w, x \cdot y\right)$ holds.

$$
\begin{gathered}
\mathord{\text{IsRootQuotient}}\left(\gamma, z, x\right)\;\Longrightarrow \\
\mathord{\text{IsRootQuotient}}\left(\gamma, w, y\right)\;\Longrightarrow \\
\mathord{\text{IsRootQuotient}}\left(\gamma, z \cdot w, x \cdot y\right)
\end{gathered}
$$

**Lean declaration (line 141)**

```lean
lemma IsRootQuotient.mul : IsRootQuotient γ z x → IsRootQuotient γ w y → IsRootQuotient γ (z * w)
  (x * y)
```

## `IsMatchingPair.mul`

**Lemma**

For any parameter $A$, $j$, $K$, $L$, $f$, $f'$, $\varphi$, $\mathord{\text{φ'}}$, parameter of type $\mathord{\text{IsMatchingPair}}\left(\left(A := A\right), \left(n := n\right), \mathord{\text{hσ}}, p, u, D, j, K, f, \varphi\right)$ $h$, parameter of type $\mathord{\text{IsMatchingPair}}\left(\mathord{\text{hσ}}, p, v, D, j, L, f', \mathord{\text{φ'}}\right)$ $h'$, if $u \cdot v$ equals $0$ and $u \cdot u$ equals $u$ and $v \cdot v$ equals $v$ and $\mathord{\text{star}}\left(u\right)$ equals $u$ and $\mathord{\text{star}}\left(v\right)$ equals $v$, then $\mathord{\text{IsMatchingPair}}\left(\mathord{\text{hσ}}, p, u + v, D, j, K \sqcap L, f \cdot f', \varphi \cdot \mathord{\text{φ'}}\right)$ holds.

$$
\begin{gathered}
\forall\, A, j, K, L, f, f', \varphi, \mathord{\text{φ'}},\; h : \mathord{\text{IsMatchingPair}}\left(\left(A := A\right), \left(n := n\right), \mathord{\text{hσ}}, p, u, D, j, K, f, \varphi\right),\; h' : \mathord{\text{IsMatchingPair}}\left(\mathord{\text{hσ}}, p, v, D, j, L, f', \mathord{\text{φ'}}\right), \\
u \cdot v = 0\;\Longrightarrow \\
u \cdot u = u\;\Longrightarrow \\
v \cdot v = v\;\Longrightarrow \\
\mathord{\text{star}}\left(u\right) = u\;\Longrightarrow \\
\mathord{\text{star}}\left(v\right) = v\;\Longrightarrow \\
\mathord{\text{IsMatchingPair}}\left(\mathord{\text{hσ}}, p, u + v, D, j, K \sqcap L, f \cdot f', \varphi \cdot \mathord{\text{φ'}}\right)
\end{gathered}
$$

**Lean declaration (line 144)**

```lean
lemma IsMatchingPair.mul {A j K L f f' φ φ'} (h : IsMatchingPair (A := A) (n := n) hσ p u D j K f φ)
  (h' : IsMatchingPair hσ p v D j L f' φ') : u * v = 0 → u * u = u → v * v = v → star u = u →
  star v = v → IsMatchingPair hσ p (u + v) D j (K ⊓ L) (f * f') (φ *
  φ')
```

## `IsRootQuotient.twistedNorm_eq_mul`

**Lemma**

For any parameter of type $\mathord{\text{IsRootQuotient}}\left(\gamma, \mathord{\text{twistedNorm}}\left(\mathord{\text{.map}}\left(\sigma\right), p, z\right), \gamma\right)$ $h$, parameter of type $\mathord{\text{IsRootQuotient}}\left(\gamma, z, a\right)$ $\mathord{\text{ha}}$, parameter of type $\mathord{\text{IsUnit}}\left(\mathord{\text{aeval}}\left(\mathord{\text{γ.1.1}}, z\right)\right)$ $\mathord{\text{hu}}$, assuming $\gamma \cdot c$ equals $c \cdot \mathord{\text{mapEnd}}\left(\mathord{\text{hσ}}, \gamma\right)$ (denoted by $\mathord{\text{hc}}$), $\mathord{\text{twistedNorm}}\left(\mathord{\text{mapEnd}}\left(\mathord{\text{hσ}}\right), p, c\right)$ equals $\gamma \cdot \mathord{\text{twistedNorm}}\left(\mathord{\text{mapEnd}}\left(\mathord{\text{hσ}}\right), p, a^{-1} \cdot c\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsRootQuotient}}\left(\gamma, \mathord{\text{twistedNorm}}\left(\mathord{\text{.map}}\left(\sigma\right), p, z\right), \gamma\right),\; \mathord{\text{hc}} : \gamma \cdot c = c \cdot \mathord{\text{mapEnd}}\left(\mathord{\text{hσ}}, \gamma\right),\; \mathord{\text{ha}} : \mathord{\text{IsRootQuotient}}\left(\gamma, z, a\right),\; \mathord{\text{hu}} : \mathord{\text{IsUnit}}\left(\mathord{\text{aeval}}\left(\mathord{\text{γ.1.1}}, z\right)\right), \\
\mathord{\text{twistedNorm}}\left(\mathord{\text{mapEnd}}\left(\mathord{\text{hσ}}\right), p, c\right) = \gamma \cdot \mathord{\text{twistedNorm}}\left(\mathord{\text{mapEnd}}\left(\mathord{\text{hσ}}\right), p, a^{-1} \cdot c\right)
\end{gathered}
$$

**Lean declaration (line 155)**

```lean
lemma IsRootQuotient.twistedNorm_eq_mul (h : IsRootQuotient γ (twistedNorm (.map σ) p z) γ) (hc :
  γ * c = c * mapEnd hσ γ) (ha : IsRootQuotient γ z a) (hu : IsUnit (aeval γ.1.1 z)) : twistedNorm
  (mapEnd hσ) p c = γ * twistedNorm (mapEnd hσ) p (a⁻¹ * c)
```

## Lean context

```lean
open Subgroup NumberField Algebra IntermediateField IsGalois ComplexEmbedding Finset

variable {E E' : Type} {L} [Field L] [NumberField L] [IsCMField L] [Field E] [Field E']
  [Algebra E L]

open Matrix Polynomial UniqueFactorizationMonoid Classical ComplexOrder Module Function U

variable {E E' n : Type} [Field E] [NumberField E] [Field E'] [NumberField E']
  [Algebra E E'] [IsGalois E E'] [Fintype n] {σ : Gal(E'/E)} (hσ : σ ≠ 1)
  [Fact (finrank E E').Prime]

include hσ

omit hσ in

omit hσ

variable {R S n : Type _} [CommRing R] [StarRing R] [Fintype n] {γ γ' a c : U (1 : Matrix n n R)}
  {σ : R →+* R} {z : Polynomial R} {w : Polynomial R} {p : ℕ} {u : R} {v : R} {D : Subgroup Rˣ}
  {x : Matrix n n R} {y : Matrix n n R} [CommRing S] [StarRing S] {hσ : ∀ x, σ _ = _}

attribute [local simp] mul_assoc mul_add conjTranspose_nonsing_inv map_aeval_matrix IsRootQuotient
```
