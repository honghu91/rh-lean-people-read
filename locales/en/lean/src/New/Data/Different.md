# Mathematical notes on `Different.lean`

Source file `src/New/Data/Different.lean`

Declarations identified: 73.
Declarations shown in the original Lean: 9.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: records of the data and parameters of this proof, names for its objects.
> 
> Set-up for this proof: dictionaries between two encodings of the same objects.
> 
> This file: Parameters N₀, d; fields K, E; infinite places as a group; CM type. Dictionary between
> places, Galois elements and residue classes; counts of all infinite places of E and of those
> congruent to 1 modulo N₀. Permutation of infinite
> places of E by an automorphism of ℂ over K. Roots of unity of K(ζ) are powers of ζ; the norm to K.
> Different of K(ζ) over K and ℚ, monogenicity, imaginary generator, its size.

## `Parameters`

> The fixed parameters: a positive multiple N₀ of 18480 and a prime d ≡ N₀/2 − 1 mod N₀
> (stated as: N₀ divides 2(d + 1), not d + 1).

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 23)**

```lean
@[local grind] structure Parameters where
  (N₀ d : ℕ)
  dvd_N₀ : 18480 ∣ N₀
  d_prime : d.Prime
  /-- `d ≡ N₀/2 - 1 mod N₀`. -/
  d_congr : N₀ ∣ 2 * (d + 1) ∧ ¬N₀ ∣ d + 1
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{P.N₀}}\ne 0$.

$$
\mathord{\text{P.N₀}}\ne 0
$$

**Lean declaration (line 34)**

```lean
instance : NeZero P.N₀
```

## `instHeegD`

**Typeclass instance**

provide an instance of $\mathord{\text{PrimeSevenModEight}}\left(\mathord{\text{P.d}}\right)$.

$$
\mathord{\text{PrimeSevenModEight}}\left(\mathord{\text{P.d}}\right)
$$

**Lean declaration (line 36)**

```lean
@[local grind! .] instance instHeegD : PrimeSevenModEight P.d
```

## `_root_.towerDeg`

> The natural number 3^c 2^s with c = ⌊log₃ s⌋ + 5, so that 81s < 3^c ≤ 243s for s ≥ 1; c = 5
> for s = 0.

**Definition**

define $\mathord{\text{\_root\_.towerDeg}}$ as $3^{\mathord{\text{.log}}\left(3, s\right) + 5} \cdot 2^{s\left(\mathord{\text{deriving}}, \mathord{\text{NeZero}}\right)}$.

$$
\mathord{\text{\_root\_.towerDeg}} = 3^{\mathord{\text{.log}}\left(3, s\right) + 5} \cdot 2^{s\left(\mathord{\text{deriving}}, \mathord{\text{NeZero}}\right)}
$$

**Lean declaration (line 41)**

```lean
def _root_.towerDeg := 3 ^ (.log 3 s + 5) * 2 ^ s deriving NeZero
```

## `N₁`

> The natural number N₁ = 3^c 2^s N₀, where 3^c 2^s = `towerDeg` s.

**Abbreviation**

define $\mathord{\text{N₁}}$ as $\mathord{\text{P.N₀}} \cdot \mathord{\text{towerDeg}}\left(s\right)$.

$$
\mathord{\text{N₁}} = \mathord{\text{P.N₀}} \cdot \mathord{\text{towerDeg}}\left(s\right)
$$

**Lean declaration (line 44)**

```lean
abbrev N₁ := P.N₀ * towerDeg s
```

## `dvd_norm_c₀`

> Every prime p dividing N₁ divides (d + 1)/4, the norm of (1 + √−d)/2.

**Lemma**

For any parameter $s$, parameter of type $\mathord{\text{p.Prime}}$ $\mathord{\text{hp}}$, assuming $p$ divides $\mathord{\text{P.N₁}}\left(s\right)$ (denoted by $h$), $p$ divides $\frac{\mathord{\text{P.d}} + 1}{4}$.

$$
\begin{gathered}
\forall\, s,\; \mathord{\text{hp}} : \mathord{\text{p.Prime}},\; h : p \mid \mathord{\text{P.N₁}}\left(s\right), \\
p \mid \frac{\mathord{\text{P.d}} + 1}{4}
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma dvd_norm_c₀ {s} (hp : p.Prime) (h : p ∣ P.N₁ s) : p ∣ (P.d + 1) / 4
```

## `lt_d`

**Lemma**

$64$ is less than $\mathord{\text{P.d}}$.

$$
64 < \mathord{\text{P.d}}
$$

**Lean declaration (line 52)**

```lean
lemma lt_d : 64 < P.d
```

## `chiK_eq_one_of_dvd`

> Every prime p dividing N₁ = 3^c 2^s N₀ has χ_K(p) = (p/d) = 1, so it splits in K = ℚ(√−d).

**Lemma**

For any parameter $s$, parameter of type $\mathord{\text{p.Prime}}$ $\mathord{\text{hp}}$, assuming $p$ divides $\mathord{\text{P.N₁}}\left(s\right)$ (denoted by $h$), $\mathord{\text{chiK}}\left(\mathord{\text{P.d}}, p\right)$ equals $1$.

$$
\begin{gathered}
\forall\, s,\; \mathord{\text{hp}} : \mathord{\text{p.Prime}},\; h : p \mid \mathord{\text{P.N₁}}\left(s\right), \\
\mathord{\text{chiK}}\left(\mathord{\text{P.d}}, p\right) = 1
\end{gathered}
$$

**Lean declaration (line 55)**

```lean
lemma chiK_eq_one_of_dvd {s} (hp : p.Prime) (h : p ∣ P.N₁ s) : chiK P.d p = 1
```

## `thirteen_le_of_chiK_ne_one`

**Lemma**

For any parameter of type $\mathord{\text{p.Prime}}$ $\mathord{\text{hp}}$, if $\mathord{\text{chiK}}\left(\mathord{\text{P.d}}, p\right)$ does not equal $1$, then $13$ is less than or equal to $p$.

$$
\begin{gathered}
\forall\, \mathord{\text{hp}} : \mathord{\text{p.Prime}}, \\
\mathord{\text{chiK}}\left(\mathord{\text{P.d}}, p\right) \ne 1\;\Longrightarrow \\
13 \le p
\end{gathered}
$$

**Lean declaration (line 60)**

```lean
lemma thirteen_le_of_chiK_ne_one (hp : p.Prime) : chiK P.d p ≠ 1 → 13 ≤ p
```

## `K`

> The imaginary quadratic field K = ℚ(i√d), as a subfield of ℂ.

**Abbreviation**

define $K$ as $\mathord{\text{QuadField}}\left(\mathord{\text{P.d}}\right)$.

$$
K = \mathord{\text{QuadField}}\left(\mathord{\text{P.d}}\right)
$$

**Lean declaration (line 64)**

```lean
abbrev K := QuadField P.d
```

## `Mω`

> The natural number M_ω = (N₀d)^(s+6); it is the order of the residue characters ω_w at the
> chosen places.

**Definition**

define $\mathord{\text{Mω}}$ as $\left(\mathord{\text{P.N₀}} \cdot \mathord{\text{P.d}}\right)^{\left(s + 6\right)\left(\mathord{\text{deriving}}, \mathord{\text{NeZero}}\right)}$.

$$
\mathord{\text{Mω}} = \left(\mathord{\text{P.N₀}} \cdot \mathord{\text{P.d}}\right)^{\left(s + 6\right)\left(\mathord{\text{deriving}}, \mathord{\text{NeZero}}\right)}
$$

**Lean declaration (line 68)**

```lean
def Mω := (P.N₀ * P.d) ^ (s + 6) deriving NeZero
```

## `N₁_mul_d_dvd_M_omega`

> The number N₁d divides M_ω = `Parameters.Mω`, for every exponent s.

**Lemma**

For any parameter $P$, $s$, $\mathord{\text{N₁}}\left(P, s\right) \cdot \mathord{\text{P.d}}$ divides $\mathord{\text{P.Mω}}\left(s\right)$.

$$
\begin{gathered}
\forall\, P, s, \\
\mathord{\text{N₁}}\left(P, s\right) \cdot \mathord{\text{P.d}} \mid \mathord{\text{P.Mω}}\left(s\right)
\end{gathered}
$$

**Lean declaration (line 71)**

```lean
lemma N₁_mul_d_dvd_M_omega {P s} : N₁ P s * P.d ∣ P.Mω s
```

## `coprime_N₁_d`

**Lemma**

$\mathord{\text{P.N₁}}\left(s\right).\mathord{\text{Coprime}}\left(\mathord{\text{P.d}}\right)$ holds.

$$
\mathord{\text{P.N₁}}\left(s\right).\mathord{\text{Coprime}}\left(\mathord{\text{P.d}}\right)
$$

**Lean declaration (line 74)**

```lean
lemma coprime_N₁_d : (P.N₁ s).Coprime P.d
```

## `E`

> The field E = K(ζ) obtained from K by adjoining a primitive root of unity ζ of order N₁ =
> 3^c 2^s N₀.

This declaration is shown in the original Lean. Unsupported symbol ,.

**Lean declaration (line 79)**

```lean
def E := CyclotomicField (P.N₁ s) P.K deriving Field, Algebra P.K, NumberField
```

## `Φ`

> The infinite places of the field E = K(ζ) of exponent s; they carry the group structure of
> Gal(E/K) (`Parameters.galOfPlace`).

**Abbreviation**

define $\Phi$ as $\mathord{\text{InfinitePlace}}\left(\mathord{\text{P.E}}\left(s\right)\right)$.

$$
\Phi = \mathord{\text{InfinitePlace}}\left(\mathord{\text{P.E}}\left(s\right)\right)
$$

**Lean declaration (line 83)**

```lean
protected abbrev Φ := InfinitePlace (P.E s)
```

## `bigOmega`

> The real number Ω = exp(γ − Re L′/L(1, χ_K))·2π/rd_E, with γ Euler's constant and rd_E the
> root discriminant of E.

**Definition**

define $\mathord{\text{bigOmega}}$ as $\mathord{\text{chowlaSelbergConst}}\left(\mathord{\text{P.d}}\right).\mathord{\text{exp}} \cdot \frac{2 \cdot \mathord{\text{.pi}}}{\mathord{\text{rootDiscr}}\left(\mathord{\text{P.E}}\left(s\right)\right)}$.

$$
\mathord{\text{bigOmega}} = \mathord{\text{chowlaSelbergConst}}\left(\mathord{\text{P.d}}\right).\mathord{\text{exp}} \cdot \frac{2 \cdot \mathord{\text{.pi}}}{\mathord{\text{rootDiscr}}\left(\mathord{\text{P.E}}\left(s\right)\right)}
$$

**Lean declaration (line 87)**

```lean
def bigOmega := (chowlaSelbergConst P.d).exp * (2 * .pi / rootDiscr (P.E s))
```

## `Instance 2`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 89)**

```lean
instance : IsCyclotomicExtension {P.N₁ s} P.K (P.E s) := CyclotomicField.isCyclotomicExtension ..
```

## `irreducible_cyclotomic`

> The N₁-th cyclotomic polynomial is irreducible over K = ℚ(√−d).

**Lemma**

$\mathord{\text{Irreducible}}\left(\mathord{\text{cyclotomic}}\left(\mathord{\text{P.N₁}}\left(s\right), \mathord{\text{P.K}}\right)\right)$ holds.

$$
\mathord{\text{Irreducible}}\left(\mathord{\text{cyclotomic}}\left(\mathord{\text{P.N₁}}\left(s\right), \mathord{\text{P.K}}\right)\right)
$$

**Lean declaration (line 92)**

```lean
lemma irreducible_cyclotomic : Irreducible (cyclotomic (P.N₁ s) P.K)
```

## `toCycloField`

> A chosen ℚ-algebra embedding of E = K(ζ), ζ of order N₁, into the cyclotomic field
> ℚ(ζ_{N₁d}).

This declaration is shown in the original Lean. Unsupported term have.

**Lean declaration (line 104)**

```lean
def toCycloField {P s} : E P s →ₐ[ℚ] cycloField (P.N₁ s * P.d) :=
  have hζ := zeta_spec (P.N₁ s * _) ℚ (cycloField (P.N₁ s * P.d))
  let := (QuadField.nonempty_algHom_of_isPrimitiveRoot P.d (hζ.pow one_le rfl)).toAlgebra
  (SplittingField.lift _ (by simp [cyclotomic_eq_prod_X_sub_primitiveRoots (hζ.pow one_le
    (mul_comm ..))])).toRatAlgHom
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{IsAbelianGalois}}\left(\mathbb{Q}, \mathord{\text{P.E}}\left(s\right)\right)$.

$$
\mathord{\text{IsAbelianGalois}}\left(\mathbb{Q}, \mathord{\text{P.E}}\left(s\right)\right)
$$

**Lean declaration (line 110)**

```lean
instance : IsAbelianGalois ℚ (P.E s)
```

## `Instance 4`

**Typeclass instance**

provide an instance of $\mathord{\text{IsAbelianGalois}}\left(\mathord{\text{P.K}}, \mathord{\text{P.E}}\left(s\right)\right)$.

$$
\mathord{\text{IsAbelianGalois}}\left(\mathord{\text{P.K}}, \mathord{\text{P.E}}\left(s\right)\right)
$$

**Lean declaration (line 112)**

```lean
instance : IsAbelianGalois P.K (P.E s)
```

## `Instance 5`

**Typeclass instance**

provide an instance of $\mathord{\text{IsTotallyComplex}}\left(\mathord{\text{P.E}}\left(s\right)\right)$.

$$
\mathord{\text{IsTotallyComplex}}\left(\mathord{\text{P.E}}\left(s\right)\right)
$$

**Lean declaration (line 114)**

```lean
instance : IsTotallyComplex (P.E s)
```

## `algHom_eq_of_mk_eq`

**Lemma**

For any parameter of type $\mathord{\text{P.E}}\left(s\right) \mathbin{\text{→ₐ}_{\mathord{\text{P.K}}}} \mathbb{C}$ $\varphi$, $\psi$, assuming $\mathord{\text{InfinitePlace.mk}}\left(\mathord{\text{φ.1}}\right)$ equals $\mathord{\text{.mk}}\left(\mathord{\text{ψ.1}}\right)$ (denoted by $h$), $\varphi$ equals $\psi$.

$$
\begin{gathered}
\forall\, \varphi, \psi : \mathord{\text{P.E}}\left(s\right) \mathbin{\text{→ₐ}_{\mathord{\text{P.K}}}} \mathbb{C},\; h : \mathord{\text{InfinitePlace.mk}}\left(\mathord{\text{φ.1}}\right) = \mathord{\text{.mk}}\left(\mathord{\text{ψ.1}}\right), \\
\varphi = \psi
\end{gathered}
$$

**Lean declaration (line 116)**

```lean
lemma algHom_eq_of_mk_eq {φ ψ : P.E s →ₐ[P.K] ℂ} (h : InfinitePlace.mk φ.1 = .mk ψ.1) : φ = ψ
```

## `Instance 6`

> `Gal(E/K)` acts simply transitively on the infinite places.

**Typeclass instance**

provide an instance of $\mathord{\text{CommGroup}}\left(\mathord{\text{P.Φ}}\left(s\right)\right)$.

$$
\mathord{\text{CommGroup}}\left(\mathord{\text{P.Φ}}\left(s\right)\right)
$$

**Lean declaration (line 120)**

```lean
instance : CommGroup (P.Φ s)
```

## `galOfPlace`

> The isomorphism v ↦ σ_v from the group of infinite places of E to Gal(E/K): the place named
> by a goes to the automorphism ζ ↦ ζ^a.

**Definition**

define $\mathord{\text{galOfPlace}}$ as $\mathord{\text{Equiv.mulEquiv}}\left(\mathord{\text{\_}}\right)$ with values of type $\mathord{\text{P.Φ}}\left(s\right) \mathbin{\text{≃*}} \mathord{\text{Gal}}\left(\frac{\mathord{\text{P.E}}\left(s\right)}{\mathord{\text{P.K}}}\right)$.

$$
\mathord{\text{galOfPlace}} = \mathord{\text{Equiv.mulEquiv}}\left(\mathord{\text{\_}}\right)
$$

**Lean declaration (line 127)**

```lean
def galOfPlace : P.Φ s ≃* Gal(P.E s/P.K) := Equiv.mulEquiv _
```

## `placeMulEquiv`

> The group isomorphism from the group Φ of infinite places of E to (ℤ/N₁)^×: the
> identification Φ = Gal(E/K) (`Parameters.galOfPlace`) followed by the cyclotomic character.

**Definition**

define $\mathord{\text{placeMulEquiv}}$ as $\mathord{\text{P.galOfPlace}}\left(s\right).\mathord{\text{trans}}\left(\mathord{\text{autEquivPow}}\left(\mathord{\text{\_}}, \mathord{\text{P.irreducible\_cyclotomic}}\left(s\right)\right)\right)$.

$$
\mathord{\text{placeMulEquiv}} = \mathord{\text{P.galOfPlace}}\left(s\right).\mathord{\text{trans}}\left(\mathord{\text{autEquivPow}}\left(\mathord{\text{\_}}, \mathord{\text{P.irreducible\_cyclotomic}}\left(s\right)\right)\right)
$$

**Lean declaration (line 131)**

```lean
def placeMulEquiv := (P.galOfPlace s).trans (autEquivPow _ (P.irreducible_cyclotomic s))
```

## `placeOfInt`

> The infinite place of E named by the class of the integer ν modulo N₁ if ν is prime to N₁,
> and the identity place otherwise.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 135)**

```lean
def placeOfInt ν := if h : IsUnit (Int.cast ν) then (P.placeMulEquiv s).symm h.unit else 1
```

## `placeClass`

> For a divisor m of N₁, the homomorphism from the group of infinite places of E, identified
> with (ℤ/N₁)^×, to (ℤ/m)^× given by reduction modulo m.

**Definition**

Given parameter $s$, $m$, $m$ divides $\mathord{\text{P.N₁}}\left(s\right)$ (denoted by $d$), define $\mathord{\text{placeClass}}\left(s, m, d\right)$ as $\mathord{\text{ZMod.unitsMap}}\left(d\right).\mathord{\text{comp}}\left(\mathord{\text{P.placeMulEquiv}}\left(s\right).\mathord{\text{toMonoidHom}}\right)$.

$$
\mathord{\text{placeClass}}\left(s, m, d\right) = \mathord{\text{ZMod.unitsMap}}\left(d\right).\mathord{\text{comp}}\left(\mathord{\text{P.placeMulEquiv}}\left(s\right).\mathord{\text{toMonoidHom}}\right)
$$

**Lean declaration (line 139)**

```lean
def placeClass {s m} (d : m ∣ P.N₁ s) := (ZMod.unitsMap d).comp (P.placeMulEquiv s).toMonoidHom
```

## `ζ`

> A chosen primitive N₁-th root of unity ζ in E.

**Definition**

define $\zeta$ as $\mathord{\text{zeta}}\left(\mathord{\text{P.N₁}}\left(s\right), \mathord{\text{P.K}}, \mathord{\text{P.E}}\left(s\right)\right)$.

$$
\zeta = \mathord{\text{zeta}}\left(\mathord{\text{P.N₁}}\left(s\right), \mathord{\text{P.K}}, \mathord{\text{P.E}}\left(s\right)\right)
$$

**Lean declaration (line 142)**

```lean
def ζ := zeta (P.N₁ s) P.K (P.E s)
```

## `Instance 7`

> The embeddings over `K`.

**Typeclass instance**

provide an instance of $\mathord{\text{CMType}}\left(\mathord{\text{P.E}}\left(s\right)\right)$.

$$
\mathord{\text{CMType}}\left(\mathord{\text{P.E}}\left(s\right)\right)
$$

**Lean declaration (line 145)**

```lean
instance : CMType (P.E s)
```

## `phi_algebraMap`

**Lemma**

For any parameter $v$, $x$, $\Phi\left(v, \mathord{\text{algebraMap}}\left(\mathord{\text{P.K}}, \mathord{\text{P.E}}\left(s\right), x\right)\right)$ equals $x$.

$$
\begin{gathered}
\forall\, v, x, \\
\Phi\left(v, \mathord{\text{algebraMap}}\left(\mathord{\text{P.K}}, \mathord{\text{P.E}}\left(s\right), x\right)\right) = x
\end{gathered}
$$

**Lean declaration (line 148)**

```lean
@[simp] lemma phi_algebraMap v x : Φ v (algebraMap P.K (P.E s) x) = x
```

## `Parameters.expand_pow_cyclotomic`

> For a prime p dividing N, the cyclotomic polynomials over any commutative ring satisfy
> Φ_N(X^{p^k}) = Φ_{Np^k}(X).

**Lemma**

For any parameter $p$, $N$, parameter of type $\mathord{\text{p.Prime}}$ $h$, parameter $k$, $R$, assuming $p$ divides $N$ (denoted by $e$) and $R$ is a commutative ring, $\mathord{\text{expand}}\left(R, p^{k}, \mathord{\text{cyclotomic}}\left(N, R\right)\right)$ equals $\mathord{\text{cyclotomic}}\left(N \cdot p^{k}, R\right)$.

$$
\begin{gathered}
\forall\, p, N,\; h : \mathord{\text{p.Prime}},\; e : p \mid N,\; k, R,\; \left[\mathord{\text{CommRing}}\left(R\right)\right], \\
\mathord{\text{expand}}\left(R, p^{k}, \mathord{\text{cyclotomic}}\left(N, R\right)\right) = \mathord{\text{cyclotomic}}\left(N \cdot p^{k}, R\right)
\end{gathered}
$$

**Lean declaration (line 156)**

```lean
lemma Parameters.expand_pow_cyclotomic {p N} (h : p.Prime) (e : p ∣ N) k R [CommRing R] :
    expand R (p ^ k) (cyclotomic N R) = cyclotomic (N * p ^ k) R
```

## `Parameters.expand_towerDeg_cyclotomic`

**Lemma**

$\mathord{\text{expand}}\left(\mathbb{C}, \mathord{\text{towerDeg}}\left(s\right), \mathord{\text{cyclotomic}}\left(\mathord{\text{P.N₀}}, \mathbb{C}\right)\right)$ equals $\mathord{\text{cyclotomic}}\left(\mathord{\text{P.N₁}}\left(s\right), \mathbb{C}\right)$.

$$
\mathord{\text{expand}}\left(\mathbb{C}, \mathord{\text{towerDeg}}\left(s\right), \mathord{\text{cyclotomic}}\left(\mathord{\text{P.N₀}}, \mathbb{C}\right)\right) = \mathord{\text{cyclotomic}}\left(\mathord{\text{P.N₁}}\left(s\right), \mathbb{C}\right)
$$

**Lean declaration (line 162)**

```lean
lemma Parameters.expand_towerDeg_cyclotomic : expand ℂ (towerDeg s) (cyclotomic P.N₀ ℂ) =
  cyclotomic (P.N₁ s) ℂ
```

## `Parameters.card_infinitePlace_E`

> The number of infinite places of E is 3^c 2^s φ(N₀), where 3^c 2^s = `towerDeg` s and φ is
> Euler's totient function.

**Lemma**

For any parameter $s$, $\mathord{\text{numInfPlaces}}\left(\mathord{\text{P.E}}\left(s\right)\right)$ equals $\mathord{\text{towerDeg}}\left(s\right) \cdot \mathord{\text{P.N₀.totient}}$.

$$
\begin{gathered}
\forall\, s, \\
\mathord{\text{numInfPlaces}}\left(\mathord{\text{P.E}}\left(s\right)\right) = \mathord{\text{towerDeg}}\left(s\right) \cdot \mathord{\text{P.N₀.totient}}
\end{gathered}
$$

**Lean declaration (line 168)**

```lean
lemma Parameters.card_infinitePlace_E s : numInfPlaces (P.E s) =
  towerDeg s * P.N₀.totient
```

## `Parameters.card_placeClass_eq`

> Exactly N₁/N₀ = 3^c 2^s = `towerDeg` s infinite places of E, read as elements of (ℤ/N₁)^×,
> are congruent to 1 modulo N₀.

**Lemma**

For any parameter $d$, $\#\left\{ v \;\middle|\; \mathord{@}\mathord{\text{placeClass}}\left(P, s, \mathord{\text{P.N₀}}, d, v\right) = 1 \right\}$ equals $\mathord{\text{towerDeg}}\left(s\right)$.

$$
\begin{gathered}
\forall\, d, \\
\#\left\{ v \;\middle|\; \mathord{@}\mathord{\text{placeClass}}\left(P, s, \mathord{\text{P.N₀}}, d, v\right) = 1 \right\} = \mathord{\text{towerDeg}}\left(s\right)
\end{gathered}
$$

**Lean declaration (line 174)**

```lean
lemma Parameters.card_placeClass_eq d : #{v | @placeClass P s P.N₀ d v = 1} = towerDeg
  s
```

## `Parameters.isPrimitiveRoot_zeta`

> The chosen element ζ of E is a primitive root of unity of order N₁ = 3^c 2^s N₀, where 3^c
> 2^s = `towerDeg` s.

**Lemma**

$\mathord{\text{IsPrimitiveRoot}}\left(\mathord{\text{P.ζ}}\left(s\right), \mathord{\text{P.N₁}}\left(s\right)\right)$ holds.

$$
\mathord{\text{IsPrimitiveRoot}}\left(\mathord{\text{P.ζ}}\left(s\right), \mathord{\text{P.N₁}}\left(s\right)\right)
$$

**Lean declaration (line 180)**

```lean
lemma Parameters.isPrimitiveRoot_zeta : IsPrimitiveRoot (P.ζ s) (P.N₁ s)
```

## `Parameters.phi_mul`

**Lemma**

For any parameter $v$, $v'$, $x$, $\Phi\left(v \cdot v', x\right)$ equals $\Phi\left(v, \mathord{\text{P.galOfPlace}}\left(s, v', x\right)\right)$.

$$
\begin{gathered}
\forall\, v, v', x, \\
\Phi\left(v \cdot v', x\right) = \Phi\left(v, \mathord{\text{P.galOfPlace}}\left(s, v', x\right)\right)
\end{gathered}
$$

**Lean declaration (line 183)**

```lean
lemma Parameters.phi_mul v v' x : Φ (v * v') x = Φ v (P.galOfPlace s v' x)
```

## `Parameters.star_ζ`

**Lemma**

$\mathord{\text{star}}\left(\mathord{\text{P.ζ}}\left(s\right)\right)$ equals $\mathord{\text{P.ζ}}\left(s\right)^{-1}$.

$$
\mathord{\text{star}}\left(\mathord{\text{P.ζ}}\left(s\right)\right) = \mathord{\text{P.ζ}}\left(s\right)^{-1}
$$

**Lean declaration (line 185)**

```lean
@[simp] lemma Parameters.star_ζ : star (P.ζ s) = (P.ζ s)⁻¹
```

## `Parameters.galOfPlace_zeta`

**Lemma**

For any parameter $v$, $\mathord{\text{P.galOfPlace}}\left(s, v, \mathord{\text{P.ζ}}\left(s\right)\right)$ equals $\mathord{\text{P.ζ}}\left(s\right)^{\mathord{\text{P.placeClass}}\left(\mathord{\text{dvd\_rfl}}, v\right).1.\mathord{\text{val}}}$.

$$
\begin{gathered}
\forall\, v, \\
\mathord{\text{P.galOfPlace}}\left(s, v, \mathord{\text{P.ζ}}\left(s\right)\right) = \mathord{\text{P.ζ}}\left(s\right)^{\mathord{\text{P.placeClass}}\left(\mathord{\text{dvd\_rfl}}, v\right).1.\mathord{\text{val}}}
\end{gathered}
$$

**Lean declaration (line 189)**

```lean
lemma Parameters.galOfPlace_zeta v : P.galOfPlace s v (P.ζ s) =
  P.ζ s ^ (P.placeClass dvd_rfl v).1.val
```

## `Parameters.two_pow_dvd_N₁`

> For every natural number s, the power 2^(s+1) divides N₁ = 3^c 2^s N₀.

**Lemma**

$2^{s + 1}$ divides $\mathord{\text{P.N₁}}\left(s\right)$.

$$
2^{s + 1} \mid \mathord{\text{P.N₁}}\left(s\right)
$$

**Lean declaration (line 193)**

```lean
lemma Parameters.two_pow_dvd_N₁ : 2 ^ (s + 1) ∣ P.N₁ s
```

## `Parameters.placeOfInt_pow`

**Lemma**

For any parameter $i$, $\mathord{\text{P.placeOfInt}}\left(s, \nu\right)^{i}$ equals $\mathord{\text{P.placeOfInt}}\left(s, \nu^{i}\right)$.

$$
\begin{gathered}
\forall\, i, \\
\mathord{\text{P.placeOfInt}}\left(s, \nu\right)^{i} = \mathord{\text{P.placeOfInt}}\left(s, \nu^{i}\right)
\end{gathered}
$$

**Lean declaration (line 196)**

```lean
lemma Parameters.placeOfInt_pow i : P.placeOfInt s ν ^ i =
  P.placeOfInt s (ν ^ i)
```

## `Parameters.placeClass_placeOfInt`

**Lemma**

For any parameter of type $\mathord{\text{IsCoprime}}\left(\nu, \mathord{\text{P.N₀}}\right)$ $h$, parameter $m$, $d$, $\mathord{@}\mathord{\text{placeClass}}\left(P, s, m, d, \mathord{\text{P.placeOfInt}}\left(s, \nu\right)\right).1$ equals $\nu$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsCoprime}}\left(\nu, \mathord{\text{P.N₀}}\right),\; m, d, \\
\mathord{@}\mathord{\text{placeClass}}\left(P, s, m, d, \mathord{\text{P.placeOfInt}}\left(s, \nu\right)\right).1 = \nu
\end{gathered}
$$

**Lean declaration (line 199)**

```lean
lemma Parameters.placeClass_placeOfInt (h : IsCoprime ν P.N₀) {m d} :
  (@placeClass P s m d (P.placeOfInt s ν)).1 = ν
```

## `Parameters.galOfPlace_placeOfInt_zeta`

> For an integer ν prime to N₀, the element of Gal(E/K) attached to the infinite place named
> by ν (`Parameters.placeOfInt`) sends the chosen primitive N₁-th root of unity ζ to ζ^ν.

**Lemma**

For any parameter of type $\mathord{\text{IsCoprime}}\left(\nu, \mathord{\text{P.N₀}}\right)$ $h$, $\mathord{\text{P.galOfPlace}}\left(s, \mathord{\text{P.placeOfInt}}\left(s, \nu\right), \mathord{\text{P.ζ}}\left(s\right)\right)$ equals $\mathord{\text{P.ζ}}\left(s\right)^{\nu}$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsCoprime}}\left(\nu, \mathord{\text{P.N₀}}\right), \\
\mathord{\text{P.galOfPlace}}\left(s, \mathord{\text{P.placeOfInt}}\left(s, \nu\right), \mathord{\text{P.ζ}}\left(s\right)\right) = \mathord{\text{P.ζ}}\left(s\right)^{\nu}
\end{gathered}
$$

**Lean declaration (line 206)**

```lean
lemma Parameters.galOfPlace_placeOfInt_zeta (h : IsCoprime ν P.N₀) :
  P.galOfPlace s (P.placeOfInt s ν) (P.ζ s) = P.ζ s ^ ν
```

## `Parameters.pow_d_ne_neg_one`

> No power dⁿ, n ≥ 0, is congruent to −1 modulo N₀.

**Lemma**

For any parameter $n$, $\left(\mathord{\text{P.d}} : \mathord{\text{ZMod}}\left(\mathord{\text{P.N₀}}\right)\right)^{n}$ does not equal $-1$.

$$
\begin{gathered}
\forall\, n, \\
\left(\mathord{\text{P.d}} : \mathord{\text{ZMod}}\left(\mathord{\text{P.N₀}}\right)\right)^{n} \ne -1
\end{gathered}
$$

**Lean declaration (line 212)**

```lean
lemma Parameters.pow_d_ne_neg_one n : (P.d : ZMod P.N₀) ^ n ≠ -1
```

## `Parameters.placeClass_placeOfInt_eq_neg_one`

**Lemma**

For any parameter $d$, $\mathord{@}\mathord{\text{placeClass}}\left(P, s, \mathord{\text{P.N₀}}, d, \mathord{\text{P.placeOfInt}}\left(s, \nu\right)\right)$ equals $-1$ if and only if $\left(\nu : \mathord{\text{ZMod}}\left(\mathord{\text{P.N₀}}\right)\right)$ equals $-1$.

$$
\begin{gathered}
\forall\, d, \\
\mathord{@}\mathord{\text{placeClass}}\left(P, s, \mathord{\text{P.N₀}}, d, \mathord{\text{P.placeOfInt}}\left(s, \nu\right)\right) = -1 \iff \left(\nu : \mathord{\text{ZMod}}\left(\mathord{\text{P.N₀}}\right)\right) = -1
\end{gathered}
$$

**Lean declaration (line 217)**

```lean
@[simp] lemma Parameters.placeClass_placeOfInt_eq_neg_one d :
  @placeClass P s P.N₀ d (P.placeOfInt s ν) = -1 ↔ (ν : ZMod P.N₀) = -1
```

## `Parameters.placePerm`

> For an automorphism σ of ℂ fixing K pointwise, the permutation of the infinite places of E given
> by multiplication by the place of the embedding σ∘Φ₁.

**Definition**

Given parameter $P$, parameter $s$, parameter of type $\mathord{\text{Gal}}\left(\frac{\mathbb{C}}{K\left(P\right)}\right)$ $\sigma$, define $\mathord{\text{Parameters.placePerm}}\left(P, s, \sigma\right)$ as $\mathord{\text{Equiv.mulLeft}}\left(\left(\mathord{\text{.mk}}\left(\mathord{\text{.comp}}\left(\sigma, \Phi\left(1\right)\right)\right) : \mathord{\text{P.Φ}}\left(s\right)\right)\right)$.

$$
\mathord{\text{Parameters.placePerm}}\left(P, s, \sigma\right) = \mathord{\text{Equiv.mulLeft}}\left(\left(\mathord{\text{.mk}}\left(\mathord{\text{.comp}}\left(\sigma, \Phi\left(1\right)\right)\right) : \mathord{\text{P.Φ}}\left(s\right)\right)\right)
$$

**Lean declaration (line 224)**

```lean
def Parameters.placePerm {P} s (σ : Gal(ℂ/K P)) := Equiv.mulLeft (.mk (.comp σ (Φ 1)) : P.Φ s)
```

## `Parameters.placePerm_spec`

> Let σ be a ring automorphism of ℂ fixing K pointwise. For every infinite place v of E and x
> ∈ E, σ(Φ_v x) = Φ_{v'} x, where Φ_v is the chosen embedding at v and v' the image of v under
> `Parameters.placePerm`.

**Lemma**

For any parameter $P$, $s$, $\sigma$, parameter $v$, $x$, $\sigma\left(\Phi\left(v, x\right)\right)$ equals $\Phi\left(\mathord{@}\mathord{\text{placePerm}}\left(P, s, \sigma, v\right), x\right)$.

$$
\begin{gathered}
\forall\, P, s, \sigma,\; v, x, \\
\sigma\left(\Phi\left(v, x\right)\right) = \Phi\left(\mathord{@}\mathord{\text{placePerm}}\left(P, s, \sigma, v\right), x\right)
\end{gathered}
$$

**Lean declaration (line 229)**

```lean
lemma Parameters.placePerm_spec {P s σ} v x : σ (Φ v x) = Φ (@placePerm P s σ v) x
```

## `Parameters.exists_zeta_pow_eq`

> Every root of unity y of E is a power ζ^k, k < N₁, of the chosen primitive N₁-th root of
> unity ζ.

**Lemma**

For any parameter of type $\mathord{\text{IsOfFinOrder}}\left(y\right)$ $h$, There exists parameter $k$ such that $k$ is less than $\mathord{\text{P.N₁}}\left(s\right)$ and $\zeta\left(P, s\right)^{k}$ equals $y$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsOfFinOrder}}\left(y\right), \\
\exists\, k,\quad k < \mathord{\text{P.N₁}}\left(s\right) \land \zeta\left(P, s\right)^{k} = y
\end{gathered}
$$

**Lean declaration (line 239)**

```lean
lemma Parameters.exists_zeta_pow_eq (h : IsOfFinOrder y) : ∃ k < P.N₁ s, ζ P s ^ k = y
```

## `Parameters.prod_phi_eq_norm`

**Lemma**

$\prod_{v} \Phi\left(v, y\right)$ equals $\mathord{\text{Algebra.norm}}\left(\mathord{\text{P.K}}, y\right)$.

$$
\prod_{v} \Phi\left(v, y\right) = \mathord{\text{Algebra.norm}}\left(\mathord{\text{P.K}}, y\right)
$$

**Lean declaration (line 249)**

```lean
lemma Parameters.prod_phi_eq_norm : ∏ v, Φ v y = Algebra.norm P.K y
```

## `zetaInt`

> The chosen primitive N₁-th root of unity of E, regarded as an element of the ring of
> integers of E.

**Abbreviation**

Given parameter $P$, $s$, define $\mathord{\text{zetaInt}}\left(P, s\right)$ as $\mathord{@}\mathord{\text{isPrimitiveRoot\_zeta}}\left(P, s\right).\mathord{\text{toInteger}}$.

$$
\mathord{\text{zetaInt}}\left(P, s\right) = \mathord{@}\mathord{\text{isPrimitiveRoot\_zeta}}\left(P, s\right).\mathord{\text{toInteger}}
$$

**Lean declaration (line 260)**

```lean
abbrev zetaInt P s := (@isPrimitiveRoot_zeta P s).toInteger
```

## `coe_zetaInt`

**Lemma**

$\mathord{\text{P.zetaInt}}\left(s\right)$ equals $\mathord{\text{P.ζ}}\left(s\right)$.

$$
\mathord{\text{P.zetaInt}}\left(s\right) = \mathord{\text{P.ζ}}\left(s\right)
$$

**Lean declaration (line 262)**

```lean
@[simp] lemma coe_zetaInt : P.zetaInt s = P.ζ s
```

## `isPrimitiveRoot_zetaInt`

**Lemma**

$\mathord{\text{IsPrimitiveRoot}}\left(\mathord{\text{P.zetaInt}}\left(s\right), \mathord{\text{P.N₁}}\left(s\right)\right)$ holds.

$$
\mathord{\text{IsPrimitiveRoot}}\left(\mathord{\text{P.zetaInt}}\left(s\right), \mathord{\text{P.N₁}}\left(s\right)\right)
$$

**Lean declaration (line 264)**

```lean
lemma isPrimitiveRoot_zetaInt : IsPrimitiveRoot (P.zetaInt s) (P.N₁ s)
```

## `c₀InE`

> The image of c₀ = (1+√−d)/2 under the inclusion of the ring of integers of K into that of E.

**Abbreviation**

Given parameter $P$, $s$, define $\mathord{\text{c₀InE}}\left(P, s\right)$ as $\mathord{\text{c₀}}\left(\mathord{\text{P.d}}\right)$ with values of type $\mathord{\text{𝓞}}\left(E\left(P, s\right)\right)$.

$$
\mathord{\text{c₀InE}}\left(P, s\right) = \mathord{\text{c₀}}\left(\mathord{\text{P.d}}\right)
$$

**Lean declaration (line 268)**

```lean
abbrev c₀InE P s : 𝓞 (E P s) := c₀ P.d
```

## `sqrtNegDInE`

> The element 2c₀ − 1 = √−d of the ring of integers of E.

**Definition**

Given parameter $P$, $s$, define $\mathord{\text{sqrtNegDInE}}\left(P, s\right)$ as $\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{𝓞}}\left(E\left(P, s\right)\right), \mathord{\text{sqrtNegDInt}}\left(\mathord{\text{P.d}}\right)\right)$.

$$
\mathord{\text{sqrtNegDInE}}\left(P, s\right) = \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{𝓞}}\left(E\left(P, s\right)\right), \mathord{\text{sqrtNegDInt}}\left(\mathord{\text{P.d}}\right)\right)
$$

**Lean declaration (line 271)**

```lean
def sqrtNegDInE P s := algebraMap _ (𝓞 (E P s)) (sqrtNegDInt P.d)
```

## `coe_sqrtNegDInE`

**Lemma**

$\mathord{\text{P.sqrtNegDInE}}\left(s\right).\mathord{\text{val}}$ equals $\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{sqrtNegD}}\left(\mathord{\text{P.d}}\right)\right)$.

$$
\mathord{\text{P.sqrtNegDInE}}\left(s\right).\mathord{\text{val}} = \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{sqrtNegD}}\left(\mathord{\text{P.d}}\right)\right)
$$

**Lean declaration (line 276)**

```lean
@[simp] lemma coe_sqrtNegDInE : (P.sqrtNegDInE s).val = algebraMap _ _ (sqrtNegD P.d)
```

## `star_sqrtNegDInE`

**Lemma**

$\mathord{\text{star}}\left(\mathord{\text{P.sqrtNegDInE}}\left(s\right)\right)$ equals $-\mathord{\text{P.sqrtNegDInE}}\left(s\right)$.

$$
\mathord{\text{star}}\left(\mathord{\text{P.sqrtNegDInE}}\left(s\right)\right) = -\mathord{\text{P.sqrtNegDInE}}\left(s\right)
$$

**Lean declaration (line 279)**

```lean
lemma star_sqrtNegDInE : star (P.sqrtNegDInE s) = -P.sqrtNegDInE s
```

## `star_zetaInt_pow_mul`

**Lemma**

For any parameter $c$, $\mathord{\text{star}}\left(\mathord{\text{P.zetaInt}}\left(s\right)\right)^{c} \cdot \mathord{\text{P.zetaInt}}\left(s\right)^{c}$ equals $1$.

$$
\begin{gathered}
\forall\, c, \\
\mathord{\text{star}}\left(\mathord{\text{P.zetaInt}}\left(s\right)\right)^{c} \cdot \mathord{\text{P.zetaInt}}\left(s\right)^{c} = 1
\end{gathered}
$$

**Lean declaration (line 282)**

```lean
lemma star_zetaInt_pow_mul c : star (P.zetaInt s) ^ c * P.zetaInt s ^ c = 1
```

## `sqrtNegDInE_dvd`

**Lemma**

$\mathord{\text{P.sqrtNegDInE}}\left(s\right)$ divides $\mathord{\text{P.d}}$.

$$
\mathord{\text{P.sqrtNegDInE}}\left(s\right) \mid \mathord{\text{P.d}}
$$

**Lean declaration (line 285)**

```lean
lemma sqrtNegDInE_dvd :
  P.sqrtNegDInE s ∣ P.d
```

## `c₀InE_mul_one_sub`

**Lemma**

For any parameter $P$, $s$, $\mathord{\text{c₀InE}}\left(P, s\right) \cdot \left(1 - \mathord{\text{P.c₀InE}}\left(s\right)\right)$ equals $\uparrow \frac{\mathord{\text{P.d}} + 1}{4}$.

$$
\begin{gathered}
\forall\, P, s, \\
\mathord{\text{c₀InE}}\left(P, s\right) \cdot \left(1 - \mathord{\text{P.c₀InE}}\left(s\right)\right) = \uparrow \frac{\mathord{\text{P.d}} + 1}{4}
\end{gathered}
$$

**Lean declaration (line 288)**

```lean
lemma c₀InE_mul_one_sub P s : c₀InE P s * (1 - P.c₀InE s) = ↑((P.d + 1) / 4)
```

## `star_c₀InE`

**Lemma**

For any parameter $P$, $s$, $\mathord{\text{star}}\left(\mathord{\text{c₀InE}}\left(P, s\right)\right)$ equals $1 - \mathord{\text{P.c₀InE}}\left(s\right)$.

$$
\begin{gathered}
\forall\, P, s, \\
\mathord{\text{star}}\left(\mathord{\text{c₀InE}}\left(P, s\right)\right) = 1 - \mathord{\text{P.c₀InE}}\left(s\right)
\end{gathered}
$$

**Lean declaration (line 291)**

```lean
lemma star_c₀InE P s :
  star (c₀InE P s) = 1 - P.c₀InE s
```

## `Instance 8`

**Typeclass instance**

provide an instance of $\mathord{\text{StablyUnram}}\left(\mathord{\text{P.E}}\left(s\right)\right)$.

$$
\mathord{\text{StablyUnram}}\left(\mathord{\text{P.E}}\left(s\right)\right)
$$

**Lean declaration (line 294)**

```lean
instance : StablyUnram (P.E s)
```

## `relDifferent_spec`

> Let z ∈ 𝓞_E be a primitive N₁-th root of unity and y the derivative of the N₁-th cyclotomic
> polynomial at z. Then y divides N₁, y generates the different of E/K, and 𝓞_E = 𝓞_K[z].

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 299)**

```lean
lemma relDifferent_spec (hz :
  IsPrimitiveRoot z (P.N₁ s)) : let y := (cyclotomic (P.N₁ s) _).derivative.eval z
  y ∣ P.N₁ s ∧ span {y} = differentIdeal (𝓞 P.K) _ ∧ (𝓞 P.K)[z] = ⊤ := by
  have hz' := hz.map_of_injective coe_injective
  have : IsCyclotomicExtension _ ℚ ℚ⟮_⟯ := hz'.intermediateField_adjoin_isCyclotomicExtension _
  have h := IsPrimitiveRoot.coe_submonoidClass_iff (ζ := AdjoinSimple.gen ℚ _).1 hz'
  rcases hz.isRoot_cyclotomic one_le, (cyclotomic_eq_minpoly h one_le).trans (minpoly_coe
    h.toInteger) ▸ conductor_mul_differentIdeal _ ℚ _ _ (adjoin_primitive_root_eq_top h),
    congr($((cyclotomic.dvd_X_pow_sub_one (P.N₁ s) _).choose_spec).derivative.eval z * z)
  refine ⟨?d, have := (coprime_N₁_d ..).symm.cast.mono sqrtNegDInE_dvd ?d; .imp_left .symm
    (differentIdeal_eq_span_of_dvd P.K (adjoin_primitive_root_eq_top hz') (cyclotomic (P.N₁ s)
      _) ?_ ?_ (.trans ?_ (IsDedekindDomain.map_differentIdeal_dvd_differentIdeal ℤ _ _ (𝓞 ℚ⟮z.val⟯)
      ?_)))⟩ <;> simp_all [isCoprime_span_singleton_iff, ← derivative_map, ← eval_map_apply, hz.1,
    ← eval_map_algebraMap, conductor_eq_top_of_adjoin_eq_top, Rat.adjoin_singleton_eq_top,
    derivative_pow, mul_assoc, pow_sub_one_mul, mem_span_singleton] <;> trivial
```

## `relDifferentGen`

> The integer P'(ζ) of E, P the N₁-th cyclotomic polynomial and ζ the chosen root; it
> generates the different of E/K.

**Abbreviation**

Given parameter $P$, $s$, define $\mathord{\text{relDifferentGen}}\left(P, s\right)$ as $\mathord{\text{cyclotomic}}\left(\mathord{\text{N₁}}\left(P, s\right), \mathord{\text{\_}}\right).\mathord{\text{derivative.eval}}\left(\mathord{\text{P.zetaInt}}\left(s\right)\right)$.

$$
\mathord{\text{relDifferentGen}}\left(P, s\right) = \mathord{\text{cyclotomic}}\left(\mathord{\text{N₁}}\left(P, s\right), \mathord{\text{\_}}\right).\mathord{\text{derivative.eval}}\left(\mathord{\text{P.zetaInt}}\left(s\right)\right)
$$

**Lean declaration (line 317)**

```lean
abbrev relDifferentGen P s := (cyclotomic (N₁ P s) _).derivative.eval (P.zetaInt s)
```

## `relDifferentGen_dvd_N₁`

**Lemma**

$\mathord{\text{P.relDifferentGen}}\left(s\right)$ divides $\mathord{\text{P.N₁}}\left(s\right)$.

$$
\mathord{\text{P.relDifferentGen}}\left(s\right) \mid \mathord{\text{P.N₁}}\left(s\right)
$$

**Lean declaration (line 319)**

```lean
lemma relDifferentGen_dvd_N₁ : P.relDifferentGen s ∣ P.N₁ s
```

## `relDifferentGen_ne_zero`

**Lemma**

For any parameter $P$, $s$, $\mathord{\text{relDifferentGen}}\left(P, s\right).\mathord{\text{val}}$ does not equal $0$.

$$
\begin{gathered}
\forall\, P, s, \\
\mathord{\text{relDifferentGen}}\left(P, s\right).\mathord{\text{val}} \ne 0
\end{gathered}
$$

**Lean declaration (line 321)**

```lean
@[simp↓] lemma relDifferentGen_ne_zero P s :
  (relDifferentGen P s).val ≠ 0
```

## `different_eq_span_relDifferentGen_mul`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 324)**

```lean
lemma different_eq_span_relDifferentGen_mul : differentIdeal ℤ _ =
  span {P.relDifferentGen s * P.sqrtNegDInE s} := by
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal _ (𝓞 P.K)]
  simp [← (relDifferent_spec isPrimitiveRoot_zetaInt).2, span_mul_span]
```

## `cycloConductor_mem_different`

> The integer N₁d lies in the different of E over ℚ.

**Lemma**

$\uparrow \left(\mathord{\text{P.N₁}}\left(s\right) \cdot \mathord{\text{P.d}}\right)$ belongs to $\mathord{\text{differentIdeal}}\left(\mathbb{Z}, \mathord{\text{𝓞}}\left(\mathord{\text{P.E}}\left(s\right)\right)\right)$.

$$
\uparrow \left(\mathord{\text{P.N₁}}\left(s\right) \cdot \mathord{\text{P.d}}\right) \in \mathord{\text{differentIdeal}}\left(\mathbb{Z}, \mathord{\text{𝓞}}\left(\mathord{\text{P.E}}\left(s\right)\right)\right)
$$

**Lean declaration (line 330)**

```lean
lemma cycloConductor_mem_different : ↑(P.N₁ s * P.d) ∈ differentIdeal ℤ (𝓞 (P.E s))
```

## `exists_unit_mul_relDifferentGen_real`

**Lemma**

There exists parameter $c$ such that $\mathord{\text{star}}\left(c\right) \cdot c$ equals $1$ and $\mathord{\text{star}}\left(c \cdot \mathord{\text{P.relDifferentGen}}\left(s\right)\right)$ equals $c \cdot \mathord{\text{P.relDifferentGen}}\left(s\right)$.

$$
\exists\, c,\quad \mathord{\text{star}}\left(c\right) \cdot c = 1 \land \mathord{\text{star}}\left(c \cdot \mathord{\text{P.relDifferentGen}}\left(s\right)\right) = c \cdot \mathord{\text{P.relDifferentGen}}\left(s\right)
$$

**Lean declaration (line 334)**

```lean
lemma exists_unit_mul_relDifferentGen_real : ∃ c, star c * c = 1 ∧ star (c * P.relDifferentGen s) =
  c * P.relDifferentGen s
```

## `ϖ`

> The integer ϖ_E = c·P'(ζ)·√−d of E, for a chosen c with c̄c = 1 and c·P'(ζ) real: a purely
> imaginary generator of the different of E.

**Definition**

Given parameter $P$, $s$, define $\mathord{\text{ϖ}}\left(P, s\right)$ as $\mathord{@}\mathord{\text{exists\_unit\_mul\_relDifferentGen\_real}}\left(P, s\right).\mathord{\text{choose}} \cdot \left(\mathord{\text{P.relDifferentGen}}\left(s\right) \cdot \mathord{\text{P.sqrtNegDInE}}\left(s\right)\right)$.

$$
\mathord{\text{ϖ}}\left(P, s\right) = \mathord{@}\mathord{\text{exists\_unit\_mul\_relDifferentGen\_real}}\left(P, s\right).\mathord{\text{choose}} \cdot \left(\mathord{\text{P.relDifferentGen}}\left(s\right) \cdot \mathord{\text{P.sqrtNegDInE}}\left(s\right)\right)
$$

**Lean declaration (line 346)**

```lean
def ϖ P s :=
  (@exists_unit_mul_relDifferentGen_real P s).choose * (P.relDifferentGen s * P.sqrtNegDInE s)
```

## `star_ϖ`

> The integer ϖ_E = `Parameters.ϖ` of E is purely imaginary: its complex conjugate is −ϖ_E.

**Lemma**

$\mathord{\text{star}}\left(\mathord{\text{P.ϖ}}\left(s\right)\right)$ equals $-\mathord{\text{P.ϖ}}\left(s\right)$.

$$
\mathord{\text{star}}\left(\mathord{\text{P.ϖ}}\left(s\right)\right) = -\mathord{\text{P.ϖ}}\left(s\right)
$$

**Lean declaration (line 350)**

```lean
lemma star_ϖ : star (P.ϖ s) = -P.ϖ s
```

## `different_eq_span_varpi`

> The different of E over ℚ is the principal ideal generated by ϖ_E (`Parameters.ϖ`).

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 353)**

```lean
lemma different_eq_span_varpi : differentIdeal ℤ _ = span {P.ϖ s} := by
  grind [ϖ, span_singleton_mul_left_unit, isUnit_iff_exists, different_eq_span_relDifferentGen_mul]
```

## `prod_varpi_eq_rootDiscr_pow`

> The product of the absolute values of ϖ_E over the infinite places of E equals rd_E raised
> to the number of infinite places, rd_E the root discriminant.

**Lemma**

$\prod_{v : \mathord{\text{P.Φ}}\left(s\right)} v\left(\mathord{\text{P.ϖ}}\left(s\right).\mathord{\text{val}}\right)$ equals $\mathord{\text{rootDiscr}}\left(\mathord{\text{P.E}}\left(s\right)\right)^{\mathord{\text{numInfPlaces}}\left(\mathord{\text{P.E}}\left(s\right)\right)}$.

$$
\prod_{v : \mathord{\text{P.Φ}}\left(s\right)} v\left(\mathord{\text{P.ϖ}}\left(s\right).\mathord{\text{val}}\right) = \mathord{\text{rootDiscr}}\left(\mathord{\text{P.E}}\left(s\right)\right)^{\mathord{\text{numInfPlaces}}\left(\mathord{\text{P.E}}\left(s\right)\right)}
$$

**Lean declaration (line 358)**

```lean
lemma prod_varpi_eq_rootDiscr_pow : ∏ v : P.Φ s, v (P.ϖ s).val =
  rootDiscr (P.E s) ^ numInfPlaces (P.E s)
```

## `infinitePlace_apply_varpi`

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 364)**

```lean
lemma infinitePlace_apply_varpi (v : P.Φ s) : v (P.ϖ s).val = v (P.relDifferentGen s) * √P.d :=
  mk_Φ v ▸ by simp [ϖ, -sqrtNegDInE, -mk_Φ, by
  simpa using congr(√‖Φ v $(exists_unit_mul_relDifferentGen_real.choose_spec.1).val‖)]
```

## Lean context

```lean
noncomputable section

section

open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative

namespace Parameters

variable (P : Parameters) (s) {p : ℕ}

end Parameters

open Finset Fintype IsCoprime ZMod

variable {P : Parameters} {s} {ν : ℤ}

end

variable {P s} {y : Parameters.E P s}

namespace Parameters

open Ideal Finset IntermediateField IsCyclotomicExtension NumberField Polynomial Algebra
  InfinitePlace RingOfIntegers NeZero QuadField algebraMap

variable {P s : _} {z : 𝓞 (E P s)}

attribute [local simp] isPrimitiveRoot_zetaInt pos ne map_ofNat different_eq_span_and_adjoin_c₀
  prod_pow prod_nonneg sqrtNegDInE
```
