# Mathematical notes on `Setup.lean`

Source file `src/New/Filling/Setup.lean`

Declarations identified: 79.
Declarations shown in the original Lean: 13.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: records of the data and parameters of this proof, names for its objects.
> 
> Letters of this folder: f = (e₁, …, e_ϱ, z) is the frame, Z(γ) = (h(f_j, γf_l)), κ indexes X₀; 𝖴,
> 𝖴⁰, H, S are
> `besselU`, `besselU0`, `besselH`, `besselS`; Gq = 𝖦 = `GRes`; standing hypotheses: `IsAdmissible`.
> This file: Data record for filling, size hypotheses, names for groups, terms, amplitudes and
> constants.

## `Filling`

> The data of the filling theorem over E: a split prime N = ππ̄, two other primes with chosen
> places above them, a generator ϖ of the different, a free level Kc, and Bessel systems at
> infinity.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 22)**

```lean
structure Filling where
  (N : ℕ) (levelPrime : _ → ℕ) (piBar : (𝔸f E)ˣ) (ϖ : 𝓞 E) (b) chosenPlaces : Fin 2 → Set (FinPlace E)
  [fintypeChosen (i) : Fintype (chosenPlaces i)]
  (columnLevel) (aut_columnLevel (g) : classAut (stdSpace E 𝔰.κ).Γf columnLevel g = ⊥) [hasFiniteType_columnLevel : IsLevel columnLevel]
  besselSys : InfinitePlace E → BesselSystem 𝔰 b (numInfPlaces E)
  piBar_mul_star : piBar * star piBar.1 = N
  N_prime : N.Prime
  N_split (w : FinPlace E) : v (piBar.1 w) = 1 ∨ w.q = N ∧ v (piBar.1 (star w)) = 1
  piBar_mem : ↑piBar ∈ Ô E
  levelPrime_prime i : (levelPrime i).Prime ∧ levelPrime i ≠ N
  le_levelPrime i : b ^ 10 ≤ levelPrime i
  levelPrime_le i : levelPrime i ≤ b ^ 11
  chosenPlaces_q i : ∀ w ∈ chosenPlaces i, w.q = levelPrime i
  chosenPlaces_injective : (·.2.1 : (Σ i, chosenPlaces i) → _).Injective
  star_notMem_chosenPlaces {i j w} : w ∈ chosenPlaces i → star w ∉ chosenPlaces j
  g_dvd_iff r : ↑(levelPrime 0 * levelPrime 1) ∣ r ↔ ∀ p : Σ i, chosenPlaces i, reduceAt p.2 r = 0 ∧ reduceAt p.2.1 (star r) = 0
  card_chosenPlaces i : card (chosenPlaces i) = numInfPlaces E
  star_ϖ : star ϖ = -ϖ
  span_ϖ : differentIdeal ℤ _ = .span {ϖ}
  /-- The rank ϱ is at least 10⁵. -/
  ϱ_le : 10 ^ 5 ≤ 𝔰.ϱ
  pow_six_le : 2⁻¹ ^ 𝔰.ϱ ≤ b⁻¹ ^ 6
  degree_le : (𝔰.ϱ + 1) * Module.finrank ℚ E ≤ 2 ^ (2 * 𝔰.ϱ)
  pow_le_k : 1000 * (2 * 𝔰.ϱ + 2) ^ 9 ≤ 𝔰.k
  ϱ_le_k : 1000 * (2 * 𝔰.ϱ + 2) ≤ 𝔰.k
  k_le_f : 𝔰.k ≤ numInfPlaces E
  size_le : (200 * (numInfPlaces E * 𝔰.k) * rootDiscr E) ^ 1000 ≤ b
  f_le_b : numInfPlaces E ≤ b / 1000
  k_le_b : 𝔰.k ≤ b
  rd_le_b : rootDiscr E ≤ b
  succ_le_b : ↑(𝔰.ϱ + 1) ≤ b
  thousand_le_b : 1000 ≤ b
  one_le_b : 1 ≤ b
  g_le_b_pow : ↑(levelPrime 0 * levelPrime 1) ≤ b ^ 23
  le_g : b ^ 19 ≤ ↑(levelPrime 0 * levelPrime 1)
  le_N : (5 : ℝ) ≤ N
  pow_chain : 10 ^ 10 * 𝔰.n ^ 4 ≤ 𝔰.n ^ 6 ∧ 3 * 𝔰.n ^ 6 + 12 ≤ 𝔰.n ^ 7 ∧ 𝔰.n ^ 7 ≤ 𝔰.k
```

## `g`

> The natural number g = q₀q₁, the product of the two primes of the data.

**Abbreviation**

define $g$ as $\mathord{\text{S.levelPrime}}\left(0\right) \cdot \mathord{\text{S.levelPrime}}\left(1\right)$.

$$
g = \mathord{\text{S.levelPrime}}\left(0\right) \cdot \mathord{\text{S.levelPrime}}\left(1\right)
$$

**Lean declaration (line 70)**

```lean
abbrev g := S.levelPrime 0 * S.levelPrime 1
```

## `ratMiddle`

> For a commutative ring R, the diagonal Gram matrix over R of X₀ ⊕ Ez in the standard basis:
> 1 on κ and −N at z.

**Abbreviation**

define $\mathord{\text{ratMiddle}}$ as $\mathord{\text{𝔰.middleGram}}\left(\left(\mathord{\text{S.N}} : R\right)\right)$.

$$
\mathord{\text{ratMiddle}} = \mathord{\text{𝔰.middleGram}}\left(\left(\mathord{\text{S.N}} : R\right)\right)
$$

**Lean declaration (line 74)**

```lean
abbrev ratMiddle := 𝔰.middleGram (S.N : R)
```

## `latMiddle`

> For a commutative ring R, the Gram matrix over R of X₀ ⊕ Ez in the lattice basis, where
> e_{k₀} is replaced by e_{k₀}/π̄ + z/N.

**Abbreviation**

define $\mathord{\text{latMiddle}}$ as $\mathord{\text{latMiddleGram}}\left(\mathord{\text{𝔰}}, \left(\mathord{\text{S.N}} : R\right)\right)$.

$$
\mathord{\text{latMiddle}} = \mathord{\text{latMiddleGram}}\left(\mathord{\text{𝔰}}, \left(\mathord{\text{S.N}} : R\right)\right)
$$

**Lean declaration (line 78)**

```lean
abbrev latMiddle := latMiddleGram 𝔰 (S.N : R)
```

## `G`

> For a commutative ring R with involution, the unitary group over R of the form made of ϱ
> hyperbolic pairs and the middle Gram matrix `Filling.ratMiddle`.

**Abbreviation**

Given an instance of $\mathord{\text{StarRing}}\left(R\right)$ is available, define $G$ as $\mathord{\text{S.ratMiddle}}\left(R\right).G$.

$$
G = \mathord{\text{S.ratMiddle}}\left(R\right).G
$$

**Lean declaration (line 82)**

```lean
abbrev G [StarRing R] := (S.ratMiddle R).G
```

## `GFin`

> The unitary group over the finite adeles of E of the form made of ϱ hyperbolic pairs and the
> middle Gram matrix `Filling.latMiddle` (lattice basis).

**Abbreviation**

define $\mathord{\text{GFin}}$ as $\mathord{\text{S.latMiddle}}\left(\mathord{\text{𝔸f}}\left(E\right)\right).G$.

$$
\mathord{\text{GFin}} = \mathord{\text{S.latMiddle}}\left(\mathord{\text{𝔸f}}\left(E\right)\right).G
$$

**Lean declaration (line 86)**

```lean
abbrev GFin := (S.latMiddle (𝔸f E)).G
```

## `GRes`

> The finite group Gq (or 𝖦): the product, over i = 0,1 and the chosen places w above qᵢ, of
> the general linear groups of
> rank dim V over the residue fields at w.

**Abbreviation**

define $\mathord{\text{GRes}}$ as $\forall\, i,\;w : \mathord{\text{S.chosenPlaces}}\left(i\right),\quad \mathord{\text{GL}}\left(\mathord{\text{𝔰.BesselIndex}}, \mathord{\text{ResField}}\left(\mathord{\text{w.1}}\right)\right)$.

$$
\mathord{\text{GRes}} = \forall\, i,\;w : \mathord{\text{S.chosenPlaces}}\left(i\right),\quad \mathord{\text{GL}}\left(\mathord{\text{𝔰.BesselIndex}}, \mathord{\text{ResField}}\left(\mathord{\text{w.1}}\right)\right)
$$

**Lean declaration (line 91)**

```lean
abbrev GRes := ∀ i (w : S.chosenPlaces i), GL 𝔰.BesselIndex (ResField w.1)
```

## `BesselCoord`

> The set of tuples choosing, for each infinite place v, one coordinate index of the Bessel
> system at v.

**Abbreviation**

define $\mathord{\text{BesselCoord}}$ as $\forall\, v,\quad \mathord{\text{S.besselSys}}\left(v\right).I$.

$$
\mathord{\text{BesselCoord}} = \forall\, v,\quad \mathord{\text{S.besselSys}}\left(v\right).I
$$

**Lean declaration (line 95)**

```lean
abbrev BesselCoord := ∀ v, (S.besselSys v).I
```

## `Classes`

> The set of double cosets U(X₀)(E⁺) \ U(X₀)(𝔸_f) / Kc, for the unitary group of the standard
> form on κ.

**Definition**

define $\mathord{\text{Classes}}$ as $\mathord{\text{DoubleCosets}}\left(\mathord{\text{stdSpace}}\,\ldots.\mathord{\text{Γf}}, \mathord{\text{S.columnLevel}}, \mathord{\text{deriving}}, \mathord{\text{Nonempty}}\right)$.

$$
\mathord{\text{Classes}} = \mathord{\text{DoubleCosets}}\left(\mathord{\text{stdSpace}}\,\ldots.\mathord{\text{Γf}}, \mathord{\text{S.columnLevel}}, \mathord{\text{deriving}}, \mathord{\text{Nonempty}}\right)
$$

**Lean declaration (line 99)**

```lean
def Classes := DoubleCosets (stdSpace ..).Γf S.columnLevel deriving Nonempty
```

## `frameProducts`

> For a rational element γ of the unitary group, the matrix Z(γ) = (h(f_j, γf_l)) of products
> between the frame and its image under γ.

**Abbreviation**

Given parameter of type $\mathord{\text{S.G}}\left(E\right)$ $\gamma$, define $\mathord{\text{frameProducts}}\left(\gamma\right)$ as $\mathord{\text{S.ratMiddle}}\left(E\right).\mathord{\text{frameGram}}\left(\gamma\right)$.

$$
\mathord{\text{frameProducts}}\left(\gamma\right) = \mathord{\text{S.ratMiddle}}\left(E\right).\mathord{\text{frameGram}}\left(\gamma\right)
$$

**Lean declaration (line 107)**

```lean
abbrev frameProducts (γ : S.G E) := (S.ratMiddle E).frameGram γ
```

## `latStabilizer`

> The subgroup K of the finite adelic unitary group (lattice basis) of elements that are
> integral invertible matrices over the profinite completion of the ring of integers.

**Definition**

define $\mathord{\text{latStabilizer}}$ as $\mathord{\text{intGL}}\left(\mathord{\text{\_}}, \mathord{\text{Ô}}\left(E\right)\right).\mathord{\text{subgroupOf}}\left(\mathord{\text{S.GFin}}\right)$.

$$
\mathord{\text{latStabilizer}} = \mathord{\text{intGL}}\left(\mathord{\text{\_}}, \mathord{\text{Ô}}\left(E\right)\right).\mathord{\text{subgroupOf}}\left(\mathord{\text{S.GFin}}\right)
$$

**Lean declaration (line 111)**

```lean
def latStabilizer := (intGL _ (Ô E)).subgroupOf S.GFin
```

## `reduction`

> The homomorphism from the integral subgroup K to the finite group Gq reducing matrix entries
> modulo each chosen place above q₀ and q₁.

**Definition**

define $\mathord{\text{reduction}}$ as $\mathord{\text{.pi}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{.pi}}\left(\left(\mathord{\text{reduceAt}}\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{intGL.map}} \mathbin{|\!>} \mathord{\text{.comp}}\left(\mathord{\text{S.GFin.subtype.subgroupComap}}\left(\mathord{\text{\_}}\right)\right)\right)\right)\right)$ with values of type $\mathord{\text{S.latStabilizer}} \mathbin{\text{→*}} \mathord{\text{S.GRes}}$.

$$
\mathord{\text{reduction}} = \mathord{\text{.pi}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{.pi}}\left(\left(\mathord{\text{reduceAt}}\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{intGL.map}} \mathbin{|\!>} \mathord{\text{.comp}}\left(\mathord{\text{S.GFin.subtype.subgroupComap}}\left(\mathord{\text{\_}}\right)\right)\right)\right)\right)
$$

**Lean declaration (line 115)**

```lean
protected def reduction : S.latStabilizer →* S.GRes := .pi fun _ ↦
  .pi (reduceAt · |> intGL.map |>.comp (S.GFin.subtype.subgroupComap _))
```

## `principalLevel`

> The principal congruence subgroup K(g): the kernel of the reduction from K to Gq, as a
> subgroup of the finite adelic unitary group.

**Definition**

define $\mathord{\text{principalLevel}}$ as $\mathord{\text{S.reduction.ker.map}}\left(\mathord{\text{S.latStabilizer.subtype}}\right)$.

$$
\mathord{\text{principalLevel}} = \mathord{\text{S.reduction.ker.map}}\left(\mathord{\text{S.latStabilizer.subtype}}\right)
$$

**Lean declaration (line 120)**

```lean
def principalLevel := S.reduction.ker.map S.latStabilizer.subtype
```

## `reducedImage`

> For a subgroup A of the finite adelic unitary group, the image of A ∩ K in the finite group
> Gq under reduction.

**Definition**

Given parameter $A$, define $\mathord{\text{reducedImage}}\left(A\right)$ as $\mathord{\text{Subgroup.subgroupOf}}\left(A, \mathord{\text{\_}}\right).\mathord{\text{map}}\left(\mathord{\text{S.reduction}}\right)$.

$$
\mathord{\text{reducedImage}}\left(A\right) = \mathord{\text{Subgroup.subgroupOf}}\left(A, \mathord{\text{\_}}\right).\mathord{\text{map}}\left(\mathord{\text{S.reduction}}\right)
$$

**Lean declaration (line 124)**

```lean
def reducedImage A := (Subgroup.subgroupOf A _).map S.reduction
```

## `kappa`

> The real number κ_v, the real part of g·v(ϖ)/(2πi), where v(ϖ) is the image of ϖ under the
> chosen embedding at v.

**Definition**

define $\mathord{\text{kappa}}$ as $\frac{\mathord{\text{S.g}} \cdot \Phi\left(v, \mathord{\text{S.ϖ.val}}\right)}{2 \cdot \pi \cdot \mathord{\text{.I}}}.\mathord{\text{re}}$.

$$
\mathord{\text{kappa}} = \frac{\mathord{\text{S.g}} \cdot \Phi\left(v, \mathord{\text{S.ϖ.val}}\right)}{2 \cdot \pi \cdot \mathord{\text{.I}}}.\mathord{\text{re}}
$$

**Lean declaration (line 128)**

```lean
def kappa := (S.g * Φ v S.ϖ.val / (2 * π * .I)).re
```

## `basisScale`

> The scales of the normalised basis at v: κ_v^(ϱ−a)/√N on e_a, 1 on κ, 1/√N on z, and the
> inverse of the scale of e_a on e*_a.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 132)**

```lean
def basisScale : 𝔰.BesselIndex → ℂ := let s a := S.kappa v ^ (𝔰.ϱ - a) / √S.N; (s ·) ⊕ᵥ
    ((1 ⊕ᵥ fun _ ↦ s 𝔰.ϱ) ⊕ᵥ (s ·)⁻¹)
```

## `map_splitGram_ratMiddle`

**Lemma**

For any parameter $R'$, parameter of type $R \mathbin{\text{→+*}} R'$ $f$, assuming $R'$ is a commutative ring, $\mathord{\text{S.ratMiddle}}\left(R\right).\mathord{\text{splitGram.map}}\left(f\right)$ equals $\mathord{\text{S.ratMiddle}}\left(\mathord{\text{\_}}\right).\mathord{\text{splitGram}}$.

$$
\begin{gathered}
\forall\, R',\; \left[\mathord{\text{CommRing}}\left(R'\right)\right],\; f : R \mathbin{\text{→+*}} R', \\
\mathord{\text{S.ratMiddle}}\left(R\right).\mathord{\text{splitGram.map}}\left(f\right) = \mathord{\text{S.ratMiddle}}\left(\mathord{\text{\_}}\right).\mathord{\text{splitGram}}
\end{gathered}
$$

**Lean declaration (line 138)**

```lean
lemma map_splitGram_ratMiddle {R'} [CommRing R'] (f : R →+* R') : (S.ratMiddle R).splitGram.map f =
  (S.ratMiddle _).splitGram
```

## `selfDualChar`

> The additive character x ↦ ψ_f(−x/ϖ) of the finite adeles of E, with values in ℂ.

**Definition**

define $\mathord{\text{selfDualChar}}$ as $\mathord{\text{Circle.coeHom.compAddChar}}\left(\mathord{\text{ψf}}\left(E\right)\right).\mathord{\text{mulShift}}\left(\uparrow \left(-\mathord{\text{S.ϖ.val}}^{-1}\right)\right)$.

$$
\mathord{\text{selfDualChar}} = \mathord{\text{Circle.coeHom.compAddChar}}\left(\mathord{\text{ψf}}\left(E\right)\right).\mathord{\text{mulShift}}\left(\uparrow \left(-\mathord{\text{S.ϖ.val}}^{-1}\right)\right)
$$

**Lean declaration (line 142)**

```lean
def selfDualChar := (Circle.coeHom.compAddChar (ψf E)).mulShift ↑(-S.ϖ.val⁻¹)
```

## `varpi_ne_zero`

**Lemma**

$\mathord{\text{S.ϖ.val}}$ does not equal $0$.

$$
\mathord{\text{S.ϖ.val}} \ne 0
$$

**Lean declaration (line 144)**

```lean
@[simp high] lemma varpi_ne_zero :
  S.ϖ.val ≠ 0
```

## `frameScaleSq`

> The number κ_v^(2(ϱ−a))/N, the square of the scale of the frame vector of index a at v.

**Definition**

define $\mathord{\text{frameScaleSq}}$ as $\frac{\mathord{\text{S.kappa}}\left(v\right)^{2 \cdot \left(\mathord{\text{𝔰.ϱ}} - a\right)}}{\mathord{\text{S.N}}}$.

$$
\mathord{\text{frameScaleSq}} = \frac{\mathord{\text{S.kappa}}\left(v\right)^{2 \cdot \left(\mathord{\text{𝔰.ϱ}} - a\right)}}{\mathord{\text{S.N}}}
$$

**Lean declaration (line 148)**

```lean
def frameScaleSq := S.kappa v ^ (2 * (𝔰.ϱ - a)) / S.N
```

## `frameScaleProd`

> The product over infinite places v and a = 0,…,ϱ of (κ_v^(2(ϱ−a))/N)^(k+2(ϱ−a)), where k is
> the size of κ.

**Definition**

define $\mathord{\text{frameScaleProd}}$ as $\prod_{v} \prod_{a : \mathord{\text{Fin}}\left(\mathord{\text{𝔰.ϱ}} + 1\right)} \mathord{\text{S.frameScaleSq}}\left(v, a\right)^{\mathord{\text{𝔰.k}} + 2 \cdot \left(\mathord{\text{𝔰.ϱ}} - a\right)}$.

$$
\mathord{\text{frameScaleProd}} = \prod_{v} \prod_{a : \mathord{\text{Fin}}\left(\mathord{\text{𝔰.ϱ}} + 1\right)} \mathord{\text{S.frameScaleSq}}\left(v, a\right)^{\mathord{\text{𝔰.k}} + 2 \cdot \left(\mathord{\text{𝔰.ϱ}} - a\right)}
$$

**Lean declaration (line 152)**

```lean
def frameScaleProd := ∏ v, ∏ a : Fin (𝔰.ϱ + 1), S.frameScaleSq v a ^ (𝔰.k + 2 * (𝔰.ϱ - a))
```

## `unipCovolume`

> The number (g^(ϱ(2(ϱ+k)+1))/N^k)^f · vol(Ô)^(−ϱ(ϱ+k)) · |D_E|^(ϱ/4) / `frameScaleProd`, k = |κ|,
> f the number of infinite places; it serves as the covolume ν of 𝖴_c(g) in 𝖴_∞.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 156)**

```lean
def unipCovolume := let d := ∑ a ∈ .range 𝔰.ϱ, (a + (𝔰.k + 1) + a); (S.g ^ (2 * d + 𝔰.ϱ) /
             S.N ^ 𝔰.k) ^ numInfPlaces E / volÔ E ^ d * √√|discr E| ^ 𝔰.ϱ / S.frameScaleProd
```

## `siegelConst`

> The constant c_* = ((2π)^k rd_E^(1/2−k) / ((k−1)! N^k))^f, with k = |κ|, rd_E the root
> discriminant and f the number of infinite places.

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 161)**

```lean
def siegelConst :=
  (π ^ 𝔰.k / (𝔰.k - 1).factorial / S.N ^ 𝔰.k) ^ numInfPlaces E * √√|discr E| * volÔ E ^ 𝔰.k
```

## `termDisc`

> For a rational γ, the element 𝗀(γ) = |D_{ϱ+1}|² − N²|D_ϱ|² of E formed from the last two
> leading
> minors of Z(γ).

**Abbreviation**

define $\mathord{\text{termDisc}}$ as $\mathord{\text{frameDisc}}\left(\uparrow \mathord{\text{S.N}}, \mathord{\text{S.frameProducts}}\left(\gamma\right)\right)$.

$$
\mathord{\text{termDisc}} = \mathord{\text{frameDisc}}\left(\uparrow \mathord{\text{S.N}}, \mathord{\text{S.frameProducts}}\left(\gamma\right)\right)
$$

**Lean declaration (line 167)**

```lean
abbrev termDisc := frameDisc ↑S.N (S.frameProducts γ)
```

## `basisScale_besselFrame`

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 169)**

```lean
lemma basisScale_besselFrame : ∀ b, S.basisScale v (𝔰.besselFrame b) =
  S.kappa v ^ (𝔰.ϱ - b) / √S.N := by simp [basisScale]
```

## `coe_kappa`

**Lemma**

$\mathord{\text{S.kappa}}\left(v\right)$ equals $\frac{\mathord{\text{S.g}} \cdot \Phi\left(v, \mathord{\text{S.ϖ}}\right)}{2 \cdot \pi \cdot \mathord{\text{.I}}}$.

$$
\mathord{\text{S.kappa}}\left(v\right) = \frac{\mathord{\text{S.g}} \cdot \Phi\left(v, \mathord{\text{S.ϖ}}\right)}{2 \cdot \pi \cdot \mathord{\text{.I}}}
$$

**Lean declaration (line 172)**

```lean
lemma coe_kappa : S.kappa v = S.g * Φ v S.ϖ / (2 * π * .I)
```

## `kappa_ne_zero`

**Lemma**

$\mathord{\text{S.kappa}}\left(v\right)$ does not equal $0$.

$$
\mathord{\text{S.kappa}}\left(v\right) \ne 0
$$

**Lean declaration (line 175)**

```lean
@[simp] lemma kappa_ne_zero : S.kappa v ≠ 0
```

## `frameScaleSq_pos`

**Lemma**

$0$ is less than $\mathord{\text{S.frameScaleSq}}\left(v, a\right)$.

$$
0 < \mathord{\text{S.frameScaleSq}}\left(v, a\right)
$$

**Lean declaration (line 177)**

```lean
@[simp] lemma frameScaleSq_pos : 0 < S.frameScaleSq v a
```

## `frameScaleProd_pos`

**Lemma**

$0$ is less than $\mathord{\text{S.frameScaleProd}}$.

$$
0 < \mathord{\text{S.frameScaleProd}}
$$

**Lean declaration (line 179)**

```lean
lemma frameScaleProd_pos : 0 < S.frameScaleProd
```

## `basisScale_ne_zero`

**Lemma**

For any parameter $i$, $\mathord{\text{S.basisScale}}\left(v, i\right)$ does not equal $0$.

$$
\begin{gathered}
\forall\, i, \\
\mathord{\text{S.basisScale}}\left(v, i\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 181)**

```lean
@[simp] lemma basisScale_ne_zero : ∀ i, S.basisScale v i ≠ 0
```

## `basisScaleGL`

> The invertible diagonal complex matrix whose entries are the scales `Filling.basisScale` of the
> normalised basis at v.

**Definition**

define $\mathord{\text{basisScaleGL}}$ as $\mathord{\text{diagGL}}\left(\left(\mathord{\text{.mk0}}\left(\mathord{\text{\_}}\right) \mathbin{<\!|} \mathord{\text{S.basisScale\_ne\_zero}}\left(v, \mathord{\cdot}\right)\right)\right)$.

$$
\mathord{\text{basisScaleGL}} = \mathord{\text{diagGL}}\left(\left(\mathord{\text{.mk0}}\left(\mathord{\text{\_}}\right) \mathbin{<\!|} \mathord{\text{S.basisScale\_ne\_zero}}\left(v, \mathord{\cdot}\right)\right)\right)
$$

**Lean declaration (line 185)**

```lean
def basisScaleGL := diagGL (.mk0 _ <| S.basisScale_ne_zero v ·)
```

## `gram_basisScaleGL`

**Lemma**

$\mathord{\text{S.basisScaleGL}}\left(v\right).1\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{S.ratMiddle}}\left(\mathbb{C}\right).\mathord{\text{splitGram}} \cdot \mathord{\text{S.basisScaleGL}}\left(v\right).1$ equals $\mathord{\text{𝔰.middleGram}}\left(1\right).\mathord{\text{splitGram}}$.

$$
\mathord{\text{S.basisScaleGL}}\left(v\right).1\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{S.ratMiddle}}\left(\mathbb{C}\right).\mathord{\text{splitGram}} \cdot \mathord{\text{S.basisScaleGL}}\left(v\right).1 = \mathord{\text{𝔰.middleGram}}\left(1\right).\mathord{\text{splitGram}}
$$

**Lean declaration (line 187)**

```lean
lemma gram_basisScaleGL : (S.basisScaleGL v).1ᴴ * (S.ratMiddle ℂ).splitGram * (S.basisScaleGL v).1 =
  (𝔰.middleGram 1).splitGram
```

## `latBasis`

> The invertible matrix over the finite adeles whose columns are the lattice basis of V
> (e_{k₀} replaced by e_{k₀}/π̄ + z/ππ̄) in the standard basis.

**Abbreviation**

define $\mathord{\text{latBasis}}$ as $\mathord{\text{besselLatticeBasis}}\left(\mathord{\text{𝔰}}, \mathord{\text{S.piBar}}\right)$.

$$
\mathord{\text{latBasis}} = \mathord{\text{besselLatticeBasis}}\left(\mathord{\text{𝔰}}, \mathord{\text{S.piBar}}\right)
$$

**Lean declaration (line 192)**

```lean
abbrev latBasis := besselLatticeBasis 𝔰 S.piBar
```

## `toLatBasis`

> The isomorphism from the finite adelic unitary group in the standard basis to that in the
> lattice basis, given by conjugation with the change of basis matrix.

**Definition**

define $\mathord{\text{toLatBasis}}$ as $\mathord{\text{U.conj}}\left(\mathord{\text{\_}}, \mathord{\text{gram\_besselLatticeBasis}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{S.piBar\_mul\_star}}\right)\right).\mathord{\text{symm}}$ with values of type $\mathord{\text{S.G}}\left(\mathord{\text{𝔸f}}\left(E\right)\right) \mathbin{\text{≃*}} \mathord{\text{S.GFin}}$.

$$
\mathord{\text{toLatBasis}} = \mathord{\text{U.conj}}\left(\mathord{\text{\_}}, \mathord{\text{gram\_besselLatticeBasis}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{S.piBar\_mul\_star}}\right)\right).\mathord{\text{symm}}
$$

**Lean declaration (line 196)**

```lean
def toLatBasis : S.G (𝔸f E) ≃* S.GFin :=
  (U.conj _ (gram_besselLatticeBasis _ _ S.piBar_mul_star)).symm
```

## `ratToAdelic`

> The homomorphism from the rational unitary group to the adelic unitary group induced
> entrywise by the diagonal map from E to its adeles.

**Definition**

define $\mathord{\text{ratToAdelic}}$ as $\mathord{\text{U.map}}\left(\mathord{\text{toAdele}}, \left(h := \mathord{\text{map\_splitGram\_ratMiddle}}\,\ldots\right)\right)$ with values of type $\mathord{\text{S.G}}\left(E\right) \mathbin{\text{→*}} \mathord{\text{S.G}}\left(\mathord{\text{𝔸}}\left(E\right)\right)$.

$$
\mathord{\text{ratToAdelic}} = \mathord{\text{U.map}}\left(\mathord{\text{toAdele}}, \left(h := \mathord{\text{map\_splitGram\_ratMiddle}}\,\ldots\right)\right)
$$

**Lean declaration (line 201)**

```lean
def ratToAdelic : S.G E →* S.G (𝔸 E) := U.map toAdele (h := map_splitGram_ratMiddle ..)
```

## `adelicToInf`

> The homomorphism from the adelic unitary group to the product of copies of G₁, taking each
> infinite component and conjugating by the diagonal rescaling matrix there.

**Definition**

define $\mathord{\text{adelicToInf}}$ as $\mathord{\text{.pi}}\left(v \mapsto \mathord{\text{.comp}}\left(\mathord{\text{U.conj}}\left(\mathord{\text{\_}}, \mathord{\text{S.gram\_basisScaleGL}}\left(v\right)\right).\mathord{\text{symm}}, \mathord{\text{U.map}}\left(\mathord{\text{evalInf}}\left(v\right), \left(h := \mathord{\text{map\_splitGram\_ratMiddle}}\,\ldots\right)\right)\right)\right)$ with values of type $\mathord{\text{S.G}}\left(\mathord{\text{𝔸}}\left(E\right)\right) \mathbin{\text{→*}} \mathord{\text{type\_of}} \bmod y$.

$$
\mathord{\text{adelicToInf}} = \mathord{\text{.pi}}\left(v \mapsto \mathord{\text{.comp}}\left(\mathord{\text{U.conj}}\left(\mathord{\text{\_}}, \mathord{\text{S.gram\_basisScaleGL}}\left(v\right)\right).\mathord{\text{symm}}, \mathord{\text{U.map}}\left(\mathord{\text{evalInf}}\left(v\right), \left(h := \mathord{\text{map\_splitGram\_ratMiddle}}\,\ldots\right)\right)\right)\right)
$$

**Lean declaration (line 205)**

```lean
def adelicToInf : S.G (𝔸 E) →* type_of% y := .pi fun v ↦ .comp
  (U.conj _ (S.gram_basisScaleGL v)).symm (U.map (evalInf v) (h := map_splitGram_ratMiddle ..))
```

## `adelicToFin`

> The homomorphism from the adelic unitary group to the finite adelic unitary group in the
> lattice basis: take the finite part, then change basis.

**Definition**

define $\mathord{\text{adelicToFin}}$ as $\mathord{\text{.comp}}\left(\mathord{\text{S.toLatBasis}}, \mathord{\text{U.map}}\left(\mathord{\text{.snd}}\,\ldots, \left(h := \mathord{\text{map\_splitGram\_ratMiddle}}\,\ldots\right)\right)\right)$ with values of type $\mathord{\text{S.G}}\left(\mathord{\text{𝔸}}\left(E\right)\right) \mathbin{\text{→*}} \mathord{\text{S.GFin}}$.

$$
\mathord{\text{adelicToFin}} = \mathord{\text{.comp}}\left(\mathord{\text{S.toLatBasis}}, \mathord{\text{U.map}}\left(\mathord{\text{.snd}}\,\ldots, \left(h := \mathord{\text{map\_splitGram\_ratMiddle}}\,\ldots\right)\right)\right)
$$

**Lean declaration (line 210)**

```lean
def adelicToFin : S.G (𝔸 E) →* S.GFin :=
  .comp S.toLatBasis (U.map (.snd ..) (h := map_splitGram_ratMiddle ..))
```

## `ratToInf`

> The homomorphism sending a rational element of the unitary group to its tuple of rescaled
> images in G₁ at all infinite places.

**Definition**

define $\mathord{\text{ratToInf}}$ as $\mathord{\text{S.adelicToInf.comp}}\left(\mathord{\text{S.ratToAdelic}}\right)$.

$$
\mathord{\text{ratToInf}} = \mathord{\text{S.adelicToInf.comp}}\left(\mathord{\text{S.ratToAdelic}}\right)
$$

**Lean declaration (line 215)**

```lean
def ratToInf := S.adelicToInf.comp S.ratToAdelic
```

## `ratToFin`

> The homomorphism sending a rational element of the unitary group to its image in the finite
> adelic unitary group, written in the lattice basis.

**Definition**

define $\mathord{\text{ratToFin}}$ as $\mathord{\text{S.adelicToFin.comp}}\left(\mathord{\text{S.ratToAdelic}}\right)$.

$$
\mathord{\text{ratToFin}} = \mathord{\text{S.adelicToFin.comp}}\left(\mathord{\text{S.ratToAdelic}}\right)
$$

**Lean declaration (line 219)**

```lean
def ratToFin := S.adelicToFin.comp S.ratToAdelic
```

## `inclHFin`

> The homomorphism including the finite adelic points of U(X₀) in the finite adelic unitary
> group of V, written in the lattice basis.

**Definition**

define $\mathord{\text{inclHFin}}$ as $\mathord{\text{S.toLatBasis.toMonoidHom.comp}}\left(\mathord{\text{toBesselH}}\,\ldots\right)$.

$$
\mathord{\text{inclHFin}} = \mathord{\text{S.toLatBasis.toMonoidHom.comp}}\left(\mathord{\text{toBesselH}}\,\ldots\right)
$$

**Lean declaration (line 223)**

```lean
def inclHFin := S.toLatBasis.toMonoidHom.comp (toBesselH ..)
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{Fintype}}\left(\mathord{\text{S.Classes}}\right)$.

$$
\mathord{\text{Fintype}}\left(\mathord{\text{S.Classes}}\right)
$$

**Lean declaration (line 225)**

```lean
instance : Fintype S.Classes
```

## `h`

> For a double coset class c, the image h_c in the finite adelic unitary group of V of a
> chosen representative of c.

**Abbreviation**

define $h$ as $\mathord{\text{S.inclHFin}}\left(\mathord{\text{c.out}}\right)$.

$$
h = \mathord{\text{S.inclHFin}}\left(\mathord{\text{c.out}}\right)
$$

**Lean declaration (line 229)**

```lean
abbrev h := S.inclHFin c.out
```

## `termPosition`

> The element h_c⁻¹ γ h_c' of the finite adelic unitary group, for classes c, c' and a
> rational element γ.

**Definition**

define $\mathord{\text{termPosition}}$ as $\mathord{\text{S.h}}\left(c\right)^{-1} \cdot \mathord{\text{S.ratToFin}}\left(\gamma\right) \cdot \mathord{\text{S.h}}\left(c'\right)$.

$$
\mathord{\text{termPosition}} = \mathord{\text{S.h}}\left(c\right)^{-1} \cdot \mathord{\text{S.ratToFin}}\left(\gamma\right) \cdot \mathord{\text{S.h}}\left(c'\right)
$$

**Lean declaration (line 233)**

```lean
def termPosition := (S.h c)⁻¹ * S.ratToFin γ * S.h c'
```

## `termsOver`

> The set of terms over (c, s, c'): rational γ such that h_c⁻¹ γ h_c' lies in K and has
> reduction s.

**Definition**

define $\mathord{\text{termsOver}}$ as $\left\{ \gamma \;\middle|\; \exists\, k,\quad \mathord{\text{S.reduction}}\left(k\right) = s \land k = \mathord{\text{S.termPosition}}\left(c, c', \gamma\right) \right\}$.

$$
\mathord{\text{termsOver}} = \left\{ \gamma \;\middle|\; \exists\, k,\quad \mathord{\text{S.reduction}}\left(k\right) = s \land k = \mathord{\text{S.termPosition}}\left(c, c', \gamma\right) \right\}
$$

**Lean declaration (line 237)**

```lean
def termsOver := {γ | ∃ k, S.reduction k = s ∧ k = S.termPosition c c' γ}
```

## `classUnip`

> The group 𝖴_c(g) of rational points u of the unipotent group 𝖴 with h_c⁻¹ u h_c ∈ K(g).

**Definition**

define $\mathord{\text{classUnip}}$ as $\mathord{\text{besselU}} \sqcap \mathord{\text{S.principalLevel.comap}}\left(\mathord{\text{MulAut.conj}}\left(\mathord{\text{S.h}}\left(c\right)^{-1}\right)\right).\mathord{\text{comap}}\left(\mathord{\text{S.ratToFin}}\right)$ with values of type $\mathord{\text{Subgroup}}\left(\mathord{\text{S.G}}\left(E\right)\right)$.

$$
\mathord{\text{classUnip}} = \mathord{\text{besselU}} \sqcap \mathord{\text{S.principalLevel.comap}}\left(\mathord{\text{MulAut.conj}}\left(\mathord{\text{S.h}}\left(c\right)^{-1}\right)\right).\mathord{\text{comap}}\left(\mathord{\text{S.ratToFin}}\right)
$$

**Lean declaration (line 240)**

```lean
def classUnip : Subgroup (S.G E) :=
  besselU ⊓ (S.principalLevel.comap (MulAut.conj (S.h c)⁻¹)).comap S.ratToFin
```

## `classUnip₀`

> The subgroup 𝖴⁰_c(g) of the elements of 𝖴_c(g) that fix every frame vector.

**Definition**

define $\mathord{\text{classUnip₀}}$ as $\mathord{\text{S.classUnip}}\left(c\right) \sqcap \mathord{\text{besselU0}}$.

$$
\mathord{\text{classUnip₀}} = \mathord{\text{S.classUnip}}\left(c\right) \sqcap \mathord{\text{besselU0}}
$$

**Lean declaration (line 244)**

```lean
def classUnip₀ := S.classUnip c ⊓ besselU0
```

## `boxSize`

> The number b^(2(ϱ+1)²), the size of the boxes.

**Definition**

define $\mathord{\text{boxSize}}$ as $\mathord{\text{S.b}}^{2 \cdot \mathord{\text{𝔰.n}}^{2}}$.

$$
\mathord{\text{boxSize}} = \mathord{\text{S.b}}^{2 \cdot \mathord{\text{𝔰.n}}^{2}}
$$

**Lean declaration (line 247)**

```lean
def boxSize := S.b ^ (2 * 𝔰.n ^ 2)
```

## `IsBoxPartition`

> ω is measurable, at most 1, left invariant under 𝖴⁰ and H at infinity; ω(y) ≠ 0 and `InCut` at v
> put y_v in `frameBox` `boxSize`; ∑_{γ∈𝖴_c(g)} a(γ)ω(γy) = 1 if a sums to 1 on each coset
> 𝖴⁰_c(g)γ.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 252)**

```lean
def IsBoxPartition (ω : _ → ENNReal) := Measurable ω ∧
  (∀ y v, ω y ≠ 0 → InCut (y v) S.b → y v ∈ frameBox S.boxSize) ∧ (∀ y (a : S.classUnip c → _),
  (∀ γ, ∑' u : (S.classUnip₀ c).subgroupOf _, a (u.1 * γ) = 1) → ∑' γ, a γ * ω (S.ratToInf γ *
  y) = 1) ∧ (∀ y, ω y ≤ 1) ∧ ∀ s y, (∀ v, s v ∈ besselU0 ⊔ besselH) → ω (s * y) = ω y
```

## `besselFn`

> For y in G_∞ and a tuple i of indices, the product over infinite places v of the i_v-th
> coordinate of the local Bessel function at y_v.

**Definition**

Given parameter of type $\mathord{\text{S.BesselCoord}}$ $i$, define $\mathord{\text{besselFn}}\left(i\right)$ as $\prod_{v} \mathord{\text{S.besselSys}}\left(v\right).W\left(\sigma, y\left(v\right), i\left(v\right)\right)$.

$$
\mathord{\text{besselFn}}\left(i\right) = \prod_{v} \mathord{\text{S.besselSys}}\left(v\right).W\left(\sigma, y\left(v\right), i\left(v\right)\right)
$$

**Lean declaration (line 259)**

```lean
def besselFn (i : S.BesselCoord) := ∏ v, (S.besselSys v).W σ (y v) (i v)
```

## `besselKernel`

> For rational γ and y in G_∞, the tensor W(y) ⊗ W(γ⁻¹y)^*, with coordinates W_i(y)
> conj(W_j(γ⁻¹y)).

**Definition**

define $\mathord{\text{besselKernel}}$ as $\mathord{\text{.toLp}}\left(2, i \mapsto \mathord{\text{S.besselFn}}\left(y, \mathord{\text{i.1}}\right) \cdot \mathord{\text{star}}\left(\mathord{\text{S.besselFn}}\left(\mathord{\text{S.ratToInf}}\left(\gamma\right)^{-1} \cdot y, \mathord{\text{i.2}}\right)\right)\right)$ with values of type $\mathord{\text{EuclideanSpace}}\left(\mathbb{C}, \mathord{\text{S.BesselCoord}} \times \mathord{\text{S.BesselCoord}}\right)$.

$$
\mathord{\text{besselKernel}} = \mathord{\text{.toLp}}\left(2, i \mapsto \mathord{\text{S.besselFn}}\left(y, \mathord{\text{i.1}}\right) \cdot \mathord{\text{star}}\left(\mathord{\text{S.besselFn}}\left(\mathord{\text{S.ratToInf}}\left(\gamma\right)^{-1} \cdot y, \mathord{\text{i.2}}\right)\right)\right)
$$

**Lean declaration (line 263)**

```lean
def besselKernel : EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord) :=
  .toLp 2 fun i ↦ S.besselFn y i.1 * star (S.besselFn ((S.ratToInf γ)⁻¹ * y) i.2)
```

## `columnDim`

> The number of classes times the number of index tuples of the Bessel systems: the dimension
> of the space of columns.

**Definition**

define $\mathord{\text{columnDim}}$ as $\mathord{\text{card}}\left(\mathord{\text{S.Classes}}\right) \cdot \mathord{\text{card}}\left(\mathord{\text{S.BesselCoord}}\right)$.

$$
\mathord{\text{columnDim}} = \mathord{\text{card}}\left(\mathord{\text{S.Classes}}\right) \cdot \mathord{\text{card}}\left(\mathord{\text{S.BesselCoord}}\right)
$$

**Lean declaration (line 268)**

```lean
def columnDim := card S.Classes * card S.BesselCoord
```

## `besselDegree`

> The product over infinite places of the constants deg of the local Bessel systems.

**Definition**

define $\mathord{\text{besselDegree}}$ as $\prod_{v} \mathord{\text{S.besselSys}}\left(v\right).\mathord{\text{deg}}$.

$$
\mathord{\text{besselDegree}} = \prod_{v} \mathord{\text{S.besselSys}}\left(v\right).\mathord{\text{deg}}
$$

**Lean declaration (line 271)**

```lean
def besselDegree := ∏ v, (S.besselSys v).deg
```

## `besselDegree_pos`

**Lemma**

$0$ is less than $\mathord{\text{S.besselDegree}}$.

$$
0 < \mathord{\text{S.besselDegree}}
$$

**Lean declaration (line 273)**

```lean
lemma besselDegree_pos : 0 < S.besselDegree
```

## `mainEnergy`

> The real number 𝖽 = columnDim² / (besselDegree · mass), mass that of rank r.

**Definition**

define $\mathord{\text{mainEnergy}}$ as $\frac{\mathord{\text{S.columnDim}}^{2}}{\mathord{\text{S.besselDegree}} \cdot \mathord{\text{mass}}\left(E, \mathord{\text{𝔰.r}}\right)}$.

$$
\mathord{\text{mainEnergy}} = \frac{\mathord{\text{S.columnDim}}^{2}}{\mathord{\text{S.besselDegree}} \cdot \mathord{\text{mass}}\left(E, \mathord{\text{𝔰.r}}\right)}
$$

**Lean declaration (line 276)**

```lean
def mainEnergy := S.columnDim ^ 2 / (S.besselDegree * mass E 𝔰.r)
```

## `unipOrder`

> The number g^{fϱ(2k+2ϱ+1)}, f the number of infinite places of E; used as the order of the
> reduction Ū of the integral points of the unipotent group 𝖴.

**Abbreviation**

define $\mathord{\text{unipOrder}}$ as $\mathord{\text{S.g}}^{\mathord{\text{numInfPlaces}}\left(E\right) \cdot \left(\mathord{\text{𝔰.ϱ}} \cdot \left(2 \cdot \mathord{\text{𝔰.k}} + 2 \cdot \mathord{\text{𝔰.ϱ}} + 1\right)\right)}$.

$$
\mathord{\text{unipOrder}} = \mathord{\text{S.g}}^{\mathord{\text{numInfPlaces}}\left(E\right) \cdot \left(\mathord{\text{𝔰.ϱ}} \cdot \left(2 \cdot \mathord{\text{𝔰.k}} + 2 \cdot \mathord{\text{𝔰.ϱ}} + 1\right)\right)}
$$

**Lean declaration (line 280)**

```lean
abbrev unipOrder := S.g ^ (numInfPlaces E * (𝔰.ϱ * (2 * 𝔰.k + 2 * 𝔰.ϱ + 1)))
```

## `packetConst`

> The constant a_* = |S̄| · g^(fϱ(2k + 2ϱ + 1)) · (number of classes) · c_*, with S̄ the image
> in Gq of the Bessel subgroup, k = |κ|, f the number of infinite places.

**Definition**

define $\mathord{\text{packetConst}}$ as $\mathord{\text{Nat.card}}\left(\mathord{\text{S.reducedImage}}\left(\mathord{\text{besselS}}\right)\right) \cdot \mathord{\text{S.unipOrder}} \cdot \mathord{\text{card}}\left(\mathord{\text{S.Classes}}\right) \cdot \mathord{\text{S.siegelConst}}$.

$$
\mathord{\text{packetConst}} = \mathord{\text{Nat.card}}\left(\mathord{\text{S.reducedImage}}\left(\mathord{\text{besselS}}\right)\right) \cdot \mathord{\text{S.unipOrder}} \cdot \mathord{\text{card}}\left(\mathord{\text{S.Classes}}\right) \cdot \mathord{\text{S.siegelConst}}
$$

**Lean declaration (line 284)**

```lean
def packetConst := Nat.card (S.reducedImage besselS) * S.unipOrder * card S.Classes * S.siegelConst
```

## `besselEnergy`

> The real number 𝖽₁ (or d₁) = |S̄| · `Filling.columnDim`,
> where S̄ is the image of the Bessel subgroup S in
> Gq.

**Definition**

define $\mathord{\text{besselEnergy}}$ as $\mathord{\text{Nat.card}}\left(\mathord{\text{S.reducedImage}}\left(\mathord{\text{besselS}}\right)\right) \cdot \mathord{\text{S.columnDim}}$ with values of type $\mathbb{R}$.

$$
\mathord{\text{besselEnergy}} = \mathord{\text{Nat.card}}\left(\mathord{\text{S.reducedImage}}\left(\mathord{\text{besselS}}\right)\right) \cdot \mathord{\text{S.columnDim}}
$$

**Lean declaration (line 289)**

```lean
def besselEnergy : ℝ := Nat.card (S.reducedImage besselS) * S.columnDim
```

## `tailScale`

> The real number τ = b^{kf/4}, with k = |κ| and f the number of infinite places of E.

**Definition**

define $\mathord{\text{tailScale}}$ as $\mathord{\text{S.b}}^{\left(\frac{\mathord{\text{𝔰.k}} \cdot \mathord{\text{numInfPlaces}}\left(E\right)}{4} : \mathbb{R}\right)}$.

$$
\mathord{\text{tailScale}} = \mathord{\text{S.b}}^{\left(\frac{\mathord{\text{𝔰.k}} \cdot \mathord{\text{numInfPlaces}}\left(E\right)}{4} : \mathbb{R}\right)}
$$

**Lean declaration (line 292)**

```lean
def tailScale := S.b ^ (𝔰.k * numInfPlaces E / 4 : ℝ)
```

## `codimFactor`

> The real number 2τ⁶/g^(kf), with τ = b^(kf/4), k = |κ| and f the number of infinite places
> of E.

**Abbreviation**

define $\mathord{\text{codimFactor}}$ as $\frac{\mathord{\text{S.b}}}{\mathord{\text{S.g}}}^{\mathord{\text{𝔰.k}} \cdot \mathord{\text{numInfPlaces}}\left(E\right)} \cdot \left(2 \cdot \mathord{\text{S.tailScale}}^{2}\right)$.

$$
\mathord{\text{codimFactor}} = \frac{\mathord{\text{S.b}}}{\mathord{\text{S.g}}}^{\mathord{\text{𝔰.k}} \cdot \mathord{\text{numInfPlaces}}\left(E\right)} \cdot \left(2 \cdot \mathord{\text{S.tailScale}}^{2}\right)
$$

**Lean declaration (line 296)**

```lean
abbrev codimFactor := (S.b / S.g) ^ (𝔰.k * numInfPlaces E) * (2 * S.tailScale ^ 2)
```

## `IsAdmissible`

> The standing hypotheses: Kc is the preimage of K(g), reduction K → Gq is onto, and size
> inequalities hold between b, ϱ, k, the degree, the primes, N, ϖ, dimensions, an index and
> the mass.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 301)**

```lean
class IsAdmissible where
  columnLevel_eq : S.columnLevel = S.principalLevel.comap S.inclHFin
  reduction_surjective : Function.Surjective S.reduction
  ϖ_le v : ‖Φ v S.ϖ.val‖ ≤ S.b
  one_le_abs_kappa v : 1 ≤ |S.kappa v|
  abs_kappa_le v : |S.kappa v| ≤ S.b ^ 23
  N_le : S.N ≤ S.b ^ (60 * 𝔰.n)
  prod_band_le_inv_deg : ∏ v, 𝔰.bandConst * S.b ^ (7 * 𝔰.k) *
    (|S.kappa v| ^ (2 * 𝔰.ϱ + 1) / (S.g * S.N)) ^ (𝔰.k - 𝔰.n ^ 7) ≤ S.besselDegree⁻¹
  besselEnergy_le : S.tailScale ^ 44 * S.besselEnergy ≤ S.mainEnergy
  mainEnergy_le : S.tailScale ^ 18 * S.codimFactor * S.mainEnergy ≤ S.besselEnergy
  codimFactor_le_one : S.codimFactor ≤ 1
  card_besselCoord_le : card S.BesselCoord ≤ S.b ^ (2 * 𝔰.k * numInfPlaces E)
  le_relIndex : (S.N ^ 𝔰.k / S.b) ^ numInfPlaces E ≤
    (S.latStabilizer.comap S.inclHFin).relIndex (Kf E _)
  packetConst_mul_mass_le : S.packetConst ≤
    (1 + S.b⁻¹ ^ 9) * S.mainEnergy * S.besselDegree * 𝔰.openCellConst ^ numInfPlaces E /
    volÔ E ^ 𝔰.n * (S.unipCovolume * S.frameScaleProd / card S.BesselCoord) ^ 2
```

## `adelicToInf_apply`

**Lemma**

$\mathord{\text{S.adelicToInf}}\left(\gamma, v\right).1\left(i, j\right)$ equals $\mathord{\text{γ.1}}\left(i, j\right).1\left(v\right) \cdot \frac{\mathord{\text{S.basisScale}}\left(v, j\right)}{\mathord{\text{S.basisScale}}\left(v, i\right)}$.

$$
\mathord{\text{S.adelicToInf}}\left(\gamma, v\right).1\left(i, j\right) = \mathord{\text{γ.1}}\left(i, j\right).1\left(v\right) \cdot \frac{\mathord{\text{S.basisScale}}\left(v, j\right)}{\mathord{\text{S.basisScale}}\left(v, i\right)}
$$

**Lean declaration (line 320)**

```lean
lemma adelicToInf_apply : (S.adelicToInf γ v).1 i j = (γ.1 i j).1 v *
  (S.basisScale v j / S.basisScale v i)
```

## `ratToInf_apply`

**Lemma**

$\mathord{\text{S.ratToInf}}\left(\gamma, v\right).1\left(i, j\right)$ equals $\Phi\left(v, \mathord{\text{γ.1}}\left(i, j\right)\right) \cdot \frac{\mathord{\text{S.basisScale}}\left(v, j\right)}{\mathord{\text{S.basisScale}}\left(v, i\right)}$.

$$
\mathord{\text{S.ratToInf}}\left(\gamma, v\right).1\left(i, j\right) = \Phi\left(v, \mathord{\text{γ.1}}\left(i, j\right)\right) \cdot \frac{\mathord{\text{S.basisScale}}\left(v, j\right)}{\mathord{\text{S.basisScale}}\left(v, i\right)}
$$

**Lean declaration (line 323)**

```lean
@[simp] lemma ratToInf_apply : (S.ratToInf γ v).1 i j =
  Φ v (γ.1 i j) * (S.basisScale v j / S.basisScale v i)
```

## `coe_ratToFin`

**Lemma**

$\mathord{\text{S.ratToFin}}\left(\gamma\right)$ equals $\mathord{\text{S.latBasis}}^{-1} \cdot \mathord{\text{.map}}\left(\mathord{\text{algebraMap}}\left(E, \mathord{\text{\_}}\right), \gamma\right) \cdot \mathord{\text{S.latBasis}}$.

$$
\mathord{\text{S.ratToFin}}\left(\gamma\right) = \mathord{\text{S.latBasis}}^{-1} \cdot \mathord{\text{.map}}\left(\mathord{\text{algebraMap}}\left(E, \mathord{\text{\_}}\right), \gamma\right) \cdot \mathord{\text{S.latBasis}}
$$

**Lean declaration (line 326)**

```lean
lemma coe_ratToFin : S.ratToFin γ = S.latBasis⁻¹ * .map (algebraMap E _) γ * S.latBasis
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{Countable}}\left(\mathord{\text{S.G}}\left(E\right)\right)$.

$$
\mathord{\text{Countable}}\left(\mathord{\text{S.G}}\left(E\right)\right)
$$

**Lean declaration (line 328)**

```lean
instance : Countable (S.G E)
```

## `finite_classUnip_inter_compact`

> For a finite family f of basis indices and a compact set C, only finitely many points of C
> have the form (submatrix on rows and columns f of the rescaled u at v)_v with u ∈ 𝖴_c(g).

**Lemma**

For any parameter $m$, parameter of type $m \to \mathord{\text{\_}}$ $f$, parameter $C$, parameter of type $\mathord{\text{IsCompact}}\left(C\right)$ $\mathord{\text{hC}}$, assuming an instance of $\mathord{\text{Finite}}\left(m\right)$ is available, $\left(C \cap \mathord{\text{range}}\left(u : \mathord{\text{S.classUnip}}\left(c\right),\;v \mapsto \mathord{\text{S.ratToInf}}\left(u, v\right).1.1.\mathord{\text{submatrix}}\left(f, f\right)\right)\right).\mathord{\text{Finite}}$ holds.

$$
\begin{gathered}
\forall\, m,\; \left[\mathord{\text{Finite}}\left(m\right)\right],\; f : m \to \mathord{\text{\_}},\; C,\; \mathord{\text{hC}} : \mathord{\text{IsCompact}}\left(C\right), \\
\left(C \cap \mathord{\text{range}}\left(u : \mathord{\text{S.classUnip}}\left(c\right),\;v \mapsto \mathord{\text{S.ratToInf}}\left(u, v\right).1.1.\mathord{\text{submatrix}}\left(f, f\right)\right)\right).\mathord{\text{Finite}}
\end{gathered}
$$

**Lean declaration (line 332)**

```lean
lemma finite_classUnip_inter_compact {m} [Finite m] (f : m → _) {C} (hC : IsCompact C) : (C ∩ range
  fun (u : S.classUnip c) v ↦ (S.ratToInf u v).1.1.submatrix f f).Finite
```

## `exists_cutoff_classUnip`

> The image of a subgroup K of 𝖴_c(g) at the infinite places is discrete and has a cutoff: a
> measurable β with values in [0, ∞] and ∑_{u∈K} β(uy) = 1 for all y.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 343)**

```lean
lemma exists_cutoff_classUnip {c}
  K : let Γ := Subgroup.map (S.ratToInf.domRestrict (S.classUnip c)) K; ∃ β, Measurable β
    ∧ (∀ y, ∑' u : K, β (S.ratToInf u * y) = 1) ∧ DiscreteTopology Γ ∧ IsCutoff (H := Γ) .count β :=
  have := Continuous.discrete_of_tendsto_cofinite_cocompact (by fun_prop)
    (tendsto_cofinite_cocompact_iff.2 fun _ ↦ .of_injOn (fun ⟨_, u, _, rfl⟩ ↦ (⟨·, u, rfl⟩))
    Units.val_injective.injOn.injective.comp_left.injOn.injective.injOn ∘
    S.finite_classUnip_inter_compact c id)
  (hasCutoff_count _).1.imp fun _ h ↦ ⟨h.1, ((((K.equivMapOfInjective _ fun _ ↦ by simp [funext_iff,
    ↓Subtype.ext_iff, ↓Units.ext_iff, ← ext_iff, (RingHom.injective _).eq_iff]).tsum_eq _).trans
  (lintegral_count _).symm).trans <| h.2 ·), this, h⟩
```

## `classCutoff`

> The function β_c at the infinite places: a chosen cutoff for 𝖴⁰_c(g) times a chosen function
> satisfying `Filling.IsBoxPartition` (arbitrary if there is none).

**Definition**

define $\mathord{\text{classCutoff}}$ as $\mathord{\text{S.exists\_cutoff\_classUnip}}\left(\mathord{\text{S.classUnip₀}}\left(c\right).\mathord{\text{subgroupOf}}\left(\mathord{\text{S.classUnip}}\left(c\right)\right)\right).\mathord{\text{choose}} \cdot \mathord{\text{epsilon}}\left(\mathord{\text{S.IsBoxPartition}}\left(c\right)\right)$.

$$
\mathord{\text{classCutoff}} = \mathord{\text{S.exists\_cutoff\_classUnip}}\left(\mathord{\text{S.classUnip₀}}\left(c\right).\mathord{\text{subgroupOf}}\left(\mathord{\text{S.classUnip}}\left(c\right)\right)\right).\mathord{\text{choose}} \cdot \mathord{\text{epsilon}}\left(\mathord{\text{S.IsBoxPartition}}\left(c\right)\right)
$$

**Lean declaration (line 356)**

```lean
@[irreducible] def classCutoff := (S.exists_cutoff_classUnip
  ((S.classUnip₀ c).subgroupOf (S.classUnip c))).choose * epsilon (S.IsBoxPartition c)
```

## `amplitude`

> The amplitude of γ over the classes c, c': the integral over G_∞ of β_c(y) β_c'(γ⁻¹y) W(y) ⊗
> W(γ⁻¹y)^*.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 361)**

```lean
def amplitude := ∫ y,
  (S.classCutoff c y * S.classCutoff c' ((S.ratToInf γ)⁻¹ * y)).toReal • S.besselKernel γ y
```

## `amplitudeAbs`

> The integral over G_∞ of β_c(y) β_c'(γ⁻¹y) ‖W(y) ⊗ W(γ⁻¹y)^*‖, in [0, ∞], with β_c the
> cutoffs `Filling.classCutoff` and W the full or cut Bessel function.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 366)**

```lean
def amplitudeAbs := ∫⁻ y,
  S.classCutoff c y * S.classCutoff c' ((S.ratToInf γ)⁻¹ * y) * ‖S.besselKernel γ y‖ₑ
```

## `amplitudeSum`

> The sum A_T(c, s, c') of the amplitudes of the elements of T that are terms over (c, s, c').

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 370)**

```lean
def amplitudeSum := ∑' γ : ↥(T ∩ S.termsOver c s c'), S.amplitude c c' γ
```

## `abs_kappa_eq`

**Lemma**

$\left\lvert \mathord{\text{S.kappa}}\left(v\right) \right\rvert$ equals $\frac{\mathord{\text{S.g}} \cdot \left\lVert \Phi\left(v, \mathord{\text{S.ϖ}}\right) \right\rVert}{2 \cdot \pi}$.

$$
\left\lvert \mathord{\text{S.kappa}}\left(v\right) \right\rvert = \frac{\mathord{\text{S.g}} \cdot \left\lVert \Phi\left(v, \mathord{\text{S.ϖ}}\right) \right\rVert}{2 \cdot \pi}
$$

**Lean declaration (line 372)**

```lean
lemma abs_kappa_eq : |S.kappa v| = S.g * ‖Φ v S.ϖ‖ / (2 * π)
```

## `realFrameGram_ratToInf`

**Lemma**

For any parameter $a$, $b$, $\mathord{\text{realFrameGram}}\left(\mathord{\text{S.ratToInf}}\left(\gamma, v\right), a, b\right)$ equals $\uparrow \frac{\mathord{\text{S.kappa}}\left(v\right)^{\mathord{\text{𝔰.ϱ}} - a} \cdot \mathord{\text{S.kappa}}\left(v\right)^{\mathord{\text{𝔰.ϱ}} - b}}{\mathord{\text{S.N}}} \cdot \Phi\left(v, \mathord{\text{S.frameProducts}}\left(\gamma, a, b\right)\right)$.

$$
\begin{gathered}
\forall\, a, b, \\
\mathord{\text{realFrameGram}}\left(\mathord{\text{S.ratToInf}}\left(\gamma, v\right), a, b\right) = \uparrow \frac{\mathord{\text{S.kappa}}\left(v\right)^{\mathord{\text{𝔰.ϱ}} - a} \cdot \mathord{\text{S.kappa}}\left(v\right)^{\mathord{\text{𝔰.ϱ}} - b}}{\mathord{\text{S.N}}} \cdot \Phi\left(v, \mathord{\text{S.frameProducts}}\left(\gamma, a, b\right)\right)
\end{gathered}
$$

**Lean declaration (line 375)**

```lean
@[simp] lemma realFrameGram_ratToInf : ∀ a b, realFrameGram (S.ratToInf γ v) a b =
  ↑(S.kappa v ^ (𝔰.ϱ - a) * S.kappa v ^ (𝔰.ϱ - b) /
  S.N) * Φ v (S.frameProducts γ a b)
```

## `det_submatrix_realFrameGram_ratToInf`

**Lemma**

For any parameter $n$, parameter of type $n \to \mathord{\text{\_}}$ $e$, assuming $n$ is a finite type, $\mathord{\text{realFrameGram}}\left(\mathord{\text{S.ratToInf}}\left(\gamma, v\right)\right).\mathord{\text{submatrix}}\left(e, e\right).\mathord{\text{det}}$ equals $\left(\prod_{a} \mathord{\text{delta}} \bmod \mathord{\text{S.frameScaleSq}}\left(v, e\left(a\right)\right)\right) \cdot \Phi\left(v, \mathord{\text{S.frameProducts}}\left(\gamma\right).\mathord{\text{submatrix}}\left(e, e\right).\mathord{\text{det}}\right)$.

$$
\begin{gathered}
\forall\, n,\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; e : n \to \mathord{\text{\_}}, \\
\mathord{\text{realFrameGram}}\left(\mathord{\text{S.ratToInf}}\left(\gamma, v\right)\right).\mathord{\text{submatrix}}\left(e, e\right).\mathord{\text{det}} = \left(\prod_{a} \mathord{\text{delta}} \bmod \mathord{\text{S.frameScaleSq}}\left(v, e\left(a\right)\right)\right) \cdot \Phi\left(v, \mathord{\text{S.frameProducts}}\left(\gamma\right).\mathord{\text{submatrix}}\left(e, e\right).\mathord{\text{det}}\right)
\end{gathered}
$$

**Lean declaration (line 379)**

```lean
lemma det_submatrix_realFrameGram_ratToInf {n} [Fintype n] (e : n → _) :
  ((realFrameGram (S.ratToInf γ v)).submatrix e e).det = (∏ a, delta% S.frameScaleSq v (e a)) * Φ v
  ((S.frameProducts γ).submatrix e e).det
```

## `unipCovolume_pos`

**Lemma**

$0$ is less than $\mathord{\text{S.unipCovolume}}$.

$$
0 < \mathord{\text{S.unipCovolume}}
$$

**Lean declaration (line 384)**

```lean
lemma unipCovolume_pos : 0 < S.unipCovolume
```

## `gIdele`

> The integer g = q₀q₁ as a unit of the finite adeles of E.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 387)**

```lean
def gIdele : (𝔸f E)ˣ := .map (algebraMap E _).1 (.mk0 S.g (by simp))
```

## `unipotentChar`

> For u in the finite adelic unitary group, the number ψ_f(−σ(u)/gϖ), where σ(u) sums the
> entries just above the diagonal in the frame block of u.

**Definition**

Given parameter of type $\mathord{\text{S.GFin}}$ $u$, define $\mathord{\text{unipotentChar}}\left(u\right)$ as $\mathord{\text{S.selfDualChar}}\left(\mathord{\text{S.gIdele}}^{-1} \cdot \mathord{\text{simpleRootSum}}\left(u\right)\right)$.

$$
\mathord{\text{unipotentChar}}\left(u\right) = \mathord{\text{S.selfDualChar}}\left(\mathord{\text{S.gIdele}}^{-1} \cdot \mathord{\text{simpleRootSum}}\left(u\right)\right)
$$

**Lean declaration (line 391)**

```lean
def unipotentChar (u : S.GFin) := S.selfDualChar (S.gIdele⁻¹ * simpleRootSum u)
```

## `Agrees`

> The element s of Gq agrees: integral u, u' ∈ 𝖴 with ū s = s ū' have the same value of
> `Filling.unipotentChar`.

**Definition of the proposition**

For any parameter $u$, $u'$, if $\mathord{\text{u.1}}$ belongs to $\mathord{\text{besselU}}$ and $\mathord{\text{u'.1}}$ belongs to $\mathord{\text{besselU}}$ and $\mathord{\text{S.reduction}}\left(u\right) \cdot s$ equals $s \cdot \mathord{\text{S.reduction}}\left(u'\right)$, then $\mathord{\text{S.unipotentChar}}\left(u\right)$ equals $\mathord{\text{S.unipotentChar}}\left(u'\right)$.

$$
\begin{gathered}
\forall\, u, u', \\
\mathord{\text{u.1}} \in \mathord{\text{besselU}}\;\Longrightarrow \\
\mathord{\text{u'.1}} \in \mathord{\text{besselU}}\;\Longrightarrow \\
\mathord{\text{S.reduction}}\left(u\right) \cdot s = s \cdot \mathord{\text{S.reduction}}\left(u'\right)\;\Longrightarrow \\
\mathord{\text{S.unipotentChar}}\left(u\right) = \mathord{\text{S.unipotentChar}}\left(u'\right)
\end{gathered}
$$

**Lean declaration (line 395)**

```lean
def Agrees := ∀ u u', u.1 ∈ besselU → u'.1 ∈ besselU → S.reduction u * s = s * S.reduction u' →
  S.unipotentChar u = S.unipotentChar u'
```

## `IsStable`

> A set T of rational elements is stable if u⁻¹γu' ∈ T for all γ ∈ T and all rational points
> u, u' of 𝖴.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 400)**

```lean
def IsStable := ∀ᵉ (u ∈ besselU) (u' ∈ besselU) (γ), u⁻¹ * γ * u' ∈ T ↔ γ ∈ T
```

## `termsOfLink`

> The set of rational elements γ of the unitary group with 𝗀(γ) ≠ 0 (`frameDisc`) and link
> equal to Λ.

**Definition**

Given parameter $\Lambda$, define $\mathord{\text{termsOfLink}}\left(\Lambda\right)$ as $\left\{ \gamma \;\middle|\; \mathord{\text{S.termDisc}}\left(\gamma\right) \ne 0 \land \mathord{\text{link}}\left(\gamma\right) = \Lambda \right\}$.

$$
\mathord{\text{termsOfLink}}\left(\Lambda\right) = \left\{ \gamma \;\middle|\; \mathord{\text{S.termDisc}}\left(\gamma\right) \ne 0 \land \mathord{\text{link}}\left(\gamma\right) = \Lambda \right\}
$$

**Lean declaration (line 404)**

```lean
def termsOfLink Λ := {γ | S.termDisc γ ≠ 0 ∧ link γ = Λ}
```

## Lean context

```lean
noncomputable section

open Finset Set NumberField MeasureTheory Matrix Real Fintype Fin Complex Classical Valued

variable (E : Type) [Field E] [CMType E] (𝔰 : Shape)

variable {E 𝔰} (S : Filling E 𝔰) (R : Type) [CommRing R]

namespace Filling

attribute [instance] fintypeChosen hasFiniteType_columnLevel

attribute [scoped simp] Nat.Prime.ne_zero N_prime levelPrime_prime

variable [σ : Side] (T : Set (S.G E)) (c : S.Classes) (s : S.GRes) (c' γ v a i j)
  (y : InfinitePlace E → 𝔰.G₁)

omit σ

attribute [local simp] zero_lt_iff forall_fin_succ' splitGram middleGram pow_mul' fieldEq
  discr_ne_zero
```
