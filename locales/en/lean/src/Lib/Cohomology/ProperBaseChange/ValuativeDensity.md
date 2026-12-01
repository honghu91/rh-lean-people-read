# Mathematical notes on `ValuativeDensity.lean`

Source file `src/Lib/Cohomology/ProperBaseChange/ValuativeDensity.lean`

Declarations identified: 69.
Declarations shown in the original Lean: 26.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of commutative and general algebra (textbook or folklore).
> 
> Known result: Tilting and untilting for products of perfectoid valuation rings over O_C. Only
> products of p-complete absolutely integrally closed valuation rings over O_C are treated here. Such
> a ring is recovered from the Witt vectors of its tilt, tilting is fully faithful, and maps from a
> perfect algebra to the tilt are maps from its untilt. Source: B. Bhatt, M. Morrow, P. Scholze,
> Integral p-adic Hodge theory, Publ. Math. IHES 128 (2018), Lemma 3.10; P. Scholze, Perfectoid
> spaces, Publ. Math. IHES 116 (2012), Theorem 5.2.
> 
> Part of: Proper base change; invariance under extension of algebraically closed fields (known
> result; see Lib.Cohomology.ProperBaseChange.ProperBaseChange).
> 
> Part of: Almost acyclicity of the structure sheaf for the v-topology (known result; see
> Lib.PadicComparison.Descent.AlmostAcyclic).
> 
> Part of: Faltings' toric towers and their Koszul complexes (known result; see
> Lib.PadicComparison.ToricTower.CrystallineLines).
> 
> Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
> result; see Lib.Cohomology.Etale.ContinuityAtlas).
> 
> This file: Proper functors and the Riemann-Zariski type space of places covering them. Homotopy
> quotient by one endomorphism: Wang sequence and criterion via gamma minus one. Maps from perfect b
> to the tilt equal maps from O_C tensor W(b). Perfect algebras, perfection, and the two-chart exact
> sequence forcing f|g or g|f. A_inf-structures on tilted algebras; tensor with W(b) has no p-torsion.
> Coefficients tensored with the maximal ideal of the tilt; the ideal is idempotent. Affine maps
> surjective on valuation-ring points are covers: descent along v-covers.

## `IsProperOver`

> Z is proper over D: coincidence of two points is cut out by an ideal, and for one a ∈ Z(T)
> each geometric point sending D into a valuation ring O comes from a through some T → O.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 42)**

```lean
structure IsProperOver (s : Z ⟶ reprBy D) where
  diagonal_closed C x y : ∃ I, ∀ C' f, @Z.map C C' f x = Z.map f y ↔ I ≤ ker f.hom
  valuative_cover : ∃ T a, ∀ {K} [Field K] [IsAlgClosed K] (O : ValuationSubring K) z,
    (∀ d, baseRingMap (B := of K) s z d ∈ O) → ∃ u, @Z.map T _ (u ≫ ofHom O.subtype) a = z
```

## `IsProperOver.ext_of_jointly_injective`

**Lemma**

For any parameter of type $\mathord{\text{IsProperOver}}\left(s\right)$ $h$, parameter $J$, parameter of type $J \to \mathord{\text{\_}}$ $K$, parameter of type $\forall\, j,\quad C \longrightarrow K\left(j\right)$ $\pi$, parameter $x$, $y$, assuming For any parameter $c$, if (For any parameter $j$, $\pi\left(j, c\right)$ equals $0$), then $c$ equals $0$ (denoted by $\mathord{\text{hπ}}$) and For any parameter $j$, $\mathord{\text{Z.map}}\left(\pi\left(j\right), x\right)$ equals $\mathord{\text{Z.map}}\left(\pi\left(j\right), y\right)$ (denoted by $e$), $x$ equals $y$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsProperOver}}\left(s\right),\; J,\; K : J \to \mathord{\text{\_}},\; \pi : \forall\, j,\quad C \longrightarrow K\left(j\right),\; \mathord{\text{hπ}} : \forall\, c,\quad \left(\forall\, j,\quad \pi\left(j, c\right) = 0\right) \Longrightarrow c = 0,\; x, y,\; e : \forall\, j,\quad \mathord{\text{Z.map}}\left(\pi\left(j\right), x\right) = \mathord{\text{Z.map}}\left(\pi\left(j\right), y\right), \\
x = y
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma IsProperOver.ext_of_jointly_injective (h : IsProperOver s) {J} {K : J → _} (π : ∀ j, C ⟶ K j)
  (hπ : ∀ c, (∀ j, π j c = 0) → c = 0) {x y} (e : ∀ j, Z.map (π j) x = Z.map (π j) y) : x = y
```

## `IsProperOver.injective_map_valuationSubring`

**Lemma**

For any parameter of type $\mathord{\text{IsProperOver}}\left(s\right)$ $h$, parameter of type $\mathord{\text{ValuationSubring}}\left(F\right)$ $U$, $\left(\mathord{\text{Z.map}}\left(\mathord{\text{ofHom}}\left(\mathord{\text{U.subtype}}\right), \mathord{\cdot}\right)\right).\mathord{\text{Injective}}$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsProperOver}}\left(s\right),\; U : \mathord{\text{ValuationSubring}}\left(F\right), \\
\left(\mathord{\text{Z.map}}\left(\mathord{\text{ofHom}}\left(\mathord{\text{U.subtype}}\right), \mathord{\cdot}\right)\right).\mathord{\text{Injective}}
\end{gathered}
$$

**Lean declaration (line 51)**

```lean
lemma IsProperOver.injective_map_valuationSubring (h : IsProperOver s) (U : ValuationSubring F) :
  (Z.map (ofHom U.subtype) ·).Injective
```

## `ResiduePlace`

> For α: D → P, a place: a prime q of P with a valuation ring O of the residue field κ(q) that
> contains the image of D.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 57)**

```lean
structure ResiduePlace where
  prime : PrimeSpectrum P
  valSubring : ValuationSubring prime.1.ResidueField
  base_mem d : ↑(α d) ∈ valSubring
```

## `prodValRing`

> For α: D → P, the product of the valuation rings O over all places (q, O) of
> `ResiduePlace`.

**Abbreviation**

define $\mathord{\text{prodValRing}}$ as $\mathord{\text{of}}\left(\forall\, j : \mathord{\text{ResiduePlace}}\left(\alpha\right),\quad \mathord{\text{j.valSubring}}\right)$.

$$
\mathord{\text{prodValRing}} = \mathord{\text{of}}\left(\forall\, j : \mathord{\text{ResiduePlace}}\left(\alpha\right),\quad \mathord{\text{j.valSubring}}\right)
$$

**Lean declaration (line 66)**

```lean
abbrev prodValRing := of (∀ j : ResiduePlace α, j.valSubring)
```

## `projRing`

> For a place j, the projection ring homomorphism from the product of all the valuation rings
> to the valuation ring of j.

**Abbreviation**

define $\mathord{\text{projRing}}$ as $\mathord{\text{ofHom}}\left(\mathord{\text{evalRingHom}}\,\ldots\right)$ with values of type $\mathord{\text{prodValRing}}\left(\alpha\right) \longrightarrow \mathord{\text{of}}\left(\mathord{\text{j.valSubring}}\right)$.

$$
\mathord{\text{projRing}} = \mathord{\text{ofHom}}\left(\mathord{\text{evalRingHom}}\,\ldots\right)
$$

**Lean declaration (line 72)**

```lean
abbrev projRing : prodValRing α ⟶ of j.valSubring := ofHom (evalRingHom ..)
```

## `PlaceField`

> For a place j=(q,O), the residue field κ(q) of the prime q of P.

**Abbreviation**

define $\mathord{\text{PlaceField}}$ as $\mathord{\text{j.prime.1.ResidueField}}$.

$$
\mathord{\text{PlaceField}} = \mathord{\text{j.prime.1.ResidueField}}
$$

**Lean declaration (line 75)**

```lean
abbrev PlaceField := j.prime.1.ResidueField
```

## `toFieldProd`

> The componentwise inclusion ∏ O → ∏ κ(q), both products over all places (q, O).

**Abbreviation**

define $\mathord{\text{toFieldProd}}$ as $\mathord{\text{ofHom}}\left(\mathord{\text{algebraMap}}\,\ldots\right)$ with values of type $\mathord{\text{prodValRing}}\left(\alpha\right) \longrightarrow \left\langle \forall\, j : \mathord{\text{ResiduePlace}}\left(\alpha\right),\quad \mathord{\text{j.PlaceField}} \right\rangle$.

$$
\mathord{\text{toFieldProd}} = \mathord{\text{ofHom}}\left(\mathord{\text{algebraMap}}\,\ldots\right)
$$

**Lean declaration (line 78)**

```lean
abbrev toFieldProd : prodValRing α ⟶ ⟨∀ j : ResiduePlace α, j.PlaceField⟩ := ofHom (algebraMap ..)
```

## `denominator`

> For t∈P and a place (q,O), the element of O equal to 1 if the image of t in κ(q) lies in O,
> and its inverse otherwise.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 82)**

```lean
def denominator : j.valSubring := if h :
  ↑t ∈ j.valSubring then 1 else ⟨_, (j.valSubring.2 _).resolve_left h⟩
```

## `numerator`

> For t∈P and a place (q,O), the element of O given by the image of t in κ(q) times the
> denominator b(t).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 87)**

```lean
def numerator : j.valSubring :=
  ⟨t * j.denominator t, by simp [denominator, apply_dite]; grind [zero_mem, one_mem]⟩
```

## `isCoprime_denominator_numerator`

**Lemma**

$\mathord{\text{IsCoprime}}\left(f\left(\mathord{\text{denominator}}\left(t\right)\right), f\left(\mathord{\text{numerator}}\left(t\right)\right)\right)$ holds.

$$
\mathord{\text{IsCoprime}}\left(f\left(\mathord{\text{denominator}}\left(t\right)\right), f\left(\mathord{\text{numerator}}\left(t\right)\right)\right)
$$

**Lean declaration (line 90)**

```lean
lemma isCoprime_denominator_numerator : IsCoprime (f (denominator t)) (f (numerator t))
```

## `fractionGraph`

> For f: ∏O_j → C, the subring of (t, c) in P × C with a = bt in ∏κ_j and f(a) = f(b)c for
> some a, b in ∏O_j, f(b) a unit.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 95)**

```lean
def fractionGraph := letI := f.hom.toAlgebra
  ((⊥ : Subalgebra (prodValRing α) _).saturation (_ ⊓ (IsUnit.submonoid C).comap (snd ..))
              inf_le_left).toSubring.comap
    ((algebraMap P (∀ j : ResiduePlace α, j.PlaceField)).prodMap (.id C))
```

## `ValuativeLift`

> For Z proper over D, P absolutely flat with algebraically closed residue fields and ξ ∈
> Z(P): a point z of Z over the product of the valuation rings of all places, agreeing with ξ
> in the residue fields of P.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 103)**

```lean
structure ValuativeLift (ξ : Z P) where
  point : Z (prodValRing (baseRingMap s ξ))
  map_point_eq : Z.map toFieldProd point = Z.map (ofHom (algebraMap ..)) ξ
  isProperOver : IsProperOver s
  absolutely_flat (a : P) : ∃ y, y * a * a = a
  isAlgClosed_residueField (q : Ideal P) [q.IsPrime] : IsAlgClosed q.ResidueField
```

## `mem_fractionGraph`

**Lemma**

For any parameter $c$, $\left(t, c\right)$ belongs to $\mathord{\text{fractionGraph}}\left(f\right)$ if and only if $f\left(\mathord{\text{numerator}}\left(t\right)\right)$ equals $f\left(\mathord{\text{denominator}}\left(t\right)\right) \cdot c$.

$$
\begin{gathered}
\forall\, c, \\
\left(t, c\right) \in \mathord{\text{fractionGraph}}\left(f\right) \iff f\left(\mathord{\text{numerator}}\left(t\right)\right) = f\left(\mathord{\text{denominator}}\left(t\right)\right) \cdot c
\end{gathered}
$$

**Lean declaration (line 112)**

```lean
lemma mem_fractionGraph {c} : (t, c) ∈ fractionGraph f ↔ f (numerator t) = f (denominator t) * c
```

## `placeSpace`

> The space of places of z ∈ Z(∏O_j): maps f: ∏O_j → C, identified when they give the same point
> f(z) and the same values (f a(t) : f b(t)), t ∈ P.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 120)**

```lean
def placeSpace : PointFunctor := by use fun C ↦ ULift (Quotient ⟨fun f g : _ ⟶ C ↦ Z.map f z.1 =
  Z.map g z.1 ∧ ∀ t, f (numerator t) * g (denominator t) = g (numerator t) * f (denominator
  t), by constructor <;> intros <;> grind [!isCoprime_denominator_numerator, IsCoprime]⟩), fun k ↦
  ↾(⟨·.1.map' (· ≫ k) (by simp_all [← map_mul])⟩) <;> (repeat intro) <;> ext ⟨⟨⟩⟩ <;> rfl
```

## `placeSpaceMap`

> For z ∈ Z(∏O_j), the map from the place space W to Z sending the class of f: ∏O_j → C to
> f(z) ∈ Z(C).

This declaration is shown in the original Lean. Unsupported term ↾.

**Lean declaration (line 127)**

```lean
def placeSpaceMap : placeSpace z ⟶ Z := ⟨fun _ ↦ ↾(·.1.lift _ fun _ _ ↦ And.left), by
  intros; ext ⟨⟨⟩⟩; apply Z.map_comp_apply⟩
```

## `exists_factor_residueField`

**Lemma**

For any parameter of type $P \longrightarrow \mathord{\text{of}}\left(F\right)$ $g$, There exists parameter $\mathord{\text{ᵉ}}$, parameter of type $\mathord{\text{PrimeSpectrum}}\left(P\right)$ $q$, parameter $l$ such that $\mathord{\text{ofHom}}\left(\mathord{\text{algebraMap}}\left(P, \mathord{\text{q.1.ResidueField}}\right)\right) \gg l$ equals $g$.

$$
\begin{gathered}
\forall\, g : P \longrightarrow \mathord{\text{of}}\left(F\right), \\
\exists\, \mathord{\text{ᵉ}},\;q : \mathord{\text{PrimeSpectrum}}\left(P\right),\;l,\quad \mathord{\text{ofHom}}\left(\mathord{\text{algebraMap}}\left(P, \mathord{\text{q.1.ResidueField}}\right)\right) \gg l = g
\end{gathered}
$$

**Lean declaration (line 132)**

```lean
lemma exists_factor_residueField (g : P ⟶ of F) : ∃ᵉ (q : PrimeSpectrum P) (l),
  ofHom (algebraMap P q.1.ResidueField) ≫ l = g
```

## `placeGraph`

> The graph of a place x in `ResiduePlace.placeSpace` over C: the subring of pairs (t, c) in P × C
> with f(a_t) = f(b_t)·c for any map f representing x.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 138)**

```lean
def placeGraph := x.1.lift fractionGraph (by rintro _ _ ⟨⟩; grind +extAll [mem_fractionGraph,
  isCoprime_denominator_numerator, IsCoprime])
```

## `placeGraph_map`

**Lemma**

For any parameter of type $C \longrightarrow C'$ $k$, parameter $c$, For any parameter $x$, if $\left(t, c\right)$ belongs to $\mathord{\text{placeGraph}}\left(x\right)$, then $\left(t, k\left(c\right)\right)$ belongs to $\mathord{\text{placeGraph}}\left(\mathord{\text{placeSpace}}\left(z\right).\mathord{\text{map}}\left(k, x\right)\right)$.

$$
\begin{gathered}
\forall\, k : C \longrightarrow C',\; c, \\
\forall\, x, \\
\left(t, c\right) \in \mathord{\text{placeGraph}}\left(x\right)\;\Longrightarrow \\
\left(t, k\left(c\right)\right) \in \mathord{\text{placeGraph}}\left(\mathord{\text{placeSpace}}\left(z\right).\mathord{\text{map}}\left(k, x\right)\right)
\end{gathered}
$$

**Lean declaration (line 141)**

```lean
lemma placeGraph_map {k : C ⟶ C'} {c} : ∀ {x}, (t, c) ∈ placeGraph x → (t, k c) ∈ placeGraph
  ((placeSpace z).map k x)
```

## `killingPlaces`

> For an ideal I of P, the subfunctor of the space of places W of points that give every t ∈ I
> the value 0.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 148)**

```lean
def killingPlaces (I : Ideal P) : Subfunctor (placeSpace z) :=
  ⟨fun _ ↦ {x | ∀ t ∈ I, (t, 0) ∈ placeGraph x}, fun _ _ ↦ (by simpa using placeGraph_map <| · · ·)⟩
```

## `finiteSubring`

> For a maximal ideal q of P and a place y killing q, the subring of κ(q) = P/q formed by the
> images of the t ∈ P finite at y.

**Definition**

Given parameter of type $\mathord{\text{killingPlaces}}\left(z, q, C\right)$ $y$, define $\mathord{\text{finiteSubring}}\left(y\right)$ as $\mathord{\text{domRestrict}}\left(\mathord{\text{.comp}}\left(\mathord{\text{algebraMap}}\left(P, \mathord{\text{q.ResidueField}}\right), \mathord{\text{fst}}\,\ldots\right), \mathord{\text{placeGraph}}\left(\mathord{\text{y.1}}\right)\right).\mathord{\text{range}}$.

$$
\mathord{\text{finiteSubring}}\left(y\right) = \mathord{\text{domRestrict}}\left(\mathord{\text{.comp}}\left(\mathord{\text{algebraMap}}\left(P, \mathord{\text{q.ResidueField}}\right), \mathord{\text{fst}}\,\ldots\right), \mathord{\text{placeGraph}}\left(\mathord{\text{y.1}}\right)\right).\mathord{\text{range}}
$$

**Lean declaration (line 153)**

```lean
def finiteSubring (y : killingPlaces z q C) :=
  (domRestrict (.comp (algebraMap P q.ResidueField) (fst ..)) (placeGraph y.1)).range
```

## `placesFiniteOn`

> For an ideal J of D and a subring B of κ(q), the subfunctor of places vanishing on q that
> are finite on B and whose structure map from D kills J.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 158)**

```lean
def placesFiniteOn := zeroPoints ((killingPlaces ..).ι ≫ placeSpaceMap z ≫ s) J ⊓ ⟨fun _ ↦
  {y | B ≤ finiteSubring z y}, fun k _ h _ i ↦ (h i).imp' (⟨_, placeGraph_map ·.2⟩) (by simp)⟩
```

## `placeGraph_unique`

**Lemma**

For any parameter $c$, $d$, if $\left(t, c\right)$ belongs to $\mathord{\text{placeGraph}}\left(x\right)$ and $\left(t, d\right)$ belongs to $\mathord{\text{placeGraph}}\left(x\right)$, then $c$ equals $d$.

$$
\begin{gathered}
\forall\, c, d, \\
\left(t, c\right) \in \mathord{\text{placeGraph}}\left(x\right)\;\Longrightarrow \\
\left(t, d\right) \in \mathord{\text{placeGraph}}\left(x\right)\;\Longrightarrow \\
c = d
\end{gathered}
$$

**Lean declaration (line 163)**

```lean
lemma placeGraph_unique {c d} : (t, c) ∈ placeGraph x → (t, d) ∈ placeGraph x → c = d
```

## `isRelAffine_killingPlaces`

**Lemma**

For any parameter $I$, $\mathord{\text{IsRelAffine}}\left(\mathord{\text{killingPlaces}}\left(z, I\right).\iota\right)$ holds.

$$
\begin{gathered}
\forall\, I, \\
\mathord{\text{IsRelAffine}}\left(\mathord{\text{killingPlaces}}\left(z, I\right).\iota\right)
\end{gathered}
$$

**Lean declaration (line 167)**

```lean
lemma isRelAffine_killingPlaces I : IsRelAffine (killingPlaces z I).ι
```

## `mem_finiteSubring_iff`

This declaration is shown in the original Lean. Unsupported term ⟦.

**Lean declaration (line 171)**

```lean
lemma mem_finiteSubring_iff {f} h : ↑t ∈ finiteSubring z (⟨⟨⟦f⟧⟩, h⟩ : killingPlaces z q C) ↔ IsUnit
  (f (denominator t)) := ⟨fun ⟨⟨⟨u, c⟩, v⟩, _⟩ ↦ (isCoprime_denominator_numerator ..).isUnit_of_dvd
  ⟨_, mem_fractionGraph.1 (by simpa using! add_mem v (h (t - u) (by simp_all
  [← algebraMap_residueField_eq_zero])))⟩, (·.dvd.rec fun _ ↦ (⟨⟨_, mem_fractionGraph.2 ·⟩, rfl⟩))⟩
```

## `mem_fractionGraph_projRing`

**Lemma**

For any parameter of type $\mathord{\text{\_}} \longrightarrow C$ $\varphi$, parameter of type $P$ $t$, parameter $h$, $\left(t, \varphi\left(\left\langle t, h \right\rangle\right)\right)$ belongs to $\mathord{\text{fractionGraph}}\left(\mathord{\text{j.projRing}} \gg \varphi\right)$.

$$
\begin{gathered}
\forall\, \varphi : \mathord{\text{\_}} \longrightarrow C,\; t : P,\; h, \\
\left(t, \varphi\left(\left\langle t, h \right\rangle\right)\right) \in \mathord{\text{fractionGraph}}\left(\mathord{\text{j.projRing}} \gg \varphi\right)
\end{gathered}
$$

**Lean declaration (line 176)**

```lean
lemma mem_fractionGraph_projRing {φ : _ ⟶ C} (t : P) h : (t, φ ⟨t, h⟩) ∈ fractionGraph
  (j.projRing ≫ φ)
```

## `projRing_mem_killingPlaces`

This declaration is shown in the original Lean. Unsupported term ⟦.

**Lean declaration (line 179)**

```lean
lemma projRing_mem_killingPlaces j φ : ⟨⟦projRing j ≫ φ⟧⟩ ∈ killingPlaces z j.prime.1 C := fun _ _ ↦
  mem_fractionGraph.2 (by simp_all [numerator, ← algebraMap_residueField_eq_zero,
  ← ZeroMemClass.zero_def])
```

## `isRelAffine_placesFiniteOn`

**Lemma**

$\mathord{\text{IsRelAffine}}\left(\mathord{\text{placesFiniteOn}}\left(z, J, B\right).\iota\right)$ holds.

$$
\mathord{\text{IsRelAffine}}\left(\mathord{\text{placesFiniteOn}}\left(z, J, B\right).\iota\right)
$$

**Lean declaration (line 183)**

```lean
lemma isRelAffine_placesFiniteOn : IsRelAffine (placesFiniteOn z J B).ι
```

## `baseRingMap_mem_placeGraph`

**Lemma**

For any parameter $d$, $\left(\mathord{\text{baseRingMap}}\left(s, \xi, d\right), \mathord{\text{baseRingMap}}\left(\mathord{\text{placeSpaceMap}}\left(z\right) \gg s, x, d\right)\right)$ belongs to $\mathord{\text{placeGraph}}\left(x\right)$.

$$
\begin{gathered}
\forall\, d, \\
\left(\mathord{\text{baseRingMap}}\left(s, \xi, d\right), \mathord{\text{baseRingMap}}\left(\mathord{\text{placeSpaceMap}}\left(z\right) \gg s, x, d\right)\right) \in \mathord{\text{placeGraph}}\left(x\right)
\end{gathered}
$$

**Lean declaration (line 189)**

```lean
lemma baseRingMap_mem_placeGraph d : (baseRingMap s ξ d, baseRingMap (placeSpaceMap z ≫ s) x d) ∈
  placeGraph x
```

## `exists_place_of_isLocalRing`

> Let Z be proper over D, z ∈ Z(∏O_j) agree with ξ ∈ Z(P) over ∏ κ(q), R a local ring. Each
> x ∈ W(R) has a place (q, O') and a local map O' → R with x the class of ∏O_j → O ⊂ O' → R for every
> place (q, O), O ⊂ O'.

This declaration is shown in the original Lean. Unsupported term ⟦.

**Lean declaration (line 196)**

```lean
lemma exists_place_of_isLocalRing : ∀ x : placeSpace z _,
  ∃ (j : ResiduePlace (baseRingMap s ξ)) (φ : j.valSubring →+* R), IsLocalHom φ ∧ ∀ O k i, x =
  ⟨⟦projRing ⟨j.prime, O, k⟩ ≫ ofHom (φ.comp (O.inclusion _ i))⟧⟩ := by
  rintro ⟨⟨f⟩⟩; have := z.isAlgClosed_residueField
  obtain ⟨_, _, _, _, _, U, _, I⟩ :=
    IsTest.exists_valuationSubring_atPrime .pi (comap f.hom (maximalIdeal _))
  obtain ⟨ψ, ⟨⟩⟩ : ∃ ψ, ofHom _ ≫ ψ = f := ⟨_, hom_ext (I.lift_comp (by simp))⟩
  have ⟨G, e⟩ : _ ≫ ofHom U.subtype ∈ range (toFieldProd ≫ ·) :=
    ⟨_, hom_ext (IsLocalization.map_comp
    (M := .pi univ (nonZeroDivisors ·.valSubring)) fun _ _ ↦ I.nonZeroDivisors_le_comap
    _ _ (by simp_all [↓funext_iff, Submonoid.mem_pi, mem_nonZeroDivisors_iff]))⟩
  have ⟨q, l, o⟩ := exists_factor_residueField (ofHom (algebraMap P _) ≫ G)
  use ⟨q, U.comap l.hom, fun d ↦ congr($o _ ∈ U).trans congr($e (⟨_, ·.base_mem d⟩) ∈ _) ▸ by simp⟩,
    ψ.hom.comp (l.hom.restrict _ U (by simp)), ⟨fun _ ↦ not_imp_not.1 fun _ ↦
    I.map_eq_maximalIdeal.ge.trans (comap ψ.hom (maximalIdeal R)).map_comap_le (by simp_all
    [Submonoid.isUnit_iff_and])⟩, fun O k i ↦ congr((placeSpace z).map ψ ⟨$(Quot.sound (b :=
    _ ≫ ofHom (restrict _ O U i)) ⟨z.isProperOver.injective_map_valuationSubring _ (by
    have := congr(Z.map G $z.map_point_eq =
      Z.map (ofHom (evalRingHom PlaceField ⟨q, O, k⟩) ≫ l) $z.map_point_eq)
    simp_rw [← Z.map_comp_apply, e, ← o] at *
    tauto), fun t ↦ Subtype.ext (congr($(congr($e _).symm.trans ((map_mul G.hom ..).trans
    congr($o.symm t * $e _))) * _ = $(map_mul l.hom ..) * _).mpr (mul_right_comm ..))⟩)⟩)
```

## `isProperOver_placeSpace`

**Lemma**

$\mathord{\text{IsProperOver}}\left(\mathord{\text{placeSpaceMap}}\left(z\right) \gg s\right)$ holds.

$$
\mathord{\text{IsProperOver}}\left(\mathord{\text{placeSpaceMap}}\left(z\right) \gg s\right)
$$

**Lean declaration (line 219)**

```lean
lemma isProperOver_placeSpace : IsProperOver (placeSpaceMap z ≫ s)
```

## `finiteSubring_total_and_exists_place`

This declaration is shown in the original Lean. Unsupported term ⟦.

**Lean declaration (line 231)**

```lean
lemma finiteSubring_total_and_exists_place {x : placeSpace z ⟨R⟩} m :
  (∀ t, t ∈ finiteSubring z ⟨x, m⟩ ∨ t⁻¹ ∈ finiteSubring z ⟨x, m⟩) ∧ ∀ O h,
  O.1 ≤ finiteSubring z ⟨x, m⟩ → ∃ φ, x = ⟨⟦projRing ⟨⟨q, M.isPrime⟩, O, h⟩ ≫ φ⟧⟩ := by
  obtain ⟨⟨⟨_, p⟩, V, k⟩, φ, n, e⟩ := exists_place_of_isLocalRing x; cases e _ k le_rfl
  cases M.eq_of_le p.1 fun t i ↦ (z.absolutely_flat t).elim fun y _ ↦ (@p.2 (1 - y * t) t (by simp
               [sub_mul, *])).resolve_left (one_ne_zero <| placeGraph_unique (one_mem _) <| by
    simpa using add_mem (m _ (q.smul_mem y i)) <| projRing_mem_killingPlaces _ _ _ ·)
  refine (Subring.ext ?_ : finiteSubring .. = V.1) ▸ ⟨V.2, by tauto⟩
  simp [q.algebraMap_residueField_surjective.forall, mem_finiteSubring_iff, denominator]; intro
  split <;> simp_all [Submonoid.isUnit_iff_and]; erw [inv_inv]; tauto
```

## `TimesBNat`

> For a category C, the product category C × Bℕ, where Bℕ is the one-object category whose
> endomorphism monoid is the additive natural numbers.

**Abbreviation**

define $\mathord{\text{TimesBNat}}$ as $C \times \mathord{\text{SingleObj}}\left(\mathord{\text{Multiplicative}}\left(\mathbb{N}\right)\right)$.

$$
\mathord{\text{TimesBNat}} = C \times \mathord{\text{SingleObj}}\left(\mathord{\text{Multiplicative}}\left(\mathbb{N}\right)\right)
$$

**Lean declaration (line 253)**

```lean
abbrev TimesBNat := C × SingleObj (Multiplicative ℕ)
```

## `TimesBNat.fst`

> The projection functor from the product category C × Bℕ to its first factor C.

**Abbreviation**

define $\mathord{\text{TimesBNat.fst}}$ as $\mathord{\text{.mk}}\left(\left(\mathord{\cdot}.1\right), \left(\mathord{\cdot}.1\right)\right)$ with values of type $\mathord{\text{TimesBNat}}\left(C\right) \mathbin{\text{⥤}} C$.

$$
\mathord{\text{TimesBNat.fst}} = \mathord{\text{.mk}}\left(\left(\mathord{\cdot}.1\right), \left(\mathord{\cdot}.1\right)\right)
$$

**Lean declaration (line 256)**

```lean
abbrev TimesBNat.fst : TimesBNat C ⥤ C := .mk (·.1) (·.1)
```

## `TimesBNat.incl`

> The functor C → C × Bℕ sending an object A to (A, ∗) and a morphism f to (f, identity).

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 259)**

```lean
abbrev TimesBNat.incl : C ⥤ TimesBNat C := .mk (·, ⟨⟩) (·, 𝟙 _)
```

## `TimesBNat.natWithShift`

> The functor on C × Bℕ represented in the factor Bℕ: the set ℕ, constant on C, with the
> generator acting by the shift.

**Abbreviation**

define $\mathord{\text{TimesBNat.natWithShift}}$ as $\mathord{\text{.mk}}\left(\left(\mathord{\cdot}.2\right), \left(\mathord{\cdot}.2\right)\right) \mathbin{\text{⋙}} \mathord{\text{uliftCoyoneda}}\left(\left\langle \left\langle  \right\rangle \right\rangle\right)$ with values of type $\mathord{\text{TimesBNat}}\left(C\right) \mathbin{\text{⥤}} \mathord{\text{Type}}\left(1\right)$.

$$
\mathord{\text{TimesBNat.natWithShift}} = \mathord{\text{.mk}}\left(\left(\mathord{\cdot}.2\right), \left(\mathord{\cdot}.2\right)\right) \mathbin{\text{⋙}} \mathord{\text{uliftCoyoneda}}\left(\left\langle \left\langle  \right\rangle \right\rangle\right)
$$

**Lean declaration (line 267)**

```lean
abbrev TimesBNat.natWithShift : TimesBNat C ⥤ Type 1 := .mk (·.2) (·.2) ⋙ uliftCoyoneda ⟨⟨⟩⟩
```

## `TimesBNat.shiftEnd`

> For a set-valued functor Y on C × Bℕ and a natural number k, the endomorphism of the
> restriction of Y to C given at A by Y(id_A, k).

**Definition**

define $\mathord{\text{TimesBNat.shiftEnd}}$ as $\mathord{\text{toMonoidHomEquiv.2}}\left(\mathord{\text{Y.curryObj.flip.mapEnd}}\left(\mathord{\text{\_}}\right).\mathord{\text{comp}}\left(\mathord{\text{SingleObj.toEnd}}\left(\mathord{\text{\_}}\right).\mathord{\text{toMonoidHom}}\right)\right)$ with values of type $\mathord{\text{AddChar}}\left(\mathbb{N}, \mathord{\text{End}}\left(\mathord{\text{incl}}\left(C\right) \mathbin{\text{⋙}} Y\right)\right)$.

$$
\mathord{\text{TimesBNat.shiftEnd}} = \mathord{\text{toMonoidHomEquiv.2}}\left(\mathord{\text{Y.curryObj.flip.mapEnd}}\left(\mathord{\text{\_}}\right).\mathord{\text{comp}}\left(\mathord{\text{SingleObj.toEnd}}\left(\mathord{\text{\_}}\right).\mathord{\text{toMonoidHom}}\right)\right)
$$

**Lean declaration (line 271)**

```lean
def TimesBNat.shiftEnd : AddChar ℕ (End (incl C ⋙ Y)) :=
  toMonoidHomEquiv.2 ((Y.curryObj.flip.mapEnd _).comp (SingleObj.toEnd _).toMonoidHom)
```

## `IsLine`

> the cohomology of U is that of the homotopy quotient Y

**Abbreviation**

Given parameter of type $Y \longrightarrow \mathord{\text{TimesBNat.fst}}\left(C\right) \mathbin{\text{⋙}} U$ $a$, define $\mathord{\text{IsLine}}\left(a\right)$ as $\mathord{\text{IsBijective}}\left(\mathord{\text{.restrict}}\left(\mathord{\text{\_}}, F\right), \mathord{\text{freeAbMap}}\left(a\right)\right)$.

$$
\mathord{\text{IsLine}}\left(a\right) = \mathord{\text{IsBijective}}\left(\mathord{\text{.restrict}}\left(\mathord{\text{\_}}, F\right), \mathord{\text{freeAbMap}}\left(a\right)\right)
$$

**Lean declaration (line 276)**

```lean
abbrev IsLine (a : Y ⟶ TimesBNat.fst C ⋙ U) := IsBijective (.restrict _ F) (freeAbMap a)
```

## `TimesBNat.isBijective_induced`

> For a set-valued functor X on C, the projection X(A) × ℕ → X(A) induces bijections from
> Hⁿ(X, F) to the cohomology of X × ℕ on C × Bℕ, ℕ acting by translation, with coefficients F
> pulled back.

**Lemma**

For any parameter $X$, $\mathord{\text{IsLine}}\left(F, \mathord{\text{SemiCartesianMonoidalCategory.fst}}\left(\mathord{\text{fst}}\left(C\right) \mathbin{\text{⋙}} X, \mathord{\text{natWithShift}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, X, \\
\mathord{\text{IsLine}}\left(F, \mathord{\text{SemiCartesianMonoidalCategory.fst}}\left(\mathord{\text{fst}}\left(C\right) \mathbin{\text{⋙}} X, \mathord{\text{natWithShift}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 281)**

```lean
lemma TimesBNat.isBijective_induced {X} : IsLine F (SemiCartesianMonoidalCategory.fst (fst C ⋙ X)
  natWithShift)
```

## `TimesBNat.shortExact_induced`

> Known result: Faltings' toric towers and their Koszul complexes.

This declaration is shown in the original Lean. Expected ), found ▷.

**Lean declaration (line 286)**

```lean
lemma TimesBNat.shortExact_induced : ∃ w, ShortExact ⟨Sub.sub (freeAb.map
  ((fst C).whiskerLeft (shiftEnd Y 1).asHom ▷ natWithShift))
    (freeAb.map (_ ◁ {app _ := ↾.map .succ})),
  freeAb.map ⟨fun _ ↦ ↾fun x ↦ (shiftEnd Y x.2.1).asHom.app _ x.1, fun _ _ f ↦ by
    ext; exact congr($((Y.map_commSq ⟨by simp; rfl⟩).w) _)⟩, w⟩ := by
  refine have h A : ShortExact ⟨ofHom (map (Prod.map ((shiftEnd Y 1).asHom.app A) id) - map
    (Prod.map id
    (ULift.map .succ))), ofHom (map fun (x, ⟨k⟩) ↦ (shiftEnd Y k).asHom.app A x), ?_⟩ :=
      Splitting.shortExact ⟨ofHom (lift fun x ↦ x.2.1.rec 0 (fun k h x ↦
      h ((shiftEnd Y 1).asHom.app A x) - of (x, ⟨k⟩)) x.1), ofHom (map (·, ⟨0⟩)), ?_, by
        ext; simp, ?_⟩
    shortExact_of_app (h ·.1 |>.ab_injective_f) (exact_of_shortComplex_exact <|
      h ·.1 |>.1) (h ·.1 |>.ab_surjective_g) <;> ext ⟨x, ⟨k⟩⟩ <;> revert x <;> induction k <;>
    simp_all [map_add_eq_mul, sub_add, sub_eq_iff_comm]
```

## `KoszulExact`

> The map i is injective, every fixed point of g lies in its image, and z ↦ g(z) − z is onto.

**Definition of the proposition**

For any parameter $A$, $B$, parameter of type $A \to B$ $i$, parameter $g$, assuming an instance of $\mathord{\text{Sub}}\left(B\right)$ is available, $\mathord{\text{Injective}}\left(i\right)$ holds and ($\mathord{\text{fixedPoints}}\left(g\right)$ is contained in $\mathord{\text{.range}}\left(i\right)$ and $\mathord{\text{Surjective}}\left(g - \mathord{\text{id}}\right)$ holds).

$$
\begin{gathered}
\forall\, A, B,\; \left[\mathord{\text{Sub}}\left(B\right)\right],\; i : A \to B,\; g, \\
\mathord{\text{Injective}}\left(i\right) \land \mathord{\text{fixedPoints}}\left(g\right) \subseteq \mathord{\text{.range}}\left(i\right) \land \mathord{\text{Surjective}}\left(g - \mathord{\text{id}}\right)
\end{gathered}
$$

**Lean declaration (line 302)**

```lean
abbrev KoszulExact {A B} [Sub B] (i : A → B) g :=
  Injective i ∧ fixedPoints g ⊆ .range i ∧ Surjective (g - id)
```

## `IsLine.of_acyclic`

> Let Y restricted to C be Hom(E, ψ−), with q: Y → h_A induced by i: ψA → E and the generator
> of ℕ acting by g. If restriction along ψ preserves H(h_E, F') and F'(i), F'(g) satisfy
> `KoszulExact`, then q^* is bijective for F'∘ψ.

This declaration is shown in the original Lean. Unsupported symbol ≅.

**Lean declaration (line 308)**

```lean
lemma IsLine.of_acyclic {Y ψ A E} {q : Y ⟶ TimesBNat.fst C ⋙ reprBy A} (e : ψ ⋙ reprBy E ≅ incl C ⋙
  Y) (a : IsAcyclicAt ψ F' E) i g (hi : ∀ D f, ψ.map (q _ (e.1 D f)).1 = i ≫ f.1) (hg : CommSq
  (ψ.whiskerLeft (reprMap g)) e.1 e.1 (shiftEnd Y 1).asHom)
    (h : KoszulExact (F'.map i) (F'.map g)) :
  IsLine (ψ ⋙ F') q := let r := homOfValue (.restrict (_ ⋙ ψ) F') (SemiCartesianMonoidalCategory.fst
    _ natWithShift ≫ (TimesBNat.fst C).whiskerLeft e.2)
  have ⟨(b : Bijective r), o⟩ := isBijective_reprBy_iff.1 ((a.precomp_of_bijective _ rfl (e.app ·
    |>.toEquiv.symm.bijective)).trans isBijective_induced)
  let S := mk _ _ (shortExact_induced Y).1
  have E z : S.f ≫ r z = r (F'.map g z - z) :=
    hom_ext fun D x ↦ by erw [map_sub (r z D).1, homOfValue_app,
    homOfValue_app, homOfValue_app, congr($(hg.vert_inv.w) _ x.1), map_sub, F'.map_comp_apply]; rfl
  have t y : S.g ≫ homOfValue (.restrict _ (_ ⋙ _)) q y = r (F'.map i y) := hom_ext fun D x ↦ by
    erw [homOfValue_app (c := .restrict ..) q y D, q.naturality_apply, homOfValue_app,
      ← F'.map_comp_apply, ← hi, e.inv_hom_id_app_apply]; aesop
  isBijective_reprBy_iff.2 ⟨⟨fun _ _ k ↦ h.1 (b.1 (t _ ▸ k ▸ t _)), (S.g ≫ · |> b.2 |>.elim fun z
    k ↦ (@h.2.1 z (sub_eq_zero.1 (b.1 (by simp [← E, k])))).imp fun _ _ ↦ (shortExact_induced
    Y).2.3.1 _ _ (by aesop))⟩, (o · |> @Injective.subsingleton _ _ _ ((contravariant
    (shortExact_induced Y).2 _).f_injective_of_g_surjective fun m _ ↦ m.casesOn ((((mk₀_bijective
    ..).2.comp b.2).comp h.2.2).forall.2 (⟨_, E · ▸ mk₀_comp_mk₀ ..⟩)) (⟨0, o · |>.1 _ ·⟩)))⟩
```

## `homTiltIso`

> For a perfect O^♭-algebra b, the natural isomorphism Hom(b, S^♭) ≅ Hom(O_C ⊗_{A_inf} W(b),
> S) of functors on p-adic tests S, sending f to θ∘W(f).

This declaration is shown in the original Lean. Unsupported symbol ≅.

**Lean declaration (line 338)**

```lean
def homTiltIso {b : CommAlg _} [PerfectRing b p] : tilt ⋙ reprBy b ≅ algFunctor ⋙ reprBy
  ((wittFunctor ⋙ algBaseChange _) b) := isoOfAppBijective (whiskerLeft _ (pointMap (Y :=
  _ ⋙ algBaseChange _ ⋙ reprBy _) ⟨𝟙 _⟩) ≫ whiskerRight thetaIso.1 (reprBy _)) fun c ↦ by
  erw [← (Equiv.ulift.trans (algBaseChangeAdj.homEquiv ..)).comp_bijective,
    bijective_iff_existsUnique]
  rintro ⟨g : WittVector p b →+* c.ProdRing, k⟩
  let φ := constantCoeff.liftOfRightInverse (teichmuller p) .refl
    ⟨.comp (Ideal.Quotient.mk (.span {↑p})) g, by simp [cast_eq_zero, witt_reduction_spec OFlat]⟩
  have := @of_ringHom_of_ne_zero _ _ _ _ _ φ.domain_nontrivial b.3.2 p out _
  let ψ := Perfection.lift p b _ φ
  use ⟨ofHom ⟨ψ, (ψ.comp _).congr_fun (hom_ext p fun x ↦ by
    erw [← coeff_tiltMap _ (teichmuller p x).mk_fontaineTheta, ← k, map_teichmuller]
    rfl)⟩⟩, ext_apply (RingHom.congr_fun (witt_hom_ext (g := g) fun _ ↦ by
    erw [c.thetaIso_hom_one_tmul, map_teichmuller, fontaineTheta_teichmuller]
    exact teichmuller_spec fun _ ↦ ⟨_, rfl, by simp [← map_pow]⟩)), fun ⟨_⟩ h ↦ congr(⟨$(ext_apply
    (RingHom.congr_fun (hom_ext p fun x ↦ (@mk_fontaineTheta c.ProdRing ..).symm.trans
    (c.thetaIso_hom_one_tmul _ ▸ congr(⟦$h.1 (teichmuller p x)⟧)))))⟩)
```

## `Instance 1`

> Known result: Tilting and untilting for products of perfectoid valuation rings over O_C.

**Typeclass instance**

provide an instance of $\mathord{\text{tilt.Full}}$.

$$
\mathord{\text{tilt.Full}}
$$

**Lean declaration (line 357)**

```lean
instance : tilt.Full
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{algFunctor.Faithful}}$.

$$
\mathord{\text{algFunctor.Faithful}}
$$

**Lean declaration (line 360)**

```lean
instance : algFunctor.Faithful
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{tilt.Faithful}}$.

$$
\mathord{\text{tilt.Faithful}}
$$

**Lean declaration (line 362)**

```lean
instance : tilt.Faithful
```

## `PerfectAlg`

> The full subcategory of commutative S-algebras on which x ↦ x^p is bijective.

**Abbreviation**

Given an instance of $\mathord{\text{ThePrime}}\left(p\right)$ is available, define $\mathord{\text{PerfectAlg}}$ as $\mathord{@}\mathord{\text{ObjectProperty.FullSubcategory}}\left(\mathord{\text{CommAlg}}\left(S\right), \mathord{\text{\_}}, \left(\mathord{\text{PerfectRing}}\left(\mathord{\cdot}, p\right)\right)\right)$.

$$
\mathord{\text{PerfectAlg}} = \mathord{@}\mathord{\text{ObjectProperty.FullSubcategory}}\left(\mathord{\text{CommAlg}}\left(S\right), \mathord{\text{\_}}, \left(\mathord{\text{PerfectRing}}\left(\mathord{\cdot}, p\right)\right)\right)
$$

**Lean declaration (line 376)**

```lean
abbrev PerfectAlg [ThePrime p] := @ObjectProperty.FullSubcategory (CommAlg S) _ (PerfectRing · p)
```

## `Instance 4`

**Typeclass instance**

provide an instance of $\mathord{\text{PerfectRing}}\left(\mathord{\text{b.1}}, p\right)$.

$$
\mathord{\text{PerfectRing}}\left(\mathord{\text{b.1}}, p\right)
$$

**Lean declaration (line 380)**

```lean
instance : PerfectRing b.1 p
```

## `MaxIdealFlat`

> The maximal ideal 𝔪 of the local ring O^♭.

This declaration is shown in the original Lean. Unsupported term ↥.

**Lean declaration (line 383)**

```lean
abbrev MaxIdealFlat := ↥(IsLocalRing.maximalIdeal OFlat)
```

## `PadicTest.perfectTilt`

> The functor from p-adic tests to perfect O^♭-algebras sending S to its tilt S^♭.

**Definition**

define $\mathord{\text{PadicTest.perfectTilt}}$ as $\mathord{\text{ObjectProperty.lift}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \left(\mathord{\cdot}.\mathord{\text{isPerfectTorsionFree\_tilt.1}}\right)\right)$ with values of type $\mathord{\text{PadicTest}} \mathbin{\text{⥤}} \mathord{\text{PerfectAlg}}\left(\mathord{\text{OFlat}}\right)$.

$$
\mathord{\text{PadicTest.perfectTilt}} = \mathord{\text{ObjectProperty.lift}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \left(\mathord{\cdot}.\mathord{\text{isPerfectTorsionFree\_tilt.1}}\right)\right)
$$

**Lean declaration (line 386)**

```lean
def PadicTest.perfectTilt : PadicTest ⥤ PerfectAlg OFlat :=
  ObjectProperty.lift _ _ (·.isPerfectTorsionFree_tilt.1)
```

## `p_eq_zero_of_algebra_oFlat`

**Lemma**

assuming an instance of $\mathord{\text{Algebra}}\left(\mathord{\text{OFlat}}, S\right)$ is available, $\left(p : S\right)$ equals $0$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Algebra}}\left(\mathord{\text{OFlat}}, S\right)\right], \\
\left(p : S\right) = 0
\end{gathered}
$$

**Lean declaration (line 389)**

```lean
lemma p_eq_zero_of_algebra_oFlat [Algebra OFlat S] :
  (p : S) = 0
```

## `perfectRing_monoidAlgebra`

> For a commutative additive monoid G that is a module over the non-negative rationals, the
> monoid algebra O^♭[G] is perfect: x ↦ x^p is bijective on it.

**Lemma**

For any parameter $G$, assuming an instance of $\mathord{\text{AddCommMonoid}}.\{\text{0}\}\left(G\right)$ is available and an instance of $\mathord{\text{Module}}\left(\mathbb{Q}\right) \ge 0\left(G\right)$ is available, $\mathord{\text{PerfectRing}}\left(\mathord{\text{OFlat}}\left[G\right], p\right)$ holds.

$$
\begin{gathered}
\forall\, G,\; \left[\mathord{\text{AddCommMonoid}}.\{\text{0}\}\left(G\right)\right],\; \left[\mathord{\text{Module}}\left(\mathbb{Q}\right) \ge 0\left(G\right)\right], \\
\mathord{\text{PerfectRing}}\left(\mathord{\text{OFlat}}\left[G\right], p\right)
\end{gathered}
$$

**Lean declaration (line 394)**

```lean
lemma perfectRing_monoidAlgebra G [AddCommMonoid.{0} G] [Module ℚ≥0 G] : PerfectRing OFlat[G] p
```

## `isReduced_of_perfectRing`

**Lemma**

if $\mathord{\text{PerfectRing}}\left(S, p\right)$ holds, then $\mathord{\text{IsReduced}}\left(S\right)$ holds.

$$
\begin{gathered}
\mathord{\text{PerfectRing}}\left(S, p\right)\;\Longrightarrow \\
\mathord{\text{IsReduced}}\left(S\right)
\end{gathered}
$$

**Lean declaration (line 399)**

```lean
lemma isReduced_of_perfectRing : PerfectRing S p → IsReduced S
```

## `laurent_split`

> Every Laurent polynomial over S is a polynomial in T plus a polynomial in T⁻¹ without
> constant term: S[T, T⁻¹] = S[T] + T⁻¹ S[T⁻¹], that is, H¹(ℙ¹, 𝒪) = 0.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 404)**

```lean
lemma laurent_split : Surjective fun (P, Q) ↦ @toLaurent S _ P + LaurentPolynomial.invert
    (X * Q).toLaurent := (·.induction_on' (fun _ _ ⟨x, a⟩ ⟨y, b⟩ ↦ ⟨x + y, by grind⟩)
    (·.rec (⟨⟨monomial · ·, 0⟩, by simp⟩) (⟨⟨0, monomial · ·⟩, by simp [Int.negSucc_eq]⟩)))
```

## `natCast_eq_zero_of_algebra`

**Lemma**

$\left(p : B\right)$ equals $0$.

$$
\left(p : B\right) = 0
$$

**Lean declaration (line 411)**

```lean
lemma natCast_eq_zero_of_algebra : (p : B) = 0
```

## `PerfectAlg.closed_under_widePushoutShape`

**Lemma**

For any parameter $J$, $\mathord{\text{ObjectProperty.IsClosedUnderColimitsOfShape}}\left(\left(C := \mathord{\text{CommAlg}}\left(S\right)\right), \left(\mathord{\text{PerfectRing}}\left(\mathord{\cdot}, p\right)\right), \mathord{\text{WidePushoutShape}}\left(J\right)\right)$ holds.

$$
\begin{gathered}
\forall\, J, \\
\mathord{\text{ObjectProperty.IsClosedUnderColimitsOfShape}}\left(\left(C := \mathord{\text{CommAlg}}\left(S\right)\right), \left(\mathord{\text{PerfectRing}}\left(\mathord{\cdot}, p\right)\right), \mathord{\text{WidePushoutShape}}\left(J\right)\right)
\end{gathered}
$$

**Lean declaration (line 413)**

```lean
lemma PerfectAlg.closed_under_widePushoutShape J : ObjectProperty.IsClosedUnderColimitsOfShape (C :=
  CommAlg S) (PerfectRing · p) (WidePushoutShape J)
```

## `exists_perfection_quotient`

> The perfection of B/t, for p = 0 in S: a map e from B to a perfect S-algebra with e(t) = 0,
> through which every such map factors; e(r) = e(s) implies t ∣ r^{p^n} − s^{p^n} for some n,
> and every element has a p^n-th power in the image.

**Lemma**

For any parameter $t$, There exists parameter of type $\mathord{\text{PerfectAlg}}\left(S\right)$ $c$, parameter of type $B \mathbin{\text{→ₐ}_{S}} \mathord{\text{c.1}}$ $e$ such that (For any parameter of type $\mathord{\text{PerfectAlg}}\left(S\right)$ $d$, parameter of type $B \mathbin{\text{→ₐ}_{S}} \mathord{\text{d.1}}$ $\varphi$, if $\varphi\left(t\right)$ equals $0$, then There exists parameter $\psi$ such that $\mathord{\text{.comp}}\left(\psi, e\right)$ equals $\varphi$) and ((For any parameter $r$, $s$, if $e\left(r\right)$ equals $e\left(s\right)$, then There exists parameter $n$ such that $t$ divides $r^{p^{n}} - s^{p^{n}}$) and ($e\left(t\right)$ equals $0$ and (For any parameter $y$, There exists parameter $n$, $r$ such that $e\left(r\right)$ equals $y^{p^{n}}$))).

$$
\begin{gathered}
\forall\, t, \\
\exists\, c : \mathord{\text{PerfectAlg}}\left(S\right),\;e : B \mathbin{\text{→ₐ}_{S}} \mathord{\text{c.1}},\quad \left(\forall\, d : \mathord{\text{PerfectAlg}}\left(S\right),\;\varphi : B \mathbin{\text{→ₐ}_{S}} \mathord{\text{d.1}},\quad \varphi\left(t\right) = 0 \Longrightarrow \left(\exists\, \psi,\quad \mathord{\text{.comp}}\left(\psi, e\right) = \varphi\right)\right) \land \left(\forall\, r, s,\quad e\left(r\right) = e\left(s\right) \Longrightarrow \left(\exists\, n,\quad t \mid r^{p^{n}} - s^{p^{n}}\right)\right) \land e\left(t\right) = 0 \land \left(\forall\, y,\quad \exists\, n, r,\quad e\left(r\right) = y^{p^{n}}\right)
\end{gathered}
$$

**Lean declaration (line 424)**

```lean
lemma exists_perfection_quotient t : ∃ (c : PerfectAlg S) (e : B →ₐ[S] c.1),
  (∀ {d : PerfectAlg S} (φ : B →ₐ[S] d.1), φ t = 0 → ∃ ψ, .comp ψ e = φ) ∧ (∀ r s, e r = e s → ∃ n,
  t ∣ r ^ p ^ n - s ^ p ^ n) ∧ e t = 0 ∧ ∀ y, ∃ n r, e r = y ^ p ^ n
```

## `perfectRing_of_pow_surjective`

> A reduced ring S with p = 0 in which every element is a p-th power is perfect: x ↦ x^p is
> bijective.

**Lemma**

For any parameter of type $\mathord{\text{Surjective}}\left(\left(\left(\mathord{\cdot}^{p} : S \to S\right)\right)\right)$ $s$, assuming an instance of $\mathord{\text{IsReduced}}\left(S\right)$ is available, $\mathord{\text{PerfectRing}}\left(S, p\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsReduced}}\left(S\right)\right],\; s : \mathord{\text{Surjective}}\left(\left(\left(\mathord{\cdot}^{p} : S \to S\right)\right)\right), \\
\mathord{\text{PerfectRing}}\left(S, p\right)
\end{gathered}
$$

**Lean declaration (line 441)**

```lean
lemma perfectRing_of_pow_surjective [IsReduced S] (s : Surjective (· ^ p : S → S)) :
    PerfectRing S p
```

## `perfectRing_tensor`

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 444)**

```lean
lemma perfectRing_tensor [PerfectRing S p] (B D : PerfectAlg S) : PerfectRing (B.1 ⊗[S] D.1) p :=
  (PerfectAlg.closed_under_widePushoutShape h _).1 _ ⟨⟨_, _, (IsPushout.of_is_coproduct
  (B.1.binaryCofanIsColimit _) CommAlgCat.isInitialSelf).isColimit⟩, (·.rec ‹_› (·.rec B.2 D.2))⟩
```

## `exists_perfect_blowup_charts`

> For S perfect with p = 0 and f, g in a perfect S-algebra B, there are perfect S-algebras B₁,
> B₂ under B and B₀ with g ∣ f in B₁, f ∣ g in B₂ and B → B₁ × B₂ → B₀ → 0 exact as S-modules,
> the first map injective after tensoring with any perfect S-algebra.

**Lemma**

For any parameter of type $\mathord{\text{PerfectAlg}}\left(S\right)$ $B$, parameter $f$, $g$, assuming an instance of $\mathord{\text{PerfectRing}}\left(S, p\right)$ is available, There exists parameter of type $\mathord{\text{PerfectAlg}}\left(S\right)$ $\mathord{\text{B₁}}$, $\mathord{\text{B₂}}$, $\mathord{\text{B₀}}$, parameter of type $\mathord{\text{B.1}} \mathbin{\text{→ₐ}_{S}} \mathord{\text{B₁.1}}$ $\mathord{\text{i₁}}$, parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₐ}_{S}} \mathord{\text{B₂.1}}$ $\mathord{\text{i₂}}$, parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{S}} \mathord{\text{B₀.1}}$ $j$ such that $\mathord{\text{i₁}}\left(g\right)$ divides $\mathord{\text{i₁}}\left(f\right)$ and ($\mathord{\text{i₂}}\left(f\right)$ divides $\mathord{\text{i₂}}\left(g\right)$ and ($\mathord{\text{Surjective}}\left(j\right)$ holds and ($\mathord{\text{Exact}}\left(\mathord{\text{i₁.prod}}\left(\mathord{\text{i₂}}\right), j\right)$ holds and (For any parameter of type $\mathord{\text{PerfectAlg}}\left(S\right)$ $D$, $\mathord{\text{Injective}}\left(\mathord{\text{i₁.prod}}\left(\mathord{\text{i₂}}\right).\mathord{\text{toLinearMap.rTensor}}\left(\mathord{\text{D.1}}\right)\right)$ holds)))).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{PerfectRing}}\left(S, p\right)\right],\; B : \mathord{\text{PerfectAlg}}\left(S\right),\; f, g, \\
\exists\, \mathord{\text{B₁}}, \mathord{\text{B₂}}, \mathord{\text{B₀}} : \mathord{\text{PerfectAlg}}\left(S\right),\;\mathord{\text{i₁}} : \mathord{\text{B.1}} \mathbin{\text{→ₐ}_{S}} \mathord{\text{B₁.1}},\;\mathord{\text{i₂}} : \mathord{\text{\_}} \mathbin{\text{→ₐ}_{S}} \mathord{\text{B₂.1}},\;j : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{S}} \mathord{\text{B₀.1}},\quad \mathord{\text{i₁}}\left(g\right) \mid \mathord{\text{i₁}}\left(f\right) \land \mathord{\text{i₂}}\left(f\right) \mid \mathord{\text{i₂}}\left(g\right) \land \mathord{\text{Surjective}}\left(j\right) \land \mathord{\text{Exact}}\left(\mathord{\text{i₁.prod}}\left(\mathord{\text{i₂}}\right), j\right) \land \left(\forall\, D : \mathord{\text{PerfectAlg}}\left(S\right),\quad \mathord{\text{Injective}}\left(\mathord{\text{i₁.prod}}\left(\mathord{\text{i₂}}\right).\mathord{\text{toLinearMap.rTensor}}\left(\mathord{\text{D.1}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 451)**

```lean
lemma exists_perfect_blowup_charts [PerfectRing S p] (B : PerfectAlg S) f g :
  ∃ (B₁ B₂ B₀ : PerfectAlg S) (i₁ : B.1 →ₐ[S] B₁.1)
  (i₂ : _ →ₐ[S] B₂.1) (j : _ →ₗ[S] B₀.1), i₁ g ∣ i₁ f ∧ i₂ f ∣ i₂ g ∧ Surjective j ∧ Exact
  (i₁.prod i₂) j ∧ ∀ D : PerfectAlg S, Injective ((i₁.prod i₂).toLinearMap.rTensor D.1)
```

## `Instance 5`

**Typeclass instance**

provide an instance of $\mathord{\text{Algebra}}\left(\mathord{\text{Ainf}}, b\right)$.

$$
\mathord{\text{Algebra}}\left(\mathord{\text{Ainf}}, b\right)
$$

**Lean declaration (line 486)**

```lean
instance : Algebra Ainf b
```

## `Instance 6`

**Typeclass instance**

provide an instance of $\mathord{\text{IsScalarTower}}\left(\mathord{\text{Ainf}}, \mathord{\text{OFlat}}, b\right)$.

$$
\mathord{\text{IsScalarTower}}\left(\mathord{\text{Ainf}}, \mathord{\text{OFlat}}, b\right)
$$

**Lean declaration (line 488)**

```lean
instance : IsScalarTower Ainf OFlat b
```

## `wittConstCoeff`

> For an O^♭-algebra b, the A_inf-linear map W(b) → b sending a Witt vector to its zeroth
> coefficient.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 492)**

```lean
def wittConstCoeff := (⟨constantCoeff, by tauto⟩ : wittFunctor.obj b →ₐ[Ainf] b).toLinearMap
```

## `isSMulRegular_tensor_witt`

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 494)**

```lean
lemma isSMulRegular_tensor_witt {𝒜} [AddCommGroup.{0} 𝒜] [Module Ainf 𝒜] (h :
  IsSMulRegular 𝒜 p) {b} : IsPerfectTorsionFree b → IsSMulRegular (𝒜 ⊗[Ainf] wittFunctor.obj b) p
  | ⟨_, hb⟩ => have := isTorsionFree_of_dvd_pow hb (OFlat.exists_dvd_pow not_isUnit_pFlat)
    isSMulRegular_tensor_of_flat_mod (wittConstCoeff b) (witt_reduction_spec OFlat _).1
      (witt_reduction_spec OFlat _).1 (witt_reduction_spec OFlat _).2.1.1 h
```

## `tensorCoeff`

> For an O^♭-module M, the functor b ↦ b ⊗ M, tensor product over O^♭, from commutative
> O^♭-algebras to O^♭-modules.

This declaration is shown in the original Lean. Unsupported term 𝟭.

**Lean declaration (line 504)**

```lean
abbrev tensorCoeff (M : ModuleCat OFlat) := asModules (𝟭 _) ⋙ MonoidalCategory.tensorRight M
```

## `almostCoeff`

> For an O^♭-module N, the functor b ↦ b ⊗ N ⊗ 𝔪 from commutative O^♭-algebras to O^♭-modules,
> 𝔪 the maximal ideal of O^♭ and tensor products over O^♭.

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 508)**

```lean
abbrev almostCoeff N [AddCommGroup N] [Module OFlat N] :=
  tensorCoeff (.of _ (N ⊗[OFlat] MaxIdealFlat))
```

## `MaxIdealFlat.exists_smul_eq`

> For m in the maximal ideal 𝔪 of O^♭ and t ≠ 0 in O^♭, one can write m = s·k with k in 𝔪 and
> s in O^♭ such that t divides a power of s.

**Lemma**

For any parameter of type $\mathord{\text{MaxIdealFlat}}$ $m$, parameter of type $\mathord{\text{OFlat}}$ $t$, assuming $t$ does not equal $0$ (denoted by $h$), There exists parameter $s$, $k$ such that $s \cdot k$ equals $m$ and (There exists parameter $n$ such that $t$ divides $s^{n}$).

$$
\begin{gathered}
\forall\, m : \mathord{\text{MaxIdealFlat}},\; t : \mathord{\text{OFlat}},\; h : t \ne 0, \\
\exists\, s, k,\quad s \cdot k = m \land \left(\exists\, n,\quad t \mid s^{n}\right)
\end{gathered}
$$

**Lean declaration (line 513)**

```lean
lemma MaxIdealFlat.exists_smul_eq (m : MaxIdealFlat) {t : OFlat} (h : t ≠ 0) : ∃ s k, s • k = m ∧
  ∃ n, t ∣ s ^ n
```

## `IsRelAffine.hasCohomDenseImage_of_lifts`

> If p: X → Y is relatively representable and surjective on O-points for every valuation
> subring O of every algebraically closed field, then the image of p on test rings is dense in
> Y for coefficients the locally constant Λ-valued functions.
> 
> Known result: Descent of torsion étale cohomology along v-covers; excision, transfer, limits.

**Lemma**

For any parameter $X$, $Y$, $p$, $\Lambda$, parameter of type $\mathord{@}\mathord{\text{IsRelAffine}}\left(X, Y, p\right)$ $\mathord{\text{hp}}$, parameter of type $\forall\, K,\;\left[\mathord{\text{Field}}\left(K\right)\right],\;\left[\mathord{\text{IsAlgClosed}}\left(K\right)\right],\;O : \mathord{\text{ValuationSubring}}\left(K\right),\quad \mathord{\text{Surjective}}\left(p\left(\left\langle O \right\rangle\right)\right)$ $h$, $\mathord{\text{HasCohomDenseImage}}\left(\Lambda, p\right)$ holds.

$$
\begin{gathered}
\forall\, X, Y, p, \Lambda,\; \mathord{\text{hp}} : \mathord{@}\mathord{\text{IsRelAffine}}\left(X, Y, p\right),\; h : \forall\, K,\;\left[\mathord{\text{Field}}\left(K\right)\right],\;\left[\mathord{\text{IsAlgClosed}}\left(K\right)\right],\;O : \mathord{\text{ValuationSubring}}\left(K\right),\quad \mathord{\text{Surjective}}\left(p\left(\left\langle O \right\rangle\right)\right), \\
\mathord{\text{HasCohomDenseImage}}\left(\Lambda, p\right)
\end{gathered}
$$

**Lean declaration (line 522)**

```lean
lemma IsRelAffine.hasCohomDenseImage_of_lifts {X Y p Λ} (hp : @IsRelAffine X Y p) (h :
  ∀ {K} [Field K] [IsAlgClosed K] (O : ValuationSubring K), Surjective (p ⟨O⟩)) : HasCohomDenseImage
  Λ p
```

## `IsCohomDense.of_affine_cover`

> Let V_i ⊂ Y be finitely many relatively representable subfunctors. A subfunctor U of Y on
> test rings is dense for Λ if every point of Y in a valuation ring of an algebraically closed
> field lies in some V_i contained in U on test rings.

**Lemma**

For any parameter $Y$, $\Lambda$, $U$, $J$, parameter of type $J \to \mathord{\text{\_}}$ $V$, parameter of type $\forall\, i,\quad \mathord{\text{IsRelAffine}}\left(\iota\left(V\left(i\right)\right)\right)$ $r$, assuming an instance of $\mathord{\text{Finite}}.\{\text{1}\}\left(J\right)$ is available and For any parameter $K$, parameter of type $\mathord{\text{ValuationSubring}}\left(K\right)$ $O$, parameter $y$, assuming $K$ is a field and an instance of $\mathord{\text{IsAlgClosed}}\left(K\right)$ is available, There exists parameter $i$ such that $V\left(i\right).\mathord{\text{whisker}}\left(\mathord{\text{\_}}\right)$ is less than or equal to $U$ and $y$ belongs to $V\left(i, \left\langle O \right\rangle\right)$ (denoted by $h$), $\mathord{\text{IsCohomDense}}\left(\left(Y := \mathord{\text{testIncl}} \mathbin{\text{⋙}} Y\right), \mathord{\text{locConstCoeff}}\left(\Lambda\right), U\right)$ holds.

$$
\begin{gathered}
\forall\, Y, \Lambda, U, J,\; \left[\mathord{\text{Finite}}.\{\text{1}\}\left(J\right)\right],\; V : J \to \mathord{\text{\_}},\; r : \forall\, i,\quad \mathord{\text{IsRelAffine}}\left(\iota\left(V\left(i\right)\right)\right),\; h : \forall\, K,\;\left[\mathord{\text{Field}}\left(K\right)\right],\;\left[\mathord{\text{IsAlgClosed}}\left(K\right)\right],\;O : \mathord{\text{ValuationSubring}}\left(K\right),\;y,\quad \exists\, i,\quad V\left(i\right).\mathord{\text{whisker}}\left(\mathord{\text{\_}}\right) \le U \land y \in V\left(i, \left\langle O \right\rangle\right), \\
\mathord{\text{IsCohomDense}}\left(\left(Y := \mathord{\text{testIncl}} \mathbin{\text{⋙}} Y\right), \mathord{\text{locConstCoeff}}\left(\Lambda\right), U\right)
\end{gathered}
$$

**Lean declaration (line 545)**

```lean
lemma IsCohomDense.of_affine_cover {Y Λ U J} [Finite.{1} J] {V : J → _} (r : ∀ i,
  IsRelAffine (ι (V i))) (h : ∀ {K} [Field K] [IsAlgClosed K] (O : ValuationSubring K) y, ∃ i,
  (V i).whisker _ ≤ U ∧ y ∈ V i ⟨O⟩) : IsCohomDense (Y := testIncl ⋙ Y) (locConstCoeff Λ) U
```

## Lean context

```lean
noncomputable section

section

attribute [-simp] RingHomCompTriple.comp_apply

open Pi CategoryTheory CommRingCat IsLocalRing RingHom Ideal ResidueField Set algebraMap

variable {Z} {D P C C' : CommRingCat} (α : D ⟶ P) {s : Z ⟶ reprBy D} {F} [Field.{0} F]

namespace ResiduePlace

variable {α} (s) (f : prodValRing α ⟶ C) (t : P) (j : ResiduePlace α)

variable {f t s} {ξ : Z P} (z : ValuativeLift s ξ)

variable {z} {R} [CommRing R] [IsLocalRing R] {q : Ideal P} [M : q.IsMaximal] (x : placeSpace z C)

variable (z) (J : Ideal D) (B : Subring q.ResidueField)

variable {z J B x}

end ResiduePlace

end

section

open CategoryTheory Function FreeAbelianGroup AddCommGrpCat

variable (C) {C'} [Category C] [Category C'] {F : AbFunctor C} {F' : AbFunctor C'} {U}

open TimesBNat Abelian.Ext Comparison freeAb ShortComplex LongExactSeq MonoidalCategory
  CartesianMonoidalCategory AddChar

variable {C} (Y : TimesBNat C ⥤ Type 1)

variable {Y} (F) in

end

section

open NeZero CategoryTheory Functor Function ConcreteCategory WittVector Perfection PadicTest CharP

variable {p} [ThePrime p]

end

section

open Algebra.TensorProduct AddMonoidAlgebra CategoryTheory CharP Fact Function Ideal PerfectClosure
  Polynomial TensorProduct Limits Ideal.Quotient

attribute [-instance] instCharZeroOfIsSemireal instCoeTCOfCoe

variable {p} (S) [CommRing.{0} S]

variable {S} [ThePrime p] (b : PerfectAlg S) (h : (p : S) = 0) (B) [CommRing.{0} B] [Algebra S B]

include h

omit [ThePrime p] in

end

open TensorProduct WittVector CategoryTheory CommRingCat Ideal Subfunctor Function Pi RingHom

variable {p} [ThePrime p] (b : CommAlg OFlat)

variable {p : _} [ThePrime p]
```
