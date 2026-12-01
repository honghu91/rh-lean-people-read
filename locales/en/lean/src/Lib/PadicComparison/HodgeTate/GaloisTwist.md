# Mathematical notes on `GaloisTwist.lean`

Source file `src/Lib/PadicComparison/HodgeTate/GaloisTwist.lean`

Declarations identified: 12.

See the Lean context at the end for file-level parameters and notation.

> Part of: Hodge–Tate map from Hodge cohomology to p-adic étale cohomology (known result; see
> Lib.PadicComparison.HodgeTate.HodgeTateVectors).
> 
> This file: For smooth spaces, forgetting first-order lifts of points preserves cohomology. Galois
> twist of p-adic tests scales μ by the cyclotomic character, preserves contraction class.

## `PairRestrictBijective`

> Restriction along B_{S,M} → T, from the cohomology of N(T) on p-adic tests S to that of
> N(B_{S,M}) on pairs (S,M), is bijective in all degrees.

**Definition**

Given parameter $N$, define $\mathord{\text{PairRestrictBijective}}\left(N\right)$ as $\mathord{\text{Comparison.restrict}}\left(\mathord{\text{toTest}}, \mathord{\text{genericCoeff}}\right).\mathord{\text{IsBijective}}\left(\left(N := \mathord{\text{genericOver}} \mathbin{\text{⋙}} N\right), \mathord{\text{Functor.whiskerRight}}\left(\mathord{\text{toGeneric}}, N\right)\right)$.

$$
\mathord{\text{PairRestrictBijective}}\left(N\right) = \mathord{\text{Comparison.restrict}}\left(\mathord{\text{toTest}}, \mathord{\text{genericCoeff}}\right).\mathord{\text{IsBijective}}\left(\left(N := \mathord{\text{genericOver}} \mathbin{\text{⋙}} N\right), \mathord{\text{Functor.whiskerRight}}\left(\mathord{\text{toGeneric}}, N\right)\right)
$$

**Lean declaration (line 17)**

```lean
def PairRestrictBijective N := (Comparison.restrict toTest genericCoeff).IsBijective (N :=
  genericOver ⋙ N) (Functor.whiskerRight toGeneric N)
```

## `PairRestrictBijective.injective_restrictToPairs`

**Lemma**

For any parameter $N$, $n$, parameter of type $\mathord{\text{PairRestrictBijective}}\left(N\right)$ $H$, $\mathord{\text{Injective}}\left(\mathord{@}\mathord{\text{restrictToPairs}}\left(p, k, \mathord{\text{\_}}, \mathord{\text{\_}}, N, n\right)\right)$ holds.

$$
\begin{gathered}
\forall\, N, n,\; H : \mathord{\text{PairRestrictBijective}}\left(N\right), \\
\mathord{\text{Injective}}\left(\mathord{@}\mathord{\text{restrictToPairs}}\left(p, k, \mathord{\text{\_}}, \mathord{\text{\_}}, N, n\right)\right)
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma PairRestrictBijective.injective_restrictToPairs {N n} (H : PairRestrictBijective N) :
  Injective (@restrictToPairs p k _ _ N n)
```

## `PairRestrictBijective.exists_hodgeTateMap_eq`

> If restriction along B_{S,M} → T = S[1/p] is bijective on the cohomology of N
> (`PairRestrictBijective`), then for x ∈ Hdg^q(N) the class λ_h(x) is the restriction
> (`restrictToPairs`) of a class of degree q + h on p-adic tests.

**Lemma**

For any parameter $N$, $q$, parameter of type $\mathord{\text{PairRestrictBijective}}\left(N\right)$ $H$, parameter $h$, parameter of type $\mathord{\text{HodgeH}}\left(N, q\right)$ $x$, There exists parameter $\xi$ such that $\mathord{\text{hodgeTateMap}}\left(h, x\right)$ equals $\mathord{\text{restrictToPairs}}\left(\left(n := q + h\right), \xi\right)$.

$$
\begin{gathered}
\forall\, N, q,\; H : \mathord{\text{PairRestrictBijective}}\left(N\right),\; h,\; x : \mathord{\text{HodgeH}}\left(N, q\right), \\
\exists\, \xi,\quad \mathord{\text{hodgeTateMap}}\left(h, x\right) = \mathord{\text{restrictToPairs}}\left(\left(n := q + h\right), \xi\right)
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
lemma PairRestrictBijective.exists_hodgeTateMap_eq {N q} (H : PairRestrictBijective N) h (x :
  HodgeH N q) : ∃ ξ, hodgeTateMap h x = restrictToPairs (n := q + h) ξ
```

## `HodgeTatePair.existsUnique_hom`

**Lemma**

For any parameter of type $\mathord{\text{HodgeTatePair}}$ $A$, $D$, parameter $f$, parameter of type $\mathord{\text{\_}} \to \mathord{\text{\_}}$ $v$, There is a unique parameter of type $A \longrightarrow D$ $g$ such that (For any parameter $i$, $\mathord{\text{g.2}}\left(\mathord{\text{single}}\left(i, 1\right)\right)$ equals $v\left(i\right)$) and $\mathord{\text{g.1}}$ equals $f$.

$$
\begin{gathered}
\forall\, A, D : \mathord{\text{HodgeTatePair}},\; f,\; v : \mathord{\text{\_}} \to \mathord{\text{\_}}, \\
\exists!\, g : A \longrightarrow D,\quad \left(\forall\, i,\quad \mathord{\text{g.2}}\left(\mathord{\text{single}}\left(i, 1\right)\right) = v\left(i\right)\right) \land \mathord{\text{g.1}} = f
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
lemma HodgeTatePair.existsUnique_hom (A D : HodgeTatePair) f (v : _ → _) : ∃! g : A ⟶ D,
  (∀ i, g.2 (single i 1) = v i) ∧ g.1 = f
```

## `HodgeTatePair.isSquareZero_toGeneric`

**Lemma**

For any parameter $A$, $\mathord{\text{IsSquareZero}}\left(\mathord{\text{toGeneric}}\left(A\right)\right)$ holds.

$$
\begin{gathered}
\forall\, A, \\
\mathord{\text{IsSquareZero}}\left(\mathord{\text{toGeneric}}\left(A\right)\right)
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma HodgeTatePair.isSquareZero_toGeneric A : IsSquareZero (toGeneric A)
```

## `IsChartCovered.pairRestrictBijective`

> For a field k mapping to Q̄_p, if every field-valued point of X lies in a chart with étale
> coordinates, then ℤ[X] satisfies `PairRestrictBijective`.

**Lemma**

For any parameter $n$, $X$, assuming an instance of $\mathord{\text{IsChartCovered}}\left(n, X\right)$ is available, $\mathord{\text{PairRestrictBijective}}\left(\mathord{\text{freeAb}}\left(X\right)\right)$ holds.

$$
\begin{gathered}
\forall\, n, X,\; \left[h : \mathord{\text{IsChartCovered}}\left(n, X\right)\right], \\
\mathord{\text{PairRestrictBijective}}\left(\mathord{\text{freeAb}}\left(X\right)\right)
\end{gathered}
$$

**Lean declaration (line 43)**

```lean
lemma IsChartCovered.pairRestrictBijective {n X} [h : IsChartCovered n X] : PairRestrictBijective
  (freeAb X)
```

## `PadicTest.structMap_twist`

**Lemma**

For any parameter $p$, parameter of type $\mathord{\text{Gp}}\left(p\right)$ $g$, parameter $c$, $z$, assuming an instance of $\mathord{\text{ThePrime}}\left(p\right)$ is available, $\mathord{\text{twist}}\left(g, c\right).\mathord{\text{structMap}}\left(z\right)$ equals $\mathord{\text{c.structMap}}\left(g \cdot z\right)$.

$$
\begin{gathered}
\forall\, p,\; \left[\mathord{\text{ThePrime}}\left(p\right)\right],\; g : \mathord{\text{Gp}}\left(p\right),\; c, z, \\
\mathord{\text{twist}}\left(g, c\right).\mathord{\text{structMap}}\left(z\right) = \mathord{\text{c.structMap}}\left(g \cdot z\right)
\end{gathered}
$$

**Lean declaration (line 78)**

```lean
lemma PadicTest.structMap_twist {p} [ThePrime p] (g : Gp p) c z : (twist g c).structMap z =
  c.structMap (g • z)
```

## `thickeningOver.mulMu_twist`

**Lemma**

For any parameter of type $\mathord{\text{c.GenericRing}}$ $t$, $\mathord{\text{mulMu}}\left(c, t\right)$ equals $\mathord{\text{mulMu}}\left(\mathord{\text{.twist}}\left(g, c\right), \mathord{\text{c.structMap}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{PadicAlgCl}}\left(p\right), \mathord{\text{cyclotomicGp}}\left(g^{-1}\right).1\right)\right) \cdot t\right)$.

$$
\begin{gathered}
\forall\, t : \mathord{\text{c.GenericRing}}, \\
\mathord{\text{mulMu}}\left(c, t\right) = \mathord{\text{mulMu}}\left(\mathord{\text{.twist}}\left(g, c\right), \mathord{\text{c.structMap}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{PadicAlgCl}}\left(p\right), \mathord{\text{cyclotomicGp}}\left(g^{-1}\right).1\right)\right) \cdot t\right)
\end{gathered}
$$

**Lean declaration (line 84)**

```lean
lemma thickeningOver.mulMu_twist (t : c.GenericRing) : mulMu c t = mulMu (.twist g c)
    (c.structMap (algebraMap _ (PadicAlgCl p) (cyclotomicGp g⁻¹).1) * t)
```

## `twistGenericCoeff`

> For g in G_p, the morphism from `genericCoeff` composed with the twist of structure maps by
> g to `genericCoeff` that is the identity on each R[1/p].

**Definition**

Given parameter $p$, an instance of $\mathord{\text{ThePrime}}\left(p\right)$ is available, parameter of type $\mathord{\text{Gp}}\left(p\right)$ $g$, define $\mathord{\text{twistGenericCoeff}}\left(p, g\right)$ as $\mathord{\text{.mk}}\left(\left(\mathord{\text{ofHom}} \mathbin{<\!|} \mathord{\text{.id}} \mathbin{<\!|} \mathord{\text{ULift}}\left(\mathord{\cdot}.\mathord{\text{GenericRing}}\right)\right)\right)$ with values of type $\mathord{\text{PadicTest.twist}}\left(g\right) \mathbin{\text{⋙}} \mathord{\text{genericCoeff}} \longrightarrow \mathord{\text{genericCoeff}}$.

$$
\mathord{\text{twistGenericCoeff}}\left(p, g\right) = \mathord{\text{.mk}}\left(\left(\mathord{\text{ofHom}} \mathbin{<\!|} \mathord{\text{.id}} \mathbin{<\!|} \mathord{\text{ULift}}\left(\mathord{\cdot}.\mathord{\text{GenericRing}}\right)\right)\right)
$$

**Lean declaration (line 97)**

```lean
def twistGenericCoeff {p} [ThePrime p] (g : Gp p) :
  PadicTest.twist g ⋙ genericCoeff ⟶ genericCoeff := .mk (ofHom <| .id <| ULift ·.GenericRing)
```

## `HodgeTatePair.galTwist`

> For g in the Galois group of Q̄_p/ℚ_p, the endofunctor of `HodgeTatePair` twisting the
> structure map of the underlying test by g and keeping all other data.

**Definition**

define $\mathord{\text{HodgeTatePair.galTwist}}$ as $\mathord{\text{.mk}}\left(\left(\left\langle \mathord{\text{\_}}, \mathord{\cdot}.\mathord{\text{rank}} \right\rangle\right), f \mapsto \left\langle \mathord{\text{PadicTest.twist}}\left(g\right).\mathord{\text{map}}\left(\mathord{\text{f.1}}\right), \mathord{\text{f.2}} \right\rangle\right)$ with values of type $\mathord{\text{HodgeTatePair}} \mathbin{\text{⥤}} \mathord{\text{HodgeTatePair}}$.

$$
\mathord{\text{HodgeTatePair.galTwist}} = \mathord{\text{.mk}}\left(\left(\left\langle \mathord{\text{\_}}, \mathord{\cdot}.\mathord{\text{rank}} \right\rangle\right), f \mapsto \left\langle \mathord{\text{PadicTest.twist}}\left(g\right).\mathord{\text{map}}\left(\mathord{\text{f.1}}\right), \mathord{\text{f.2}} \right\rangle\right)
$$

**Lean declaration (line 102)**

```lean
def HodgeTatePair.galTwist : HodgeTatePair ⥤ HodgeTatePair := .mk (⟨_, ·.rank⟩) fun f ↦
  ⟨(PadicTest.twist g).map f.1, f.2⟩
```

## `HodgeTatePair.twistForms`

> The identity of ⋀_T(T^n), T = S[1/p], at each pair (S, n), as a natural map from Λ =
> `HodgeTatePair.formCoeff` to Λ precomposed with the twist by g.

**Definition**

define $\mathord{\text{HodgeTatePair.twistForms}}$ as $\mathord{\text{.mk}}\left(X \mapsto \mathord{\text{ofHom}}\left(\mathord{\text{.id}}\left(\mathord{\text{ULift}}\left(\mathord{\text{ExteriorAlgebra}}\left(\mathord{\text{X.test.GenericRing}}, \mathord{\text{\_}} \to \mathord{\text{X.test.GenericRing}}\right)\right)\right)\right)\right)$ with values of type $\mathord{\text{formCoeff}} \longrightarrow \mathord{\text{galTwist}}\left(g\right) \mathbin{\text{⋙}} \mathord{\text{formCoeff}}$.

$$
\mathord{\text{HodgeTatePair.twistForms}} = \mathord{\text{.mk}}\left(X \mapsto \mathord{\text{ofHom}}\left(\mathord{\text{.id}}\left(\mathord{\text{ULift}}\left(\mathord{\text{ExteriorAlgebra}}\left(\mathord{\text{X.test.GenericRing}}, \mathord{\text{\_}} \to \mathord{\text{X.test.GenericRing}}\right)\right)\right)\right)\right)
$$

**Lean declaration (line 107)**

```lean
def HodgeTatePair.twistForms : formCoeff ⟶ galTwist g ⋙ formCoeff := .mk fun X ↦
  ofHom (.id (ULift (ExteriorAlgebra X.test.GenericRing (_ → X.test.GenericRing))))
```

## `HodgeTatePair.contractionPow_galTwist`

**Lemma**

For any parameter $h$, $\mathord{\text{pullbackAlong}}\left(\mathord{\text{twistForms}}\left(g\right), \mathord{\text{TotalH.comp}}\left(\mathord{\text{.map}}\left(\mathord{\text{restrictAlong}}\left(\mathord{\text{galTwist}}\left(g\right)\right), \mathord{\text{contractionPow}}\left(h\right)\right), \mathord{\text{.homClass}}\left(\mathord{\text{toTest.whiskerLeft}}\left(\mathord{\text{twistGenericCoeff}}\left(g\right)\right)\right)\right)\right)$ equals $\mathord{\text{contractionPow}}\left(h\right)$.

$$
\begin{gathered}
\forall\, h, \\
\mathord{\text{pullbackAlong}}\left(\mathord{\text{twistForms}}\left(g\right), \mathord{\text{TotalH.comp}}\left(\mathord{\text{.map}}\left(\mathord{\text{restrictAlong}}\left(\mathord{\text{galTwist}}\left(g\right)\right), \mathord{\text{contractionPow}}\left(h\right)\right), \mathord{\text{.homClass}}\left(\mathord{\text{toTest.whiskerLeft}}\left(\mathord{\text{twistGenericCoeff}}\left(g\right)\right)\right)\right)\right) = \mathord{\text{contractionPow}}\left(h\right)
\end{gathered}
$$

**Lean declaration (line 110)**

```lean
lemma HodgeTatePair.contractionPow_galTwist h :
  pullbackAlong (twistForms g) (TotalH.comp (.map (restrictAlong (galTwist g)) (contractionPow h))
  (.homClass (toTest.whiskerLeft (twistGenericCoeff g)))) = contractionPow h
```

## Lean context

```lean
noncomputable section

open CategoryTheory Function TrivSqZeroExt Pi thickeningOver EtaleChart HodgeTatePair TotalH
  Comparison DirectSum Ideal

variable {p k} [Field k] [EmbeddedInQpBar p k]

open PadicTest MulSemiringAction AddCommGrpCat

seal exteriorMap contraction

variable (g : Gp p) (c : PadicTest)
```
