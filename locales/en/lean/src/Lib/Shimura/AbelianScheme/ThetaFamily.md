# Mathematical notes on `ThetaFamily.lean`

Source file `src/Lib/Shimura/AbelianScheme/ThetaFamily.lean`

Declarations identified: 31.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> Known result: Abelian schemes (isogenies finite flat, [m]*L = L^{m²}, Cartier, unramified
> torsion). Here abelian scheme means smooth, proper and divisible, over any local ring. The
> parallelogram law is a hypothesis in place of the theorem of the cube, and quasi-finiteness is read
> from a projective embedding. Source: B. Edixhoven, G. van der Geer, B. Moonen, Abelian Varieties
> (draft), (5.1)–(5.2) and ch. IV §3; The Stacks project, Section 0BF9; EGA IV and S. Bosch, W.
> Lütkebohmert, M. Raynaud, Néron Models (1990) 7.3, 8.1.
> 
> Part of: Moduli of abelian varieties by theta values (theta-null embedding, universal family) (known
> result; see Lib.Shimura.ThetaModuli.UniversalFamily).
> 
> This file: Isogenies are finite flat; homomorphisms killing the kernel factor through them.
> Uniqueness of linear lifts, lattice index as determinant norm, number of torsion points.
> Theta-embedded PEL families, their objects, pull-backs, full level structures, logarithm along a
> line.

## `exists_factor_through_isogeny`

> Over Artinian k, let A be a commutative group scheme, B, C abelian schemes, f : A → B a
> finite flat surjective homomorphism. A homomorphism g : A → C killing the points of ker f in
> finite local k-algebras factors through f by a homomorphism.

**Lemma**

For any parameter $k$, parameter $A$, $B$, $C$, parameter of type $A \longrightarrow B$ $f$, parameter of type $A \longrightarrow C$ $g$, assuming $k$ is a commutative ring and an instance of $\mathord{\text{IsArtinianRing}}\left(k\right)$ is available and an instance of $\mathord{\text{AddObj}}\left(A\right)$ is available and an instance of $\mathord{\text{IsAbelianScheme}}\left(B\right)$ is available and an instance of $\mathord{\text{IsAbelianScheme}}\left(C\right)$ is available and an instance of $\mathord{\text{IsIsogeny}}\left(f\right)$ is available and an instance of $\mathord{\text{IsAdditive}}\left(g\right)$ is available and For any parameter $S$, parameter of type $\mathord{\text{specOver}}\left(k, S\right) \longrightarrow \mathord{\text{\_}}$ $y$, assuming $S$ is a commutative ring and an instance of $\mathord{\text{IsLocalRing}}\left(S\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(k, S\right)$ is available and an instance of $\mathord{\text{Module.Finite}}\left(k, S\right)$ is available and an instance of $\mathord{\text{IsNoetherianRing}}\left(S\right)$ is available, if $y \gg f$ equals $0$, then $y \gg g$ equals $0$ (denoted by $h$), There exists parameter $j$ such that $\mathord{\text{IsAdditive}}\left(j\right)$ holds and $f \gg j$ equals $g$.

$$
\begin{gathered}
\forall\, k,\; \left[\mathord{\text{CommRing}}\left(k\right)\right],\; \left[\mathord{\text{IsArtinianRing}}\left(k\right)\right],\; A, B, C,\; \left[\mathord{\text{AddObj}}\left(A\right)\right],\; \left[\mathord{\text{IsAbelianScheme}}\left(B\right)\right],\; \left[\mathord{\text{IsAbelianScheme}}\left(C\right)\right],\; f : A \longrightarrow B,\; \left[F : \mathord{\text{IsIsogeny}}\left(f\right)\right],\; g : A \longrightarrow C,\; \left[\mathord{\text{IsAdditive}}\left(g\right)\right],\; h : \forall\, S,\;\left[\mathord{\text{CommRing}}\left(S\right)\right],\;\left[\mathord{\text{IsLocalRing}}\left(S\right)\right],\;\left[\mathord{\text{Algebra}}\left(k, S\right)\right],\;\left[\mathord{\text{Module.Finite}}\left(k, S\right)\right],\;\left[\mathord{\text{IsNoetherianRing}}\left(S\right)\right],\;y : \mathord{\text{specOver}}\left(k, S\right) \longrightarrow \mathord{\text{\_}},\quad y \gg f = 0 \Longrightarrow y \gg g = 0, \\
\exists\, j,\quad \mathord{\text{IsAdditive}}\left(j\right) \land f \gg j = g
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma exists_factor_through_isogeny {k} [CommRing k] [IsArtinianRing k] {A B C} [AddObj A]
  [IsAbelianScheme B] [IsAbelianScheme C] (f : A ⟶ B) [F : IsIsogeny f] (g : A ⟶ C) [IsAdditive g]
  (h : ∀ S [CommRing S] [IsLocalRing S] [Algebra k S] [Module.Finite k S] [IsNoetherianRing S] (y :
  specOver k S ⟶ _), y ≫ f = 0 → y ≫ g = 0) : ∃ j, IsAdditive j ∧ f ≫ j = g
```

## `finite_flat_of_quasiFinite`

> A locally quasi-finite surjective homomorphism of abelian schemes over a local ring is an
> isogeny: it is finite and flat (and surjective).
> 
> Known result: Abelian schemes: isogenies finite flat, [m]*L = L^{m²}, Cartier, unramified
> torsion.

**Lemma**

For any parameter $R$, parameter $A$, $B$, parameter of type $A \longrightarrow B$ $f$, parameter of type $\mathord{\text{LocallyQuasiFinite}}\left(\mathord{\text{f.left}}\right)$ $h$, parameter of type $\mathord{\text{Surjective}}\left(\mathord{\text{f.left}}\right)$ $\mathord{\text{hf}}$, assuming $R$ is a commutative ring and an instance of $\mathord{\text{IsLocalRing}}\left(R\right)$ is available and an instance of $\mathord{@}\mathord{\text{IsAbelianScheme}}\left(\mathord{\text{Spec}}\left(\left\langle R \right\rangle\right), A\right)$ is available and an instance of $\mathord{\text{IsAbelianScheme}}\left(B\right)$ is available and an instance of $\mathord{\text{IsAdditive}}\left(f\right)$ is available, $\mathord{\text{IsIsogeny}}\left(f\right)$ holds.

$$
\begin{gathered}
\forall\, R,\; \left[\mathord{\text{CommRing}}\left(R\right)\right],\; \left[\mathord{\text{IsLocalRing}}\left(R\right)\right],\; A, B,\; \left[\mathord{@}\mathord{\text{IsAbelianScheme}}\left(\mathord{\text{Spec}}\left(\left\langle R \right\rangle\right), A\right)\right],\; \left[\mathord{\text{IsAbelianScheme}}\left(B\right)\right],\; f : A \longrightarrow B,\; \left[\mathord{\text{IsAdditive}}\left(f\right)\right],\; h : \mathord{\text{LocallyQuasiFinite}}\left(\mathord{\text{f.left}}\right),\; \mathord{\text{hf}} : \mathord{\text{Surjective}}\left(\mathord{\text{f.left}}\right), \\
\mathord{\text{IsIsogeny}}\left(f\right)
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma finite_flat_of_quasiFinite {R} [CommRing R] [IsLocalRing R] {A B}
  [@IsAbelianScheme (Spec ⟨R⟩) A] [IsAbelianScheme B] (f : A ⟶ B) [IsAdditive f] (h :
  LocallyQuasiFinite f.left) (hf : Surjective f.left) : IsIsogeny f
```

## `Uniformisation.linear_ext`

**Lemma**

For any parameter of type $V' \mathbin{\text{→L}_{\mathbb{C}}} \mathord{\text{\_}}$ $F$, $G$, assuming For any parameter $z$, $\mathord{\text{u.expMap}}\left(F\left(z\right)\right)$ equals $\mathord{\text{u.expMap}}\left(G\left(z\right)\right)$ (denoted by $h$), $F$ equals $G$.

$$
\begin{gathered}
\forall\, F, G : V' \mathbin{\text{→L}_{\mathbb{C}}} \mathord{\text{\_}},\; h : \forall\, z,\quad \mathord{\text{u.expMap}}\left(F\left(z\right)\right) = \mathord{\text{u.expMap}}\left(G\left(z\right)\right), \\
F = G
\end{gathered}
$$

**Lean declaration (line 100)**

```lean
lemma Uniformisation.linear_ext {F G : V' →L[ℂ] _} (h : ∀ z, u.expMap (F z) = u.expMap (G z)) : F =
  G
```

## `relIndex_comap_lattice`

> Let L be a lattice in a finite-dimensional complex space V and F an injective ℂ-linear
> endomorphism of V with F(L) ⊂ L. Then the index of L in F⁻¹(L) equals det F times its
> complex conjugate, that is |det F|².

**Lemma**

For any parameter $L$, parameter of type $V \mathbin{\text{→ₗ}_{\mathbb{C}}} V$ $F$, parameter of type $\Uparrow F.\mathord{\text{Injective}}$ $\mathord{\text{hb}}$, assuming an instance of $\mathord{\text{IsFullRankLattice}}\left(L\right)$ is available and For any parameter $z$, if $z$ belongs to $L$, then $F\left(z\right)$ belongs to $L$ (denoted by $h$), $\mathord{\text{relIndex}}\left(\mathord{\text{L.toAddSubgroup}}, \mathord{\text{L.toAddSubgroup.comap}}\left(F\right)\right)$ equals $\mathord{\text{F.det}} \cdot \mathord{\text{conj}}\left(\mathord{\text{F.det}}\right)$.

$$
\begin{gathered}
\forall\, L,\; \left[\mathord{\text{IsFullRankLattice}}\left(L\right)\right],\; F : V \mathbin{\text{→ₗ}_{\mathbb{C}}} V,\; h : \forall\, z,\quad z \in L \Longrightarrow F\left(z\right) \in L,\; \mathord{\text{hb}} : \Uparrow F.\mathord{\text{Injective}}, \\
\mathord{\text{relIndex}}\left(\mathord{\text{L.toAddSubgroup}}, \mathord{\text{L.toAddSubgroup.comap}}\left(F\right)\right) = \mathord{\text{F.det}} \cdot \mathord{\text{conj}}\left(\mathord{\text{F.det}}\right)
\end{gathered}
$$

**Lean declaration (line 107)**

```lean
lemma relIndex_comap_lattice {L} [IsFullRankLattice L] {F : V →ₗ[ℂ] V} (h : ∀ z ∈ L, F z ∈ L) (hb :
  (⇑F).Injective) :
  relIndex L.toAddSubgroup (L.toAddSubgroup.comap F) = F.det * conj F.det
```

## `Uniformisation.card_torsion`

> Let O be a valuation ring with fraction field ℂ, A a commutative group scheme over O, and
> V/L ≅ A(O) a uniformisation with dim V = d. For m ≠ 0, exactly m^{2d} points of A(O) are
> killed by m.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 119)**

```lean
lemma Uniformisation.card_torsion (u : Uniformisation A V) {m} (hm : m ≠ 0) :
    .card {y : 𝟙_ _ ⟶ A // m • y = 0} = m ^ (finrank ℂ V * 2) := by
  erw [← congr(Nat.card $((nsmulAddMonoidHom m).ker.map_comap_eq_self_of_surjective u.4)),
    ← relIndex_ker, ← @Nat.cast_inj ℂ]
  convert! @relIndex_comap_lattice _ _ u.L _ ((m : ℂ) • 1) _ (lsmul_injective ?_)
    <;> simp_all [SetLike.ext_iff, pow_mul, sq, Nat.cast_smul_eq_nsmul, ↓det_smul]
```

## `ThetaFamily`

> A family for the PEL data D: an abelian scheme with O_E-action over an O_E-scheme S, of
> relative dimension n[E⁺:ℚ], embedded by theta coordinates, with level points and signature
> condition, whose theta data determine affine points of S.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 135)**

```lean
structure ThetaFamily S (τ : S ⟶ Spec ⟨𝓞 E⟩) where
  A : Over S
  [isAbelianScheme : IsAbelianScheme A]
  [moduleObj : ModuleObj (𝓞 E) A]
  N : LineBundle ..
  embeds : N.IsProjEmbedding A.hom
  η : D.levelTorsion →ₗ[𝓞 E] 𝟙_ _ ⟶ A
  theta_law {B} [CommRing B] [IsLocalRing B] (t : Spec ⟨B⟩ ⟶ S) {T} [AddObj T] [ModuleObj _ T] {q}
    (h : IsGroupBaseChange t (B := T) q) : ∃ c, IsThetaStructure (D.lagrangian.addSubgroupOf _)
      (.comp (h.pullSection ∘ₗ η) (AddSubgroup.inclusion D.T_le_levelTorsion)) (embeds.1.pull
    q.left) c
  class_laws : D.HasClassLaws N.picClass
  signature (b : ℤ) {B} (t : Spec B ⟶ S) [IsLocalRing B] : ∃ V z m, IsLieChart A (ι := Fin
    (abelianDim E D.Index)) t V z m ∧ HasSignature (preimage (t ≫ τ)).hom (star D.β - b) (D.β - b) m
  relative_dim : SmoothOfRelativeDimension (abelianDim E D.Index) A.hom
  eq_of_list_eq {B} (t t' : Spec B ⟶ S) : t ≫ τ = t' ≫ τ →
    (∀ l, N.pull (t ≫ (η l).left) = N.pull (t' ≫ (η l).left)) → t = t'
```

## `ThetaObject`

> An object of the family X over a scheme T: a morphism from T to the base of X.

**Abbreviation**

Given parameter of type $\mathord{\text{ThetaFamily}}\left(D, Z, \tau\right)$ $\mathord{\text{\_}}$, parameter $T$, define $\mathord{\text{ThetaObject}}\left(\mathord{\text{\_}}, T\right)$ as $T \longrightarrow Z$.

$$
\mathord{\text{ThetaObject}}\left(\mathord{\text{\_}}, T\right) = T \longrightarrow Z
$$

**Lean declaration (line 158)**

```lean
abbrev ThetaObject (_ : ThetaFamily D Z τ) T := T ⟶ Z
```

## `groupScheme`

> The group scheme with O_E-action of an object x over S: the pull-back of the abelian scheme
> of the family along x : S → base.

This declaration is shown in the original Lean. Unsupported symbol ,.

**Lean declaration (line 166)**

```lean
def groupScheme := X.A.pullback x deriving AddObj, ModuleObj (𝓞 E), IsAbelianScheme
```

## `toFamily`

> The projection from the abelian scheme of an object x to that of the family X, as a morphism
> over the base of X.

**Definition**

define $\mathord{\text{toFamily}}$ as $\mathord{\text{mapPullbackAdj}}\left(\mathord{\text{\_}}\right).\mathord{\text{counit}}\left(\mathord{\text{\_}}\right)$ with values of type $\mathord{\text{map}}\left(x, \mathord{\text{x.groupScheme}}\right) \longrightarrow \mathord{\text{X.A}}$.

$$
\mathord{\text{toFamily}} = \mathord{\text{mapPullbackAdj}}\left(\mathord{\text{\_}}\right).\mathord{\text{counit}}\left(\mathord{\text{\_}}\right)
$$

**Lean declaration (line 170)**

```lean
def toFamily : map x x.groupScheme ⟶ X.A := (mapPullbackAdj _).counit _
```

## `isGroupBaseChange`

**Lemma**

$\mathord{\text{IsGroupBaseChange}}\left(\mathord{\text{\_}}, \mathord{\text{x.toFamily}}\right)$ holds.

$$
\mathord{\text{IsGroupBaseChange}}\left(\mathord{\text{\_}}, \mathord{\text{x.toFamily}}\right)
$$

**Lean declaration (line 172)**

```lean
lemma isGroupBaseChange : IsGroupBaseChange _ x.toFamily
```

## `smoothOfRelativeDimension`

**Typeclass instance**

provide an instance of $\mathord{\text{SmoothOfRelativeDimension}}\left(\mathord{\text{abelianDim}}\left(E, \mathord{\text{D.Index}}\right), \mathord{\text{x.groupScheme.hom}}\right)$.

$$
\mathord{\text{SmoothOfRelativeDimension}}\left(\mathord{\text{abelianDim}}\left(E, \mathord{\text{D.Index}}\right), \mathord{\text{x.groupScheme.hom}}\right)
$$

**Lean declaration (line 174)**

```lean
instance smoothOfRelativeDimension : SmoothOfRelativeDimension (abelianDim E D.Index)
  x.groupScheme.hom
```

## `lineBundle`

> The line bundle, with its coordinates, on the abelian scheme of an object: the pull-back of
> the bundle N of the family along the projection.

**Definition**

define $\mathord{\text{lineBundle}}$ as $\mathord{@}\mathord{\text{pull}}\left(\mathord{\text{\_}}, \mathord{\text{x.groupScheme.left}}, \mathord{\text{\_}}, \mathord{\text{X.N}}, \mathord{\text{x.toFamily.left}}\right)$.

$$
\mathord{\text{lineBundle}} = \mathord{@}\mathord{\text{pull}}\left(\mathord{\text{\_}}, \mathord{\text{x.groupScheme.left}}, \mathord{\text{\_}}, \mathord{\text{X.N}}, \mathord{\text{x.toFamily.left}}\right)
$$

**Lean declaration (line 181)**

```lean
def lineBundle := @pull _ x.groupScheme.left _ X.N x.toFamily.left
```

## `isProjEmbedding`

**Lemma**

$\mathord{\text{x.lineBundle.IsProjEmbedding}}\left(\mathord{\text{x.groupScheme.hom}}\right)$ holds.

$$
\mathord{\text{x.lineBundle.IsProjEmbedding}}\left(\mathord{\text{x.groupScheme.hom}}\right)
$$

**Lean declaration (line 183)**

```lean
lemma isProjEmbedding : x.lineBundle.IsProjEmbedding x.groupScheme.hom
```

## `levelPoints`

> The level points of an object: the O_E-linear map from the 𝔑-torsion of (𝔸_f / Ô)ⁿ to
> sections of its abelian scheme, pulled back from those of the family.

**Definition**

define $\mathord{\text{levelPoints}}$ as $\mathord{\text{x.isGroupBaseChange.pullSection}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{X.η}}\right)$.

$$
\mathord{\text{levelPoints}} = \mathord{\text{x.isGroupBaseChange.pullSection}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{X.η}}\right)
$$

**Lean declaration (line 188)**

```lean
def levelPoints := x.isGroupBaseChange.pullSection ∘ₗ X.η
```

## `levelPoints_comp_toFamily`

**Lemma**

For any parameter $l$, $\mathord{\text{x.levelPoints}}\left(l\right).\mathord{\text{left}} \gg \mathord{\text{x.toFamily.left}}$ equals $x \gg \mathord{\text{X.η}}\left(l\right).\mathord{\text{left}}$.

$$
\begin{gathered}
\forall\, l, \\
\mathord{\text{x.levelPoints}}\left(l\right).\mathord{\text{left}} \gg \mathord{\text{x.toFamily.left}} = x \gg \mathord{\text{X.η}}\left(l\right).\mathord{\text{left}}
\end{gathered}
$$

**Lean declaration (line 190)**

```lean
lemma levelPoints_comp_toFamily l : (x.levelPoints l).left ≫ x.toFamily.left = x ≫ (X.η l).left
```

## `hasClassLaws`

**Lemma**

$\mathord{\text{D.HasClassLaws}}\left(\mathord{\text{x.lineBundle.picClass}}\right)$ holds.

$$
\mathord{\text{D.HasClassLaws}}\left(\mathord{\text{x.lineBundle.picClass}}\right)
$$

**Lean declaration (line 193)**

```lean
lemma hasClassLaws :
  D.HasClassLaws x.lineBundle.picClass
```

## `pairing_pow_smul_adjoint`

> For an object x, an integer b, a natural number k and scheme-valued points y, z of its abelian
> scheme, ⟨(β − b)^k y, z⟩ = ⟨y, (β̄ − b)^k z⟩ for the pairing of [N].

**Lemma**

For any integer $b$, parameter $k$, parameter $T$, For any parameter of type $T \longrightarrow \mathord{\text{\_}}$ $y$, $z$, $\mathord{\text{x.lineBundle.picClass.pairing}}\left(\left(\mathord{\text{D.β}} - b\right)^{k} \cdot y, z\right)$ equals $\mathord{\text{x.lineBundle.picClass.pairing}}\left(y, \left(\mathord{\text{star}}\left(\mathord{\text{D.β}}\right) - b\right)^{k} \cdot z\right)$.

$$
\begin{gathered}
\forall\, b\in \mathbb{Z},\; k,\; T, \\
\forall\, y, z : T \longrightarrow \mathord{\text{\_}}, \\
\mathord{\text{x.lineBundle.picClass.pairing}}\left(\left(\mathord{\text{D.β}} - b\right)^{k} \cdot y, z\right) = \mathord{\text{x.lineBundle.picClass.pairing}}\left(y, \left(\mathord{\text{star}}\left(\mathord{\text{D.β}}\right) - b\right)^{k} \cdot z\right)
\end{gathered}
$$

**Lean declaration (line 199)**

```lean
lemma pairing_pow_smul_adjoint (b : ℤ) k {T} : ∀ y z : T ⟶ _,
  x.lineBundle.picClass.pairing ((D.β - b) ^ k • y) z =
  x.lineBundle.picClass.pairing y ((star D.β - b) ^ k • z)
```

## `IsPullbackAlong`

> The object x' over S' is the pull-back of the object x over S along b : S' → S: as maps to
> the base of the family, x' = x∘b.

**Definition of the proposition**

For any parameter of type $\mathord{\text{ThetaObject}}\left(X, \mathord{\text{\_}}\right)$ $x'$, $x$, $b \gg x$ equals $x'$.

$$
\begin{gathered}
\forall\, x', x : \mathord{\text{ThetaObject}}\left(X, \mathord{\text{\_}}\right), \\
b \gg x = x'
\end{gathered}
$$

**Lean declaration (line 212)**

```lean
abbrev IsPullbackAlong (x' x : ThetaObject X _) := b ≫ x = x'
```

## `schemeMap`

> For x' the pull-back of x along b, the S-morphism from the abelian scheme of x' to that of x
> that commutes with the projections to the family.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 220)**

```lean
def schemeMap : map b x'.groupScheme ⟶ x.groupScheme :=
  x.isGroupBaseChange.pointEquiv.symm (homMk x'.toFamily.left (by simp [h]))
```

## `comp_toFamily`

**Lemma**

$\mathord{\text{h.schemeMap.left}} \gg \mathord{\text{x.toFamily.left}}$ equals $\mathord{\text{x'.toFamily.left}}$.

$$
\mathord{\text{h.schemeMap.left}} \gg \mathord{\text{x.toFamily.left}} = \mathord{\text{x'.toFamily.left}}
$$

**Lean declaration (line 223)**

```lean
lemma comp_toFamily : h.schemeMap.left ≫ x.toFamily.left = x'.toFamily.left
```

## `isGroupBaseChange`

> If x' is the pull-back of x along b : S' → S, then `ThetaObject.IsPullbackAlong.schemeMap` makes
> the abelian scheme of x' the base change along b of that of x, O_E-linearly on points.

**Lemma**

$\mathord{\text{IsGroupBaseChange}}\left(b, \mathord{\text{h.schemeMap}}\right)$ holds.

$$
\mathord{\text{IsGroupBaseChange}}\left(b, \mathord{\text{h.schemeMap}}\right)
$$

**Lean declaration (line 228)**

```lean
lemma isGroupBaseChange : IsGroupBaseChange b h.schemeMap
```

## `lineBundle_eq_pull`

**Lemma**

$\mathord{\text{x'.lineBundle}}$ equals $\mathord{\text{x.lineBundle.pull}}\left(\mathord{\text{h.schemeMap.left}}\right)$.

$$
\mathord{\text{x'.lineBundle}} = \mathord{\text{x.lineBundle.pull}}\left(\mathord{\text{h.schemeMap.left}}\right)
$$

**Lean declaration (line 234)**

```lean
lemma lineBundle_eq_pull : x'.lineBundle = x.lineBundle.pull h.schemeMap.left
```

## `lineBundle_pow_eq_pull`

**Lemma**

For any parameter $m$, $\mathord{\text{x'.lineBundle.pow}}\left(m\right)$ equals $\mathord{\text{x.lineBundle.pow}}\left(m\right).\mathord{\text{pull}}\left(\mathord{\text{h.schemeMap.left}}\right)$.

$$
\begin{gathered}
\forall\, m, \\
\mathord{\text{x'.lineBundle.pow}}\left(m\right) = \mathord{\text{x.lineBundle.pow}}\left(m\right).\mathord{\text{pull}}\left(\mathord{\text{h.schemeMap.left}}\right)
\end{gathered}
$$

**Lean declaration (line 237)**

```lean
lemma lineBundle_pow_eq_pull m : x'.lineBundle.pow m = (x.lineBundle.pow m).pull h.schemeMap.left
```

## `levelPoints_eq_pullSection`

**Lemma**

For any parameter $l$, $\mathord{\text{x'.levelPoints}}\left(l\right)$ equals $\mathord{\text{h.isGroupBaseChange.pullSection}}\left(\mathord{\text{x.levelPoints}}\left(l\right)\right)$.

$$
\begin{gathered}
\forall\, l, \\
\mathord{\text{x'.levelPoints}}\left(l\right) = \mathord{\text{h.isGroupBaseChange.pullSection}}\left(\mathord{\text{x.levelPoints}}\left(l\right)\right)
\end{gathered}
$$

**Lean declaration (line 240)**

```lean
lemma levelPoints_eq_pullSection l : x'.levelPoints l = h.isGroupBaseChange.pullSection
  (x.levelPoints l)
```

## `exists_isPullbackAlong`

**Lemma**

There exists parameter $x'$ such that $\mathord{\text{IsPullbackAlong}}\left(b, x', x\right)$ holds.

$$
\exists\, x',\quad \mathord{\text{IsPullbackAlong}}\left(b, x', x\right)
$$

**Lean declaration (line 246)**

```lean
lemma exists_isPullbackAlong : ∃ x', IsPullbackAlong b x' x
```

## `baseHom`

> For an object x over Spec R, the ring homomorphism O_E → R induced by x and the structure
> morphism of the base of the family to Spec O_E.

**Definition**

define $\mathord{\text{baseHom}}$ as $\mathord{\text{preimage}}\left(y \gg \tau\right).\mathord{\text{hom}}$ with values of type $\mathord{\text{𝓞}}\left(E\right) \mathbin{\text{→+*}} R$.

$$
\mathord{\text{baseHom}} = \mathord{\text{preimage}}\left(y \gg \tau\right).\mathord{\text{hom}}
$$

**Lean declaration (line 250)**

```lean
def baseHom : 𝓞 E →+* R := (preimage (y ≫ τ)).hom
```

## `FullStructure`

> A full structure: an O_E-linear injection of (𝔸_f / Ô)ⁿ into sections extending the level
> points; for each ι : R → ℂ and some unit ε of Ẑ, lifts of m-torsion translations to N^m
> commute on coordinates up to c with ι(c) = ψ_f(εm·form).

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 255)**

```lean
structure FullStructure where
  torsionPoint : _root_.AdelicTorsion E D.Index →ₗ[𝓞 E] 𝟙_ _ ⟶ y.groupScheme
  injective : (⇑torsionPoint).Injective
  eta_eq l : y.levelPoints l = torsionPoint l
  weil_pairing (ι : R →+* ℂ) : ∃ ε : (Ô ℚ)ˣ, ∀ (m : ℕ) x z, m • torsionClass x = 0 →
    m • torsionClass z = 0 → ∃ c, ι c = ψf E (finAdeleIncl ℚ E ε * (m * xiForm D.ξ x z)) ∧ ∀ Φ Ψ,
    IsTranslationLift (y.lineBundle.pow m) (torsionPoint (torsionClass x)) Φ → IsTranslationLift _
    (torsionPoint (torsionClass z)) Ψ → ∀ h i, Φ (Ψ (coordSection h i)) =
    c • Ψ (Φ (coordSection h i))
```

## `IsPullbackAlong.baseHom_eq_comp`

**Lemma**

For any parameter of type $R \mathbin{\text{→+*}} K$ $\varphi$, parameter of type $\mathord{\text{ThetaObject}}\left(X, \mathord{\text{\_}}\right)$ $x$, $y$, parameter of type $\mathord{\text{y.IsPullbackAlong}}\left(\mathord{\text{specMap}}\left(\varphi\right), x\right)$ $e$, assuming $K$ is a commutative ring, $\mathord{\text{y.baseHom}}$ equals $\mathord{\text{φ.comp}}\left(\mathord{\text{x.baseHom}}\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{CommRing}}\left(K\right)\right],\; \varphi : R \mathbin{\text{→+*}} K,\; x, y : \mathord{\text{ThetaObject}}\left(X, \mathord{\text{\_}}\right),\; e : \mathord{\text{y.IsPullbackAlong}}\left(\mathord{\text{specMap}}\left(\varphi\right), x\right), \\
\mathord{\text{y.baseHom}} = \mathord{\text{φ.comp}}\left(\mathord{\text{x.baseHom}}\right)
\end{gathered}
$$

**Lean declaration (line 265)**

```lean
lemma IsPullbackAlong.baseHom_eq_comp [CommRing K] {φ : R →+* K} {x y : ThetaObject X _} (e :
  y.IsPullbackAlong (specMap φ) x) :
  y.baseHom = φ.comp x.baseHom
```

## `exists_tangent_log`

> For an object over a local ring with ρ(β) = b ∈ ℤ, some ω sends points x of A vanishing
> modulo a square-zero ideal into that ideal, additively, compatibly with base change, with
> ω(cx) = ρ(c)ω(x); and ω(x) = 0 forces (β̄ − b)x = 0.

This declaration is shown in the original Lean. The quantifier or function is missing arguments or a delimiter.

**Lean declaration (line 274)**

```lean
lemma exists_tangent_log {b : ℤ} (hb : y.baseHom (D.β - b) = 0) : ∃ ω : ∀ ⦃C⦄ ⦃_ : Spec C ⟶ _⦄,
  (_ ⟶ y.groupScheme) → C, ∀ ⦃C C' ψ⦄ [@IsSqZeroExt C C' ψ] ⦃t⦄ ⦃x : .mk t ⟶ y.groupScheme⦄,
  IsInfinitesimal ψ x → (∀ c, ω (c • x) = preimage t (y.baseHom c) * ω x) ∧
  (ω x = 0 → (star D.β - b) • x = 0) ∧ (∀ ⦃x'⦄, IsInfinitesimal ψ x' → ω (x + x') =
  ω x + ω x') ∧ ψ (ω x) = 0 ∧ ∀ ⦃D χ t'⦄ (a : .mk (t' : Spec D ⟶ _) ⟶ Over.mk t), a.left = Spec.map
  χ → ω (a ≫ x) = χ (ω x) := let ⟨V, z, m, ⟨J, M⟩, Y, ξ, k, E⟩ := X.signature b y
  ⟨fun _ _ x ↦ tangentCoords z ((star D.β - b) • y.isGroupBaseChange.pointEquiv x) k,
    fun _ _ ψ _ t x h ↦ by
  have T {x} : IsInfinitesimal .. → IsInfinitesimal ψ (y.isGroupBaseChange.pointEquiv (T :=
    .mk t) x) := y.isGroupBaseChange.pointEquiv.map_eq_zero_iff.2
  obtain ⟨⟨i, M⟩, N⟩ := M (map_preimage t =≫ _), (T h).smul _
  exact ⟨(by simp_all [smul_comm _ ·, M N, M (T h), baseHom, ← Matrix.map_mul, mul_vecMulVec,
    map_smul']), fun _ ↦ y.isGroupBaseChange.pointEquiv.injective
    (by simp_all [J.eq_zero_of_tangentCoords i N, M (T h), baseHom,
    (E.1.map _).mul_right_eq_zero, funext_iff, mulVec_apply_eq_sum, mul_assoc, vecMulVec,
    ← Finset.mul_sum]), fun _ h ↦ by simp [M N, (T h).smul], J.map_tangentCoords_eq_zero i N k,
    fun _ _ _ a e ↦ by simpa using! congrFun (J.tangentCoords_comp i N ((map y).2 a) e) k⟩⟩
```

## `FullStructure.exists_isTranslationLift`

**Lemma**

For any parameter of type $\mathord{\text{y.FullStructure}}$ $e$, parameter $m$, $l$, assuming $m \cdot l$ equals $0$ (denoted by $a$), There exists parameter $\Phi$ such that $\mathord{\text{IsTranslationLift}}\left(\mathord{\text{y.lineBundle.pow}}\left(m\right), \mathord{\text{e.torsionPoint}}\left(l\right), \Phi\right)$ holds.

$$
\begin{gathered}
\forall\, e : \mathord{\text{y.FullStructure}},\; m, l,\; a : m \cdot l = 0, \\
\exists\, \Phi,\quad \mathord{\text{IsTranslationLift}}\left(\mathord{\text{y.lineBundle.pow}}\left(m\right), \mathord{\text{e.torsionPoint}}\left(l\right), \Phi\right)
\end{gathered}
$$

**Lean declaration (line 292)**

```lean
lemma FullStructure.exists_isTranslationLift (e : y.FullStructure) {m l} (a : m • l = 0) : ∃ Φ,
  IsTranslationLift (y.lineBundle.pow m) (e.torsionPoint l) Φ
```

## `FullStructure.exists_pullback`

> Let R be a local ring, φ : R → ℂ a local homomorphism and y' the pull-back of the object y
> along φ. For every full structure on y, pulling back its sections gives a full structure on
> y'.

**Lemma**

For any parameter of type $\mathord{\text{y.FullStructure}}$ $e$, assuming an instance of $\mathord{\text{IsLocalHom}}\left(\varphi\right)$ is available, There exists parameter of type $\mathord{\text{y'.FullStructure}}$ $e'$ such that $\mathord{\text{e'.torsionPoint}}$ equals $\mathord{\text{h.isGroupBaseChange.pullSection}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{e.torsionPoint}}\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsLocalHom}}\left(\varphi\right)\right],\; e : \mathord{\text{y.FullStructure}}, \\
\exists\, e' : \mathord{\text{y'.FullStructure}},\quad \mathord{\text{e'.torsionPoint}} = \mathord{\text{h.isGroupBaseChange.pullSection}} \circ \mathord{\text{ₗ}}\left(\mathord{\text{e.torsionPoint}}\right)
\end{gathered}
$$

**Lean declaration (line 300)**

```lean
lemma FullStructure.exists_pullback [IsLocalHom φ] (e : y.FullStructure) : ∃ e' : y'.FullStructure,
  e'.torsionPoint = h.isGroupBaseChange.pullSection ∘ₗ e.torsionPoint
```

## Lean context

```lean
noncomputable section

section

open CategoryTheory Category AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
  Algebra TensorProduct HasRingHomProperty MorphismProperty RingHom Module Flat LinearMap
  IsLocalRing Over CommRingCat Ideal Scheme Spec IsLocalization AtPrime AddMonObj

end

section

open Int Complex AddSubgroup LinearMap ComplexConjugate CategoryTheory MonoidalCategory Module

variable {O} [CommRing O] [ValuativeArc O] {A} [AddObj A] {V V'} [FinComplexSpace V]
  [FinComplexSpace V'] (u : Uniformisation (O := O) A V)

end

open CategoryTheory AlgebraicGeometry MonoidalCategory NumberField Over LineBundle OverMorphism
  Matrix Spec Pic

variable {E} [Field E] [CMBase E] (D : PEL E)

attribute [instance] ThetaFamily.moduleObj ThetaFamily.isAbelianScheme ThetaFamily.relative_dim

variable {D} {S S' Z : Scheme} (b : S' ⟶ S) {τ} {X : ThetaFamily D Z τ} {R K} [CommRing R]

variable (x : ThetaObject X S) (y : ThetaObject X (Spec ⟨R⟩))

namespace ThetaObject

attribute [irreducible] groupScheme toFamily

namespace IsPullbackAlong

variable {b x x'} (h : IsPullbackAlong b x' x)

end IsPullbackAlong

variable [IsLocalRing R] {φ : R →+* ℂ} {y y'} (h : IsPullbackAlong (specMap φ) y' y)
```
