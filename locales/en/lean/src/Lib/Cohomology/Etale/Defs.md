# Mathematical notes on `Defs.lean`

Source file `src/Lib/Cohomology/Etale/Defs.lean`

Declarations identified: 49.
Declarations shown in the original Lean: 16.

See the Lean context at the end for file-level parameters and notation.

> Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
> result; see Lib.Cohomology.Etale.ContinuityAtlas).
> 
> This file: Cohomology as Ext of presheaves: equivalences, dense subfunctors, comparisons, fibre
> powers, additivity.

## `Instance 1`

> A functor is applied to an object.

**Typeclass instance**

provide an instance of $\mathord{\text{CoeFun}}\left(D \mathbin{\text{⥤}} T, \mathord{\text{\_}} \mapsto D \to T\right)$.

$$
\mathord{\text{CoeFun}}\left(D \mathbin{\text{⥤}} T, \mathord{\text{\_}} \mapsto D \to T\right)
$$

**Lean declaration (line 18)**

```lean
instance : CoeFun (D ⥤ T) fun _ ↦ D → T
```

## `Instance 2`

> A map of functors is applied to an object.

**Typeclass instance**

Given parameter of type $D \mathbin{\text{⥤}} T$ $F$, $G$, provide an instance of $\mathord{\text{CoeFun}}\left(F \longrightarrow G, \mathord{\text{\_}} \mapsto \forall\, A,\quad F\left(A\right) \longrightarrow G\left(A\right)\right)$.

$$
\mathord{\text{CoeFun}}\left(F \longrightarrow G, \mathord{\text{\_}} \mapsto \forall\, A,\quad F\left(A\right) \longrightarrow G\left(A\right)\right)
$$

**Lean declaration (line 21)**

```lean
instance {F G : D ⥤ T} : CoeFun (F ⟶ G) fun _ ↦ ∀ A, F A ⟶ G A
```

## `Instance 3`

> A subfunctor is applied to an object.

**Typeclass instance**

Given parameter of type $D \mathbin{\text{⥤}} \mathord{\text{\_}}$ $F$, provide an instance of $\mathord{\text{CoeFun}}\left(\mathord{\text{Subfunctor}}\left(F\right), \mathord{\text{\_}} \mapsto \forall\, A,\quad \mathord{\text{Set}}\left(F\left(A\right)\right)\right)$.

$$
\mathord{\text{CoeFun}}\left(\mathord{\text{Subfunctor}}\left(F\right), \mathord{\text{\_}} \mapsto \forall\, A,\quad \mathord{\text{Set}}\left(F\left(A\right)\right)\right)
$$

**Lean declaration (line 24)**

```lean
instance {F : D ⥤ _} : CoeFun (Subfunctor F) fun _ ↦ ∀ A, Set (F A)
```

## `AbFunctor`

> The category of covariant functors from C to abelian groups.

**Abbreviation**

define $\mathord{\text{AbFunctor}}$ as $C \mathbin{\text{⥤}} \mathord{\text{AddCommGrpCat}}.\{\text{1}\}$.

$$
\mathord{\text{AbFunctor}} = C \mathbin{\text{⥤}} \mathord{\text{AddCommGrpCat}}.\{\text{1}\}
$$

**Lean declaration (line 27)**

```lean
abbrev AbFunctor := C ⥤ AddCommGrpCat.{1}
```

## `HasH`

> The assertion that Ext groups in the category of functors from C to abelian groups exist,
> with values in a larger universe.

**Definition**

define $\mathord{\text{HasH}}$ as $\mathord{\text{HasExt}}.\{\text{2}\}\left(\mathord{\text{AbFunctor}}\left(C\right)\right)$.

$$
\mathord{\text{HasH}} = \mathord{\text{HasExt}}.\{\text{2}\}\left(\mathord{\text{AbFunctor}}\left(C\right)\right)
$$

**Lean declaration (line 31)**

```lean
@[reducible] def HasH := HasExt.{2} (AbFunctor C)
```

## `cech`

> For p: E → Y, the (m+1)-fold fibre power of E over Y: tuples of m+1 points of E(A) with the
> same image in Y(A).

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 37)**

```lean
def cech m := mk ({e : Fin (m + 1) → _ // ∀ i j, p.app · (e i) = p _ (e j)})
  fun f ↦ ↾fun e ↦ ⟨(E.map f <| e.1 ·), by simp; grind⟩
```

## `cech.proj`

> The projection from the (m+1)-fold fibre power of p: E → Y to E taking the j-th coordinate.

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 41)**

```lean
def cech.proj m (j : Fin (m + 1)) : cech p m ⟶ E where app _ := ↾(·.1 j)
```

## `sigma`

> For a family X_i of set-valued functors on C, the functor sending A to the disjoint union of
> the X_i(A).

This declaration is shown in the original Lean. Unsupported term ↾.

**Lean declaration (line 45)**

```lean
def sigma := mk (Σ i, X i ·) fun f ↦ ↾(⟨_, (X _).map f ·.2⟩)
```

## `sigma.ι`

> The inclusion of X_i into the disjoint union of the family of functors X.

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 48)**

```lean
def sigma.ι i : X i ⟶ sigma X where app _ := ↾(⟨i, ·⟩)
```

## `Instance 4`

**Typeclass instance**

provide an instance of $\mathord{\text{HasH}}\left(C\right)$.

$$
\mathord{\text{HasH}}\left(C\right)
$$

**Lean declaration (line 53)**

```lean
instance : HasH C
```

## `H`

> The group Ext^n(N,F) in the category of functors from C to abelian groups; for N = Z[Y] it
> is the cohomology H^n(Y,F).

**Abbreviation**

define $H$ as $\mathord{\text{Ext}}\left(N, F, n\right)$.

$$
H = \mathord{\text{Ext}}\left(N, F, n\right)
$$

**Lean declaration (line 57)**

```lean
abbrev H := Ext N F n
```

## `freeAb`

> The functor sending a set-valued functor Y on C to Z[Y], whose value at A is the free
> abelian group on Y(A).

**Definition**

define $\mathord{\text{freeAb}}$ as $\mathord{\text{whiskeringRight}}\,\ldots\left(\mathord{\text{free}}\right)$ with values of type $\left(D \mathbin{\text{⥤}} \mathord{\text{Type}}\left(1\right)\right) \mathbin{\text{⥤}} D \mathbin{\text{⥤}} \mathord{\text{Ab}}.\{\text{1}\}$.

$$
\mathord{\text{freeAb}} = \mathord{\text{whiskeringRight}}\,\ldots\left(\mathord{\text{free}}\right)
$$

**Lean declaration (line 61)**

```lean
def freeAb : (D ⥤ Type 1) ⥤ D ⥤ Ab.{1} := (whiskeringRight ..) free
```

## `liftCoeff`

> A functor from C to small abelian groups, regarded as taking values in abelian groups of the
> next universe.

**Definition**

Given parameter of type $C \mathbin{\text{⥤}} \mathord{\text{Ab}}.\{\text{0}\}$ $F$, define $\mathord{\text{liftCoeff}}\left(F\right)$ as $F \mathbin{\text{⋙}} \mathord{\text{uliftFunctor}}$ with values of type $\mathord{\text{AbFunctor}}\left(C\right)$.

$$
\mathord{\text{liftCoeff}}\left(F\right) = F \mathbin{\text{⋙}} \mathord{\text{uliftFunctor}}
$$

**Lean declaration (line 65)**

```lean
def liftCoeff (F : C ⥤ Ab.{0}) : AbFunctor C := F ⋙ uliftFunctor
```

## `reprFunctor`

> The contravariant functor sending an object A of C to the set-valued functor h_A = Hom(A,−),
> lifted to the next universe.

**Definition**

define $\mathord{\text{reprFunctor}}$ as $\mathord{@}\mathord{\text{uliftCoyoneda}}.\{\text{1}\}\left(C, \mathord{\text{\_}}\right)$.

$$
\mathord{\text{reprFunctor}} = \mathord{@}\mathord{\text{uliftCoyoneda}}.\{\text{1}\}\left(C, \mathord{\text{\_}}\right)
$$

**Lean declaration (line 69)**

```lean
def reprFunctor := @uliftCoyoneda.{1} C _
```

## `reprBy`

> The functor h_A = Hom(A,−) represented by the object A.

**Abbreviation**

Given parameter of type $C$ $A$, define $\mathord{\text{reprBy}}\left(A\right)$ as $\mathord{\text{reprFunctor}}\left(\left\langle A \right\rangle\right)$.

$$
\mathord{\text{reprBy}}\left(A\right) = \mathord{\text{reprFunctor}}\left(\left\langle A \right\rangle\right)
$$

**Lean declaration (line 72)**

```lean
abbrev reprBy (A : C) := reprFunctor ⟨A⟩
```

## `reprMap`

> For a morphism f: A → B of C, the map h_B → h_A of representable functors h_A = Hom(A,−)
> given by precomposition with f.

**Abbreviation**

Given parameter of type $C$ $A$, $B$, parameter of type $A \longrightarrow B$ $f$, define $\mathord{\text{reprMap}}\left(A, B, f\right)$ as $\mathord{\text{reprFunctor.map}}\left(\mathord{\text{f.op}}\right)$.

$$
\mathord{\text{reprMap}}\left(A, B, f\right) = \mathord{\text{reprFunctor.map}}\left(\mathord{\text{f.op}}\right)
$$

**Lean declaration (line 76)**

```lean
abbrev reprMap {A B : C} (f : A ⟶ B) := reprFunctor.map f.op
```

## `restrictAlong`

> For a functor φ: C' → C and any category D, the restriction functor N ↦ N∘φ from functors C
> → D to functors C' → D.

**Abbreviation**

define $\mathord{\text{restrictAlong}}$ as $\mathord{\text{whiskeringLeft}}\,\ldots\left(\varphi\right)$ with values of type $\left(C \mathbin{\text{⥤}} D\right) \mathbin{\text{⥤}} C' \mathbin{\text{⥤}} D$.

$$
\mathord{\text{restrictAlong}} = \mathord{\text{whiskeringLeft}}\,\ldots\left(\varphi\right)
$$

**Lean declaration (line 80)**

```lean
abbrev restrictAlong : (C ⥤ D) ⥤ C' ⥤ D := (whiskeringLeft ..) φ
```

## `H.map`

> For α: N' → N, the homomorphism Ext^n(N,F) → Ext^n(N',F) given by precomposition with α.

**Definition**

Given parameter $N$, $N'$, parameter $F$, parameter of type $N' \longrightarrow N$ $\alpha$, parameter $n$, define $\mathord{\text{H.map}}\left(N, N', F, \alpha, n\right)$ as $\mathord{\text{mk₀}}\left(\alpha\right).\mathord{\text{precomp}}\left(F, \mathord{\text{n.zero\_add}}\right)$ with values of type $\mathord{@}H\left(C, \mathord{\text{\_}}, N, F, n\right) \mathbin{\text{→+}} H\left(N', F, n\right)$.

$$
\mathord{\text{H.map}}\left(N, N', F, \alpha, n\right) = \mathord{\text{mk₀}}\left(\alpha\right).\mathord{\text{precomp}}\left(F, \mathord{\text{n.zero\_add}}\right)
$$

**Lean declaration (line 83)**

```lean
def H.map {N N'} F (α : N' ⟶ N) n : @H C _ N F n →+ H N' F n := (mk₀ α).precomp F n.zero_add
```

## `H.push`

> For β: F → F', the homomorphism Ext^n(N,F) → Ext^n(N,F') given by postcomposition with β.

**Definition**

Given parameter $F$, $F'$, parameter of type $F \longrightarrow F'$ $\beta$, parameter $n$, define $\mathord{\text{H.push}}\left(F, F', \beta, n\right)$ as $\mathord{\text{mk₀}}\left(\beta\right).\mathord{\text{postcomp}}\left(N, \mathord{\text{rfl}}\right)$ with values of type $H\left(N, F, n\right) \mathbin{\text{→+}} H\left(N, F', n\right)$.

$$
\mathord{\text{H.push}}\left(F, F', \beta, n\right) = \mathord{\text{mk₀}}\left(\beta\right).\mathord{\text{postcomp}}\left(N, \mathord{\text{rfl}}\right)
$$

**Lean declaration (line 86)**

```lean
def H.push {F F'} (β : F ⟶ F') n : H N F n →+ H N F' n := (mk₀ β).postcomp N rfl
```

## `H.pushHom`

> The additive map sending a morphism β: F → G to the induced homomorphism Ext^n(N,F) →
> Ext^n(N,G).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 90)**

```lean
def H.pushHom := mk' (@push _ _ N F G · n) (by simp [push, mk₀_add])
```

## `CoeffAction`

> An action of the ring R on the functor F, that is, a ring homomorphism from R to the
> endomorphism ring of F.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 94)**

```lean
class CoeffAction where act : R →+* End F
```

## `Instance 5`

**Typeclass instance**

Given an instance of $\mathord{\text{CoeffAction}}\left(R, F\right)$ is available, parameter $n$, provide an instance of $\mathord{\text{Module}}\left(R, H\left(N, F, n\right)\right)$.

$$
\mathord{\text{Module}}\left(R, H\left(N, F, n\right)\right)
$$

**Lean declaration (line 96)**

```lean
instance [CoeffAction R F] n : Module R (H N F n)
```

## `IsCohomEquiv`

> α: N' → N is an equivalence for F: the pull-back Ext^n(N,F) → Ext^n(N',F) is bijective for
> every n.

**Definition**

Given parameter $N$, $N'$, parameter $\alpha$, define $\mathord{\text{IsCohomEquiv}}\left(N, N', \alpha\right)$ as $\forall\, n,\quad \mathord{\text{Bijective}}\left(\mathord{@}\mathord{\text{H.map}}\left(C, \mathord{\text{\_}}, N, N', F, \alpha, n\right)\right)$.

$$
\mathord{\text{IsCohomEquiv}}\left(N, N', \alpha\right) = \forall\, n,\quad \mathord{\text{Bijective}}\left(\mathord{@}\mathord{\text{H.map}}\left(C, \mathord{\text{\_}}, N, N', F, \alpha, n\right)\right)
$$

**Lean declaration (line 102)**

```lean
def IsCohomEquiv {N N'} α := ∀ n, Bijective (@H.map C _ N N' F α n)
```

## `Comparison`

> A comparison from F on C to F' on C': a functor φ: C' → C with a natural transformation β:
> F∘φ → F'.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 106)**

```lean
structure Comparison (F' : AbFunctor C') where of :: (φ) coeffHom : φ ⋙ F ⟶ F'
```

## `Comparison.id`

> The comparison from F to itself given by the identity functor of C and the identity of F.

This declaration is shown in the original Lean. Unsupported term 𝟭.

**Lean declaration (line 109)**

```lean
abbrev Comparison.id := of (𝟭 C) (𝟙 F)
```

## `Comparison.pull`

> For a comparison (φ,β) and α: N' → N∘φ, the homomorphism Ext^n(N,F) → Ext^n(N',F') obtained
> by restricting along φ, pushing by β and pulling by α.

**Definition**

Given parameter $F$, $F'$, parameter of type $\mathord{\text{Comparison}}\left(F, F'\right)$ $c$, parameter of type $\mathord{\text{AbFunctor}}\left(C\right)$ $N$, parameter of type $\mathord{\text{AbFunctor}}\left(C'\right)$ $N'$, parameter of type $N' \longrightarrow \mathord{\text{c.φ}} \mathbin{\text{⋙}} N$ $\alpha$, parameter $n$, define $\mathord{\text{Comparison.pull}}\left(F, F', c, N, N', \alpha, n\right)$ as $\mathord{\text{H.map}}\left(\mathord{\text{\_}}, \alpha, n\right).\mathord{\text{comp}}\left(\mathord{\text{H.push}}\left(\mathord{\text{\_}}, \mathord{\text{c.coeffHom}}, n\right).\mathord{\text{comp}}\left(\mathord{\text{restrictAlong}}\left(\mathord{\text{\_}}\right).\mathord{\text{mapExtAddHom}}\,\ldots\right)\right)$ with values of type $H\left(N, F, n\right) \mathbin{\text{→+}} H\left(N', F', n\right)$.

$$
\mathord{\text{Comparison.pull}}\left(F, F', c, N, N', \alpha, n\right) = \mathord{\text{H.map}}\left(\mathord{\text{\_}}, \alpha, n\right).\mathord{\text{comp}}\left(\mathord{\text{H.push}}\left(\mathord{\text{\_}}, \mathord{\text{c.coeffHom}}, n\right).\mathord{\text{comp}}\left(\mathord{\text{restrictAlong}}\left(\mathord{\text{\_}}\right).\mathord{\text{mapExtAddHom}}\,\ldots\right)\right)
$$

**Lean declaration (line 113)**

```lean
def Comparison.pull {F F'} (c : Comparison F F') {N : AbFunctor C} {N' : AbFunctor C'} (α :
  N' ⟶ c.φ ⋙ N) n : H N F n →+
  H N' F' n := (H.map _ α n).comp ((H.push _ c.coeffHom n).comp ((restrictAlong _).mapExtAddHom ..))
```

## `toArrowFunctor`

> The functor sending a natural transformation p between functors D → T to the functor A ↦ p_A
> from D to the category of arrows of T.

**Definition**

Given parameter $T$, an instance of $\mathord{\text{Category}} \cdot T$ is available, define $\mathord{\text{toArrowFunctor}}\left(T\right)$ as $\left(\mathord{\text{evaluation}}\left(D, T\right) \mathbin{\text{⋙}} \mathord{\text{mapArrowFunctor}}\,\ldots\right).\mathord{\text{flip}}$.

$$
\mathord{\text{toArrowFunctor}}\left(T\right) = \left(\mathord{\text{evaluation}}\left(D, T\right) \mathbin{\text{⋙}} \mathord{\text{mapArrowFunctor}}\,\ldots\right).\mathord{\text{flip}}
$$

**Lean declaration (line 119)**

```lean
def toArrowFunctor {T} [Category* T] := (evaluation D T ⋙ mapArrowFunctor ..).flip
```

## `cechFunctor`

> The functor sending a map p: E → Y of set-valued functors on C to the (m+1)-fold fibre power
> of E over Y.

**Definition**

Given parameter $m$, define $\mathord{\text{cechFunctor}}\left(m\right)$ as $\mathord{\text{toArrowFunctor}} \mathbin{\text{⋙}} \mathord{\text{whiskeringRight}}\left(C\,\ldots, \mathord{\text{cech}}\left(\mathord{\text{Arrow.leftToRight}}, m\right)\right)$.

$$
\mathord{\text{cechFunctor}}\left(m\right) = \mathord{\text{toArrowFunctor}} \mathbin{\text{⋙}} \mathord{\text{whiskeringRight}}\left(C\,\ldots, \mathord{\text{cech}}\left(\mathord{\text{Arrow.leftToRight}}, m\right)\right)
$$

**Lean declaration (line 123)**

```lean
def cechFunctor m := toArrowFunctor ⋙ (whiskeringRight C ..) (cech Arrow.leftToRight m)
```

## `fibreProd`

> For u: W → Y and p: E → Y, the fibre product W ×_Y E: pairs in W(A) × E(A) with the same
> image in Y(A).

This declaration is shown in the original Lean. Unsupported term /.

**Lean declaration (line 127)**

```lean
def fibreProd := mk ({x // u.app · x.1 = p _ x.2})
  fun f ↦ ↾fun x ↦ ⟨(W.map f x.1.1, E.map f x.1.2), by aesop⟩
```

## `fibreProd.fst`

> The first projection W ×_Y E → W from the fibre product of u: W → Y and p: E → Y.

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 131)**

```lean
def fibreProd.fst : fibreProd u p ⟶ W where app _ := ↾(·.1.1)
```

## `fibreProd.snd`

> The second projection W ×_Y E → E from the fibre product of u: W → Y and p: E → Y.

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 134)**

```lean
def fibreProd.snd : fibreProd u p ⟶ E where app _ := ↾(·.1.2)
```

## `pointMap`

> The map h_A → Y corresponding to a point y of Y(A) by the Yoneda lemma.

**Definition**

Given parameter $A$, parameter of type $Y\left(A\right)$ $y$, define $\mathord{\text{pointMap}}\left(A, y\right)$ as $\mathord{\text{uliftCoyonedaEquiv.symm}}\left(y\right)$ with values of type $\mathord{\text{reprBy}}\left(A\right) \longrightarrow Y$.

$$
\mathord{\text{pointMap}}\left(A, y\right) = \mathord{\text{uliftCoyonedaEquiv.symm}}\left(y\right)
$$

**Lean declaration (line 137)**

```lean
def pointMap {A} (y : Y A) : reprBy A ⟶ Y := uliftCoyonedaEquiv.symm y
```

## `sigma.desc`

> For maps f_i: X_i → Y of set-valued functors, the map from the disjoint union of the X_i to
> Y that is f_i on X_i.

This declaration is shown in the original Lean. Unsupported term ↾.

**Lean declaration (line 141)**

```lean
def sigma.desc {ι X} (f : ∀ i : ι, X i ⟶ Y) : sigma X ⟶ Y :=
  ⟨fun A ↦ ↾(f _ A ·.2), by aesop (add simp sigma)⟩
```

## `CategoryTheory.Subfunctor.whisker`

> For a subfunctor U of Y and φ: C' → C, the subfunctor U∘φ of Y∘φ.

**Definition**

define $\mathord{\text{CategoryTheory.Subfunctor.whisker}}$ as $\left\langle \mathord{\text{\_}}, \mathord{\text{\_}} \mapsto \mathord{\text{U.map}}\left(\mathord{\text{\_}}\right) \right\rangle$ with values of type $\mathord{\text{Subfunctor}}\left(\varphi \mathbin{\text{⋙}} Y\right)$.

$$
\mathord{\text{CategoryTheory.Subfunctor.whisker}} = \left\langle \mathord{\text{\_}}, \mathord{\text{\_}} \mapsto \mathord{\text{U.map}}\left(\mathord{\text{\_}}\right) \right\rangle
$$

**Lean declaration (line 145)**

```lean
def CategoryTheory.Subfunctor.whisker : Subfunctor (φ ⋙ Y) := ⟨_, fun _ ↦ U.map _⟩
```

## `IsCohomDense`

> The subfunctor U of Y is dense for F: for every point h_A → Y, the inclusion of the preimage
> of U in h_A is an equivalence for F.

**Definition**

define $\mathord{\text{IsCohomDense}}$ as $\forall\, A, y,\quad \mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{freeAb.map}}\left(\mathord{\text{U.preimage}}\left(\mathord{\text{pointMap}}\left(\left(A := A\right), y\right)\right).\iota\right)\right)$.

$$
\mathord{\text{IsCohomDense}} = \forall\, A, y,\quad \mathord{\text{IsCohomEquiv}}\left(F, \mathord{\text{freeAb.map}}\left(\mathord{\text{U.preimage}}\left(\mathord{\text{pointMap}}\left(\left(A := A\right), y\right)\right).\iota\right)\right)
$$

**Lean declaration (line 149)**

```lean
def IsCohomDense := ∀ A y, IsCohomEquiv F (freeAb.map (U.preimage (pointMap (A := A) y)).ι)
```

## `IsIdemQuotient`

> π: A → B is universal among the morphisms f from A with ι(f)(e) = 0, and ι(π) is surjective
> with kernel contained in the ideal (e).

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 153)**

```lean
def IsIdemQuotient {A B} e π := @ι.map A B π e = 0 ∧ (∀ B' f, @ι.map A B' f e = 0 →
  ∃! g, π ≫ g = f) ∧ Surjective (ι.map π) ∧ RingHom.ker (ι.map π).hom ≤ .span {e}
```

## `HasPartitions`

> Each idempotent e ≠ 1 of ι(A) has a `IsIdemQuotient` A → B, and ι(A) ≅ ι(B₁) × ι(B₂) via
> maps A → B₁, B₂ implies F(A) ≅ F(B₁) × F(B₂).

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 158)**

```lean
structure HasPartitions where
  exists_quotient A e : IsIdempotentElem e → e ≠ 1 → ∃ B π, @IsIdemQuotient _ _ ι A B e π
  bijective_prod {A B₁ B₂} π₁ π₂ : Bijective (fun x ↦ (@ι.map A B₁ π₁ x, @ι.map A B₂ π₂ x)) →
    Bijective fun x ↦ (F.map π₁ x, F.map π₂ x)
```

## `IsLocallyEverything`

> For every y ∈ Y(A) and maximal ideal m of ι(A), some a ∉ m has: y maps into U along every A
> → B making a invertible.

**Definition of the proposition**

For any parameter $A$, $y$, $m$, if $\mathord{\text{Ideal.IsMaximal}}\left(m\right)$ holds, then There exists parameter $a$ such that $a$ does not belong to $m$ and (For any parameter $B$, $f$, if $\mathord{\text{IsUnit}}\left(\mathord{@}\mathord{\text{ι.map}}\left(A, B, f, a\right)\right)$ holds, then $\mathord{\text{Y.map}}\left(f, y\right)$ belongs to $U\left(B\right)$).

$$
\begin{gathered}
\forall\, A, y, m, \\
\mathord{\text{Ideal.IsMaximal}}\left(m\right)\;\Longrightarrow \\
\exists\, a,\quad a \notin m \land \left(\forall\, B, f,\quad \mathord{\text{IsUnit}}\left(\mathord{@}\mathord{\text{ι.map}}\left(A, B, f, a\right)\right) \Longrightarrow \mathord{\text{Y.map}}\left(f, y\right) \in U\left(B\right)\right)
\end{gathered}
$$

**Lean declaration (line 165)**

```lean
abbrev IsLocallyEverything := ∀ A y m, Ideal.IsMaximal m → ∃ a ∉ m, ∀ B f, IsUnit (@ι.map A B f a) →
  Y.map f y ∈ U B
```

## `HasZariskiDescent`

> Zariski descent for F: U ⊂ Y is dense (`IsCohomDense`) if for each y in Y(X) and maximal ideal m
> of ι(X), some f ∉ m puts y into U along every X → X' inverting f.

**Definition**

define $\mathord{\text{HasZariskiDescent}}$ as $\forall\, Y, U,\quad \mathord{\text{IsLocallyEverything}}\left(\iota, U\right) \Longrightarrow \mathord{@}\mathord{\text{IsCohomDense}}\left(C, \mathord{\text{\_}}, Y, F, U\right)$.

$$
\mathord{\text{HasZariskiDescent}} = \forall\, Y, U,\quad \mathord{\text{IsLocallyEverything}}\left(\iota, U\right) \Longrightarrow \mathord{@}\mathord{\text{IsCohomDense}}\left(C, \mathord{\text{\_}}, Y, F, U\right)
$$

**Lean declaration (line 170)**

```lean
def HasZariskiDescent := ∀ ⦃Y U⦄, IsLocallyEverything ι U → @IsCohomDense C _ Y F U
```

## `IsLocallyEverything.whisker`

**Lemma**

For any parameter $\iota$, $U$, parameter of type $\mathord{@}\mathord{\text{IsLocallyEverything}}\left(C, \mathord{\text{\_}}, Y, \iota, U\right)$ $h$, $\mathord{\text{IsLocallyEverything}}\left(\varphi \mathbin{\text{⋙}} \iota, \mathord{\text{U.whisker}}\left(\varphi\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \iota, U,\; h : \mathord{@}\mathord{\text{IsLocallyEverything}}\left(C, \mathord{\text{\_}}, Y, \iota, U\right), \\
\mathord{\text{IsLocallyEverything}}\left(\varphi \mathbin{\text{⋙}} \iota, \mathord{\text{U.whisker}}\left(\varphi\right)\right)
\end{gathered}
$$

**Lean declaration (line 172)**

```lean
lemma IsLocallyEverything.whisker {ι U} (h : @IsLocallyEverything C _ Y ι U) :
  IsLocallyEverything (φ ⋙ ι) (U.whisker φ)
```

## `IsPointwiseSurjective`

> The property of p: E → Y that E(A) → Y(A) is surjective for every object A.

**Definition**

define $\mathord{\text{IsPointwiseSurjective}}$ as $\forall\, A,\quad \mathord{\text{Surjective}}\left(p\left(A\right)\right)$.

$$
\mathord{\text{IsPointwiseSurjective}} = \forall\, A,\quad \mathord{\text{Surjective}}\left(p\left(A\right)\right)
$$

**Lean declaration (line 176)**

```lean
def IsPointwiseSurjective := ∀ A, Surjective (p A)
```

## `freeAbMap`

> For u: Y' → Y∘φ, the induced map of free abelian group functors Z[Y'] → Z[Y]∘φ.

**Abbreviation**

Given parameter $Y$, $Y'$, parameter of type $Y' \longrightarrow \varphi \mathbin{\text{⋙}} Y$ $u$, define $\mathord{\text{freeAbMap}}\left(Y, Y', u\right)$ as $\mathord{\text{freeAb.map}}\left(u\right)$ with values of type $\mathord{\text{freeAb}}\left(Y'\right) \longrightarrow \varphi \mathbin{\text{⋙}} \mathord{\text{freeAb}}\left(Y\right)$.

$$
\mathord{\text{freeAbMap}}\left(Y, Y', u\right) = \mathord{\text{freeAb.map}}\left(u\right)
$$

**Lean declaration (line 181)**

```lean
abbrev freeAbMap {Y Y'} (u : Y' ⟶ φ ⋙ Y) : freeAb Y' ⟶ φ ⋙ freeAb Y := freeAb.map u
```

## `IsComparableRing`

> For f: A → R, R a ring: any a, b in R have an idempotent e of A with a ∣ f(e)b and b ∣ (1 −
> f(e))a.

**Definition of the proposition**

For any parameter $A$, parameter of type $A \to R$ $f$, assuming an instance of $\mathord{\text{Mul}}\left(A\right)$ is available, For any parameter $a$, $b$, There exists parameter $e$ such that $\mathord{\text{IsIdempotentElem}}\left(e\right)$ holds and ($a$ divides $f\left(e\right) \cdot b$ and $b$ divides $\left(1 - f\left(e\right)\right) \cdot a$).

$$
\begin{gathered}
\forall\, A,\; \left[\mathord{\text{Mul}}\left(A\right)\right],\; f : A \to R, \\
\forall\, a, b, \\
\exists\, e,\quad \mathord{\text{IsIdempotentElem}}\left(e\right) \land a \mid f\left(e\right) \cdot b \land b \mid \left(1 - f\left(e\right)\right) \cdot a
\end{gathered}
$$

**Lean declaration (line 185)**

```lean
def IsComparableRing {A} [Mul A] (f : A → R) :=
  ∀ a b, ∃ e, IsIdempotentElem e ∧ a ∣ f e * b ∧ b ∣ (1 - f e) * a
```

## `Cancels`

> ∑ m_i h_i = 0 for every family h_i in an abelian group depending only on v_i; equivalently,
> the integers m_i sum to zero on every fibre of v.

**Definition of the proposition**

For any parameter of type $I \to \mathbb{Z}$ $m$, parameter of type $I \to V$ $v$, $\sum_{i} m\left(i\right) \cdot \mathord{\text{of}}\left(v\left(i\right)\right)$ equals $0$.

$$
\begin{gathered}
\forall\, m : I \to \mathbb{Z},\; v : I \to V, \\
\sum_{i} m\left(i\right) \cdot \mathord{\text{of}}\left(v\left(i\right)\right) = 0
\end{gathered}
$$

**Lean declaration (line 190)**

```lean
def Cancels (m : I → ℤ) (v : I → V) := ∑ i, m i • of (v i) = 0
```

## `Cancels.mono`

**Lemma**

For any parameter $m$, $v$, $v'$, parameter of type $\mathord{@}\mathord{\text{Cancels}}\left(I, V, \mathord{\text{\_}}, m, v\right)$ $h$, parameter of type $\mathord{\text{FactorsThrough}}\left(v', v\right)$ $H$, $\mathord{@}\mathord{\text{Cancels}}\left(I, V', \mathord{\text{\_}}, m, v'\right)$ holds.

$$
\begin{gathered}
\forall\, m, v, v',\; h : \mathord{@}\mathord{\text{Cancels}}\left(I, V, \mathord{\text{\_}}, m, v\right),\; H : \mathord{\text{FactorsThrough}}\left(v', v\right), \\
\mathord{@}\mathord{\text{Cancels}}\left(I, V', \mathord{\text{\_}}, m, v'\right)
\end{gathered}
$$

**Lean declaration (line 192)**

```lean
lemma Cancels.mono {m v v'} (h : @Cancels I V _ m v) (H : FactorsThrough v' v) : @Cancels I V' _
    m v'
```

## `piAbFunctor`

> For a family F_i of abelian-group-valued functors on C, the functor sending A to the product
> of the groups F_i(A).

**Definition**

define $\mathord{\text{piAbFunctor}}$ as $\mathord{\text{.mk}}\left(\mathord{\text{\_}}, f \mapsto \mathord{\text{ofHom}}\left(\left(\mathord{\text{.piMap}}\left(\left(F\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.map}}\left(f\right) \mathbin{|\!>} \mathord{\text{.hom}}\right)\right)\right)\right)\right)$ with values of type $\mathord{\text{AbFunctor}}\left(C\right)$.

$$
\mathord{\text{piAbFunctor}} = \mathord{\text{.mk}}\left(\mathord{\text{\_}}, f \mapsto \mathord{\text{ofHom}}\left(\left(\mathord{\text{.piMap}}\left(\left(F\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.map}}\left(f\right) \mathbin{|\!>} \mathord{\text{.hom}}\right)\right)\right)\right)\right)
$$

**Lean declaration (line 197)**

```lean
def piAbFunctor : AbFunctor C := .mk _ fun f ↦ ofHom (.piMap (F · |>.map f |>.hom))
```

## `piAbFunctor.π`

> The projection from the product of the family of functors to its i-th factor F_i.

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 200)**

```lean
def piAbFunctor.π i : piAbFunctor F ⟶ F i where app _ := ofHom (Pi.evalAddMonoidHom ..)
```

## `AllBijective`

> For a family of maps f_i : A_i → B_i, the assertion that every f_i is bijective.

**Abbreviation**

Given parameter $\iota$, parameter of type $\iota \to \mathord{\text{Type*}}$ $A$, $B$, parameter of type $\forall\, i,\quad A\left(i\right) \Longrightarrow B\left(i\right)$ $f$, define $\mathord{\text{AllBijective}}\left(\iota, A, B, f\right)$ as $\forall\, i,\quad \mathord{\text{Bijective}}\left(f\left(i\right)\right)$.

$$
\mathord{\text{AllBijective}}\left(\iota, A, B, f\right) = \forall\, i,\quad \mathord{\text{Bijective}}\left(f\left(i\right)\right)
$$

**Lean declaration (line 203)**

```lean
abbrev AllBijective {ι} {A B : ι → Type*} (f : ∀ i, A i → B i) := ∀ i, Bijective (f i)
```

## `isoOfAppBijective`

> A natural transformation γ: F → G that is bijective on every object, as an isomorphism F ≅
> G; the target is a concrete category whose forgetful functor reflects isomorphisms.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 207)**

```lean
abbrev isoOfAppBijective {C} [Category C] {P T} [∀ X Y, FunLike (P X Y) ..] {F G : C ⥤ D}
  [@ConcreteCategory D _ P T _] [(forget D).ReflectsIsomorphisms] (γ : F ⟶ G) (h : AllBijective (γ
  ·)) := @asIso _ _ _ _ γ (by simpa [γ.isIso_iff_isIso_app, ConcreteCategory.isIso_iff_bijective])
```

## Lean context

```lean
noncomputable section

open CategoryTheory Functor AddCommGrpCat AddMonoidHom Function Abelian Ext FreeAbelianGroup

variable (C) {C'} [Category.{0,1} C] [Category.{0,1} C'] {D T : Type*} [Category* D] [Category* T]

variable {C} {Y E : D ⥤ Type 1} (p : E ⟶ Y) {J : Type 1} (X : J → C ⥤ Type 1)

variable {Y E W : C ⥤ Type 1} (ι : C ⥤ CommRingCat.{0}) (R) [Ring R] (N F G : AbFunctor C) (n : ℕ)
  (U : Subfunctor Y) (φ : C' ⥤ C) (u : W ⟶ Y) (p : E ⟶ Y)

variable {R φ} {ι : Type} (F : ι → AbFunctor C) {I V V'} [Fintype I]
```
