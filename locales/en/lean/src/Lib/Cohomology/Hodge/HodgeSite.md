# Mathematical notes on `HodgeSite.lean`

Source file `src/Lib/Cohomology/Hodge/HodgeSite.lean`

Declarations identified: 38.
Declarations shown in the original Lean: 13.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of commutative and general algebra (textbook or folklore).
> 
> Part of: Class of the diagonal and Künneth surjectivity in Hodge cohomology (Grothendieck symbols)
> (known result; see Lib.Cohomology.Hodge.FixedPointFormula).
> 
> This file: Ext classes of cocycles of functors; connecting classes commute up to sign. Hodge
> cohomology as Ext on pairs (algebra, free module); scaling, base change, charts.

## `TotalH.extClass_sign_comm`

> Let 0 → ΨK → ΞK → ΦK → 0 be short exact, naturally in K, with Φ, Ψ exact. For x in
> Ext^a(F,G), Φ(x) followed by the extension class at G equals (−1)^a times the extension
> class at F followed by Ψ(x).

**Lemma**

For any parameter of type $\mathord{\text{\_}} \mathbin{\text{⥤}} \mathord{\text{AbFunctor}}\left(C\right)$ $\Psi$, $\Xi$, $\Phi$, parameter of type $\Psi \longrightarrow \Xi$ $i$, parameter of type $\Xi \longrightarrow \Phi$ $p$, parameter of type $\forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}}$ $w$, parameter of type $\forall\, K,\quad \mathord{\text{ShortExact}}\left(\left\langle i\left(K\right), p\left(K\right), w\left(K\right) \right\rangle\right)$ $h$, parameter $a$, parameter $x$, assuming an instance of $\mathord{\text{IsExactFunctor}}\left(\Phi\right)$ is available and an instance of $\mathord{\text{IsExactFunctor}}\left(\Psi\right)$ is available and an instance of $\mathord{\text{Ξ.Additive}}$ is available, $\mathord{\text{comp}}\left(\mathord{\text{map}}\left(\Phi, \mathord{\text{.of}}\left(\mathord{\text{\_}}, a, x\right)\right), h\left(G\right).\mathord{\text{extClass.toTotalH}}\right)$ equals $\left(-1\right)^{a} \cdot \mathord{\text{comp}}\left(h\left(F\right).\mathord{\text{extClass.toTotalH}}, \mathord{\text{map}}\left(\Psi, \mathord{\text{x.toTotalH}}\right)\right)$.

$$
\begin{gathered}
\forall\, \Psi, \Xi, \Phi : \mathord{\text{\_}} \mathbin{\text{⥤}} \mathord{\text{AbFunctor}}\left(C\right),\; \left[\mathord{\text{IsExactFunctor}}\left(\Phi\right)\right],\; \left[\mathord{\text{IsExactFunctor}}\left(\Psi\right)\right],\; \left[\mathord{\text{Ξ.Additive}}\right],\; i : \Psi \longrightarrow \Xi,\; p : \Xi \longrightarrow \Phi,\; w : \forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}},\; h : \forall\, K,\quad \mathord{\text{ShortExact}}\left(\left\langle i\left(K\right), p\left(K\right), w\left(K\right) \right\rangle\right),\; a,\; x, \\
\mathord{\text{comp}}\left(\mathord{\text{map}}\left(\Phi, \mathord{\text{.of}}\left(\mathord{\text{\_}}, a, x\right)\right), h\left(G\right).\mathord{\text{extClass.toTotalH}}\right) = \left(-1\right)^{a} \cdot \mathord{\text{comp}}\left(h\left(F\right).\mathord{\text{extClass.toTotalH}}, \mathord{\text{map}}\left(\Psi, \mathord{\text{x.toTotalH}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
lemma TotalH.extClass_sign_comm {Ψ Ξ Φ : _ ⥤ AbFunctor C} [IsExactFunctor Φ] [IsExactFunctor Ψ]
  [Ξ.Additive] {i : Ψ ⟶ Ξ} {p : Ξ ⟶ Φ} {w : ∀ _, _}
  (h : ∀ K, ShortExact ⟨i K, p K, w K⟩) {a} x : comp (map Φ (.of _ a x)) (h G).extClass.toTotalH =
  (-1) ^ a • comp (h F).extClass.toTotalH (map Ψ x.toTotalH)
```

## `abTensor_shortExact`

> A short exact sequence 0 → G' → E → G → 0 of functors to abelian groups, G with flat values,
> stays short exact after pointwise tensor product with any K.

**Lemma**

For any parameter of type $\mathord{\text{AbFunctor}}\left(C\right)$ $G'$, parameter $E$, $f$, $g$, $w$, parameter of type $\mathord{\text{ShortExact}}\left(\mathord{@}\mathord{\text{mk}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, G', E, G, f, g, w\right)\right)$ $\mathord{\text{hS}}$, parameter $K$, assuming an instance of $\mathord{\text{HasFlatValues}}\left(G\right)$ is available, $\mathord{\text{ShortExact}}\left(\left\langle \mathord{\text{abTensor.flip.map}}\left(f, K\right), \mathord{\text{abTensor.flip.map}}\left(g, K\right), \mathord{\text{zero}}\left(\mathord{\text{ShortComplex.map}}\left(\left\langle f, g, w \right\rangle, \mathord{\text{\_}}\right)\right) \right\rangle\right)$ holds.

$$
\begin{gathered}
\forall\, G' : \mathord{\text{AbFunctor}}\left(C\right),\; \left[\mathord{\text{HasFlatValues}}\left(G\right)\right],\; E, f, g, w,\; \mathord{\text{hS}} : \mathord{\text{ShortExact}}\left(\mathord{@}\mathord{\text{mk}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}}, G', E, G, f, g, w\right)\right),\; K, \\
\mathord{\text{ShortExact}}\left(\left\langle \mathord{\text{abTensor.flip.map}}\left(f, K\right), \mathord{\text{abTensor.flip.map}}\left(g, K\right), \mathord{\text{zero}}\left(\mathord{\text{ShortComplex.map}}\left(\left\langle f, g, w \right\rangle, \mathord{\text{\_}}\right)\right) \right\rangle\right)
\end{gathered}
$$

**Lean declaration (line 45)**

```lean
lemma abTensor_shortExact {G' : AbFunctor C} [HasFlatValues G] {E f g w} (hS :
  ShortExact (@mk _ _ _ G' E G f g w)) K : ShortExact ⟨abTensor.flip.map f K, abTensor.flip.map g K,
  zero (ShortComplex.map ⟨f, g, w⟩ _)⟩
```

## `Gm`

> The multiplicative group: the functor sending a commutative ring R to its unit group R^×,
> written additively.

**Definition**

define $\mathord{\text{Gm}}$ as $\mathord{\text{liftCoeff}}\left(\mathord{\text{forget₂}}\,\ldots \mathbin{\text{⋙}} \mathord{\text{CommMonCat.units}} \mathbin{\text{⋙}} \mathord{\text{CommGrpCat.toAddCommGrp}}\right)$ with values of type $\mathord{\text{AbFunctor}}\left(\mathord{\text{CommRingCat}}\right)$.

$$
\mathord{\text{Gm}} = \mathord{\text{liftCoeff}}\left(\mathord{\text{forget₂}}\,\ldots \mathbin{\text{⋙}} \mathord{\text{CommMonCat.units}} \mathbin{\text{⋙}} \mathord{\text{CommGrpCat.toAddCommGrp}}\right)
$$

**Lean declaration (line 55)**

```lean
def Gm : AbFunctor CommRingCat :=
  liftCoeff (forget₂ .. ⋙ CommMonCat.units ⋙ CommGrpCat.toAddCommGrp)
```

## `Gm.ext`

**Lemma**

For any parameter $A$, parameter of type $\mathord{\text{Gm}}\left(A\right)$ $u$, $v$, $u$ equals $v$ if and only if $\mathord{\text{u.1.1}}$ equals $\mathord{\text{v.1.1}}$.

$$
\begin{gathered}
\forall\, A,\; u, v : \mathord{\text{Gm}}\left(A\right), \\
u = v \iff \mathord{\text{u.1.1}} = \mathord{\text{v.1.1}}
\end{gathered}
$$

**Lean declaration (line 58)**

```lean
lemma Gm.ext {A} {u v : Gm A} : u = v ↔ u.1.1 = v.1.1
```

## `Cocycle`

> A 1-cocycle from F to G: homomorphisms D(f): F(c) → G(d) for f: c → d, with D(gf) = G(g)D(f)
> + D(g)F(f).

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 62)**

```lean
structure Cocycle (F G : AbFunctor C) where
  component {c d} : (c ⟶ d) → (F c ⟶ _)
  cocycle_comp {c d e} f g : component (f ≫ g) =
    @component c d f ≫ G.map g + F.map f ≫ @component d e g
```

## `Cocycle.extension`

> For a cocycle D, the sequence G → E → F with E(c) = G(c) × F(c), where f acts by (y,x) ↦
> (G(f)y + D(f)x, F(f)x).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 69)**

```lean
@[local simp] def Cocycle.extension (D : Cocycle F G) : ShortComplex (AbFunctor C) := .mk (X₂ :=
  ⟨_, fun f ↦ ofHom (((G.map f).hom.coprod (D.component f).hom).prod
  ((F.map f).hom.comp (.snd ..))), by have := (D.cocycle_comp (𝟙 _) <| 𝟙 ·); aesop, by
  aesop (add simp [cocycle_comp, add_assoc])⟩) {app _ := ofHom (.inl ..)} {app _ := ofHom (.snd ..)}
```

## `Cocycle.shortExact_extension`

**Lemma**

For any parameter of type $\mathord{\text{Cocycle}}\left(F, G\right)$ $D$, $\mathord{\text{D.extension.ShortExact}}$ holds.

$$
\begin{gathered}
\forall\, D : \mathord{\text{Cocycle}}\left(F, G\right), \\
\mathord{\text{D.extension.ShortExact}}
\end{gathered}
$$

**Lean declaration (line 74)**

```lean
lemma Cocycle.shortExact_extension (D : Cocycle F G) :
  D.extension.ShortExact
```

## `Cocycle.cohomClass`

> For a cocycle D from F to G, the class in Ext^1(F,G) of its extension G → E → F, viewed in
> the total Ext group.

**Abbreviation**

Given parameter of type $\mathord{\text{Cocycle}}\left(F, G\right)$ $D$, define $\mathord{\text{Cocycle.cohomClass}}\left(D\right)$ as $\mathord{\text{Abelian.Ext.toTotalH}}\left(\mathord{\text{D.shortExact\_extension.extClass}}\right)$ with values of type $\mathord{\text{TotalH}}\left(F, G\right)$.

$$
\mathord{\text{Cocycle.cohomClass}}\left(D\right) = \mathord{\text{Abelian.Ext.toTotalH}}\left(\mathord{\text{D.shortExact\_extension.extClass}}\right)
$$

**Lean declaration (line 79)**

```lean
noncomputable abbrev Cocycle.cohomClass (D : Cocycle F G) : TotalH F G :=
  Abelian.Ext.toTotalH D.shortExact_extension.extClass
```

## `Cocycle.cohomClass_comp_eq_extClass`

**Lemma**

For any parameter of type $\mathord{\text{Cocycle}}\left(F, G\right)$ $D$, parameter $S$, parameter of type $\mathord{\text{ShortExact}}\left(S\right)$ $\mathord{\text{hS}}$, parameter of type $F \longrightarrow \mathord{\text{S.X₃}}$ $\alpha$, parameter $\beta$, parameter of type $\forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}}$ $\sigma$, assuming For any parameter $c$, $\sigma\left(c\right) \gg \mathord{\text{S.g}}\left(c\right)$ equals $\alpha\left(c\right)$ (denoted by $h$) and For any parameter $c$, $d$, $f$, $\sigma\left(c\right) \gg \mathord{\text{S.X₂.map}}\left(f\right)$ equals $\mathord{\text{D.component}}\left(f\right) \gg \beta\left(d\right) \gg \mathord{\text{S.f}}\left(d\right) + \mathord{\text{F.map}}\left(f\right) \gg \sigma\left(d\right)$ (denoted by $h'$), $\mathord{\text{D.cohomClass.comp}}\left(\mathord{\text{.homClass}}\left(\beta\right)\right)$ equals $\mathord{\text{pullbackAlong}}\left(\alpha, \mathord{\text{hS.extClass.toTotalH}}\right)$.

$$
\begin{gathered}
\forall\, D : \mathord{\text{Cocycle}}\left(F, G\right),\; S,\; \mathord{\text{hS}} : \mathord{\text{ShortExact}}\left(S\right),\; \alpha : F \longrightarrow \mathord{\text{S.X₃}},\; \beta,\; \sigma : \forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}},\; h : \forall\, c,\quad \sigma\left(c\right) \gg \mathord{\text{S.g}}\left(c\right) = \alpha\left(c\right),\; h' : \forall\, c, d, f,\quad \sigma\left(c\right) \gg \mathord{\text{S.X₂.map}}\left(f\right) = \mathord{\text{D.component}}\left(f\right) \gg \beta\left(d\right) \gg \mathord{\text{S.f}}\left(d\right) + \mathord{\text{F.map}}\left(f\right) \gg \sigma\left(d\right), \\
\mathord{\text{D.cohomClass.comp}}\left(\mathord{\text{.homClass}}\left(\beta\right)\right) = \mathord{\text{pullbackAlong}}\left(\alpha, \mathord{\text{hS.extClass.toTotalH}}\right)
\end{gathered}
$$

**Lean declaration (line 82)**

```lean
lemma Cocycle.cohomClass_comp_eq_extClass (D : Cocycle F G) {S} (hS : ShortExact S) (α :
  F ⟶ S.X₃) β (σ : ∀ _, _) (h : ∀ c, σ c ≫ S.g c = α c) (h' : ∀ c d f, σ c ≫ S.X₂.map f =
  D.component f ≫ β d ≫ S.f d + F.map f ≫ σ d) : D.cohomClass.comp (.homClass β) = pullbackAlong α
  hS.extClass.toTotalH
```

## `Cocycle.cohomClass_naturality`

**Lemma**

For any parameter $\alpha$, $\beta$, assuming For any parameter $c$, $d$, $f$, $\alpha\left(c\right) \gg \mathord{\text{D'.component}}\left(f\right)$ equals $\mathord{\text{D.component}}\left(f\right) \gg \beta\left(d\right)$ (denoted by $h$), $\mathord{\text{D.cohomClass.comp}}\left(\mathord{\text{.homClass}}\left(\beta\right)\right)$ equals $\mathord{\text{pullbackAlong}}\left(\alpha, \mathord{\text{D'.cohomClass}}\right)$.

$$
\begin{gathered}
\forall\, \alpha, \beta,\; h : \forall\, c, d, f,\quad \alpha\left(c\right) \gg \mathord{\text{D'.component}}\left(f\right) = \mathord{\text{D.component}}\left(f\right) \gg \beta\left(d\right), \\
\mathord{\text{D.cohomClass.comp}}\left(\mathord{\text{.homClass}}\left(\beta\right)\right) = \mathord{\text{pullbackAlong}}\left(\alpha, \mathord{\text{D'.cohomClass}}\right)
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
lemma Cocycle.cohomClass_naturality α β (h : ∀ c d f, α c ≫ D'.component f = D.component f ≫ β d) :
  D.cohomClass.comp (.homClass β) = pullbackAlong α D'.cohomClass
```

## `Cocycle.map_cohomClass_restrict`

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 96)**

```lean
lemma Cocycle.map_cohomClass_restrict {φ : C ⥤ C} : D.cohomClass.map (restrictAlong φ) = cohomClass
  ⟨(by exact D.component <| φ.map ·), by simp [cocycle_comp]⟩ := map_extClass D.shortExact_extension
```

## `exteriorMap`

> For a ring map a: T → T' and an a-semilinear map m: M → M', the ring homomorphism ⋀_T M →
> ⋀_{T'} M' extending a and m.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 101)**

```lean
def exteriorMap := letI := Algebra.compHom (ExteriorAlgebra T' M') a
       (ExteriorAlgebra.lift T ⟨⟨_, (ι _ ∘ₛₗ m).2⟩, by simp⟩).1
```

## `exteriorMap_iota`

**Lemma**

For any parameter $x$, $\mathord{\text{exteriorMap}}\left(m, \iota\left(T, x\right)\right)$ equals $\iota\left(\mathord{\text{\_}}, m\left(x\right)\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{exteriorMap}}\left(m, \iota\left(T, x\right)\right) = \iota\left(\mathord{\text{\_}}, m\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 104)**

```lean
@[simp] lemma exteriorMap_iota x : exteriorMap m (ι T x) = ι _ (m x)
```

## `exteriorMap_smul`

**Lemma**

For any parameter $r$, $x$, $\mathord{\text{exteriorMap}}\left(m, r \cdot x\right)$ equals $a\left(r\right) \cdot \mathord{\text{exteriorMap}}\left(m, x\right)$.

$$
\begin{gathered}
\forall\, r, x, \\
\mathord{\text{exteriorMap}}\left(m, r \cdot x\right) = a\left(r\right) \cdot \mathord{\text{exteriorMap}}\left(m, x\right)
\end{gathered}
$$

**Lean declaration (line 106)**

```lean
@[simp] lemma exteriorMap_smul r x : exteriorMap m (r • x) =
  a r • exteriorMap m x
```

## `exteriorMap_iotaMulti`

**Lemma**

For any parameter $d$, parameter $v$, $\mathord{\text{exteriorMap}}\left(m, \mathord{\text{ιMulti}}\left(\mathord{\text{\_}}, d, v\right)\right)$ equals $\mathord{\text{ιMulti}}\left(\mathord{\text{\_}}, d, m \circ v\right)$.

$$
\begin{gathered}
\forall\, d,\; v, \\
\mathord{\text{exteriorMap}}\left(m, \mathord{\text{ιMulti}}\left(\mathord{\text{\_}}, d, v\right)\right) = \mathord{\text{ιMulti}}\left(\mathord{\text{\_}}, d, m \circ v\right)
\end{gathered}
$$

**Lean declaration (line 112)**

```lean
lemma exteriorMap_iotaMulti {d} v : exteriorMap m (ιMulti _ d v) =
  ιMulti _ d (m ∘ v)
```

## `Instance 1`

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 115)**

```lean
instance : Category (HodgeTest k) where
  Hom X Y := Σ a : X.baseAlg ⟶ _,
    (_ → X.baseAlg) →ₛₗ[(a.hom : X.baseAlg →+* Y.baseAlg)] Y.Index → Y.baseAlg
  id _ := ⟨𝟙 _, .id⟩
  comp f g := ⟨f.1 ≫ g.1, g.2.1.comp f.2.1, by simp⟩
```

## `HodgeTest.withIndex`

> For a finite set ι, the functor A ↦ (A, A^ι) from k-algebras to pairs, an algebra map acting
> coordinatewise on A^ι.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 125)**

```lean
abbrev HodgeTest.withIndex [LinearOrder ι] : CommAlg k ⥤ HodgeTest k := .mk (⟨·, ι⟩) fun a ↦
  ⟨a, ⟨(a ∘ ·), by simp⟩, by aesop⟩
```

## `semilinearOfBasis`

> For a ring map a: T → T' and vectors v_i in M', the a-semilinear map T^ι → M', (t_i) ↦ Σ
> a(t_i) v_i.

**Definition**

define $\mathord{\text{semilinearOfBasis}}$ as $\sum_{i} \mathord{\text{.toSpanSingleton}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, v\left(i\right)\right) \circ \mathord{\text{ₛₗ}}\left(\mathord{\text{a.toSemilinearMap}}\right) \circ \mathord{\text{ₛₗ}}\left(\mathord{\text{.proj}}, i\right)$ with values of type $\left(\iota \to T\right) \mathbin{\text{→ₛₗ}_{a}} M'$.

$$
\mathord{\text{semilinearOfBasis}} = \sum_{i} \mathord{\text{.toSpanSingleton}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, v\left(i\right)\right) \circ \mathord{\text{ₛₗ}}\left(\mathord{\text{a.toSemilinearMap}}\right) \circ \mathord{\text{ₛₗ}}\left(\mathord{\text{.proj}}, i\right)
$$

**Lean declaration (line 132)**

```lean
def semilinearOfBasis : (ι → T) →ₛₗ[a] M' := ∑ i,
  .toSpanSingleton _ _ (v i) ∘ₛₗ a.toSemilinearMap ∘ₛₗ .proj i
```

## `semilinearOfBasis_single`

**Lemma**

For any parameter $i$, $\mathord{\text{semilinearOfBasis}}\left(a, v, \mathord{\text{Pi.single}}\left(i, 1\right)\right)$ equals $v\left(i\right)$.

$$
\begin{gathered}
\forall\, i, \\
\mathord{\text{semilinearOfBasis}}\left(a, v, \mathord{\text{Pi.single}}\left(i, 1\right)\right) = v\left(i\right)
\end{gathered}
$$

**Lean declaration (line 135)**

```lean
@[simp] lemma semilinearOfBasis_single i : semilinearOfBasis a v (Pi.single i 1) =
  v i
```

## `HodgeTest.sqZeroExt`

> The functor sending a pair (A, M) to the square-zero extension A ⊕ M, as a k-algebra.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 139)**

```lean
def HodgeTest.sqZeroExt : HodgeTest k ⥤ CommAlg k :=
  .mk (.of k <| TrivSqZeroExt _ <| _ → ·.baseAlg) fun f ↦ CommAlgCat.ofHom (by
  refine' { toFun x := (f.1 x.fst, f.2 x.snd), .. } <;> simp [TrivSqZeroExt.ext_iff])
```

## `exteriorAlg`

> The functor sending a pair (A, M) to the exterior algebra ⋀_A M, as a k-algebra.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 144)**

```lean
def exteriorAlg : HodgeTest k ⥤ AlgCat
  k := by refine' ⟨fun X ↦ .of k (ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)), fun f ↦
  AlgCat.ofHom (.mk' (exteriorMap f.2) (by simpa using exteriorMap_smul f.2 <| · • 1)), _, _⟩ <;>
  intros <;> ext <;> induction ‹_› using induction <;> aesop
```

## `hodgeCoeff`

> The functor (A, M) ↦ ⋀_A M with values in abelian groups: the coefficient of Hodge
> cohomology.

**Abbreviation**

define $\mathord{\text{hodgeCoeff}}$ as $\mathord{\text{moduleCoeff}}\left(\mathord{@}\mathord{\text{exteriorAlg}}\left(k, \mathord{\text{\_}}\right) \mathbin{\text{⋙}} \mathord{\text{forget₂}}\left(\mathord{\text{\_}}, \mathord{\text{ModuleCat}}\left(k\right)\right)\right)$.

$$
\mathord{\text{hodgeCoeff}} = \mathord{\text{moduleCoeff}}\left(\mathord{@}\mathord{\text{exteriorAlg}}\left(k, \mathord{\text{\_}}\right) \mathbin{\text{⋙}} \mathord{\text{forget₂}}\left(\mathord{\text{\_}}, \mathord{\text{ModuleCat}}\left(k\right)\right)\right)
$$

**Lean declaration (line 151)**

```lean
abbrev hodgeCoeff := moduleCoeff (@exteriorAlg k _ ⋙ forget₂ _ (ModuleCat k))
```

## `CategoryTheory.Functor.mulPairing`

> For a functor Φ to k-algebras with underlying functor F to abelian groups, the pairing F ⊗ F
> → F given by multiplication.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 155)**

```lean
def CategoryTheory.Functor.mulPairing (Φ : C ⥤ AlgCat k) : let F := moduleCoeff (Φ ⋙ forget₂ _
    (ModuleCat k)); abTensor F F ⟶ F := ⟨fun c ↦ ofHom (mul' ℤ (ULift (Φ c))).toAddMonoidHom,
  fun _ _ f ↦ addCommGrp_tensor_hom_ext fun _ _ ↦ congrArg _ (map_mul (Φ.map f).1 ..).symm⟩
```

## `HodgeTest.formBasis`

> For a test (A, A^ι), the basis of the exterior algebra ⋀_A A^ι over A formed by the wedge
> products of standard basis vectors.

**Abbreviation**

Given parameter of type $\mathord{\text{HodgeTest}}\left(k\right)$ $c$, define $\mathord{\text{HodgeTest.formBasis}}\left(c\right)$ as $\mathord{\text{basisFun}}\left(\mathord{\text{c.baseAlg}}, \mathord{\text{c.Index}}\right).\mathord{\text{ExteriorAlgebra}}$.

$$
\mathord{\text{HodgeTest.formBasis}}\left(c\right) = \mathord{\text{basisFun}}\left(\mathord{\text{c.baseAlg}}, \mathord{\text{c.Index}}\right).\mathord{\text{ExteriorAlgebra}}
$$

**Lean declaration (line 161)**

```lean
noncomputable abbrev HodgeTest.formBasis {c : HodgeTest k} :=
  (basisFun c.baseAlg c.Index).ExteriorAlgebra
```

## `exteriorMap_formBasis`

This declaration is shown in the original Lean. Unsupported symbol ↪.

**Lean declaration (line 167)**

```lean
lemma exteriorMap_formBasis (f : P ⟶ Q) (j : _ ↪o _) (h : ∀ i, f.2 (Pi.single i 1) = Pi.single (j i)
  1) s : exteriorMap f.2 (P.formBasis s) = Q.formBasis (s.map j.1) := by simp [basis_apply_ofCard,
  h, comp_def, ← Finset.orderEmbOfFin_unique' (f := (s.orderEmbOfFin _).trans j)]
```

## `HodgeTest.repr_withIndex_map`

**Lemma**

For any parameter $x$, $s$, $\mathord{\text{formBasis.repr}}\left(\mathord{\text{exteriorMap}}\left(\mathord{\text{withIndex}}\left(\iota\right).\mathord{\text{map}}\left(f\right).2, x\right), s\right)$ equals $f\left(\mathord{\text{formBasis.repr}}\left(x, s\right)\right)$.

$$
\begin{gathered}
\forall\, x, s, \\
\mathord{\text{formBasis.repr}}\left(\mathord{\text{exteriorMap}}\left(\mathord{\text{withIndex}}\left(\iota\right).\mathord{\text{map}}\left(f\right).2, x\right), s\right) = f\left(\mathord{\text{formBasis.repr}}\left(x, s\right)\right)
\end{gathered}
$$

**Lean declaration (line 171)**

```lean
lemma HodgeTest.repr_withIndex_map x s : formBasis.repr (exteriorMap ((withIndex ι).map f).2 x) s =
  f (formBasis.repr x s)
```

## `HodgeTest.baseProj`

> For a test pair C=(A,M), the k-algebra projection A⊕M→A, (a,m)↦a, from the square-zero
> extension.

**Abbreviation**

Given parameter $C$, define $\mathord{\text{HodgeTest.baseProj}}\left(C\right)$ as $\mathord{\text{CommAlgCat.ofHom}}\left(\mathord{\text{TrivSqZeroExt.fstHom}}\,\ldots\right)$ with values of type $\mathord{@}\mathord{\text{sqZeroExt}}\left(k, \mathord{\text{\_}}, C\right) \longrightarrow \mathord{\text{C.baseAlg}}$.

$$
\mathord{\text{HodgeTest.baseProj}}\left(C\right) = \mathord{\text{CommAlgCat.ofHom}}\left(\mathord{\text{TrivSqZeroExt.fstHom}}\,\ldots\right)
$$

**Lean declaration (line 177)**

```lean
abbrev HodgeTest.baseProj C : @sqZeroExt k _ C ⟶ C.baseAlg :=
  CommAlgCat.ofHom (TrivSqZeroExt.fstHom ..)
```

## `HodgeTest.hom_ext`

**Lemma**

For any parameter of type $P \longrightarrow Q$ $f$, $g$, if $\mathord{\text{f.1}}$ equals $\mathord{\text{g.1}}$ and (For any parameter $i$, $\mathord{\text{f.2}}\left(\mathord{\text{Pi.single}}\left(i, 1\right)\right)$ equals $\mathord{\text{g.2}}\left(\mathord{\text{Pi.single}}\left(i, 1\right)\right)$), then $f$ equals $g$.

$$
\begin{gathered}
\forall\, f, g : P \longrightarrow Q, \\
\mathord{\text{f.1}} = \mathord{\text{g.1}}\;\Longrightarrow \\
\left(\forall\, i,\quad \mathord{\text{f.2}}\left(\mathord{\text{Pi.single}}\left(i, 1\right)\right) = \mathord{\text{g.2}}\left(\mathord{\text{Pi.single}}\left(i, 1\right)\right)\right)\;\Longrightarrow \\
f = g
\end{gathered}
$$

**Lean declaration (line 180)**

```lean
lemma HodgeTest.hom_ext : ∀ {f g : P ⟶ Q}, f.1 = g.1 → (∀ i, f.2 (Pi.single i 1) =
  g.2 (Pi.single i 1)) → f = g
```

## `HodgeH`

> Hodge cohomology: for a functor N from k-algebras to abelian groups, Ext^q from (A, M) ↦ N(A
> ⊕ M) to (A, M) ↦ ⋀_A M, in functors on pairs.

**Abbreviation**

Given parameter $N$, $q$, define $\mathord{\text{HodgeH}}\left(N, q\right)$ as $H\left(\mathord{@}\mathord{\text{HodgeTest.sqZeroExt}}\left(k, \mathord{\text{\_}}\right) \mathbin{\text{⋙}} N, \mathord{\text{hodgeCoeff}}, q\right)$.

$$
\mathord{\text{HodgeH}}\left(N, q\right) = H\left(\mathord{@}\mathord{\text{HodgeTest.sqZeroExt}}\left(k, \mathord{\text{\_}}\right) \mathbin{\text{⋙}} N, \mathord{\text{hodgeCoeff}}, q\right)
$$

**Lean declaration (line 185)**

```lean
abbrev HodgeH N q := H (@HodgeTest.sqZeroExt k _ ⋙ N) hodgeCoeff q
```

## `HodgeH.map`

> For α: N' → N, the k-linear pull-back from the degree-q Hodge cohomology of N to that of N'.

**Abbreviation**

define $\mathord{\text{HodgeH.map}}$ as $\mathord{\text{H.mapₗ}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{Functor.whiskerLeft}}\left(\mathord{\text{\_}}, \alpha\right), q\right)$ with values of type $\mathord{\text{HodgeH}}\left(N, q\right) \mathbin{\text{→ₗ}_{k}} \mathord{\text{HodgeH}}\left(N', q\right)$.

$$
\mathord{\text{HodgeH.map}} = \mathord{\text{H.mapₗ}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{Functor.whiskerLeft}}\left(\mathord{\text{\_}}, \alpha\right), q\right)
$$

**Lean declaration (line 188)**

```lean
noncomputable abbrev HodgeH.map : HodgeH N q →ₗ[k] HodgeH N' q :=
  H.mapₗ _ _ (Functor.whiskerLeft _ α) q
```

## `HodgeTest.scaleModule`

> For t in k and a functor F on the tests (A, M), the endomorphism of F induced by the
> identity of A and multiplication by t on M.

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 193)**

```lean
def HodgeTest.scaleModule {C} [Category C] (F : HodgeTest k ⥤ C) : F ⟶ F :=
  Functor.whiskerRight (⟨fun _ ↦ ⟨𝟙 _, t • .id⟩, fun _ _ f ↦ hom_ext rfl fun _ ↦ by simpa using!
  (f.2.2 (t • 1) _).symm⟩ : 𝟭 (HodgeTest k) ⟶ 𝟭 (HodgeTest k)) F
```

## `HodgeH.scale`

> For t ∈ k, the endomorphism s_t of the degree-q Hodge cohomology of N induced by (a, m) ↦
> (a, tm) on A ⊕ M.

**Abbreviation**

define $\mathord{\text{HodgeH.scale}}$ as $\mathord{\text{H.map}}\left(\mathord{\text{\_}}, \mathord{\text{HodgeTest.scaleModule}}\left(t, \mathord{\text{\_}}\right), \mathord{\text{\_}}\right)$ with values of type $\mathord{\text{HodgeH}}\left(N, q\right) \mathbin{\text{→+}} \mathord{\text{HodgeH}}\left(N, q\right)$.

$$
\mathord{\text{HodgeH.scale}} = \mathord{\text{H.map}}\left(\mathord{\text{\_}}, \mathord{\text{HodgeTest.scaleModule}}\left(t, \mathord{\text{\_}}\right), \mathord{\text{\_}}\right)
$$

**Lean declaration (line 199)**

```lean
noncomputable abbrev HodgeH.scale : HodgeH N q →+ HodgeH N q :=
  H.map _ (HodgeTest.scaleModule t _) _
```

## `HodgeTest.existsUnique_lift_away`

**Lemma**

For any parameter $g$, parameter of type $\mathord{\text{Submonoid.powers}}\left(g\right).\mathord{\text{IsLocalizationMap}}\left(f\right)$ $h$, parameter $Z$, $\varphi$, parameter of type $\mathord{\text{IsUnit}}\left(\mathord{\text{φ.1}}\left(g\right)\right)$ $u$, There is a unique parameter of type $\mathord{\text{\_}} \longrightarrow Z$ $y$ such that $\mathord{\text{withIndex}}\left(\iota\right).\mathord{\text{map}}\left(f\right) \gg y$ equals $\varphi$.

$$
\begin{gathered}
\forall\, g,\; h : \mathord{\text{Submonoid.powers}}\left(g\right).\mathord{\text{IsLocalizationMap}}\left(f\right),\; Z, \varphi,\; u : \mathord{\text{IsUnit}}\left(\mathord{\text{φ.1}}\left(g\right)\right), \\
\exists!\, y : \mathord{\text{\_}} \longrightarrow Z,\quad \mathord{\text{withIndex}}\left(\iota\right).\mathord{\text{map}}\left(f\right) \gg y = \varphi
\end{gathered}
$$

**Lean declaration (line 202)**

```lean
lemma HodgeTest.existsUnique_lift_away g (h : (Submonoid.powers g).IsLocalizationMap f) Z φ (u :
  IsUnit (φ.1 g)) :
  ∃! y : _ ⟶ Z, (withIndex ι).map f ≫ y = φ
```

## `HodgeTest.baseComparison`

> For an E-algebra k, the comparison from Hodge coefficients over E to those over k, given by
> restriction of scalars on pairs and the identity of ⋀_A M.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 213)**

```lean
def HodgeTest.baseComparison [CommRing E] [Algebra E k] : Comparison (@hodgeCoeff E _)
  (@hodgeCoeff k _) := ⟨.mk (⟨_, ·.Index⟩) fun f ↦ ⟨(restrictAlg ..).map f.1, f.2⟩, by apply 𝟙⟩
```

## `HodgeH.baseChange`

> Base change: for an E-algebra k, the additive map from the Hodge cohomology over E of N to
> that over k of N restricted to k-algebras.

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 218)**

```lean
noncomputable def HodgeH.baseChange [CommRing E] [Algebra E k] {N : AbFunctor (CommAlg E)} :
  HodgeH N q →+ HodgeH (restrictAlg E k ⋙ N) q := HodgeTest.baseComparison.pull
  (Functor.whiskerRight (𝟙 (HodgeTest.sqZeroExt ⋙ restrictAlg E k)) N) q
```

## `HodgeH.baseChange_map`

**Lemma**

For any parameter of type $\mathord{\text{AbFunctor}}\left(\mathord{\text{CommAlg}}\left(k'\right)\right)$ $N$, $N'$, parameter of type $N' \longrightarrow N$ $\alpha$, parameter of type $\mathord{\text{HodgeH}}\left(N, q\right)$ $x$, assuming an instance of $\mathord{\text{Algebra}}\left(k', k\right)$ is available, $\mathord{\text{baseChange}}\left(\left(k := k\right), \mathord{\text{map}}\left(\alpha, x\right)\right)$ equals $\mathord{\text{map}}\left(\mathord{\text{Functor.whiskerLeft}}\left(\mathord{\text{\_}}, \alpha\right), \mathord{\text{x.baseChange}}\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Algebra}}\left(k', k\right)\right],\; N, N' : \mathord{\text{AbFunctor}}\left(\mathord{\text{CommAlg}}\left(k'\right)\right),\; \alpha : N' \longrightarrow N,\; x : \mathord{\text{HodgeH}}\left(N, q\right), \\
\mathord{\text{baseChange}}\left(\left(k := k\right), \mathord{\text{map}}\left(\alpha, x\right)\right) = \mathord{\text{map}}\left(\mathord{\text{Functor.whiskerLeft}}\left(\mathord{\text{\_}}, \alpha\right), \mathord{\text{x.baseChange}}\right)
\end{gathered}
$$

**Lean declaration (line 222)**

```lean
@[simp] lemma HodgeH.baseChange_map [Algebra k' k] {N N' : AbFunctor (CommAlg k')} (α : N' ⟶ N) (x :
  HodgeH N q) : baseChange (k := k) (map α x) = map (Functor.whiskerLeft _ α) x.baseChange
```

## `EtaleChart.exists_univPoint`

> For a chart a over a field E, with ring R and q étale coordinates, some E-algebra section u of
> R ⊕ R^q → R is universal: composing with u is a bijection from maps of tests (R, R^q) → (A, M) to
> E-algebra maps R → A ⊕ M.

**Lemma**

For any parameter of type $\mathord{\text{CommAlg}}\left(E\right) \mathbin{\text{⥤}} \mathord{\text{Type}}\left(1\right)$ $X$, parameter of type $\mathord{\text{EtaleChart}}\left(q, X\right)$ $a$, assuming $E$ is a field, There exists parameter of type $\mathord{\text{\_}} \longrightarrow \mathord{\text{HodgeTest.sqZeroExt}}\left(\left\langle \mathord{\text{\_}}, \mathord{\text{Fin}}\left(q\right) \right\rangle\right)$ $u$ such that $\mathord{\text{LeftInverse}}\left(\mathord{\text{TrivSqZeroExt.fst}}, u\right)$ holds and $\mathord{\text{AllBijective}}\left(\left(\mathord{\text{pointMap}}\left(\left(Y := \mathord{\text{\_}} \mathbin{\text{⋙}} \mathord{\text{reprBy}}\left(\mathord{\text{a.R}}\right)\right), \left\langle u \right\rangle, \mathord{\cdot}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Field}}\left(E\right)\right],\; X : \mathord{\text{CommAlg}}\left(E\right) \mathbin{\text{⥤}} \mathord{\text{Type}}\left(1\right),\; a : \mathord{\text{EtaleChart}}\left(q, X\right), \\
\exists\, u : \mathord{\text{\_}} \longrightarrow \mathord{\text{HodgeTest.sqZeroExt}}\left(\left\langle \mathord{\text{\_}}, \mathord{\text{Fin}}\left(q\right) \right\rangle\right),\quad \mathord{\text{LeftInverse}}\left(\mathord{\text{TrivSqZeroExt.fst}}, u\right) \land \mathord{\text{AllBijective}}\left(\left(\mathord{\text{pointMap}}\left(\left(Y := \mathord{\text{\_}} \mathbin{\text{⋙}} \mathord{\text{reprBy}}\left(\mathord{\text{a.R}}\right)\right), \left\langle u \right\rangle, \mathord{\cdot}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 229)**

```lean
lemma EtaleChart.exists_univPoint [Field E] {X : CommAlg E ⥤ Type 1} (a : EtaleChart q X) : ∃ u : _
  ⟶ HodgeTest.sqZeroExt ⟨_, Fin q⟩, LeftInverse TrivSqZeroExt.fst u ∧ AllBijective (pointMap (Y := _
  ⋙ reprBy a.R) ⟨u⟩ ·)
```

## `Instance 2`

**Typeclass instance**

Given $E$ is a field, an instance of $\mathord{\text{CharZero}}\left(E\right)$ is available, parameter $F$, provide an instance of $\mathord{\text{HasFlatValues}}\left(\mathord{@}\mathord{\text{moduleCoeff}}\left(E, \mathord{\text{\_}}, C, \mathord{\text{\_}}, F\right)\right)$.

$$
\mathord{\text{HasFlatValues}}\left(\mathord{@}\mathord{\text{moduleCoeff}}\left(E, \mathord{\text{\_}}, C, \mathord{\text{\_}}, F\right)\right)
$$

**Lean declaration (line 239)**

```lean
instance [Field E] [CharZero E] (F) : HasFlatValues (@moduleCoeff E _ C _ F)
```

## Lean context

```lean
open Function Pi AddCommGrpCat CategoryTheory ExteriorAlgebra IsLocalization LinearMap TotalH Limits
  ShortComplex

set_option backward.isDefEq.respectTransparency false

variable {C} [Category C] {F G : AbFunctor C} {T T' M M' : Type} [CommRing T] [CommRing T']
  [AddCommGroup M] [AddCommGroup M'] [Module T M] [Module T' M'] {a : T →+* T'} (m : M →ₛₗ[a] M')

variable {F' G' : AbFunctor C} (D : Cocycle F G) (D' : Cocycle F' G') {k : Type} [CommRing k]

attribute [local simp] Algebra.algebraMap_eq_smul_one ιMulti_apply Finsupp.single_apply
  Set.powersetCard.ofFinEmbEquiv map_list_prod

variable (ι : Type) [Fintype ι] {k' : Type} [CommRing k']

variable (a) {ι} (v : ι → M') {C : Type _} [Category C] {A B : CommAlg k} (f : A ⟶ B)

variable [LinearOrder ι] {P Q : HodgeTest k} {N : AbFunctor (CommAlg k)} {q : ℕ} {N' :
  AbFunctor (CommAlg k)} {q : ℕ} (α : N' ⟶ N) (t : k) {E : Type}
```
