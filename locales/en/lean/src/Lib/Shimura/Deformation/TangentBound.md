# Mathematical notes on `TangentBound.lean`

Source file `src/Lib/Shimura/Deformation/TangentBound.lean`

Declarations identified: 9.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Known result: Deformations of the PEL object have at most n-1 parameters. Only the upper bound
> for first-order deformations is proved here, at every good place. The proof works on the finite
> group scheme of w-torsion with Drinfeld's lifting lemma, without p-divisible groups or crystals.
> Source: N. Katz, Serre–Tate local moduli, LNM 868 (1981), §1 (Drinfeld's lemma); J. Lubin, J. Tate,
> Formal moduli for one-parameter formal Lie groups, Bull. SMF 94 (1966); M. Harris, R. Taylor, The
> Geometry and Cohomology of Some Simple Shimura Varieties (2001), III.4.1.

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{CommRing}}\left(\mathord{\text{TrivSqZeroExt}}\left(C, M \mathbin{\text{→ₗ}_{k}} C\right)\right)$.

$$
\mathord{\text{CommRing}}\left(\mathord{\text{TrivSqZeroExt}}\left(C, M \mathbin{\text{→ₗ}_{k}} C\right)\right)
$$

**Lean declaration (line 19)**

```lean
instance : CommRing (TrivSqZeroExt C (M →ₗ[k] C))
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{IsLocalRing}}\left(\mathord{\text{TrivSqZeroExt}}\left(k, M \mathbin{\text{→ₗ}_{k}} k\right)\right)$.

$$
\mathord{\text{IsLocalRing}}\left(\mathord{\text{TrivSqZeroExt}}\left(k, M \mathbin{\text{→ₗ}_{k}} k\right)\right)
$$

**Lean declaration (line 21)**

```lean
instance : IsLocalRing (TrivSqZeroExt k (M →ₗ[k] k))
```

## `sqZeroMap`

> For a k-algebra map φ: C → C', the ring homomorphism C ⊕ Hom_k(M,C) → C' ⊕ Hom_k(M,C') of
> trivial square-zero extensions given by φ and composition with φ.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 31)**

```lean
@[simps] def sqZeroMap : TrivSqZeroExt C (M →ₗ[k] C) →+* TrivSqZeroExt C' (M →ₗ[k] C') := by
  refine' {toFun x := inl (φ x.fst) + inr (φ ∘ₗ x.snd), ..} <;> aesop
```

## `toSqZeroSpec`

**Definition**

define $\mathord{\text{toSqZeroSpec}}$ as $\mathord{\text{homMk}}\left(\mathord{\text{sqZeroReduction}}\,\ldots\right)$ with values of type $\mathord{\text{map}}\left(\mathord{\text{sqZeroReduction}}\left(k, M \mathbin{\text{→ₗ}_{k}} k\right), \mathord{\text{specOver}}\left(k, C\right)\right) \longrightarrow \mathord{\text{.mk}}\left(\mathord{\text{specMap}}\left(\mathord{\text{sqZeroMap}}\left(\mathord{\text{ofId}}\left(k, C\right)\right)\right)\right)$.

$$
\mathord{\text{toSqZeroSpec}} = \mathord{\text{homMk}}\left(\mathord{\text{sqZeroReduction}}\,\ldots\right)
$$

**Lean declaration (line 35)**

```lean
def toSqZeroSpec : map (sqZeroReduction k (M →ₗ[k] k)) (specOver k C) ⟶ .mk (specMap
  (sqZeroMap (ofId k C))) := homMk (sqZeroReduction ..)
```

## `exists_point_lift`

**Lemma**

For any parameter $y$, assuming an instance of $\mathord{\text{IsLocalRing}}\left(C\right)$ is available, There exists parameter $Z$ such that $\mathord{\text{toSqZeroSpec}}\left(C\right) \gg Z$ equals $\mathord{\text{hp.isGroupBaseChange.pointEquiv}}\left(y\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsLocalRing}}\left(C\right)\right],\; y, \\
\exists\, Z,\quad \mathord{\text{toSqZeroSpec}}\left(C\right) \gg Z = \mathord{\text{hp.isGroupBaseChange.pointEquiv}}\left(y\right)
\end{gathered}
$$

**Lean declaration (line 38)**

```lean
lemma exists_point_lift [IsLocalRing C] y : ∃ Z, toSqZeroSpec C ≫ Z =
  hp.isGroupBaseChange.pointEquiv y
```

## `sqZeroSpecMap`

> For a k-algebra map φ: C → C', the induced morphism Spec(C' ⊕ Hom_k(M,C')) → Spec(C ⊕
> Hom_k(M,C)) over Spec(k ⊕ M*), M* the dual of M.

**Definition**

define $\mathord{\text{sqZeroSpecMap}}$ as $\mathord{\text{homMk}}\left(\mathord{\text{specMap}}\left(\mathord{\text{sqZeroMap}}\left(\varphi\right)\right)\right)$ with values of type $\mathord{\text{Over.mk}}\left(\mathord{\text{specMap}}\left(\mathord{\text{sqZeroMap}}\left(\mathord{\text{ofId}}\left(k, C'\right)\right)\right)\right) \longrightarrow \mathord{\text{.mk}}\left(\mathord{\text{specMap}}\left(\mathord{\text{sqZeroMap}}\left(\left(M := M\right), \mathord{\text{ofId}}\left(k, C\right)\right)\right)\right)$.

$$
\mathord{\text{sqZeroSpecMap}} = \mathord{\text{homMk}}\left(\mathord{\text{specMap}}\left(\mathord{\text{sqZeroMap}}\left(\varphi\right)\right)\right)
$$

**Lean declaration (line 46)**

```lean
def sqZeroSpecMap : Over.mk (specMap (sqZeroMap (ofId k C'))) ⟶ .mk
  (specMap (sqZeroMap (M := M) (ofId k C))) := homMk (specMap (sqZeroMap φ))
```

## `sqZeroSpecMap_point_lift`

**Lemma**

For any parameter $y$, $Z$, assuming $\mathord{\text{toSqZeroSpec}}\left(C\right) \gg Z$ equals $\mathord{\text{hp.isGroupBaseChange.pointEquiv}}\left(y\right)$ (denoted by $e$), $\mathord{\text{toSqZeroSpec}}\left(\mathord{\text{\_}}\right) \gg \mathord{\text{sqZeroSpecMap}}\left(\varphi\right) \gg Z$ equals $\mathord{\text{hp.isGroupBaseChange.pointEquiv}}\left(\mathord{\text{specOver.map}}\left(\varphi\right) \gg y\right)$.

$$
\begin{gathered}
\forall\, y, Z,\; e : \mathord{\text{toSqZeroSpec}}\left(C\right) \gg Z = \mathord{\text{hp.isGroupBaseChange.pointEquiv}}\left(y\right), \\
\mathord{\text{toSqZeroSpec}}\left(\mathord{\text{\_}}\right) \gg \mathord{\text{sqZeroSpecMap}}\left(\varphi\right) \gg Z = \mathord{\text{hp.isGroupBaseChange.pointEquiv}}\left(\mathord{\text{specOver.map}}\left(\varphi\right) \gg y\right)
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma sqZeroSpecMap_point_lift {y Z} (e : toSqZeroSpec C ≫ Z = hp.isGroupBaseChange.pointEquiv y) :
  toSqZeroSpec _ ≫ sqZeroSpecMap φ ≫ Z = hp.isGroupBaseChange.pointEquiv (specOver.map φ ≫ y)
```

## `isInfinitesimal_of_comp_eq_zero`

**Lemma**

For any parameter of type $\mathord{\text{\_}} \longrightarrow \mathord{\text{x.groupScheme}}$ $Z$, if $\mathord{\text{toSqZeroSpec}}\left(C\right) \gg Z$ equals $0$, then $\mathord{\text{IsInfinitesimal}}\left(\mathord{\text{ofHom}}\left(\mathord{\text{fstHom}}\left(C\,\ldots\right).1\right), Z\right)$ holds.

$$
\begin{gathered}
\forall\, Z : \mathord{\text{\_}} \longrightarrow \mathord{\text{x.groupScheme}}, \\
\mathord{\text{toSqZeroSpec}}\left(C\right) \gg Z = 0\;\Longrightarrow \\
\mathord{\text{IsInfinitesimal}}\left(\mathord{\text{ofHom}}\left(\mathord{\text{fstHom}}\left(C\,\ldots\right).1\right), Z\right)
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
lemma isInfinitesimal_of_comp_eq_zero (Z : _ ⟶ x.groupScheme) : toSqZeroSpec C ≫ Z = 0 →
  IsInfinitesimal (ofHom (fstHom C ..).1) Z
```

## `tangent_bound`

> Known result: Deformations of the PEL object have at most n-1 parameters.

**Lemma**

For any parameter of type $\mathord{\text{D.IsGoodAt}}\left(\mathord{\text{ker}}\left(\mathord{\text{x₀.baseHom}}\right)\right)$ $\mathord{\text{hw}}$, parameter of type $\mathord{\text{ValuationSubring}}\left(\mathbb{C}\right)$ $V$, parameter $w$, parameter of type $\mathord{\text{FullStructure}}\left(w\right)$ $e$, parameter of type $\mathord{\text{x₀.IsRigid}}$ $\mathord{\text{hr}}$, parameter of type $V \mathbin{\text{→+*}} k$ $\chi$, parameter of type $\mathord{\text{x₀.IsPullbackAlong}}\left(\mathord{\text{specMap}}\left(\chi\right), w\right)$ $\mathord{\text{h₀}}$, assuming an instance of $\mathord{\text{IsAlgClosed}}\left(k\right)$ is available and $\mathord{\text{x.baseHom}}$ equals $\mathord{\text{algebraMap}}\,\ldots.\mathord{\text{comp}}\left(\mathord{\text{x₀.baseHom}}\right)$ (denoted by $\mathord{\text{hρ}}$) and For any parameter $l$, if $\mathord{\text{specMap}}\left(\mathord{\text{map}}\left(\mathord{\text{eval}}\left(k, M, l\right)\right).1\right) \gg x$ equals $\mathord{\text{specMap}}\left(\mathord{\text{algebraMap}}\,\ldots\right) \gg \mathord{\text{x₀}}$, then $l$ equals $0$ (denoted by $h$), $\mathord{\text{finrank}}\left(k, M\right)$ is less than or equal to $\mathord{\text{Fintype.card}}\left(\mathord{\text{D.Index}}\right) - 1$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsAlgClosed}}\left(k\right)\right],\; \mathord{\text{hw}} : \mathord{\text{D.IsGoodAt}}\left(\mathord{\text{ker}}\left(\mathord{\text{x₀.baseHom}}\right)\right),\; V : \mathord{\text{ValuationSubring}}\left(\mathbb{C}\right),\; w,\; e : \mathord{\text{FullStructure}}\left(w\right),\; \mathord{\text{hr}} : \mathord{\text{x₀.IsRigid}},\; \chi : V \mathbin{\text{→+*}} k,\; \mathord{\text{h₀}} : \mathord{\text{x₀.IsPullbackAlong}}\left(\mathord{\text{specMap}}\left(\chi\right), w\right),\; \mathord{\text{hρ}} : \mathord{\text{x.baseHom}} = \mathord{\text{algebraMap}}\,\ldots.\mathord{\text{comp}}\left(\mathord{\text{x₀.baseHom}}\right),\; h : \forall\, l,\quad \mathord{\text{specMap}}\left(\mathord{\text{map}}\left(\mathord{\text{eval}}\left(k, M, l\right)\right).1\right) \gg x = \mathord{\text{specMap}}\left(\mathord{\text{algebraMap}}\,\ldots\right) \gg \mathord{\text{x₀}} \Longrightarrow l = 0, \\
\mathord{\text{finrank}}\left(k, M\right) \le \mathord{\text{Fintype.card}}\left(\mathord{\text{D.Index}}\right) - 1
\end{gathered}
$$

**Lean declaration (line 60)**

```lean
lemma tangent_bound [IsAlgClosed k] (hw : D.IsGoodAt (ker x₀.baseHom)) {V : ValuationSubring ℂ} {w}
  (e : FullStructure w) (hr : x₀.IsRigid) {χ : V →+* k} (h₀ : x₀.IsPullbackAlong (specMap χ) w)
  (hρ : x.baseHom = (algebraMap ..).comp x₀.baseHom) (h : ∀ l, specMap (map (eval k M l)).1 ≫ x =
  specMap (algebraMap ..) ≫ x₀ → l = 0) : finrank k M ≤ Fintype.card D.Index - 1
```

## Lean context

```lean
noncomputable section

open CategoryTheory AlgebraicGeometry TrivSqZeroExt ThetaObject Obj IsGroupBaseChange CommRingCat
  DualNumber Module Dual Spec Over OverMorphism RingHom Algebra

variable {E k M} [Field E] [CMBase E] {D : PEL E} [Field k] {Z σ} [AddCommGroup M] [Module k M] {X :
  ThetaFamily D Z σ} {x₀ : ThetaObject X _} {x} (hp : IsPullbackAlong (sqZeroReduction k (M →ₗ[k]
  k)) x₀ x) ⦃C : Type⦄ {C'} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] (φ : C →ₐ[k] C')

attribute [-simp] smul_eq_zero

attribute [local simp ←] Spec.map_comp map_comp_assoc ofHom_comp AlgHom.comp_toRingHom smul_smul
  map_smul

attribute [local simp↓] map_inj lift_def algebraMap_eq_inl'

variable (C) in

include hp in
```
