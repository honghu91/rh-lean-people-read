# Mathematical notes on `LocusEquations.lean`

Source file `src/Lib/Cohomology/PointClass/LocusEquations.lean`

Declarations identified: 15.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Part of: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles
> (known result; see Lib.Cohomology.PointClass.GaloisRep).
> 
> Part of: Class of the diagonal and Künneth surjectivity in Hodge cohomology (Grothendieck symbols)
> (known result; see Lib.Cohomology.Hodge.FixedPointFormula).
> 
> This file: Projective space as functor with standard atlas; a map P^d×P¹ to P^{d+1}. Functions
> cutting out the locus where two points agree; basic properties.

## `projSpace`

> For a field k, projective d-space as the functor sending A to the unimodular vectors in
> A^{d+1} modulo units of A.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 20)**

```lean
def projSpace : CommAlg k ⥤ Type 1 := by refine ⟨fun A ↦ Quot ((MulAction.orbitRel Aˣ _).comap
  (·.1.1 : @unimodular k _ (d + 1) A → _)), fun f ↦ ↾.map (unimodular.toFunctor.map f) fun _ _ ⟨u,
  h⟩ ↦ ⟨u.map _, by simpa using! congr(f ∘ $h)⟩, ?_, ?_⟩ <;> intros <;> ext ⟨⟩ <;> rfl
```

## `projSpace.exists_isUnit_of_span_eq_top`

**Lemma**

assuming an instance of $\mathord{\text{IsLocalRing}}\left(A\right)$ is available and $\mathord{\text{span}}\left(\mathord{\text{Set.range}}\left(v\right)\right)$ equals $\top$ (denoted by $h$), There exists parameter $i$ such that $\mathord{\text{IsUnit}}\left(v\left(i\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsLocalRing}}\left(A\right)\right],\; h : \mathord{\text{span}}\left(\mathord{\text{Set.range}}\left(v\right)\right) = \top, \\
\exists\, i,\quad \mathord{\text{IsUnit}}\left(v\left(i\right)\right)
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
lemma projSpace.exists_isUnit_of_span_eq_top [IsLocalRing A] (h : span (Set.range v) = ⊤) : ∃ i,
  IsUnit (v i)
```

## `projSpace.mk`

> For v in A^{d+1} whose entries generate the unit ideal, the point [v_0 : … : v_d] of
> projective d-space.

**Definition**

Given parameter of type $\mathord{\text{Fin}}\left(d + 1\right) \to A$ $v$, $\mathord{\text{span}}\left(\mathord{\text{Set.range}}\left(v\right)\right)$ equals $\top$ (denoted by $h$), define $\mathord{\text{projSpace.mk}}\left(v, h\right)$ as $\mathord{\text{.mk}}\left(\mathord{\text{\_}}, \left\langle \mathord{\text{\_}}, h \right\rangle\right)$ with values of type $\mathord{\text{projSpace}}\left(k, d, A\right)$.

$$
\mathord{\text{projSpace.mk}}\left(v, h\right) = \mathord{\text{.mk}}\left(\mathord{\text{\_}}, \left\langle \mathord{\text{\_}}, h \right\rangle\right)
$$

**Lean declaration (line 31)**

```lean
def projSpace.mk (v : Fin (d + 1) → A) (h : span (Set.range v) = ⊤) : projSpace k d A :=
  .mk _ ⟨_, h⟩
```

## `projSpace.mk_eq_mk_iff_exists_unit`

**Lemma**

For any parameter $h'$, $\mathord{\text{mk}}\left(v, h\right)$ equals $\mathord{\text{mk}}\left(w, h'\right)$ if and only if (There exists parameter of type $\mathord{\text{Aˣ}}$ $u$ such that $u \cdot v$ equals $w$).

$$
\begin{gathered}
\forall\, h', \\
\mathord{\text{mk}}\left(v, h\right) = \mathord{\text{mk}}\left(w, h'\right) \iff \left(\exists\, u : \mathord{\text{Aˣ}},\quad u \cdot v = w\right)
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma projSpace.mk_eq_mk_iff_exists_unit {h'} : mk v h = mk w h' ↔ ∃ u : Aˣ, u • v = w
```

## `projSpace.mk_eq_mk_iff_cross_mul`

**Lemma**

For any parameter $h'$, $\mathord{\text{mk}}\left(v, h\right)$ equals $\mathord{\text{mk}}\left(w, h'\right)$ if and only if (For any parameter $a$, $b$, $v\left(a\right) \cdot w\left(b\right)$ equals $w\left(a\right) \cdot v\left(b\right)$).

$$
\begin{gathered}
\forall\, h', \\
\mathord{\text{mk}}\left(v, h\right) = \mathord{\text{mk}}\left(w, h'\right) \iff \left(\forall\, a, b,\quad v\left(a\right) \cdot w\left(b\right) = w\left(a\right) \cdot v\left(b\right)\right)
\end{gathered}
$$

**Lean declaration (line 37)**

```lean
lemma projSpace.mk_eq_mk_iff_cross_mul {h'} : mk v h = mk w h' ↔ ∀ a b, v a * w b = w a * v b
```

## `projSpace.affinePoint`

> For a k-algebra A, an index i and v in A^d, the A-point of projective d-space with
> homogeneous coordinates v and 1 inserted at position i.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 45)**

```lean
abbrev projSpace.affinePoint i v :=
  @mk k _ d A (i.insertNth 1 v) (span_eq_top_of_isUnit i (by simp))
```

## `projSpace.mk_mem_stdChart_iff`

**Lemma**

For any parameter $i$, $\mathord{\text{mk}}\left(v, h\right)$ belongs to $\mathord{\text{Subfunctor.range}}\left(\mathord{\text{pointMap}}\left(\mathord{\text{affinePoint}}\left(\left(A := \mathord{\text{of}}\left(k, \mathord{\text{MvPolynomial}}\left(\mathord{\text{\_}}, k\right)\right)\right), i, X\right)\right), A\right)$ if and only if $\mathord{\text{IsUnit}}\left(v\left(i\right)\right)$ holds.

$$
\begin{gathered}
\forall\, i, \\
\mathord{\text{mk}}\left(v, h\right) \in \mathord{\text{Subfunctor.range}}\left(\mathord{\text{pointMap}}\left(\mathord{\text{affinePoint}}\left(\left(A := \mathord{\text{of}}\left(k, \mathord{\text{MvPolynomial}}\left(\mathord{\text{\_}}, k\right)\right)\right), i, X\right)\right), A\right) \iff \mathord{\text{IsUnit}}\left(v\left(i\right)\right)
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
lemma projSpace.mk_mem_stdChart_iff i : mk v h ∈ Subfunctor.range
  (pointMap (affinePoint (A := of k (MvPolynomial _ k)) i X)) A ↔ IsUnit (v i)
```

## `projSpace.exists_eq_single_of_mul_eq_zero`

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 55)**

```lean
lemma projSpace.exists_eq_single_of_mul_eq_zero [IsLocalRing A] {w : Fin 2 → A} H hw (h : ∀ i,
  (w 1 - i * w 0) * v i = 0) : IsUnit (w 0 * ∑ i, v i) ∧ ∃ j, (mk v H, mk w hw) =
  (_ ⊗ projSpace k 1).map structureMap (affinePoint j 0, affinePoint 0 ![j]) := by
  have ⟨j, J⟩ := exists_isUnit_of_span_eq_top H
  have e := J.mul_left_eq_zero.1 (h j)
  obtain ⟨_, u⟩ := by simpa [sub_eq_zero.1 e, or_and_left] using exists_isUnit_of_span_eq_top hw
  have z i (m : v i ≠ 0) : i = j := Fin.ext (Nat.cast_injective
    (smul_left_injective k m (u.mul_left_cancel (by grind [Nat.cast_smul_eq_nsmul]))))
  use u.mul (by grind [Fintype.sum_eq_single j]),
    j; ext <;> erw [mk_eq_mk_iff_cross_mul] <;> simp <;> grind
```

## `projSpace.stdChart`

> For 0 ≤ i ≤ d, the standard chart of projective d-space where the i-th coordinate is
> invertible, on the polynomial ring in d variables.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 70)**

```lean
noncomputable def projSpace.stdChart (i : Fin (d + 1)) : EtaleChart d (projSpace k d) :=
  ⟨_, _, X, by simpa using .containsIdentities _,
  fun _ _ _ h ↦ by ext; simpa using mk_eq_mk_iff_cross_mul.1 h (i.succAbove _) i,
  fun _ ↦ Quot.ind (⟨span {·.1.1 i}, fun _ _ ↦ (mk_mem_stdChart_iff i).trans (by simp)⟩)⟩
```

## `projSpace.hasAtlas`

**Typeclass instance**

provide an instance of $\mathord{\text{HasAtlas}}\left(d, \mathord{\text{projSpace}}\left(k, d\right)\right)$.

$$
\mathord{\text{HasAtlas}}\left(d, \mathord{\text{projSpace}}\left(k, d\right)\right)
$$

**Lean declaration (line 75)**

```lean
instance projSpace.hasAtlas : HasAtlas d (projSpace k d)
```

## `projSpace.lineProductMap`

> In characteristic 0, the map P^d × P^1 → P^{d+1} sending ([v],[w_0 : w_1]) to [w_0 ∑ v_i :
> (w_1 − i w_0)v_i, i = 0, …, d].

This declaration is shown in the original Lean. Unsupported symbol ⊗.

**Lean declaration (line 83)**

```lean
def projSpace.lineProductMap : projSpace k d ⊗ projSpace k 1 ⟶ projSpace k d.succ := by refine
  ⟨fun A ↦ ↾fun x ↦ x.1.liftOn₂ x.2 (fun ⟨⟨v⟩, a⟩ ⟨⟨w⟩, b⟩ ↦ mk (cons (w 0 * ∑ i, v i) fun i ↦
  (w 1 - i * w 0) * v i) ((span _).map_id.symm.trans ((map_eq_top_iff_fields _ (𝟙 A)).2 fun K ψ
  h ↦ let := h.toField; by simpa [-not_and, not_and', insert_subset_iff] using!
    (exists_eq_single_of_mul_eq_zero (unimodular.map ψ a) (unimodular.map ψ b) · |>.1))))
  ?_ ?_, ?_⟩ <;> (first | rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ ⟨⟩ ⟨c, rfl⟩ | intros; ext ⟨⟨⟩, ⟨⟩⟩)
  <;> erw [mk_eq_mk_iff_cross_mul] <;> simp [forall_fin_succ, ← Finset.mul_sum] <;> grind
```

## `eq_comp_structureMap_of_ker_le`

**Lemma**

For any parameter of type $R \longrightarrow \mathord{\text{\_}}$ $\zeta$, parameter of type $R \longrightarrow K$ $\varphi$, assuming $\mathord{\text{ker}}\left(\mathord{\text{ζ.hom}}\right)$ is less than or equal to $\mathord{\text{ker}}\left(\mathord{\text{φ.hom}}\right)$ (denoted by $h$), $\varphi$ equals $\zeta \gg \mathord{\text{structureMap}}$.

$$
\begin{gathered}
\forall\, \zeta : R \longrightarrow \mathord{\text{\_}},\; \varphi : R \longrightarrow K,\; h : \mathord{\text{ker}}\left(\mathord{\text{ζ.hom}}\right) \le \mathord{\text{ker}}\left(\mathord{\text{φ.hom}}\right), \\
\varphi = \zeta \gg \mathord{\text{structureMap}}
\end{gathered}
$$

**Lean declaration (line 93)**

```lean
lemma eq_comp_structureMap_of_ker_le {ζ : R ⟶ _} {φ : R ⟶ K} (h : ker ζ.hom ≤ ker φ.hom) : φ =
  ζ ≫ structureMap
```

## `CutsOutLocus`

> The elements f_i of R cut out the locus P at x in X(R): a map of k-algebras α: R → C kills
> all f_i exactly when α(x) satisfies P.

**Definition of the proposition**

For any parameter of type $\mathord{\text{CommAlg}}\left(k\right) \mathbin{\text{⥤}} \mathord{\text{Type}}\left(1\right)$ $X$, parameter of type $\forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}} \Longrightarrow \mathord{\text{\_}}$ $P$, parameter $x$, parameter of type $\mathord{\text{Fin}}\left(d\right) \to R$ $f$, For any parameter $C$, $\alpha$, $\mathord{\text{span}}\left(\mathord{\text{range}}\left(f\right)\right)$ is less than or equal to $\mathord{\text{ker}}\left(\mathord{\text{α.hom}}\right)$ if and only if $P\left(C, \mathord{@}\mathord{\text{X.map}}\left(R, C, \alpha, x\right)\right)$ holds.

$$
\begin{gathered}
\forall\, X : \mathord{\text{CommAlg}}\left(k\right) \mathbin{\text{⥤}} \mathord{\text{Type}}\left(1\right),\; P : \forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}} \Longrightarrow \mathord{\text{\_}},\; x,\; f : \mathord{\text{Fin}}\left(d\right) \to R, \\
\forall\, C, \alpha, \\
\mathord{\text{span}}\left(\mathord{\text{range}}\left(f\right)\right) \le \mathord{\text{ker}}\left(\mathord{\text{α.hom}}\right) \iff P\left(C, \mathord{@}\mathord{\text{X.map}}\left(R, C, \alpha, x\right)\right)
\end{gathered}
$$

**Lean declaration (line 98)**

```lean
def CutsOutLocus (X : CommAlg k ⥤ Type 1) (P : ∀ _, _ → _) x (f : Fin d → R) :=
  ∀ C α, span (range f) ≤ ker α.hom ↔ P C (@X.map R C α x)
```

## `mem_offPoints_iff`

**Lemma**

For any parameter of type $\mathord{\text{IsField}}\left(K\right)$ $l$, assuming an instance of $\mathord{\text{IsSepFunctor}}\left(X\right)$ is available, $x$ belongs to $\mathord{\text{offPoints}}\left(s, K\right)$ if and only if it is not the case that $\mathord{@}\mathord{\text{ComesFromPoints}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, X, s, K, x\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsSepFunctor}}\left(X\right)\right],\; l : \mathord{\text{IsField}}\left(K\right), \\
x \in \mathord{\text{offPoints}}\left(s, K\right) \iff \neg \mathord{@}\mathord{\text{ComesFromPoints}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, X, s, K, x\right)
\end{gathered}
$$

**Lean declaration (line 101)**

```lean
lemma mem_offPoints_iff [IsSepFunctor X] (l : IsField K) : x ∈ offPoints s K ↔
  ¬@ComesFromPoints _ _ X s K x
```

## `CutsOutLocus.preimage_fieldLocus_not`

**Lemma**

For any parameter of type $\mathord{\text{CutsOutLocus}}\left(X, P, x, g\right)$ $h$, $\left(\mathord{\text{fieldLocus}}\left(\left(\neg P\left(\mathord{\cdot}, \mathord{\cdot}\right)\right)\right)\right).\mathord{\text{preimage}}\left(\mathord{\text{pointMap}}\left(x\right)\right)$ equals $\mathord{\text{unimodular.preimage}}\left(\mathord{\text{pointMap}}\left(\left\langle g \right\rangle\right)\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{CutsOutLocus}}\left(X, P, x, g\right), \\
\left(\mathord{\text{fieldLocus}}\left(\left(\neg P\left(\mathord{\cdot}, \mathord{\cdot}\right)\right)\right)\right).\mathord{\text{preimage}}\left(\mathord{\text{pointMap}}\left(x\right)\right) = \mathord{\text{unimodular.preimage}}\left(\mathord{\text{pointMap}}\left(\left\langle g \right\rangle\right)\right)
\end{gathered}
$$

**Lean declaration (line 105)**

```lean
lemma CutsOutLocus.preimage_fieldLocus_not (h : CutsOutLocus X P x g) :
  (fieldLocus (¬P · ·)).preimage (pointMap x) = unimodular.preimage (pointMap ⟨g⟩)
```

## Lean context

```lean
open CategoryTheory CommAlgCat Fin Ideal MvPolynomial Set MonoidalCategory RingHom

attribute [local simp] mem_span_singleton span_le Units.smul_def _root_.funext_iff

variable (k) [Field k] (d) {A : CommAlg k} {v w : Fin (d + 1) → A} {h : span (range v) = ⊤}

variable {k d}

variable [CharZero k]

variable (k d)

variable {k : _} [Field k] {X} {d : _} {R K : CommAlg k} {g : Fin d → R} {x P s}
```
