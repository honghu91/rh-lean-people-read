# Mathematical notes on `AptTupleDefs.lean`

Source file `src/New/Selmer/AptTupleDefs.lean`

Declarations identified: 13.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: records of the data and parameters of this proof, names for its objects.
> 
> Part of: Galois representations of theta lifts: irreducible block plus string (see
> New.Selmer.RowsExist).
> 
> This file: here (unlike New.Rows, New.Columns, where they are forms) a column is a conjugate
> self-dual ℓ-adic representation with prescribed jumps, unramified off S and ℓg, and a row is one
> with S empty whose lattices span all matrices. Also the Selmer length bound and the unit cr_ℓ.
> Apt labels, idempotents, normalising character, labelled columns, row-plus-string predicate.

## `IsConjSelfDual`

> R is continuous, has non-degenerate trace form, and is conjugate self-dual on traces: tr
> R(g^c) = cyc(g)^{1−t} tr R(g⁻¹) for all g, with t = 0 read as t = 1.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 21)**

```lean
structure IsConjSelfDual {D : Data P} {n} [Fintype n] t (R : GalRep ℓ D.E n) where
  continuous : Continuous R
  nondeg : IsTraceNondeg R
  trace_conj g : (R (conjGal g)).1.trace = cycInv ℓ _ _ g ^ (t - 1) * (R g⁻¹).1.trace
```

## `crudeUnit`

> The real number cr_ℓ = v_ℓ(Mk) + 2^{−ℓ}, where Mk is the integer `Data.chosenGroupOrder`.

**Definition**

Given natural number $\mathord{\text{ℓ}}$, parameter $P$, parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, define $\mathord{\text{crudeUnit}}\left(\mathord{\text{ℓ}}, P, D\right)$ as $\mathord{\text{padicValNat}}\left(\mathord{\text{ℓ}}, \mathord{\text{D.chosenGroupOrder}}\right) + \frac{1}{2}^{\mathord{\text{ℓ}}}$ with values of type $\mathord{\text{NNReal}}$.

$$
\mathord{\text{crudeUnit}}\left(\mathord{\text{ℓ}}, P, D\right) = \mathord{\text{padicValNat}}\left(\mathord{\text{ℓ}}, \mathord{\text{D.chosenGroupOrder}}\right) + \frac{1}{2}^{\mathord{\text{ℓ}}}
$$

**Lean declaration (line 27)**

```lean
def crudeUnit (ℓ : ℕ) {P} (D : Data P) : NNReal := padicValNat ℓ D.chosenGroupOrder + (1 / 2) ^ ℓ
```

## `SelmerLengthLe`

> For all large O: z ∈ O, z − 1 is a unit, and on some lattice in ψR the element γ ∈ ker cyc
> acts by z, and the continuous cocycles mod ℓ^m unramified off ℓg₀g₁, Q, Q̄, obeying
> `crysRels`, zero at γ, have normalised length ≤ (10fn + 1)·`crudeUnit`, n the
> rank.

This declaration is shown in the original Lean. Unsupported symbol in.

**Lean declaration (line 34)**

```lean
def SelmerLengthLe Q m γ (z : intQpBar ℓ) := ∀ᶠ O : CoeffRing ℓ in .atTop, ∃ u ψ' y, y.1 = ↑z ∧
  IsLatticeIn R u ∧ (∀ g, ψ' g = ψ g) ∧ let ρ := twistRep (.id O) ψ' u; ρ γ = (y : ↑O) • 1 ∧
    IsUnit (y - 1) ∧ cycChar Ω ℓ γ = 1 ∧ O.normLength (Module.length O ↥(selmerModule ρ
    (placesDividing _ ℓ ∪ placesAboveG D ∪ .conjClosure Q) (crysRels ρ) (QuotSpan (ℓ ^ m : ↑O)) ⊓
    (LinearMap.proj γ).ker)) ≤ 10 * D.f * Fintype.card n * crudeUnit ℓ D + crudeUnit ℓ D
```

## `IsColumn`

> A column of level S: R satisfies `IsConjSelfDual`; at places off S or above ℓg it is
> potentially crystalline (finite on inertia off ℓ) with jumps J, and crystalline (unramified
> off ℓ) if the place is prime to g.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 43)**

```lean
structure IsColumn extends IsConjSelfDual t R where
  local_conditions : ∀ v ∉ S \ (placesDividing _ ℓ ∪ placesAboveG D), ∀ ⦃A : ClosurePlace⦄,
    IsPlaceOver A v → IsFiniteTypeAt R A ∧ HasJumpsAt R A J ∧ (v ∉ placesAboveG D → IsGoodAt R A)
```

## `IsRow`

> A row: `IsColumn` with S empty, jumps as in `IsRowType`, bounded v(det(R(γ) −
> 1)) at places above g, lattices spanning all matrices, and two elements acting by scalars,
> one inertial and residually of large order.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 50)**

```lean
structure IsRow extends IsColumn D t J ∅ R, IsRowType D (Fintype.card n) t J where
  inertia_above_g : ∀ v ∈ placesAboveG D \ placesDividing _ ℓ,
    ∀ ⦃A : ClosurePlace⦄ (h : IsPlaceOver A v), ∃ γ N, (D.IsChosen v → γ = h.tameGenerator) ∧
    A.valuation N.cast = 1 ∧ (∀ i ∈ inertiaGroup _ A, R (i ^ N) = 1) ∧
    ∀ b, ellVal ((R (idOrConjInv b γ)).1 - 1).det ≤ Fintype.card n * crudeUnit ℓ D
  span_and_scalar : ∀ᶠ O in .atTop, ∀ u, IsLatticeIn (O := O) R u → Submodule.span O
    (.range u) = ⊤ ∧ ∃ g i α, (cycChar Ω ℓ g).1 = D.g i ^ Fintype.card n ∧ u g = (α : ↑O) • 1
  exists_scalar_inertia : ∃ᵉ (γ ∈ inertiaAbove (placesAboveG D \ placesDividing _ ℓ)) (y :
    PadicAlgCl ℓ), (R γ).1 = y • 1 ∧
    ∀ᵉ (a) (j ∈ Set.Icc 1 (4 * Fintype.card n + 2)), ‖(y ^ ℓ ^ a) ^ j - 1‖ = 1
```

## `chiOneInv`

> The ℓ-adic avatar of the algebraic character bc(υ^{−r₋})·υ^r·|·|^{r/2}, r the rank of W and
> r₋ its number of signs −1; it normalises representations of forms on V.

**Abbreviation**

define $\mathord{\text{chiOneInv}}$ as $\mathord{\text{HasWeight.inv}}\left(\left(\mu := \mathord{\text{O.a}}\right).\mathord{\text{toAlgebraic}}, -\mathord{\text{card}}\left(r\right), 0\right).\mathord{\text{avatar}}$.

$$
\mathord{\text{chiOneInv}} = \mathord{\text{HasWeight.inv}}\left(\left(\mu := \mathord{\text{O.a}}\right).\mathord{\text{toAlgebraic}}, -\mathord{\text{card}}\left(r\right), 0\right).\mathord{\text{avatar}}
$$

**Lean declaration (line 68)**

```lean
abbrev chiOneInv := (HasWeight.inv (μ := O.a).toAlgebraic (-card r) 0).avatar
```

## `chiOneInv_spec`

> Let A lie over w ∤ ℓ and let s⁻¹ act on the residue field of A as the (Nw)^k-th power. Then
> `chiOneInv` sends s to ι(ν_w)^{−k}, ν_w the scalar `AutChar.frobValue` for υ^{r₋} and the
> rank of W.

**Lemma**

For any parameter of type $\mathord{\text{AuxPair}}\left(\mathord{\text{D.E}}, r, n\right)$ $O$, parameter of type $\mathord{\text{FinPlace}}\left(\mathord{\text{\_}}\right)$ $w$, parameter of type $\mathord{\text{ClosurePlace}}$ $A$, parameter of type $\mathord{\text{IsPlaceOver}}\left(A, w\right)$ $a$, parameter $k$, parameter $s$, parameter of type $\mathord{\text{IsFrob}}\left(A, \mathord{\text{w.q}}^{k}, s^{-1}\right)$ $h$, assuming $\uparrow \mathord{\text{ℓ}}$ does not belong to $\mathord{\text{w.1}}$ (denoted by $l$), $\mathord{\text{chiOneInv}}\left(O, s\right)$ equals $\mathord{\text{ιℓ}}\left(\mathord{\text{O.a.frobValue}}\left(r, w\right)^{-1}\right)^{k}$.

$$
\begin{gathered}
\forall\, O : \mathord{\text{AuxPair}}\left(\mathord{\text{D.E}}, r, n\right),\; w : \mathord{\text{FinPlace}}\left(\mathord{\text{\_}}\right),\; A : \mathord{\text{ClosurePlace}},\; a : \mathord{\text{IsPlaceOver}}\left(A, w\right),\; l : \uparrow \mathord{\text{ℓ}} \notin \mathord{\text{w.1}},\; k,\; s,\; h : \mathord{\text{IsFrob}}\left(A, \mathord{\text{w.q}}^{k}, s^{-1}\right), \\
\mathord{\text{chiOneInv}}\left(O, s\right) = \mathord{\text{ιℓ}}\left(\mathord{\text{O.a.frobValue}}\left(r, w\right)^{-1}\right)^{k}
\end{gathered}
$$

**Lean declaration (line 73)**

```lean
lemma chiOneInv_spec {O : AuxPair D.E r n} {w : FinPlace _} {A : ClosurePlace} (a :
  IsPlaceOver A w) (l : ↑ℓ ∉ w.1) k {s} (h :
  IsFrob A (w.q ^ k) s⁻¹) : chiOneInv O s = ιℓ (O.a.frobValue r w)⁻¹ ^ k
```

## `normalisedRep`

> The normalised representation: R twisted by the character `chiOneInv`.

**Abbreviation**

define $\mathord{\text{normalisedRep}}$ as $\mathord{\text{twistByChar}}\left(\left(m := n\right), \mathord{\text{chiOneInv}}\left(O\right), R\right)$.

$$
\mathord{\text{normalisedRep}} = \mathord{\text{twistByChar}}\left(\left(m := n\right), \mathord{\text{chiOneInv}}\left(O\right), R\right)
$$

**Lean declaration (line 82)**

```lean
abbrev normalisedRep := twistByChar (m := n) (chiOneInv O) R
```

## `twistedLabel`

> The label c_i with its roots multiplied by the element of the residue field that labels the
> character ψ_w⁻¹, w the i-th chosen place of O and ψ the tame part of its character.

**Definition**

Given parameter $i$, define $\mathord{\text{twistedLabel}}\left(i\right)$ as $c\left(i\right).\mathord{\text{scaleRoots}}\left(\mathord{\text{charName}}\left(\mathord{\text{faithfulChar}}\left(\mathord{\text{ResField}}\left(\mathord{\text{O.chosenPlace}}\left(i\right)\right)\right), \mathord{\text{O.ψ}}\left(\mathord{\text{\_}}\right)^{-1}\right).1\right)$.

$$
\mathord{\text{twistedLabel}}\left(i\right) = c\left(i\right).\mathord{\text{scaleRoots}}\left(\mathord{\text{charName}}\left(\mathord{\text{faithfulChar}}\left(\mathord{\text{ResField}}\left(\mathord{\text{O.chosenPlace}}\left(i\right)\right)\right), \mathord{\text{O.ψ}}\left(\mathord{\text{\_}}\right)^{-1}\right).1\right)
$$

**Lean declaration (line 86)**

```lean
def twistedLabel i :=
  (c i).scaleRoots (charName (faithfulChar (ResField (O.chosenPlace i))) (O.ψ _)⁻¹).1
```

## `IsApt`

> O has the places of ϑ, tame part ω^jϑ (1 ≤ j ≤ m), odd ranks r' ≤ r, n − r' ≤ t; the c_i are
> labels of degree r', twisted labels lack the root 1, and over each g_k one label is
> primitive with r' = r, or X − 1 with r' = 1.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 92)**

```lean
structure IsApt (ϑ : D.Twist) where
  toLevelPlaces_eq : O.toLevelPlaces = D.levelPlaces ϑ
  tame_part_eq : ∃ j ∈ Icc 1 D.m, O.ψ = D.ω ^ (j : ℤ) * ϑ.ψ
  odd : Odd (card r) ∧ Odd O.rankDiff
  rank_le : card r ≤ D.r ∧ O.rankDiff ≤ D.t
  isLabel i : IsLabel (card r) (c i)
  exists_primitive k : ∃ i, ↑(D.g k) ∈ (O.chosenPlace i).1 ∧
    (card r = D.r ∧ IsPrimitiveLabel (card r) (c i) ∨ card r = 1 ∧ c i = X - 1)
  isLabel_twistedLabel i : ¬(twistedLabel O c i).IsRoot 1
```

## `tupleProj`

> The endomorphism of the space of forms given by the action of the group-algebra idempotent
> attached to the tuple of labels c.

**Abbreviation**

define $\mathord{\text{tupleProj}}$ as $\mathord{\text{O.groupAlgAction}}\left(\mathord{\text{tupleIdem}}\left(r, c\right)\right)$.

$$
\mathord{\text{tupleProj}} = \mathord{\text{O.groupAlgAction}}\left(\mathord{\text{tupleIdem}}\left(r, c\right)\right)
$$

**Lean declaration (line 104)**

```lean
abbrev tupleProj := O.groupAlgAction (tupleIdem r c)
```

## `HasRow`

> R is a row, and for every tame character ϑ, each eigenform lifting z on a pair V with
> character μϑ has normalised trace ψ·tr R + Σ_{e<t} cyc^{−e}, ψ the avatar of ϑ⁻¹.

**Definition of the proposition**

(There exists parameter $\tau$ such that $\mathord{\text{IsRow}}\left(\left(n := r\right), D, \mathord{\text{O.rankDiff}}, \tau, R\right)$ holds) and (For any parameter of type $\mathord{\text{D.TameChar}}$ $\mathord{\text{ϑ}}$, parameter of type $\mathord{\text{AuxPair}}\left(\mathord{\text{\_}}, r, n\right)$ $V$, parameter $y$, $H$, $S$, if $\mathord{\text{V.μ}}$ equals $\mathord{\text{O.μ}} \cdot \mathord{\text{ϑ.toAutChar}}$ and $\mathord{\text{V.Lifts}}\left(y, z\right)$ holds and $\mathord{\text{IsEigenform}}\left(y, H\right)$ holds and $\mathord{\text{Attached}}\left(H, S\right)$ holds, then For any parameter $g$, $\mathord{\text{normalisedRep}}\left(V, S, g\right).1.\mathord{\text{trace}}$ equals $\mathord{\text{ϑ.invAvatar}}\left(g\right) \cdot R\left(g\right).1.\mathord{\text{trace}} + \sum_{e \in \mathord{\text{.range}}\left(\mathord{\text{V.rankDiff}}\right)} \mathord{\text{cycInv}}\left(\mathord{\text{ℓ}}, \mathord{\text{\_}}, \mathord{\text{\_}}, g\right)^{e}$).

$$
\left(\exists\, \tau,\quad \mathord{\text{IsRow}}\left(\left(n := r\right), D, \mathord{\text{O.rankDiff}}, \tau, R\right)\right) \land \left(\forall\, \mathord{\text{ϑ}} : \mathord{\text{D.TameChar}},\;V : \mathord{\text{AuxPair}}\left(\mathord{\text{\_}}, r, n\right),\;y, H, S,\quad \mathord{\text{V.μ}} = \mathord{\text{O.μ}} \cdot \mathord{\text{ϑ.toAutChar}} \Longrightarrow \mathord{\text{V.Lifts}}\left(y, z\right) \Longrightarrow \mathord{\text{IsEigenform}}\left(y, H\right) \Longrightarrow \mathord{\text{Attached}}\left(H, S\right) \Longrightarrow \left(\forall\, g,\quad \mathord{\text{normalisedRep}}\left(V, S, g\right).1.\mathord{\text{trace}} = \mathord{\text{ϑ.invAvatar}}\left(g\right) \cdot R\left(g\right).1.\mathord{\text{trace}} + \sum_{e \in \mathord{\text{.range}}\left(\mathord{\text{V.rankDiff}}\right)} \mathord{\text{cycInv}}\left(\mathord{\text{ℓ}}, \mathord{\text{\_}}, \mathord{\text{\_}}, g\right)^{e}\right)\right)
$$

**Lean declaration (line 108)**

```lean
def HasRow := (∃ τ, IsRow (n := r) D O.rankDiff τ R) ∧ ∀ {ϑ : D.TameChar} {V : AuxPair _ r n} {y H
  S}, V.μ = O.μ * ϑ.toAutChar → V.Lifts y z → IsEigenform y H → Attached H S → ∀ g, (normalisedRep V
  S g).1.trace = ϑ.invAvatar g * (R g).1.trace + ∑ e ∈ .range V.rankDiff, cycInv ℓ _ _ g ^ e
```

## `IsLabelledColumn`

> R is a column (`IsColumn`) for k of type J and level S, and inertia at each chosen place
> of O is killed through the tame characters given by the roots of its label c.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 114)**

```lean
structure IsLabelledColumn extends IsColumn (n := m) D k J S R where
  labelled ⦃i A⦄ : IsLabelledAt A (faithfulChar (ResField (O.chosenPlace i))) (card r).factorial
    (PolyKillsAt R A) (c i)
```

## Lean context

```lean
noncomputable section

variable {ℓ} [ThePrime ℓ] {P} (D : Data P) [PadicIso ℓ] {n} [Fintype n] (t)
  (J : (D.E →+* ℂ) → Multiset ℤ) (ψ : AbsGal D →* PadicAlgCl ℓ) (S) (R : GalRep ℓ D.E n)

variable {D} in

open Polynomial Fintype Set AlgHeckeChar AutChar

variable {ℓ : _} [ThePrime ℓ] {P : _} {D : Data P} [PadicIso ℓ] {r} {n : _} {m} [Fintype r] [Fintype
  n] [Fintype m] (O : AuxPair D.E r n) (k) (J : _) (c : ∀ i, (ResField (O.chosenPlace i))[X]) (S :
  _) (z) (R : _)
```
