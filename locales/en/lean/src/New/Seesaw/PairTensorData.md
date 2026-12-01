# Mathematical notes on `PairTensorData.lean`

Source file `src/New/Seesaw/PairTensorData.lean`

Declarations identified: 29.
Declarations shown in the original Lean: 10.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: records of the data and parameters of this proof, names for its objects.
> 
> This file: Integral branching pairing for interlacing weights; definite periods as class sums, norm
> bound. Names for spaces, characters, levels, lifts and descents on the two grids.

## `exists_branching_pairing`

> For weights of parameters l′ (rank n+1) and −l (rank n), l, l′ interlacing, some integer
> matrix B pairs them invariantly under diag(g,u) up to ∏det(u_τ)^{N_τ}, with explicit bounds
> on N and B, and periods over definite U(n) are constants times means of this pairing.

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 22)**

```lean
lemma exists_branching_pairing [Nonempty n] {l l' s t r} {σ : _ ⊕ Unit ≃ n'} (hσ :
  (s ⊕ᵥ r) ∘ σ.symm = t) (ht : t = 1) (h : IsHCParam κ e l') (h' : IsHCParam κ' e' (-l)) (hi :
  ∀ w x, (#{j | x < l' w j} - #{i | x < l w i} : ℤ) ∈ Icc 0 1) : ∃ B : Matrix _ _ ℤ, (∃ N : _ → ℤ,
  (∀ (S R : Type) [CommRing S] [StarRing S] [Field R] [CharZero R] (f : _ → S →+* R) g u v' v,
  weylRep κ' e' (g.1.map <| f ·) *ᵥ v' ⬝ᵥ B.map (↑) *ᵥ weylRep κ e ((U.block σ (g, u)).1.map <|
  f ·) *ᵥ v = (∏ τ, (u.1.map (f τ)).det ^ N τ : Rˣ) * v' ⬝ᵥ B.map (↑) *ᵥ v) ∧ (∀ τ, (N τ).natAbs ≤
  boxes κ (card n') + (e τ).natAbs) ∧ ∀ M, boxes κ (card n') ≤ M → ∀ v' v, ‖v' ⬝ᵥ B.map (↑) *ᵥ v‖ ≤
  ((M ^ M) ^ 3 :) * √(weylNormSq v') * √(weylNormSq v)) ∧ ∀ g, ∃ c, ∀ (V : Space E n s) [V.IsStd]
  (η : AlgForm n _ e') (φ : AlgForm _ _ e) u K [IsLevel K], ∫ x, ofAlgForm (-l) s η x *
  ofAlgForm l' t φ (G.reindex σ hσ (.sum (x, 1, u)) * (g, 1)) ∂V.quotMeasure = c / stdLevelIndex K *
  classIntegral stdRatPoints K fun h ↦ η.1 h ⬝ᵥ B.map (↑) *ᵥ φ.1 (U.block σ (h, u)) := by
  obtain ⟨hn, ⟨⟩, κ₀, e₀, k⟩ := by simpa using card_congr σ.symm, (by simp_all [funext_iff,
    reindex_equiv σ] : (s, r, t) = 1),
    exists_isHCParam_of_hasGap (by simpa using h'.hasGap · 0 |>.neg)
  let d τ q := (hcParameter κ₀ e₀ (card n) τ q - hcParameter κ e (card n') τ q.succ) / 2
  have J w q (o : q.succ ≤ card n) : d w q ∈ Icc 0 ↑(κ w q.succ) := by
    obtain ⟨⟨i, a⟩, ⟨j, _⟩, _, c⟩ := k.exists_decrPosition_eq w o,
      h.exists_decrPosition_eq w (.trans o hn.ge), h.exists_decrPosition_eq w (o.trans_lt hn.ge)
    rcases a.2.2 (l' w j), c.2.2 (l w i), hi w (l' w j),
      hi w (l w i); grind -linarith [decrPosition]
  obtain ⟨⟨A, L, hv, -, hA⟩, b, b1, b2, b3⟩ := exists_dual_pairing_of_isHCParam k h',
    exists_branching_matrix (fun _ ↦ σ) κ₀ 0 e e₀ (funext₂ fun w q ↦ (κ w q).sub_add_min_cancel
    (d w (q - 1)).toNat) (by grind -linarith) nofun (by grind -linarith [card_pos_iff])
  use A * b, ⟨_, by introv _; rw [map_intCast_mul_mulVec, mulVec_mulVec v, b1 _ (g.1.map <|
    f ·) (f · |> u.1.map |>.det)] <;> simp [map_intCast_mul_mulVec, ← mulVec_mulVec, Units.smul_def,
    ← ext_iff, PolyRep.blockScalar, reindex_equiv σ]; tauto, fun τ ↦ ?_, fun M m _ _ ↦ ?_⟩, fun g ↦
    (integral_algFormCoeff_blockEmb (stdSpace ..) (by simp) b3 (_ ∘ₗ conjWeylRep κ e g⁻¹) _).imp
    fun _ H V _ η φ _ _ _ ↦ by simpa [algFormCoeff, map_intCast_mul_mulVec,
    IsStd.eq_stdSpace] using! H φ _ _ _ _ (isAutomorphic_algFormCoeff η) (hv _ _)
  grw [Int.natAbs_add_le, ← FitsRanks.refl.sum_diagramWeight_eq_boxes,
    ← single_le_sum _ (mem_univ (τ, ⟨0, by omega⟩))] <;> simp; simp [diagramWeight_apply]; bound
  grw [map_intCast_mul_mulVec, (hA _).choose_spec.2, gramForm_apply,
    le_sqrt_of_sq_le (posDef_cauchy_schwarz weylGram_posDef ..),
    ← weylNormSq, ← weylNormSq, (hA _).choose_spec.1, b2] <;> simp [field, sqrt_sq_eq_abs]
  grw [← boxes, ← m, ← FitsRanks.refl.sum_diagramWeight_eq_boxes,
    ← @FitsRanks.sum_diagramWeight_eq_boxes n, sum_le_sum]
  intro (w, q); grind -linarith [J w _ (Nat.sub_one_lt_of_lt _)]; grind
```

## `gridSpace`

> The hermitian space at node (i, j) of grid z, offset o: for o = 0, Y_j at (0, j) in V and Y₀
> ⊕ ⟨1⟩ at (0, 0) in Z; for o > 0, at (0, 0) the opposite of that for o − 1; otherwise
> `signedSpace`.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 68)**

```lean
def gridSpace : ∀ o z i j, Space D.E _ (D.gridSigns z o i j)
  | 0, true, 0, 0 => ((D.spaceY 0).sum (signedSpace ..)).reindex (.refl _) D.gridSigns_zero.symm
  | 0, false, 0, j => D.spaceY j | _ + 1, _, 0, 0 => (gridSpace ..).neg | _, _, _, _ =>
    signedSpace ..
```

## `gridKernel`

> The pair of kernels `kernelPair` for the parameter and signs at the node (i, j) of grid
> z.

**Definition**

Given parameter $z$, $i$, $j$, define $\mathord{\text{gridKernel}}\left(z, i, j\right)$ as $\mathord{\text{kernelPair}}\left(\mathord{\text{D.gridParam}}\left(z, 0, i, j\right), \mathord{\text{D.gridSigns}}\left(z, 0, i, j\right)\right)$.

$$
\mathord{\text{gridKernel}}\left(z, i, j\right) = \mathord{\text{kernelPair}}\left(\mathord{\text{D.gridParam}}\left(z, 0, i, j\right), \mathord{\text{D.gridSigns}}\left(z, 0, i, j\right)\right)
$$

**Lean declaration (line 75)**

```lean
def gridKernel z i j := kernelPair (D.gridParam z 0 i j) (D.gridSigns z 0 i j)
```

## `GridForm`

> The forms on the unitary group of the node (a, b) of grid z whose type has the doubled
> parameter −`Data.gridParam`.

**Abbreviation**

Given parameter $z$, $a$, $b$, define $\mathord{\text{GridForm}}\left(z, a, b\right)$ as $\mathord{\text{gridSpace}}\,\ldots.\mathord{\text{Form}}\left(\mathord{\text{D.gridKernel}}\left(z, a, b, \mathord{\text{true}}\right)\right)$.

$$
\mathord{\text{GridForm}}\left(z, a, b\right) = \mathord{\text{gridSpace}}\,\ldots.\mathord{\text{Form}}\left(\mathord{\text{D.gridKernel}}\left(z, a, b, \mathord{\text{true}}\right)\right)
$$

**Lean declaration (line 79)**

```lean
abbrev GridForm z a b := (gridSpace ..).Form (D.gridKernel z a b true)
```

## `gridChar`

> The character μ⁰_{l+1} ϑ^{l+1} υ^⌊|n|/2⌋ if c is true, and the untwisted μ⁰_{l+1} υ^⌈|n|/2⌉
> if c is false.

This declaration is shown in the original Lean. Expected ), found then.

**Lean declaration (line 83)**

```lean
def gridChar := D.liftChar (bif c then ϑ.pow (l + 1) else .one) (l + 1) *
  WeilData.upsilonU1 ^ ((Fintype.card n + (!c).toNat) / 2)
```

## `gridTamePart`

> The family ω_w^{l+1} ϑ_w^{l+1} of residue field characters if c is true, ω_w^{l+1}
> otherwise: the tame part of μ_{l+1}⁰ϑ^{l+1}, respectively μ_{l+1}⁰.

This declaration is shown in the original Lean. Expected ), found then.

**Lean declaration (line 88)**

```lean
abbrev gridTamePart := D.liftTamePart (bif c then ϑ.pow (l + 1) else .one) (l + 1)
```

## `triangleOrder`

> The order of the general linear group over the residue ring of `Data.triangleModulus`, of the
> rank of the space at node (0, n) of grid z.

**Abbreviation**

Given parameter $z$, $\mathord{\text{ϑ}}$, $n$, define $\mathord{\text{triangleOrder}}\left(z, \mathord{\text{ϑ}}, n\right)$ as $\mathord{\text{Fintype.card}}\left(\mathord{\text{GL}}\left(\mathord{\text{D.GridIndex}}\left(z, 0, n\right), \mathord{\text{D.triangleModulus}}\left(z, \mathord{\text{ϑ}}\right).\mathord{\text{ResRing}}\right)\right)$.

$$
\mathord{\text{triangleOrder}}\left(z, \mathord{\text{ϑ}}, n\right) = \mathord{\text{Fintype.card}}\left(\mathord{\text{GL}}\left(\mathord{\text{D.GridIndex}}\left(z, 0, n\right), \mathord{\text{D.triangleModulus}}\left(z, \mathord{\text{ϑ}}\right).\mathord{\text{ResRing}}\right)\right)
$$

**Lean declaration (line 92)**

```lean
abbrev triangleOrder z ϑ n := Fintype.card (GL (D.GridIndex z 0 n) (D.triangleModulus z ϑ).ResRing)
```

## `Node`

> Nodes of the two grids: triples (z, a, b), standing for the space V_{a,b} if z is false and
> Z_{b,a} if z is true.

**Abbreviation**

define $\mathord{\text{Node}}$ as $\mathord{\text{Bool}} \times \mathbb{N} \times \mathbb{N}$.

$$
\mathord{\text{Node}} = \mathord{\text{Bool}} \times \mathbb{N} \times \mathbb{N}
$$

**Lean declaration (line 96)**

```lean
abbrev Node := Bool × ℕ × ℕ
```

## `NodeIndex`

> The basis index set `Data.GridIndex` of the grid node p = (z, i, j).

**Abbreviation**

Given parameter of type $\mathord{\text{Node}}$ $p$, define $\mathord{\text{NodeIndex}}\left(p\right)$ as $\mathord{\text{D.GridIndex}}\left(\mathord{\text{p.1}}, \mathord{\text{p.2.1}}, \mathord{\text{p.2.2}}\right)$.

$$
\mathord{\text{NodeIndex}}\left(p\right) = \mathord{\text{D.GridIndex}}\left(\mathord{\text{p.1}}, \mathord{\text{p.2.1}}, \mathord{\text{p.2.2}}\right)
$$

**Lean declaration (line 99)**

```lean
abbrev NodeIndex (p : Node) := D.GridIndex p.1 p.2.1 p.2.2
```

## `nodeLevel`

> The level at node p, inside GL over O_E/𝔟Q, 𝔟 the b₁-th power of the product of the chosen
> places: trivial at (false, 0, b), else the kernel of reduction modulo 𝔟.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 103)**

```lean
def nodeLevel p := if !p.1 ∧
  p.2.1 = 0 then ⊥ else (GeneralLinearGroup.map (n := D.NodeIndex p) (reduceToTriangle ϑ true)).ker
```

## `levelIndex`

> The index of the level `Data.nodeLevel` at node (a, b) of grid z in the general linear group,
> as a complex number.

**Abbreviation**

Given parameter $z$, $a$, $b$, define $\mathord{\text{levelIndex}}\left(z, a, b\right)$ as $\left(\mathord{\text{nodeLevel}}\left(\mathord{\text{ϑ}}, \left(z, a, b\right)\right).\mathord{\text{index}} : \mathbb{C}\right)$.

$$
\mathord{\text{levelIndex}}\left(z, a, b\right) = \left(\mathord{\text{nodeLevel}}\left(\mathord{\text{ϑ}}, \left(z, a, b\right)\right).\mathord{\text{index}} : \mathbb{C}\right)
$$

**Lean declaration (line 108)**

```lean
abbrev levelIndex z a b := ((nodeLevel ϑ (z, a, b)).index : ℂ)
```

## `gridLevelForms`

> The forms on Z_{i,0} of the type of `Data.GridForm` fixed by the principal level of
> `Data.gridLevelGen`.

**Abbreviation**

Given parameter $i$, define $\mathord{\text{gridLevelForms}}\left(i\right)$ as $\mathord{\text{levelSpace}}\left(\mathord{\text{gridSpace}}\,\ldots.\mathord{\text{formRep}}\left(\mathord{\text{D.gridKernel}}\left(\mathord{\text{true}}, 0, i, \mathord{\text{true}}\right)\right), \mathord{\text{principalLevel}}\left(\mathord{\text{\_}}, \mathord{\text{D.gridLevelGen}}\right)\right)$.

$$
\mathord{\text{gridLevelForms}}\left(i\right) = \mathord{\text{levelSpace}}\left(\mathord{\text{gridSpace}}\,\ldots.\mathord{\text{formRep}}\left(\mathord{\text{D.gridKernel}}\left(\mathord{\text{true}}, 0, i, \mathord{\text{true}}\right)\right), \mathord{\text{principalLevel}}\left(\mathord{\text{\_}}, \mathord{\text{D.gridLevelGen}}\right)\right)
$$

**Lean declaration (line 112)**

```lean
abbrev gridLevelForms i :=
  levelSpace ((gridSpace ..).formRep (D.gridKernel true 0 i true)) (principalLevel _ D.gridLevelGen)
```

## `isConjKernelPair_gridKernel`

**Lemma**

assuming $i$ is less than or equal to $\mathord{\text{D.m}}$ and $j$ is less than or equal to $\mathord{\text{D.m}}$ (denoted by $h$), $\mathord{\text{IsConjKernelPair}}\left(\mathord{\text{D.gridKernel}}\left(z, i, j\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : i \le \mathord{\text{D.m}} \land j \le \mathord{\text{D.m}}, \\
\mathord{\text{IsConjKernelPair}}\left(\mathord{\text{D.gridKernel}}\left(z, i, j\right)\right)
\end{gathered}
$$

**Lean declaration (line 115)**

```lean
lemma isConjKernelPair_gridKernel (h : i ≤ D.m ∧ j ≤ D.m) : IsConjKernelPair (D.gridKernel z i j)
```

## `gridChar_hasWeight`

**Typeclass instance**

provide an instance of $\mathord{\text{gridChar}}\left(\mathord{\text{ϑ}}, c, l, n\right).\mathord{\text{HasWeight}}\left(\mathord{\text{D.gridWeight}}\left(c, l, n\right), \mathord{\text{gridTamePart}}\left(\mathord{\text{ϑ}}, c, l\right)\right)$.

$$
\mathord{\text{gridChar}}\left(\mathord{\text{ϑ}}, c, l, n\right).\mathord{\text{HasWeight}}\left(\mathord{\text{D.gridWeight}}\left(c, l, n\right), \mathord{\text{gridTamePart}}\left(\mathord{\text{ϑ}}, c, l\right)\right)
$$

**Lean declaration (line 119)**

```lean
instance gridChar_hasWeight : (gridChar ϑ c l n).HasWeight (D.gridWeight c l n)
  (gridTamePart ϑ c l)
```

## `isEdgeFamily_grid`

> Steps of the grids are edges: for a step from (i, j) to (i', j') = (i+1, j) or (i, j+1) with
> i', j' ≤ m, and any family ϑ, the characters `Data.gridChar`, types `Data.gridKernel` and
> polynomial `Data.gridHarmonic` satisfy `IsEdgeFamily`.

This declaration is shown in the original Lean. Unsupported symbol then.

**Lean declaration (line 125)**

```lean
lemma isEdgeFamily_grid {I} (ϑ : I → _) d {c l i' j'} (e : (c, l, i', j') = bif d then (z, i, i + 1,
  j) else (!z, j, i, j + 1)) (hi : i' ≤ D.m := by omega) (hj : j' ≤ D.m := by omega) : IsEdgeFamily
  (fun x ↦ gridChar (ϑ x) c l) (D.gridKernel z i j) (D.gridKernel z i' j') d (D.gridHarmonic 0 d c
  l ..) := isEdgeFamily_of_paramsCorrespond _ _ (D.paramsCorrespond_grid _ _ _ _ _ e)
```

## `gridSpace_diag`

> For j ≤ m, the space Z_{j,j} equals the orthogonal sum of V_{j,j} and the standard line of
> sign (−1)^j, with the basis relabelled by the bijection `Data.gridDiagEquiv`.

**Lemma**

For any parameter $h$, $\mathord{\text{D.gridSpace}}\left(0, \mathord{\text{\_}}, j, j\right)$ equals $\mathord{\text{gridSpace}}\,\ldots.\mathord{\text{sum}}\left(\mathord{\text{signedSpace}}\,\ldots\right).\mathord{\text{reindex}}\left(\mathord{\text{\_}}, \mathord{\text{D.gridDiagEquiv\_spec}}\left(h\right)\right)$.

$$
\begin{gathered}
\forall\, h, \\
\mathord{\text{D.gridSpace}}\left(0, \mathord{\text{\_}}, j, j\right) = \mathord{\text{gridSpace}}\,\ldots.\mathord{\text{sum}}\left(\mathord{\text{signedSpace}}\,\ldots\right).\mathord{\text{reindex}}\left(\mathord{\text{\_}}, \mathord{\text{D.gridDiagEquiv\_spec}}\left(h\right)\right)
\end{gathered}
$$

**Lean declaration (line 132)**

```lean
lemma gridSpace_diag h : D.gridSpace 0 _ j j =
  ((gridSpace ..).sum (signedSpace ..)).reindex _ (D.gridDiagEquiv_spec h)
```

## `gridSpace_subdiag`

> For every j there is a bijection of basis indices, compatible with the signs, under which
> the space Z_{j+1,j} equals the space V_{j+1,j}.

**Lemma**

For any parameter $j$, There exists parameter $\tau$, $h$ such that $\mathord{\text{D.gridSpace}}\left(0, \mathord{\text{true}}, j, j + 1\right)$ equals $\mathord{\text{D.gridSpace}}\left(0, \mathord{\text{false}}, j + 1, j\right).\mathord{\text{reindex}}\left(\mathord{\text{.symm}}\left(\tau\right), h\right)$.

$$
\begin{gathered}
\forall\, j, \\
\exists\, \tau, h,\quad \mathord{\text{D.gridSpace}}\left(0, \mathord{\text{true}}, j, j + 1\right) = \mathord{\text{D.gridSpace}}\left(0, \mathord{\text{false}}, j + 1, j\right).\mathord{\text{reindex}}\left(\mathord{\text{.symm}}\left(\tau\right), h\right)
\end{gathered}
$$

**Lean declaration (line 140)**

```lean
lemma gridSpace_subdiag j : ∃ τ h, D.gridSpace 0 true j (j + 1) =
  (D.gridSpace 0 false (j + 1) j).reindex (.symm τ) h
```

## `pointDescent`

> The descent from node (0, b+1) to (0, b) whose datum is the indicator of the standard
> inclusion modulo `Data.triangleModulus`, times the order of GL modulo `Data.triangleModulus` at (0,
> b).

This declaration is shown in the original Lean. Unsupported term !.

**Lean declaration (line 148)**

```lean
def pointDescent z b : D.GridForm z 0 (b + 1) →ₗ[ℂ] D.GridForm z 0 b := (triangleOrder z ϑ b : ℂ) •
  modDescent _ _ (gridChar ϑ (!z) b) (D.gridHarmonic 0 false (!z) b z 0 b 0 (b + 1))
  (inclusionDatum (triangleModulus z ϑ).ResRing) ..
```

## `iotaPlus`

> The composite of the descents `Data.pointDescent` from node (0, m) to node (0, b) of grid z; the
> identity for b = m, zero for b > m.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 154)**

```lean
def iotaPlus z b : D.GridForm z 0 D.m →ₗ[ℂ] D.GridForm z 0 b := if b < D.m then pointDescent ϑ .. ∘ₗ
  iotaPlus .. else Pi.single (M := (D.GridForm .. →ₗ[ℂ] D.GridForm z 0 ·)) _ .id b
```

## `descentMove`

> The descent of forms from node (a, b + 1) to node (a, b) of grid z, with the indicator of
> the matrix y modulo 𝔪 = `Data.gridModulus` as finite datum.

This declaration is shown in the original Lean. Unsupported term !.

**Lean declaration (line 161)**

```lean
def descentMove (y : Matrix (D.GridIndex z a (b + 1)) (D.GridIndex z a b) (gridModulus ϑ).ResRing) :
  D.GridForm z a (b + 1) →ₗ[ℂ] D.GridForm z a b
  := modDescent _ _ (gridChar ϑ (!z) b) (D.gridHarmonic 0 false (!z) b ..) (Pi.single y 1) ..
```

## `liftMove`

> The lift of forms from node (a, b) to node (a + 1, b) of grid z, with the indicator of the
> matrix y modulo 𝔪 as finite datum.

**Definition**

Given parameter of type $\mathord{\text{Matrix}}\left(\mathord{\text{D.GridIndex}}\left(z, a + 1, b\right), \mathord{\text{D.GridIndex}}\left(z, a, b\right), \mathord{\text{gridModulus}}\left(\mathord{\text{ϑ}}\right).\mathord{\text{ResRing}}\right)$ $y$, define $\mathord{\text{liftMove}}\left(y\right)$ as $\mathord{\text{modLift}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{gridChar}}\left(\mathord{\text{ϑ}}, z, a\right), \mathord{\text{D.gridHarmonic}}\left(0, \mathord{\text{true}}, z, a\,\ldots\right), \mathord{\text{Pi.single}}\left(y, 1\right)\,\ldots\right)$ with values of type $\mathord{\text{D.GridForm}}\left(z, a, b\right) \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{D.GridForm}}\left(z, a + 1, b\right)$.

$$
\mathord{\text{liftMove}}\left(y\right) = \mathord{\text{modLift}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{gridChar}}\left(\mathord{\text{ϑ}}, z, a\right), \mathord{\text{D.gridHarmonic}}\left(0, \mathord{\text{true}}, z, a\,\ldots\right), \mathord{\text{Pi.single}}\left(y, 1\right)\,\ldots\right)
$$

**Lean declaration (line 167)**

```lean
def liftMove (y : Matrix (D.GridIndex z (a + 1) b) (D.GridIndex z a b) (gridModulus ϑ).ResRing) :
  D.GridForm z a b →ₗ[ℂ] D.GridForm z (a + 1) b
  := modLift _ _ (gridChar ϑ z a) (D.gridHarmonic 0 true z a ..) (Pi.single y 1) ..
```

## `gridChar_det`

> For k in K_0, the character `Data.gridChar` at det k is the character modulo 𝔪 with local
> components (ω_wϑ_w)^(l+1) if c, else ω_w^(l+1), at det(k mod 𝔪), whatever the index type n.

**Lemma**

For any parameter $n'$, parameter $s$, parameter of type $\mathord{\text{Kf}}\left(\mathord{\text{D.E}}, n'\right)$ $k$, assuming $n'$ is a finite type, $\mathord{\text{gridChar}}\left(\mathord{\text{ϑ}}, c, l, n\right).1\left(\mathord{\text{G.det}}\left(\left(s := s\right), \left(1, \mathord{\text{k.1}}\right)\right)\right)$ equals $\mathord{\text{gridModulus}}\left(\mathord{\text{ϑ}}\right).\mathord{\text{charOfTamePart}}\left(\mathord{\text{gridTamePart}}\left(\mathord{\text{ϑ}}, c, l\right), \mathord{\text{gridModulus}}\left(\mathord{\text{ϑ}}\right).\mathord{\text{reductionK₀}}\left(k\right).1.\mathord{\text{det}}\right)$.

$$
\begin{gathered}
\forall\, n',\; \left[\mathord{\text{Fintype}}\left(n'\right)\right],\; s,\; k : \mathord{\text{Kf}}\left(\mathord{\text{D.E}}, n'\right), \\
\mathord{\text{gridChar}}\left(\mathord{\text{ϑ}}, c, l, n\right).1\left(\mathord{\text{G.det}}\left(\left(s := s\right), \left(1, \mathord{\text{k.1}}\right)\right)\right) = \mathord{\text{gridModulus}}\left(\mathord{\text{ϑ}}\right).\mathord{\text{charOfTamePart}}\left(\mathord{\text{gridTamePart}}\left(\mathord{\text{ϑ}}, c, l\right), \mathord{\text{gridModulus}}\left(\mathord{\text{ϑ}}\right).\mathord{\text{reductionK₀}}\left(k\right).1.\mathord{\text{det}}\right)
\end{gathered}
$$

**Lean declaration (line 173)**

```lean
lemma gridChar_det {n'} [Fintype n'] s (k : Kf D.E n') : (gridChar ϑ c l n).1 (G.det (s := s)
    (1, k.1)) = (gridModulus ϑ).charOfTamePart (gridTamePart ϑ c l) ((gridModulus ϑ).reductionK₀
  k).1.det
```

## `levelIndex_eq_untwisted`

> In grid Z, and in grid V for a ≠ 0, the index of the level at node (a, b) is the order of GL
> of its rank over O_E/𝔟, so it is free of ϑ.

**Lemma**

assuming $z$ holds or $a$ does not equal $0$ (denoted by $h$), $\mathord{\text{levelIndex}}\left(\mathord{\text{ϑ}}, z, a, b\right)$ equals $\mathord{\text{Fintype.card}}\left(\mathord{\text{GL}}\left(\mathord{\text{D.GridIndex}}\left(z, a, b\right), \mathord{\text{D.gridModulus}}\left(1\right).\mathord{\text{ResRing}}\right)\right)$.

$$
\begin{gathered}
\forall\, h : z \lor a \ne 0, \\
\mathord{\text{levelIndex}}\left(\mathord{\text{ϑ}}, z, a, b\right) = \mathord{\text{Fintype.card}}\left(\mathord{\text{GL}}\left(\mathord{\text{D.GridIndex}}\left(z, a, b\right), \mathord{\text{D.gridModulus}}\left(1\right).\mathord{\text{ResRing}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 181)**

```lean
lemma levelIndex_eq_untwisted (h : z ∨ a ≠ 0) : levelIndex ϑ z a b =
  Fintype.card (GL (D.GridIndex z a b) (D.gridModulus 1).ResRing)
```

## `absNorm_piGBar`

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 188)**

```lean
lemma absNorm_piGBar : Ideal.absNorm (.span {D.piGBar}) =
  D.gProd ^ D.f := by simp [span_piGBar, prod_q_chosenPlace]
```

## `v_chosenIdele`

**Lemma**

For any parameter $w$, $\mathord{\text{Valued.v}}\left(\mathord{\text{D.chosenIdele.1}}\left(w\right)\right)$ equals $\mathord{\text{Valued.v}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{Ô}}\left(\mathord{\text{\_}}\right), \mathord{\text{D.piGBar}}\right).1\left(w\right)\right)$.

$$
\begin{gathered}
\forall\, w, \\
\mathord{\text{Valued.v}}\left(\mathord{\text{D.chosenIdele.1}}\left(w\right)\right) = \mathord{\text{Valued.v}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{Ô}}\left(\mathord{\text{\_}}\right), \mathord{\text{D.piGBar}}\right).1\left(w\right)\right)
\end{gathered}
$$

**Lean declaration (line 191)**

```lean
lemma v_chosenIdele w : Valued.v (D.chosenIdele.1 w) = Valued.v ((algebraMap _ (Ô _) D.piGBar).1
  w)
```

## `valuation_shift_const_eq_ideleA_norm`

**Lemma**

For any parameter $k$, $\mathord{\text{hk}}$, parameter $w$, $\mathord{\text{Valued.v}}\left(\left(\mathord{\text{D.gradingY}}\left(k, \mathord{\text{hk}}\right).c : \mathord{\text{𝔸f}}\left(\mathord{\text{\_}}\right)\right)\left(w\right)\right)$ equals $\mathord{\text{Valued.v}}\left(\left(\mathord{\text{D.ideleA}} \cdot \mathord{\text{star}}\left(\mathord{\text{D.ideleA.1}}\right)\right)\left(w\right)\right)$.

$$
\begin{gathered}
\forall\, k, \mathord{\text{hk}},\; w, \\
\mathord{\text{Valued.v}}\left(\left(\mathord{\text{D.gradingY}}\left(k, \mathord{\text{hk}}\right).c : \mathord{\text{𝔸f}}\left(\mathord{\text{\_}}\right)\right)\left(w\right)\right) = \mathord{\text{Valued.v}}\left(\left(\mathord{\text{D.ideleA}} \cdot \mathord{\text{star}}\left(\mathord{\text{D.ideleA.1}}\right)\right)\left(w\right)\right)
\end{gathered}
$$

**Lean declaration (line 195)**

```lean
lemma valuation_shift_const_eq_ideleA_norm {k hk} w : Valued.v (((D.gradingY k hk).c : 𝔸f _) w) =
  Valued.v ((D.ideleA * star D.ideleA.1) w)
```

## `spansLattice_gradingY`

**Lemma**

For any parameter $k$, $\mathord{\text{hk}}$, $\mathord{\text{gradingY}}\left(k, \mathord{\text{hk}}\right).\mathord{\text{SpansLattice}}\left(\mathord{\text{D.ideleA}}, \mathord{\text{D.piIdele}}, \mathord{\text{D.latticeScale}}\left(k\right)\right)$ holds.

$$
\begin{gathered}
\forall\, k, \mathord{\text{hk}}, \\
\mathord{\text{gradingY}}\left(k, \mathord{\text{hk}}\right).\mathord{\text{SpansLattice}}\left(\mathord{\text{D.ideleA}}, \mathord{\text{D.piIdele}}, \mathord{\text{D.latticeScale}}\left(k\right)\right)
\end{gathered}
$$

**Lean declaration (line 204)**

```lean
lemma spansLattice_gradingY k hk : (gradingY k hk).SpansLattice D.ideleA D.piIdele
  (D.latticeScale k)
```

## `chosenLevel_inf_trivialOn_le`

**Lemma**

For any parameter $n$, assuming $n$ is a finite type, $\mathord{\text{chosenLevel}} \sqcap \mathord{\text{Gf.trivialOn}}\left(n, \mathord{\text{ϑ.Q}}\right)$ is less than or equal to $\mathord{\text{levelOf}}\left(\mathord{\text{D.levelPlaces}}\left(\mathord{\text{ϑ}}\right).\mathord{\text{placeAt}}, \bot\right)$.

$$
\begin{gathered}
\forall\, n,\; \left[\mathord{\text{Fintype}}\left(n\right)\right], \\
\mathord{\text{chosenLevel}} \sqcap \mathord{\text{Gf.trivialOn}}\left(n, \mathord{\text{ϑ.Q}}\right) \le \mathord{\text{levelOf}}\left(\mathord{\text{D.levelPlaces}}\left(\mathord{\text{ϑ}}\right).\mathord{\text{placeAt}}, \bot\right)
\end{gathered}
$$

**Lean declaration (line 207)**

```lean
lemma chosenLevel_inf_trivialOn_le {n} [Fintype n] : chosenLevel ⊓ Gf.trivialOn n ϑ.Q ≤
  levelOf (D.levelPlaces ϑ).placeAt ⊥
```

## `Data.reducedVacuum`

> The pure tensor over i ≤ ϱ of τ_N (at the places dividing π) applied to the tensor of the
> translated vacua `Data.translateDatum` t of lifts 2i + 1 and 2i + 2.

**Definition**

Given parameter $P$, parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, parameter $t$, define $\mathord{\text{Data.reducedVacuum}}\left(P, D, t\right)$ as $\mathord{\text{TensorChain.pure}}\left(\mathord{\text{D.pairTranslates}}\left(\mathord{\text{D.translateDatum}}\left(t\right)\right), \mathord{\text{D.ϱ}} + 1\right)$.

$$
\mathord{\text{Data.reducedVacuum}}\left(P, D, t\right) = \mathord{\text{TensorChain.pure}}\left(\mathord{\text{D.pairTranslates}}\left(\mathord{\text{D.translateDatum}}\left(t\right)\right), \mathord{\text{D.ϱ}} + 1\right)
$$

**Lean declaration (line 215)**

```lean
def Data.reducedVacuum {P} (D : Data P) t :=
  TensorChain.pure (D.pairTranslates (D.translateDatum t)) (D.ϱ + 1)
```

## Lean context

```lean
noncomputable section

open Matrix Finset Fintype PolyRep Space Real

variable {E n n'} [Field E] [CMType E] [Fintype n] [Fintype n'] {κ κ' e e'}

attribute [local grind] hcParameter diagramWeight_apply Ioo_eq_empty

namespace Data

variable {P} {D : Data P} (ϑ : D.MFoldTwist) {z : Bool} {i j a b} (c :
  Bool) (l : ℕ) (n : Type) [Fintype n]

variable {ϑ}

variable {P : _} (D : Data P) (ϑ : D.TameChar)

end Data
```
