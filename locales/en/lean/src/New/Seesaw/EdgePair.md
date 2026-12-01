# Mathematical notes on `EdgePair.lean`

Source file `src/New/Seesaw/EdgePair.lean`

Declarations identified: 21.
Declarations shown in the original Lean: 8.

See the Lean context at the end for file-level parameters and notation.

> Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).
> 
> This file: Finite part of the zero term; its frequency lies in the dual period lattice. Two lifts as
> one arrow: weight-zero splitting, finite evaluation map and its equivariance.

## `zeroTermFin`

> The map f ↦ zero term along D of v ⊗ f, where v is the Fock vacuum moved by a chosen real
> element adapted to D: the finite part of the constant term.

This declaration is shown in the original Lean. Unsupported symbol in.

**Lean declaration (line 24)**

```lean
@[local simp] def zeroTermFin := D.zeroTerm ∘L V.integrated (realWeil
  (blockU (D.exists_isAdapted_and_frame_eq 1).choose.1) vacVector)

unseal finitePart in
```

## `zeroTermFin_spec`

**Lemma**

(For any parameter $f$, if $f$ belongs to $\mathord{\text{V.finitePart}}$, then $\mathord{\text{zeroTermFin}}\left(D, f\right)$ belongs to $\mathord{\text{V₀.finitePart}}$) and (For any parameter $y$, $v$, There exists parameter $\mathord{\text{v₀}}$ such that For any parameter $f$, $\mathord{\text{D.zeroTerm}}\left(\mathord{\text{V.ϱ}}\left(y, \mathord{\text{V.integrated}}\left(v, f\right)\right)\right)$ equals $\mathord{\text{V₀.integrated}}\left(\mathord{\text{v₀}}, \mathord{\text{zeroTermFin}}\left(D, \mathord{\text{V.finHeisOp}}\left(\mathord{\text{finCoord}}\left(y\right), f\right)\right)\right)$).

$$
\left(\forall\, f,\quad f \in \mathord{\text{V.finitePart}} \Longrightarrow \mathord{\text{zeroTermFin}}\left(D, f\right) \in \mathord{\text{V₀.finitePart}}\right) \land \left(\forall\, y, v,\quad \exists\, \mathord{\text{v₀}},\quad \forall\, f,\quad \mathord{\text{D.zeroTerm}}\left(\mathord{\text{V.ϱ}}\left(y, \mathord{\text{V.integrated}}\left(v, f\right)\right)\right) = \mathord{\text{V₀.integrated}}\left(\mathord{\text{v₀}}, \mathord{\text{zeroTermFin}}\left(D, \mathord{\text{V.finHeisOp}}\left(\mathord{\text{finCoord}}\left(y\right), f\right)\right)\right)\right)
$$

**Lean declaration (line 28)**

```lean
lemma zeroTermFin_spec : (∀ f ∈ V.finitePart, zeroTermFin D f ∈ V₀.finitePart) ∧ ∀ y v, ∃ v₀, ∀ f,
  D.zeroTerm (V.ϱ y (V.integrated v f)) = V₀.integrated
  v₀ (zeroTermFin D (V.finHeisOp (finCoord y) f))
```

## `zeroTermFin_finHeisOp_finFrameVector`

**Lemma**

For any parameter $b$, parameter $z$, $w$, parameter $f$, assuming $z$ equals $\mathord{\text{D.finFrameVector}}\left(1, 1, 0, w, b\right)$ (denoted by $h$), $\mathord{\text{zeroTermFin}}\left(D, \mathord{\text{V.finHeisOp}}\left(z, f\right)\right)$ equals $\mathord{\text{V₀.finHeisOp}}\left(w, \mathord{\text{zeroTermFin}}\left(D, f\right)\right)$.

$$
\begin{gathered}
\forall\, b,\; z, w,\; h : z = \mathord{\text{D.finFrameVector}}\left(1, 1, 0, w, b\right),\; f, \\
\mathord{\text{zeroTermFin}}\left(D, \mathord{\text{V.finHeisOp}}\left(z, f\right)\right) = \mathord{\text{V₀.finHeisOp}}\left(w, \mathord{\text{zeroTermFin}}\left(D, f\right)\right)
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
lemma zeroTermFin_finHeisOp_finFrameVector b {z w} (h : z = D.finFrameVector 1 1 0 w b) f :
    zeroTermFin D (V.finHeisOp z f) = V₀.finHeisOp w (zeroTermFin D f)
```

## `zeroTermFin_support`

> Let MM'ᴴ = 1 and let f be fixed by ϱ_f(Mx) for all x ∈ Ô^n. If the constant term
> `zeroTermFin` of ϱ_f(y)f is nonzero, then y ∈ M'Ô^n + k^⊥, k the finite part of the
> isotropic frame of the splitting.

**Lemma**

For any parameter $M$, $M'$, parameter $f$, $y$, assuming $\mathord{\text{zeroTermFin}}\left(D, \mathord{\text{V.finHeisOp}}\left(y, f\right)\right)$ does not equal $0$ (denoted by $h$) and $M \cdot \mathord{\text{M'ᴴ}}$ equals $1$ (denoted by $m$) and For any parameter $x$, if $x$ belongs to $\mathord{\text{stdLattice}}\left(E, n\right)$, then $\mathord{\text{V.finHeisOp}}\left(M \cdot \mathord{\text{ᵥ}}\left(x\right), f\right)$ equals $f$ (denoted by $\mathord{\text{hf}}$), There exists parameter $l$ such that $l$ belongs to $\mathord{\text{stdLattice}}\left(E, n\right)$ and $\mathord{\text{D.kAdelic.map}}\left(\mathord{\text{snd}}, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{ᵥ}}\left(y - M' \cdot \mathord{\text{ᵥ}}\left(l\right)\right)$ equals $0$.

$$
\begin{gathered}
\forall\, M, M',\; f, y,\; h : \mathord{\text{zeroTermFin}}\left(D, \mathord{\text{V.finHeisOp}}\left(y, f\right)\right) \ne 0,\; m : M \cdot \mathord{\text{M'ᴴ}} = 1,\; \mathord{\text{hf}} : \forall\, x,\quad x \in \mathord{\text{stdLattice}}\left(E, n\right) \Longrightarrow \mathord{\text{V.finHeisOp}}\left(M \cdot \mathord{\text{ᵥ}}\left(x\right), f\right) = f, \\
\exists\, l,\quad l \in \mathord{\text{stdLattice}}\left(E, n\right) \land \mathord{\text{D.kAdelic.map}}\left(\mathord{\text{snd}}, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{ᵥ}}\left(y - M' \cdot \mathord{\text{ᵥ}}\left(l\right)\right) = 0
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma zeroTermFin_support M M' {f y} (h : zeroTermFin D (V.finHeisOp y f) ≠ 0) (m : M * M'ᴴ = 1)
  (hf : ∀ x ∈ stdLattice E n, V.finHeisOp (M *ᵥ x) f = f) : ∃ l ∈ stdLattice E n, (D.kAdelic.map
  snd)ᴴ *ᵥ (y - M' *ᵥ l) = 0
```

## `zeroTermFin_finHeisOp_vacElem`

> If B = ig + kc is integral (i, k the frames of the splitting), some C makes, for all y, the zero
> term of the vacuum translated by y equal to ζC·ω(g)ϱ_f(Bᴴy)vac, with ζ zero or a root of unity.

**Lemma**

For any parameter $g$, parameter of type $\mathord{\text{Matrix}}\left(p, \mathord{\text{\_}}, \mathord{\text{𝔸f}}\left(E\right)\right)$ $c$, parameter $B$, parameter of type $\mathord{\text{IsIntMatrix}}\left(\mathord{\text{Ô}}\left(E\right), B\right)$ $\mathord{\text{hB}}$, assuming $B$ equals $\mathord{\text{D.iAdelic.map}}\left(\mathord{\text{snd}}\right) \cdot \mathord{\text{g.1.1}} + \mathord{\text{D.kAdelic.map}}\left(\mathord{\text{snd}}\right) \cdot c$ (denoted by $e$), There exists parameter $C$ such that For any parameter $y$, There exists parameter $\zeta$ such that ($\zeta$ equals $0$ or $\mathord{\text{IsOfFinOrder}}\left(\zeta\right)$ holds) and $\mathord{\text{zeroTermFin}}\left(D, \mathord{\text{V.finHeisOp}}\left(y, \mathord{\text{V.vacElem}}\right)\right)$ equals $\left(\zeta \cdot C : \mathbb{C}\right) \cdot \mathord{\text{V₀.ω}}\left(\left(1, g\right), \mathord{\text{V₀.finHeisOp}}\left(\mathord{\text{Bᴴ}} \cdot \mathord{\text{ᵥ}}\left(y\right), \mathord{\text{V₀.vacElem}}\right)\right)$.

$$
\begin{gathered}
\forall\, g,\; c : \mathord{\text{Matrix}}\left(p, \mathord{\text{\_}}, \mathord{\text{𝔸f}}\left(E\right)\right),\; B,\; e : B = \mathord{\text{D.iAdelic.map}}\left(\mathord{\text{snd}}\right) \cdot \mathord{\text{g.1.1}} + \mathord{\text{D.kAdelic.map}}\left(\mathord{\text{snd}}\right) \cdot c,\; \mathord{\text{hB}} : \mathord{\text{IsIntMatrix}}\left(\mathord{\text{Ô}}\left(E\right), B\right), \\
\exists\, C,\quad \forall\, y,\quad \exists\, \zeta,\quad \left(\zeta = 0 \lor \mathord{\text{IsOfFinOrder}}\left(\zeta\right)\right) \land \mathord{\text{zeroTermFin}}\left(D, \mathord{\text{V.finHeisOp}}\left(y, \mathord{\text{V.vacElem}}\right)\right) = \left(\zeta \cdot C : \mathbb{C}\right) \cdot \mathord{\text{V₀.ω}}\left(\left(1, g\right), \mathord{\text{V₀.finHeisOp}}\left(\mathord{\text{Bᴴ}} \cdot \mathord{\text{ᵥ}}\left(y\right), \mathord{\text{V₀.vacElem}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 58)**

```lean
lemma zeroTermFin_finHeisOp_vacElem g (c : Matrix p _ (𝔸f E)) {B} (e : B =
  D.iAdelic.map snd * g.1.1 + D.kAdelic.map snd * c) (hB : IsIntMatrix (Ô E) B) : ∃ C, ∀ y, ∃ ζ,
  (ζ = 0 ∨ IsOfFinOrder ζ) ∧ zeroTermFin D (V.finHeisOp y V.vacElem) = (ζ * C : ℂ) • V₀.ω (1,
  g) (V₀.finHeisOp (Bᴴ *ᵥ y) V₀.vacElem)
```

## `GradeZeroPart`

> For integer weights on the basis of V, with J pairing only opposite weights: a rational isometry
> from V'' onto the span of the basis vectors of weight zero.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 90)**

```lean
structure GradeZeroPart (V : Space E ι ε) (V'' : Space E _ ε'') (wt : ι → ℤ) where
  index : ι'' ↪ _
  mem_range_index incl : incl ∈ Set.range index ↔ wt incl = 0
  incl : Matrix ι _ E
  incl_eq_zero a b : wt a ≠ 0 → incl a b = 0
  gram_incl : inclᴴ * V.J * incl = V''.J
  grade_add a b : V.J a b ≠ 0 → wt a + wt b = 0
```

## `ratCoordMatrix_sum`

**Lemma**

For any parameter $g$, $\mathord{\text{V.sum}}\left(V'\right).\mathord{\text{ratCoordMatrix}}\left(\mathord{\text{.sum}}\left(g\right)\right)$ equals $\mathord{\text{fromBlocks}}\left(\mathord{\text{V.ratCoordMatrix}}\left(\mathord{\text{g.1}}\right), 0, 0, \mathord{\text{V'.ratCoordMatrix}}\left(\mathord{\text{g.2}}\right)\right)$.

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{V.sum}}\left(V'\right).\mathord{\text{ratCoordMatrix}}\left(\mathord{\text{.sum}}\left(g\right)\right) = \mathord{\text{fromBlocks}}\left(\mathord{\text{V.ratCoordMatrix}}\left(\mathord{\text{g.1}}\right), 0, 0, \mathord{\text{V'.ratCoordMatrix}}\left(\mathord{\text{g.2}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 99)**

```lean
lemma ratCoordMatrix_sum g : (V.sum V').ratCoordMatrix (.sum g) = fromBlocks
  (V.ratCoordMatrix g.1) 0 0 (V'.ratCoordMatrix g.2)
```

## `GradeZeroPart.splitting`

> The splitting of V over its weight-zero part V'' whose isotropic frame k consists of the basis
> vectors of positive weight.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 107)**

```lean
def GradeZeroPart.splitting (Z : GradeZeroPart V V'' w) : V.Splitting V'' {i // 0 < w i} :=
  have := congr((fun M ↦ (trace M, M * V.J⁻¹)) (V.J⁻¹ * $(show diagonal (if 0 < w · then 1 else 0) *
    V.J = V.J * diagonal fun i ↦ 1 - ite (0 < w i) 1 0 - ite (w i = 0) 1 0 by simp; grind
    [GradeZeroPart])))
  by use inclMatrix E (↑), V.J⁻¹ * inclMatrix E (@Subtype.val ι _), Z.incl <;> simp [↓gram_incl,
    Matrix.mul_assoc, Z.mem_range_index, V.isHermitian_J.inv.eq, ← @Nat.cast_inj E,
    ← Fintype.card_range Z.index, trace_mul_comm] at * <;>
    grind [GradeZeroPart, incl_eq_zero, star_zero, Fintype.sum_eq_zero]
```

## `GradeZeroPart.hom`

> If V'' is the weight-zero part of V, all weights even, and Y' has a string of even length,
> then Hom(X', V'') is the weight-zero part of Hom(V', V).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 118)**

```lean
def GradeZeroPart.hom (Z : GradeZeroPart V V'' w) (hs' : Even s') (hw : ∀ i, Even (w i)) :
    GradeZeroPart (V'.hom V) ((stdSpace E X').hom V'') fun r ↦ w r.1 - Y'.gradeOf r.2 := by
  use Z.index.prodMap (.trans .inl Y'.indexEquiv.toEmbedding), ?_, Z.incl ⊗ₖ inclMatrix E
    (Y'.indexEquiv ∘ .inl) <;> simp [gram_incl, hom_J, Y'.J_inv_eq_gradedGram] <;> simp [gradedGram,
    reindex_equiv Y'.indexEquiv] <;> grind [incl_eq_zero, GradeZeroPart]
```

## `stackedT`

> The adelic map (T*, T') from V' to V⁻ ⊕ V'', for the frequency maps T : Y → Y' and T' : Y' →
> Y'' with constant c.

**Definition**

define $\mathord{\text{stackedT}}$ as $\mathord{\text{fromRows}}\left(\mathord{\text{V.formAdjoint}}\left(V', \mathord{\text{Y.stringMap}}\left(Y'\right)\right), \mathord{\text{Y'.stringMap}}\left(Y''\right)\right)$.

$$
\mathord{\text{stackedT}} = \mathord{\text{fromRows}}\left(\mathord{\text{V.formAdjoint}}\left(V', \mathord{\text{Y.stringMap}}\left(Y'\right)\right), \mathord{\text{Y'.stringMap}}\left(Y''\right)\right)
$$

**Lean declaration (line 126)**

```lean
def stackedT := fromRows (V.formAdjoint V' (Y.stringMap Y')) (Y'.stringMap Y'')
```

## `stackedTFin`

> The finite part of `stackedT`, in the frame coordinates of Hom(V', V⁻ ⊕ V''),
> multiplied by α⁻¹.

**Definition**

define $\mathord{\text{stackedTFin}}$ as $\mathord{\text{finCoord}}\left(\mathord{\text{V'.homAtPoint}}\left(\mathord{\text{flipSum}}\left(V, V''\right), \mathord{\text{stackedT}}\left(Y, Y', Y''\right)\right)\right)$.

$$
\mathord{\text{stackedTFin}} = \mathord{\text{finCoord}}\left(\mathord{\text{V'.homAtPoint}}\left(\mathord{\text{flipSum}}\left(V, V''\right), \mathord{\text{stackedT}}\left(Y, Y', Y''\right)\right)\right)
$$

**Lean declaration (line 130)**

```lean
def stackedTFin := finCoord (V'.homAtPoint (flipSum V V'') (stackedT Y Y' Y''))
```

## `inclX_mul_stringMap_mul_inclX_inv`

**Lemma**

For any parameter $g$, $g'$, $\mathord{\text{V'.ratCoordMatrix}}\left(\mathord{\text{Y'.inclX}}\left(g'\right)\right) \cdot \mathord{\text{Y.stringMap}}\left(Y'\right) \cdot \mathord{\text{V.ratCoordMatrix}}\left(\mathord{\text{Y.inclX}}\left(g\right)^{-1}\right)$ equals $\mathord{\text{Y.stringMap}}\left(Y'\right)$.

$$
\begin{gathered}
\forall\, g, g', \\
\mathord{\text{V'.ratCoordMatrix}}\left(\mathord{\text{Y'.inclX}}\left(g'\right)\right) \cdot \mathord{\text{Y.stringMap}}\left(Y'\right) \cdot \mathord{\text{V.ratCoordMatrix}}\left(\mathord{\text{Y.inclX}}\left(g\right)^{-1}\right) = \mathord{\text{Y.stringMap}}\left(Y'\right)
\end{gathered}
$$

**Lean declaration (line 133)**

```lean
lemma inclX_mul_stringMap_mul_inclX_inv g g' : V'.ratCoordMatrix (Y'.inclX g') * Y.stringMap Y' *
  V.ratCoordMatrix (Y.inclX g)⁻¹ = Y.stringMap Y'
```

## `ArrowPair`

> Data for two consecutive lifts Y → Y' → Y'': an identification of the grade-zero part of V⁻
> ⊕ V'' with X⁻ ⊕ X'' plus q hyperbolic planes, compatible with U(X) × U(X₀) and with (T*,
> T').

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 141)**

```lean
structure ArrowPair where
  zeroPart : GradeZeroPart (flipSum V V'') (hypSum q (flipSum (stdSpace E X) (stdSpace E X'')))
    (Y.gradeOf ⊕ᵥ Y''.gradeOf)
  string_spec : Odd s ∧ s' = s - 1 ∧ s'' = s' - 1 ∧ Y'.c = Y.c
  even_card_add : Even (Fintype.card ι + Fintype.card ι'')
  embX : G (n := X₀) E 1 →* G (n := X'') E 1
  det_embX k : (embX k).det = k.det
  intertwines g k : fromBlocks (V.ratCoordMatrix (Y.inclX g)) 0 0
    (V''.ratCoordMatrix (Y''.inclX k)) * zeroPart.incl.map toAdele =
    zeroPart.incl.map toAdele * (G.sum (s := hypSigns q) (1, .sum (g.neg, embX k))).mat
  gradeOne : q ↪ {l // Y'.gradeOf l = 1}
  stackedT_apply a l : stackedT Y Y' Y'' (zeroPart.index a) l = ∑ k,
    ite (l = gradeOne k) ↑(zeroPart.incl (zeroPart.index a) (.inl (.inr k)) * Y'.c) 0
```

## `ArrowPair.homZeroPart`

> For a pair D of consecutive lifts, Hom(X', grade-zero part of V⁻ ⊕ V'') as the degree-zero
> part of Hom(V', V⁻ ⊕ V'').

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 159)**

```lean
def ArrowPair.homZeroPart := D.zeroPart.hom Y' (by grind [ArrowPair])
  (by simp [reindex_equiv Y.indexEquiv, reindex_equiv Y''.indexEquiv]; grind [ArrowPair])
```

## `ArrowPair.splitting`

> The splitting of Hom(V', V⁻ ⊕ V'') that removes first the maps of nonzero degree, then the
> maps into the hyperbolic planes, leaving Hom(X', X⁻ ⊕ X'').

**Definition**

define $\mathord{\text{ArrowPair.splitting}}$ as $\mathord{\text{D.homZeroPart.splitting.comp}}\left(\mathord{\text{removePlanes}}\left(q, \mathord{\text{\_}}\right).\mathord{\text{homTarget}}\left(\mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{ArrowPair.splitting}} = \mathord{\text{D.homZeroPart.splitting.comp}}\left(\mathord{\text{removePlanes}}\left(q, \mathord{\text{\_}}\right).\mathord{\text{homTarget}}\left(\mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 164)**

```lean
def ArrowPair.splitting := D.homZeroPart.splitting.comp ((removePlanes q _).homTarget _)
```

## `ArrowPair.finEval`

> The finite evaluation on data for Hom(V', V⁻ ⊕ V''): translate by α⁻¹(T*, T'), take the
> finite zero term along `ArrowPair.splitting`, and apply a left inverse of `arrowTensor`.

**Definition**

define $\mathord{\text{ArrowPair.finEval}}$ as $\mathord{\text{arrowTensor.leftInverse}} \circ \mathord{\text{ₗ}}\left(\left(\mathord{\text{zeroTermFin}}\left(\mathord{\text{D.splitting}}\right) \circ L\left(\mathord{\text{finHeisOp}}, \mathord{\text{\_}}, \mathord{\text{stackedTFin}}\left(Y, Y', Y''\right)\right)\right).1\right)$.

$$
\mathord{\text{ArrowPair.finEval}} = \mathord{\text{arrowTensor.leftInverse}} \circ \mathord{\text{ₗ}}\left(\left(\mathord{\text{zeroTermFin}}\left(\mathord{\text{D.splitting}}\right) \circ L\left(\mathord{\text{finHeisOp}}, \mathord{\text{\_}}, \mathord{\text{stackedTFin}}\left(Y, Y', Y''\right)\right)\right).1\right)
$$

**Lean declaration (line 168)**

```lean
def ArrowPair.finEval :=
  arrowTensor.leftInverse ∘ₗ (zeroTermFin D.splitting ∘L finHeisOp _ (stackedTFin Y Y' Y'')).1
```

## `ArrowPair.arrowTensor_finEval`

**Lemma**

For any parameter of type $\mathord{\text{finitePart}}\left(\mathord{\text{\_}}\right)$ $\Phi$, $\Psi$, $\mathord{\text{arrowTensor}}\left(\mathord{\text{D.finEval}}\left(\mathord{\text{arrowProduct}}\left(\Phi, \mathord{\text{Ψ.1}}\right)\right)\right)$ equals $\mathord{\text{zeroTermFin}}\left(\mathord{\text{D.splitting}}, \mathord{\text{finHeisOp}}\left(\mathord{\text{\_}}, \mathord{\text{stackedTFin}}\left(Y, Y', Y''\right), \mathord{\text{arrowProduct}}\left(\mathord{\text{Φ.1}}, \Psi\right)\right)\right)$.

$$
\begin{gathered}
\forall\, \Phi, \Psi : \mathord{\text{finitePart}}\left(\mathord{\text{\_}}\right), \\
\mathord{\text{arrowTensor}}\left(\mathord{\text{D.finEval}}\left(\mathord{\text{arrowProduct}}\left(\Phi, \mathord{\text{Ψ.1}}\right)\right)\right) = \mathord{\text{zeroTermFin}}\left(\mathord{\text{D.splitting}}, \mathord{\text{finHeisOp}}\left(\mathord{\text{\_}}, \mathord{\text{stackedTFin}}\left(Y, Y', Y''\right), \mathord{\text{arrowProduct}}\left(\mathord{\text{Φ.1}}, \Psi\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 171)**

```lean
lemma ArrowPair.arrowTensor_finEval (Φ Ψ : finitePart _) : arrowTensor (D.finEval (arrowProduct Φ
  Ψ.1)) = zeroTermFin D.splitting (finHeisOp _ (stackedTFin Y Y' Y'') (arrowProduct Φ.1 Ψ))
```

## `ArrowPair.zeroTerm_splitting_tripleWeil`

> The constant term along `ArrowPair.splitting` intertwines the action of U(X) × U(X') × U(X₀)
> through V, V', V'' with the action of (g, g', D.embX k) for X, X', X'', both normalised by the
> splitting characters of a and b.

**Lemma**

For any parameter $a$, $b$, $g$, $g'$, $k$, $f$, $\mathord{\text{D.splitting.zeroTerm}}\left(\mathord{\text{tripleWeil}}\left(a, b, \left(\mathord{\text{Y.inclX}}\left(g\right), \mathord{\text{Y'.inclX}}\left(g'\right), \mathord{\text{Y''.inclX}}\left(k\right)\right), f\right)\right)$ equals $\mathord{\text{tripleWeil}}\left(a, b, \left(g, g', \mathord{\text{D.embX}}\left(k\right)\right), \mathord{\text{D.splitting.zeroTerm}}\left(f\right)\right)$.

$$
\begin{gathered}
\forall\, a, b, g, g', k, f, \\
\mathord{\text{D.splitting.zeroTerm}}\left(\mathord{\text{tripleWeil}}\left(a, b, \left(\mathord{\text{Y.inclX}}\left(g\right), \mathord{\text{Y'.inclX}}\left(g'\right), \mathord{\text{Y''.inclX}}\left(k\right)\right), f\right)\right) = \mathord{\text{tripleWeil}}\left(a, b, \left(g, g', \mathord{\text{D.embX}}\left(k\right)\right), \mathord{\text{D.splitting.zeroTerm}}\left(f\right)\right)
\end{gathered}
$$

**Lean declaration (line 179)**

```lean
lemma ArrowPair.zeroTerm_splitting_tripleWeil a b g g' k f :
    D.splitting.zeroTerm (tripleWeil a b (Y.inclX g, Y'.inclX g', Y''.inclX k) f) =
  tripleWeil a b (g, g', D.embX k) (D.splitting.zeroTerm f)
```

## `ArrowPair.finEval_inclXFin`

> The finite evaluation `ArrowPair.finEval` commutes with the finite points of U(X) × U(X') ×
> U(X₀).

**Lemma**

For any parameter $a$, $b$, parameter $g$, $g'$, $k$, $k'$, $x$, parameter $\Phi$, $\mathord{\text{Φ'}}$, assuming $\mathord{\text{Y''.inclXFin}}\left(k\right)$ equals $x$ (denoted by $\mathord{\text{hx}}$) and $\mathord{\text{D.embX}}\left(\left(1, k\right)\right)$ equals $\left(1, k'\right)$ (denoted by $e$), $\mathord{\text{D.finEval}}\left(\mathord{\text{arrowProduct}}\left(\mathord{\text{liftWeilFin}}\left(a, \left(\mathord{\text{Y.inclXFin}}\left(g\right), \mathord{\text{Y'.inclXFin}}\left(g'\right)\right), \Phi\right).1, \mathord{\text{liftWeilFin}}\left(b, \left(\mathord{\text{Y'.inclXFin}}\left(g'\right), x\right), \mathord{\text{Φ'}}\right).1\right)\right)$ equals $\mathord{\text{.map}}\left(\mathord{\text{liftWeilFin}}\left(a, \left(g, g'\right)\right), \mathord{\text{liftWeilFin}}\left(b, \left(g', k'\right)\right), \mathord{\text{D.finEval}}\left(\mathord{\text{arrowProduct}}\left(\Phi, \mathord{\text{Φ'}}\right)\right)\right)$.

$$
\begin{gathered}
\forall\, a, b,\; g, g', k, k', x,\; \mathord{\text{hx}} : \mathord{\text{Y''.inclXFin}}\left(k\right) = x,\; e : \mathord{\text{D.embX}}\left(\left(1, k\right)\right) = \left(1, k'\right),\; \Phi, \mathord{\text{Φ'}}, \\
\mathord{\text{D.finEval}}\left(\mathord{\text{arrowProduct}}\left(\mathord{\text{liftWeilFin}}\left(a, \left(\mathord{\text{Y.inclXFin}}\left(g\right), \mathord{\text{Y'.inclXFin}}\left(g'\right)\right), \Phi\right).1, \mathord{\text{liftWeilFin}}\left(b, \left(\mathord{\text{Y'.inclXFin}}\left(g'\right), x\right), \mathord{\text{Φ'}}\right).1\right)\right) = \mathord{\text{.map}}\left(\mathord{\text{liftWeilFin}}\left(a, \left(g, g'\right)\right), \mathord{\text{liftWeilFin}}\left(b, \left(g', k'\right)\right), \mathord{\text{D.finEval}}\left(\mathord{\text{arrowProduct}}\left(\Phi, \mathord{\text{Φ'}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 211)**

```lean
lemma ArrowPair.finEval_inclXFin a b {g g' k k' x} (hx : Y''.inclXFin k = x) (e : D.embX (1, k) =
  (1, k')) Φ Φ' : D.finEval (arrowProduct (liftWeilFin a (Y.inclXFin g, Y'.inclXFin g') Φ).1
  (liftWeilFin b (Y'.inclXFin g', x) Φ').1) = .map (liftWeilFin a (g, g'))
  (liftWeilFin b (g', k')) (D.finEval (arrowProduct Φ Φ'))
```

## `middlePair`

> The pair data for strings of lengths s, s − 1 (even), s − 2: one hyperbolic plane, spanned
> by the middle vectors z of Y and z'' of Y'', is removed.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 237)**

```lean
def middlePair (h : s ≠ 1) :
  ArrowPair X₀ Unit Y Y' Y'' := let z _ := Sum.inl (Y.indexEquiv (.inr ⟨s / 2, by grind⟩))
  let z' _ := Sum.inr (Y''.indexEquiv (.inr ⟨s'' / 2, by grind⟩))
  let j := Sum.map (Y.indexEquiv ∘ .inl) (Y''.indexEquiv ∘ .inl)
  by use ⟨⟨z ⊕ᵥ z' ⊕ᵥ j, ?_⟩, ?_, fromCols (fromCols ((2 * N)⁻¹ • (inclMatrix E z - inclMatrix E
    z')) (inclMatrix E z + inclMatrix E z')) (inclMatrix E j), ?_, ?_, ?_⟩, H, H', .id _, ?_, ?_,
    ⟨fun _ ↦ ⟨Y'.indexEquiv (.inr ⟨s'' / 2, by grind⟩), ?_⟩, ?_⟩ <;> simp +zetaDelta
    [↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y'.indexEquiv, Y.2, ↓reindex_equiv Y''.indexEquiv,
    ↓Y.formAdjoint_apply Y', Y''.2, apply_ite star] <;> grind [Y.3]
```

## `lastPair`

> The pair data for s = 1 and Y'' without string, N = pp̄: no plane is removed, and z/p is
> adjoined to X₀ as last basis vector of X''.

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 249)**

```lean
def lastPair (e : p * star p = N) (h : s = 1) : ArrowPair (X₀ ⊕ Unit) Empty Y Y' Y'' := let j :=
    isEmptyElim ⊕ᵥ (Sum.inl ∘ Y.indexEquiv ∘ .inl ⊕ᵥ (.inr ∘ Y''.indexEquiv ∘ .inl ⊕ᵥ fun _ ↦
    .inl (Y.indexEquiv (.inr ⟨0, h.ge⟩))))
  by use ⟨⟨j, ?_⟩, ?_, of fun a b ↦ ite (a = j b) (ite (b = .inr (.inr (.inr ()))) p⁻¹ 1) 0, ?_, ?_,
    ?_⟩, H, H', .comp (G.blockEmb (e := .refl _) Sum.elim_one_one.symm) (.inl ..), ?_, ?_,
    .ofIsEmpty <;> simp [j, ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y'.indexEquiv,
    Y.2, ↓reindex_equiv Y''.indexEquiv, ↓Y.formAdjoint_apply Y', Y''.2, apply_ite star,
    univ_eq_empty] <;> grind [Y.3]
```

## Lean context

```lean
noncomputable section

section

open stdLattice MatMul Matrix Prod Space

attribute [local simp ←] Matrix.map_mul RingHom.coe_snd Splitting.mixedTerm_zero

attribute [local simp] semichar Splitting.frameAt Splitting.finFrameVector omega_integrated
  mulVec_finVec finVec.eq_1 rep_apply_apply

variable {E n n₀ p : Type} [Field E] [CMType E] [Fintype n] [Fintype n₀] [Fintype p] {s s₀}
  {V : Space E n s} {V₀ : Space E n₀ s₀} [WeilData E] (D : V.Splitting V₀ p)

end

open Finset Fintype Grading Kronecker Matrix Space Splitting

attribute [-simp] Unitary.mul_star_self_of_mem

variable {E ι ι' ι'' X X' X'' X₀ q : Type} [Field E] [CMType E] [WeilData E] [Fintype ι] [Fintype
  ι'] [Fintype ι''] [Fintype X] [Fintype X'] [Fintype X''] [Fintype X₀] [Fintype q] {ε ε' ε'' s s'
  s''} {V : Space E ι ε} {V' : Space E ι' ε'} {V'' : Space E ι'' ε''} {N p} (Y : Grading V N X s)
  (Y' : Grading V' N X' s') {Y'' : Grading V'' N X₀ s''} {w : ι → ℤ} (Y'' : Grading V'' N X₀ s'')

omit [WeilData E] in

attribute [local simp] Fintype.card_subtype ratCoordMatrix_inclX diagonal_apply det_inclX entrywise
  inclMatrix ratCoordMatrix_sum

omit [WeilData E] in

variable (X'' q) in

variable {Y Y' Y''} (D : ArrowPair X'' q Y Y' Y'')

attribute [local simp ←] Function.Embedding.toFun_eq_coe

attribute [local simp] Function.Injective G.blockEmb stringMap stringReversal Subtype.ext_iff
  stackedT flipSpace gradedGram hypSum

variable (Y Y' Y'') (H : Odd s ∧ s' = s - 1 ∧ s'' = s' - 1 ∧ Y'.c = Y.c)
  (H' : Even (Fintype.card ι + Fintype.card ι''))
```
