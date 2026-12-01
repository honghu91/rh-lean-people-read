# Mathematical notes on `TwoEdgesOnePair.lean`

Source file `src/Lib/Weil/DualPair/TwoEdgesOnePair.lean`

Declarations identified: 25.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
> result; see Lib.Weil.DualPair.KernelDecay).
> 
> Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
> (known result; see Lib.Weil.MixedModel.ZeroTermLaw).
> 
> This file: Heisenberg group law and its normalisation by the dual pair, in rational coordinates.
> Parabolic elements act on the zero term along an isotropic subspace; determinant bookkeeping. Tensor
> of two Weil representations as one pair via adjoint; theta kernels multiply.

## `x_inv_mulVec_matToVec`

**Lemma**

For any parameter $E$, $\iota$, $\mathord{\text{ι'}}$, parameter $\varepsilon$, $\mathord{\text{ε'}}$, parameter of type $\mathord{\text{Space}}\left(E, \iota, \varepsilon\right)$ $V$, parameter of type $\mathord{\text{Space}}\left(E, \mathord{\text{ι'}}, \mathord{\text{ε'}}\right)$ $V'$, parameter $w$, assuming $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available and $\iota$ is a finite type and $\mathord{\text{ι'}}$ is a finite type, $\mathord{\text{V.hom}}\left(V'\right).x^{-1}.1.\mathord{\text{mulVec}}\left(\mathord{\text{matToVec}}\left(w\right)\right)$ equals $\mathord{\text{V.homAtPoint}}\left(V', w\right)$.

$$
\begin{gathered}
\forall\, E, \iota, \mathord{\text{ι'}},\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; \left[\mathord{\text{Fintype}}\left(\mathord{\text{ι'}}\right)\right],\; \varepsilon, \mathord{\text{ε'}},\; V : \mathord{\text{Space}}\left(E, \iota, \varepsilon\right),\; V' : \mathord{\text{Space}}\left(E, \mathord{\text{ι'}}, \mathord{\text{ε'}}\right),\; w, \\
\mathord{\text{V.hom}}\left(V'\right).x^{-1}.1.\mathord{\text{mulVec}}\left(\mathord{\text{matToVec}}\left(w\right)\right) = \mathord{\text{V.homAtPoint}}\left(V', w\right)
\end{gathered}
$$

**Lean declaration (line 15)**

```lean
lemma x_inv_mulVec_matToVec {E ι ι'} [Field E] [CMType E] [Fintype ι] [Fintype ι'] {ε ε'} {V :
  Space E ι ε} {V' : Space E ι' ε'} w : (V.hom V').x⁻¹.1.mulVec (matToVec w) = V.homAtPoint V' w
```

## `ratCoordMatrix_onHom`

This declaration is shown in the original Lean. Unsupported symbol ⊗.

**Lean declaration (line 29)**

```lean
@[simp] lemma ratCoordMatrix_onHom : (U.hom V₀).ratCoordMatrix (.onHom (g, g₀)) =
  V₀.ratCoordMatrix g₀ ⊗ₖ (U.ratCoordMatrix g⁻¹)ᵀ := by simp [hom]
```

## `pairWeil_homHeisOp`

**Lemma**

For any parameter $a$, $b$, $w$, $f$, assuming an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available, $\mathord{\text{pairWeil}}\left(U, \mathord{\text{\_}}, a, b, \left(g, \mathord{\text{g₀}}\right), \mathord{\text{homHeisOp}}\left(w, f\right)\right)$ equals $\mathord{\text{homHeisOp}}\left(\mathord{\text{V₀.ratCoordMatrix}}\left(\mathord{\text{g₀}}\right) \cdot w \cdot \mathord{\text{U.ratCoordMatrix}}\left(g^{-1}\right), \mathord{\text{pairWeil}}\left(U, \mathord{\text{V₀}}, a, b, \left(g, \mathord{\text{g₀}}\right), f\right)\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{WeilData}}\left(E\right)\right],\; a, b, w, f, \\
\mathord{\text{pairWeil}}\left(U, \mathord{\text{\_}}, a, b, \left(g, \mathord{\text{g₀}}\right), \mathord{\text{homHeisOp}}\left(w, f\right)\right) = \mathord{\text{homHeisOp}}\left(\mathord{\text{V₀.ratCoordMatrix}}\left(\mathord{\text{g₀}}\right) \cdot w \cdot \mathord{\text{U.ratCoordMatrix}}\left(g^{-1}\right), \mathord{\text{pairWeil}}\left(U, \mathord{\text{V₀}}, a, b, \left(g, \mathord{\text{g₀}}\right), f\right)\right)
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma pairWeil_homHeisOp [WeilData E] a b w f : pairWeil U _ a b (g, g₀) (homHeisOp w f) =
  homHeisOp (V₀.ratCoordMatrix g₀ * w * U.ratCoordMatrix g⁻¹) (pairWeil U V₀ a b
  (g, g₀) f)
```

## `det_ratCoordMatrix`

**Lemma**

For any parameter $g$, $\mathord{\text{U.ratCoordMatrix}}\left(g\right).\mathord{\text{det}}$ equals $\mathord{\text{g.det}}$.

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{U.ratCoordMatrix}}\left(g\right).\mathord{\text{det}} = \mathord{\text{g.det}}
\end{gathered}
$$

**Lean declaration (line 36)**

```lean
lemma det_ratCoordMatrix g : (U.ratCoordMatrix g).det = g.det
```

## `det_eq_one_of_hasDegreeGe_one`

**Lemma**

For any parameter of type $\mathord{\text{HasDegreeGe}}\left(\mathord{\text{wt}}, \mathord{\text{wt}}, 1, \mathord{\text{U.ratCoordMatrix}}\left(g\right) - 1\right)$ $h$, $\mathord{\text{g.det}}$ equals $1$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{HasDegreeGe}}\left(\mathord{\text{wt}}, \mathord{\text{wt}}, 1, \mathord{\text{U.ratCoordMatrix}}\left(g\right) - 1\right), \\
\mathord{\text{g.det}} = 1
\end{gathered}
$$

**Lean declaration (line 38)**

```lean
lemma det_eq_one_of_hasDegreeGe_one (h : HasDegreeGe wt wt 1 (U.ratCoordMatrix g - 1)) :
  g.det = 1
```

## `det_inclX`

**Lemma**

For any parameter of type $\mathord{\text{Grading}}\left(U, N, \mathord{\text{n₀}}, s\right)$ $Y$, $\mathord{\text{Y.inclX}}\left(g\right).\mathord{\text{det}}$ equals $\mathord{\text{g.det}}$.

$$
\begin{gathered}
\forall\, Y : \mathord{\text{Grading}}\left(U, N, \mathord{\text{n₀}}, s\right), \\
\mathord{\text{Y.inclX}}\left(g\right).\mathord{\text{det}} = \mathord{\text{g.det}}
\end{gathered}
$$

**Lean declaration (line 42)**

```lean
lemma det_inclX (Y : Grading U N n₀ s) : (Y.inclX g).det =
  g.det
```

## `kAdelic_mul_submatrix`

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(n, m, \mathord{\text{𝔸}}\left(E\right)\right)$ $B$, parameter of type $\mathord{\text{HasDegreeGe}}\left(\mathord{\text{wt}}, 0, 1, B\right)$ $h$, $\mathord{\text{D.kAdelic}} \cdot \mathord{\text{B.submatrix}}\left(\mathord{\text{val}}, \mathord{\text{id}}\right)$ equals $\mathord{\text{U.x}}^{-1}.1 \cdot B$.

$$
\begin{gathered}
\forall\, B : \mathord{\text{Matrix}}\left(n, m, \mathord{\text{𝔸}}\left(E\right)\right),\; h : \mathord{\text{HasDegreeGe}}\left(\mathord{\text{wt}}, 0, 1, B\right), \\
\mathord{\text{D.kAdelic}} \cdot \mathord{\text{B.submatrix}}\left(\mathord{\text{val}}, \mathord{\text{id}}\right) = \mathord{\text{U.x}}^{-1}.1 \cdot B
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma kAdelic_mul_submatrix (B : Matrix n m (𝔸 E)) (h : HasDegreeGe wt 0 1 B) : D.kAdelic *
  B.submatrix val id = U.x⁻¹.1 * B
```

## `kAdelic_mulVec`

**Lemma**

For any parameter $y$, assuming For any parameter $i$, if it is not the case that $0$ is less than $\mathord{\text{wt}}\left(i\right)$, then $y\left(i\right)$ equals $0$ (denoted by $h$), $\mathord{\text{D.kAdelic}} \cdot \mathord{\text{ᵥ}}\left(y\right) \circ \mathord{\text{val}}$ equals $\uparrow \mathord{\text{U.x}}^{-1} \cdot \mathord{\text{ᵥ}}\left(y\right)$.

$$
\begin{gathered}
\forall\, y,\; h : \forall\, i,\quad \neg 0 < \mathord{\text{wt}}\left(i\right) \Longrightarrow y\left(i\right) = 0, \\
\mathord{\text{D.kAdelic}} \cdot \mathord{\text{ᵥ}}\left(y\right) \circ \mathord{\text{val}} = \uparrow \mathord{\text{U.x}}^{-1} \cdot \mathord{\text{ᵥ}}\left(y\right)
\end{gathered}
$$

**Lean declaration (line 51)**

```lean
lemma kAdelic_mulVec {y} (h : ∀ i, ¬0 < wt i → y i = 0) : D.kAdelic *ᵥ y ∘ val = ↑U.x⁻¹ *ᵥ y
```

## `actsOnFrame_submatrix_ratCoordMatrix`

**Lemma**

assuming For any parameter $i$, $l$, if $\mathord{\text{wt}}\left(i\right)$ is less than $1$ and $0$ is less than $\mathord{\text{wt}}\left(l\right)$, then $\mathord{\text{U.ratCoordMatrix}}\left(g, i, l\right)$ equals $0$ (denoted by $h$), $\mathord{\text{D.ActsOnFrame}}\left(g, \mathord{\text{submatrix}}\left(\mathord{\text{U.ratCoordMatrix}}\left(g\right), \mathord{\text{val}}, \mathord{\text{val}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \forall\, i, l,\quad \mathord{\text{wt}}\left(i\right) < 1 \Longrightarrow 0 < \mathord{\text{wt}}\left(l\right) \Longrightarrow \mathord{\text{U.ratCoordMatrix}}\left(g, i, l\right) = 0, \\
\mathord{\text{D.ActsOnFrame}}\left(g, \mathord{\text{submatrix}}\left(\mathord{\text{U.ratCoordMatrix}}\left(g\right), \mathord{\text{val}}, \mathord{\text{val}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
lemma actsOnFrame_submatrix_ratCoordMatrix (h : ∀ i l, wt i < 1 → 0 < wt l → U.ratCoordMatrix g i
  l = 0) : D.ActsOnFrame g (submatrix (U.ratCoordMatrix g) val val)
```

## `zeroTerm_omega_of_inclMatrix`

**Lemma**

For any parameter $C$, parameter of type $\mathord{\text{HasDegreeGe}}\left(0, \mathord{\text{wt}}, 0, \mathord{\text{U.ratCoordMatrix}}\left(g\right) - C\right)$ $h$, parameter of type $\mathord{\text{HasDegreeGe}}\left(\mathord{\text{wt}}, 0 \sqcap \mathord{\text{wt}}, 1, C - 1\right)$ $h'$, parameter of type $\mathord{\text{HasDegreeGe}}\left(\mathord{\text{wt}}, 0, 1, \mathord{\text{U.ratCoordMatrix}}\left(g\right) \cdot \mathord{\text{D.i.map}}\left(\mathord{\text{toAdele}}\right) - \mathord{\text{D.i.map}}\left(\mathord{\text{toAdele}}\right) \cdot \mathord{\text{V₀.ratCoordMatrix}}\left(\mathord{\text{g₀}}\right)\right)$ $e$, parameter $f$, assuming an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available and $\mathord{\text{C.det}}$ equals $\mathord{\text{u.1}}$ (denoted by $\mathord{\text{hu}}$), $\mathord{\text{D.zeroTerm}}\left(\mathord{\text{U.ω}}\left(g, f\right)\right)$ equals $\mathord{\text{upsilonU1.1}}\left(u\right).1^{-1} \cdot \mathord{\text{V₀.ω}}\left(\mathord{\text{g₀}}, \mathord{\text{D.zeroTerm}}\left(f\right)\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{WeilData}}\left(E\right)\right],\; C,\; h : \mathord{\text{HasDegreeGe}}\left(0, \mathord{\text{wt}}, 0, \mathord{\text{U.ratCoordMatrix}}\left(g\right) - C\right),\; h' : \mathord{\text{HasDegreeGe}}\left(\mathord{\text{wt}}, 0 \sqcap \mathord{\text{wt}}, 1, C - 1\right),\; \mathord{\text{hu}} : \mathord{\text{C.det}} = \mathord{\text{u.1}},\; e : \mathord{\text{HasDegreeGe}}\left(\mathord{\text{wt}}, 0, 1, \mathord{\text{U.ratCoordMatrix}}\left(g\right) \cdot \mathord{\text{D.i.map}}\left(\mathord{\text{toAdele}}\right) - \mathord{\text{D.i.map}}\left(\mathord{\text{toAdele}}\right) \cdot \mathord{\text{V₀.ratCoordMatrix}}\left(\mathord{\text{g₀}}\right)\right),\; f, \\
\mathord{\text{D.zeroTerm}}\left(\mathord{\text{U.ω}}\left(g, f\right)\right) = \mathord{\text{upsilonU1.1}}\left(u\right).1^{-1} \cdot \mathord{\text{V₀.ω}}\left(\mathord{\text{g₀}}, \mathord{\text{D.zeroTerm}}\left(f\right)\right)
\end{gathered}
$$

**Lean declaration (line 58)**

```lean
lemma zeroTerm_omega_of_inclMatrix [WeilData E]
    {C} (h : HasDegreeGe 0 wt 0 (U.ratCoordMatrix g - C)) (h' :
  HasDegreeGe wt (0 ⊓ wt) 1 (C - 1)) (hu : C.det = u.1) (e : HasDegreeGe wt 0 1
  (U.ratCoordMatrix g * D.i.map toAdele - D.i.map toAdele * V₀.ratCoordMatrix g₀)) f :
  D.zeroTerm (U.ω g f) = (upsilonU1.1 u).1⁻¹ • V₀.ω g₀ (D.zeroTerm f)
```

## `flipSum`

> For hermitian spaces V and V'', the orthogonal sum V⁻ ⊕ V'' of V with its form negated and
> V''.

**Abbreviation**

Given parameter of type $\mathord{\text{Space}}\left(E, \iota, \varepsilon\right)$ $V$, parameter of type $\mathord{\text{Space}}\left(E, \mathord{\text{\_}}, \mathord{\text{ε''}}\right)$ $V''$, define $\mathord{\text{flipSum}}\left(V, V''\right)$ as $\mathord{\text{flipSpace}}\left(V\right).\mathord{\text{sum}}\left(V''\right)$.

$$
\mathord{\text{flipSum}}\left(V, V''\right) = \mathord{\text{flipSpace}}\left(V\right).\mathord{\text{sum}}\left(V''\right)
$$

**Lean declaration (line 83)**

```lean
noncomputable abbrev flipSum (V : Space E ι ε) (V'' : Space E _ ε'') := (flipSpace V).sum V''
```

## `arrowProduct`

> The bounded bilinear map combining data on Hom(V,V') and Hom(V',V'') into one datum on
> Hom(V', V⁻ ⊕ V''), the first being carried to Hom(V', V⁻) by a scaled adjoint.

**Definition**

define $\mathord{\text{arrowProduct}}$ as $\mathord{\text{V'.hom}}\left(\mathord{\text{flipSum}}\left(V, V''\right)\right).\mathord{\text{boxProd}}\left(\mathord{\text{homSigns\_sum\_target}}, \left(\mathord{\text{V₂}} := \mathord{\text{V'.hom}}\left(V''\right)\right)\right) \circ L\left(\mathord{\text{flipCoords}}\left(\mathord{\text{star\_normNegOne\_mul\_self}}, \mathord{\text{rfl}}\right).\mathord{\text{map}}, \left(\mathord{\text{V₁}} := \mathord{\text{V.hom}}\left(V'\right)\right), \left(V := \mathord{\text{V'.hom}}\left(\mathord{\text{flipSpace}}\left(V\right)\right)\right)\right)$.

$$
\mathord{\text{arrowProduct}} = \mathord{\text{V'.hom}}\left(\mathord{\text{flipSum}}\left(V, V''\right)\right).\mathord{\text{boxProd}}\left(\mathord{\text{homSigns\_sum\_target}}, \left(\mathord{\text{V₂}} := \mathord{\text{V'.hom}}\left(V''\right)\right)\right) \circ L\left(\mathord{\text{flipCoords}}\left(\mathord{\text{star\_normNegOne\_mul\_self}}, \mathord{\text{rfl}}\right).\mathord{\text{map}}, \left(\mathord{\text{V₁}} := \mathord{\text{V.hom}}\left(V'\right)\right), \left(V := \mathord{\text{V'.hom}}\left(\mathord{\text{flipSpace}}\left(V\right)\right)\right)\right)
$$

**Lean declaration (line 87)**

```lean
noncomputable def arrowProduct := (V'.hom (flipSum V V'')).boxProd homSigns_sum_target (V₂ := V'.hom
  V'') ∘L (flipCoords star_normNegOne_mul_self rfl).map (V₁ := V.hom V') (V := V'.hom (flipSpace V))
```

## `tripleWeil`

> The Weil operator of (g₂, g₁ ⊕ g₃) on Hom(V', V⁻ ⊕ V''), times a_V(det g₂) a_{V'}(det g₁)⁻¹
> b_{V'}(det g₃) b_{V''}(det g₂)⁻¹ υ(det g₁)^{rk V'} υ(det g₂)^{−rk V}, where a_V = aυ^⌊rk
> V/2⌋.

**Definition**

define $\mathord{\text{tripleWeil}}$ as $\left(\mathord{\text{pairChar}}\left(\mathord{\text{rankTwist}}\left(a, \iota\right), \mathord{\text{rankTwist}}\left(a, \mathord{\text{ι'}}\right), \left(\mathord{\text{.fst}}\left(g\right), \mathord{\text{g.2.1}}\right)\right) \cdot \mathord{\text{pairChar}}\left(\mathord{\text{rankTwist}}\left(b, \mathord{\text{ι'}}\right), \mathord{\text{rankTwist}}\left(b, \mathord{\text{ι''}}\right), \mathord{\text{g.2}}\right) \cdot \mathord{\text{pairChar}}\left(\mathord{\text{upsilonU1}}^{\mathord{\text{card}}\left(\mathord{\text{ι'}}\right)}, \mathord{\text{upsilonU1}}^{\mathord{\text{card}}\left(\iota\right)}, \left(\mathord{\text{g.2.1}}, \mathord{\text{g.1}}\right)\right)\right) \cdot \mathord{\text{V'.hom}}\left(\mathord{\text{flipSum}}\left(V, V''\right)\right).\omega\left(\mathord{\text{.onHom}}\left(\left(\mathord{\text{g.2.1}}, \mathord{\text{.sum}}\left(\left(\mathord{\text{g.1.neg}}, \mathord{\text{g.2.2}}\right)\right)\right)\right)\right)$.

$$
\mathord{\text{tripleWeil}} = \left(\mathord{\text{pairChar}}\left(\mathord{\text{rankTwist}}\left(a, \iota\right), \mathord{\text{rankTwist}}\left(a, \mathord{\text{ι'}}\right), \left(\mathord{\text{.fst}}\left(g\right), \mathord{\text{g.2.1}}\right)\right) \cdot \mathord{\text{pairChar}}\left(\mathord{\text{rankTwist}}\left(b, \mathord{\text{ι'}}\right), \mathord{\text{rankTwist}}\left(b, \mathord{\text{ι''}}\right), \mathord{\text{g.2}}\right) \cdot \mathord{\text{pairChar}}\left(\mathord{\text{upsilonU1}}^{\mathord{\text{card}}\left(\mathord{\text{ι'}}\right)}, \mathord{\text{upsilonU1}}^{\mathord{\text{card}}\left(\iota\right)}, \left(\mathord{\text{g.2.1}}, \mathord{\text{g.1}}\right)\right)\right) \cdot \mathord{\text{V'.hom}}\left(\mathord{\text{flipSum}}\left(V, V''\right)\right).\omega\left(\mathord{\text{.onHom}}\left(\left(\mathord{\text{g.2.1}}, \mathord{\text{.sum}}\left(\left(\mathord{\text{g.1.neg}}, \mathord{\text{g.2.2}}\right)\right)\right)\right)\right)
$$

**Lean declaration (line 93)**

```lean
noncomputable def tripleWeil := (pairChar (rankTwist a ι) (rankTwist a ι') (.fst g, g.2.1) *
  pairChar (rankTwist b ι') (rankTwist b ι'') g.2 * pairChar (upsilonU1 ^ card ι') (upsilonU1 ^ card
  ι) (g.2.1, g.1)) • (V'.hom (flipSum V V'')).ω (.onHom (g.2.1, .sum (g.1.neg, g.2.2)))
```

## `arrowTensor`

> The linear map induced by `arrowProduct` from the tensor product of the finite parts 𝒲_f of
> Hom(V,V') and Hom(V',V'') to the data on Hom(V', V⁻ ⊕ V'').

**Definition**

define $\mathord{\text{arrowTensor}}$ as $\mathord{\text{lift}}\left(\mathord{\text{arrowProduct.toLinearMap₁₂}}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{mapIncl}}, \mathord{\text{V.hom}}\left(V'\right).\mathord{\text{finitePart}}, \mathord{\text{V'.hom}}\left(V''\right).\mathord{\text{finitePart}}\right)$.

$$
\mathord{\text{arrowTensor}} = \mathord{\text{lift}}\left(\mathord{\text{arrowProduct.toLinearMap₁₂}}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{mapIncl}}, \mathord{\text{V.hom}}\left(V'\right).\mathord{\text{finitePart}}, \mathord{\text{V'.hom}}\left(V''\right).\mathord{\text{finitePart}}\right)
$$

**Lean declaration (line 99)**

```lean
noncomputable def arrowTensor :=
  lift arrowProduct.toLinearMap₁₂ ∘ₗ mapIncl (V.hom V').finitePart (V'.hom V'').finitePart
```

## `liftWeilFin`

> The Weil representation of the finite adelic U(V) × U(V') ∋ (g, h) on the finite part 𝒲_f of
> Hom(V,V'), twisted by (aυ^⌊rk V/2⌋)(det h) (aυ^⌊rk V'/2⌋)(det g)⁻¹.

**Abbreviation**

define $\mathord{\text{liftWeilFin}}$ as $\mathord{\text{pairWeilFinite}}\left(V, V', \mathord{\text{rankTwist}}\left(a, \iota\right), \mathord{\text{rankTwist}}\left(a, \mathord{\text{ι'}}\right)\right)$.

$$
\mathord{\text{liftWeilFin}} = \mathord{\text{pairWeilFinite}}\left(V, V', \mathord{\text{rankTwist}}\left(a, \iota\right), \mathord{\text{rankTwist}}\left(a, \mathord{\text{ι'}}\right)\right)
$$

**Lean declaration (line 104)**

```lean
noncomputable abbrev liftWeilFin := pairWeilFinite V V' (rankTwist a ι) (rankTwist a ι')
```

## `ratCoordMatrix_flipSpace`

**Lemma**

For any parameter $g$, $\mathord{\text{flipSpace}}\left(V\right).\mathord{\text{ratCoordMatrix}}\left(\mathord{\text{g.neg}}\right)$ equals $\mathord{\text{V.ratCoordMatrix}}\left(g\right)$.

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{flipSpace}}\left(V\right).\mathord{\text{ratCoordMatrix}}\left(\mathord{\text{g.neg}}\right) = \mathord{\text{V.ratCoordMatrix}}\left(g\right)
\end{gathered}
$$

**Lean declaration (line 108)**

```lean
@[simp] lemma ratCoordMatrix_flipSpace g : (flipSpace V).ratCoordMatrix g.neg =
  V.ratCoordMatrix g
```

## `theta_arrowProduct`

**Lemma**

There exists parameter $z$ such that $z$ does not equal $0$ and (For any parameter $f$, $f'$, $\theta\left(\mathord{\text{\_}}, \mathord{\text{arrowProduct}}\left(f, f'\right)\right)$ equals $z \cdot \left(\mathord{\text{V.hom}}\left(V'\right).\theta\left(f\right) \cdot \mathord{\text{V'.hom}}\left(V''\right).\theta\left(f'\right)\right)$).

$$
\exists\, z,\quad z \ne 0 \land \left(\forall\, f, f',\quad \theta\left(\mathord{\text{\_}}, \mathord{\text{arrowProduct}}\left(f, f'\right)\right) = z \cdot \left(\mathord{\text{V.hom}}\left(V'\right).\theta\left(f\right) \cdot \mathord{\text{V'.hom}}\left(V''\right).\theta\left(f'\right)\right)\right)
$$

**Lean declaration (line 112)**

```lean
lemma theta_arrowProduct : ∃ z ≠ 0, ∀ f f', θ _ (arrowProduct f f') =
  z * ((V.hom V').θ f * (V'.hom V'').θ f')
```

## `homHeisOp_arrowProduct`

**Lemma**

For any parameter $w$, $w'$, $\mathord{\text{homHeisOp}}\left(\mathord{\text{fromRows}}\left(\mathord{\text{V.formAdjoint}}\left(V', w\right), w'\right), \mathord{\text{arrowProduct}}\left(f, f'\right)\right)$ equals $\mathord{\text{arrowProduct}}\left(\mathord{\text{homHeisOp}}\left(w, f\right), \mathord{\text{homHeisOp}}\left(w', f'\right)\right)$.

$$
\begin{gathered}
\forall\, w, w', \\
\mathord{\text{homHeisOp}}\left(\mathord{\text{fromRows}}\left(\mathord{\text{V.formAdjoint}}\left(V', w\right), w'\right), \mathord{\text{arrowProduct}}\left(f, f'\right)\right) = \mathord{\text{arrowProduct}}\left(\mathord{\text{homHeisOp}}\left(w, f\right), \mathord{\text{homHeisOp}}\left(w', f'\right)\right)
\end{gathered}
$$

**Lean declaration (line 117)**

```lean
lemma homHeisOp_arrowProduct w w' : homHeisOp (fromRows (V.formAdjoint V' w) w')
  (arrowProduct f f') = arrowProduct (homHeisOp w f) (homHeisOp w' f')
```

## `finHeisOp_arrowProduct`

**Lemma**

For any parameter $y$, $\mathord{\text{finHeisOp}}\left(\mathord{\text{\_}}, y, \mathord{\text{arrowProduct}}\left(f, f'\right)\right)$ equals $\mathord{\text{stdLattice.semichar}}\left(q \mapsto y\left(\left(\mathord{\text{.inl}}\left(\mathord{\text{q.2}}\right), \mathord{\text{Prod.fst}}\left(q\right)\right)\right)\right)^{2} \cdot \mathord{\text{arrowProduct}}\left(\mathord{\text{finHeisOp}}\left(\mathord{\text{\_}}, q \mapsto \mathord{\text{normNegOne.1.1}} \cdot \mathord{\text{star}}\left(y\left(\left(\mathord{\text{.inl}}\left(\mathord{\text{q.2}}\right), \mathord{\text{q.1}}\right)\right)\right), f\right), \mathord{\text{finHeisOp}}\left(\mathord{\text{\_}}, q \mapsto y\left(\left(\mathord{\text{.inr}}\left(\mathord{\text{q.1}}\right), \mathord{\text{q.2}}\right)\right), f'\right)\right)$.

$$
\begin{gathered}
\forall\, y, \\
\mathord{\text{finHeisOp}}\left(\mathord{\text{\_}}, y, \mathord{\text{arrowProduct}}\left(f, f'\right)\right) = \mathord{\text{stdLattice.semichar}}\left(q \mapsto y\left(\left(\mathord{\text{.inl}}\left(\mathord{\text{q.2}}\right), \mathord{\text{Prod.fst}}\left(q\right)\right)\right)\right)^{2} \cdot \mathord{\text{arrowProduct}}\left(\mathord{\text{finHeisOp}}\left(\mathord{\text{\_}}, q \mapsto \mathord{\text{normNegOne.1.1}} \cdot \mathord{\text{star}}\left(y\left(\left(\mathord{\text{.inl}}\left(\mathord{\text{q.2}}\right), \mathord{\text{q.1}}\right)\right)\right), f\right), \mathord{\text{finHeisOp}}\left(\mathord{\text{\_}}, q \mapsto y\left(\left(\mathord{\text{.inr}}\left(\mathord{\text{q.1}}\right), \mathord{\text{q.2}}\right)\right), f'\right)\right)
\end{gathered}
$$

**Lean declaration (line 123)**

```lean
lemma finHeisOp_arrowProduct y : finHeisOp _ y (arrowProduct f f') =
  stdLattice.semichar (fun q ↦ y (.inl q.2, Prod.fst q)) ^ 2 • arrowProduct (finHeisOp _ (fun q ↦
  normNegOne.1.1 * star (y (.inl q.2, q.1))) f) (finHeisOp _ (fun q ↦ y (.inr q.1, q.2)) f')
```

## `arrowProduct_vacElem`

**Lemma**

$\mathord{\text{arrowProduct}}\left(\mathord{\text{V.hom}}\left(V'\right).\mathord{\text{vacElem}}, \mathord{\text{V'.hom}}\left(V''\right).\mathord{\text{vacElem}}\right)$ equals $\mathord{\text{vacElem}}\left(\mathord{\text{\_}}\right)$.

$$
\mathord{\text{arrowProduct}}\left(\mathord{\text{V.hom}}\left(V'\right).\mathord{\text{vacElem}}, \mathord{\text{V'.hom}}\left(V''\right).\mathord{\text{vacElem}}\right) = \mathord{\text{vacElem}}\left(\mathord{\text{\_}}\right)
$$

**Lean declaration (line 130)**

```lean
@[simp] lemma arrowProduct_vacElem : arrowProduct (V.hom V').vacElem (V'.hom V'').vacElem =
  vacElem _
```

## `arrowProduct_twistedPairWeil`

**Lemma**

For any parameter $g$, $g'$, $g''$, $\mathord{\text{arrowProduct}}\left(\mathord{\text{twistedPairWeil}}\left(\mathord{\text{rankTwist}}\left(a\right), \left(g, g'\right), f\right), \mathord{\text{twistedPairWeil}}\left(\mathord{\text{rankTwist}}\left(b\right), \left(g', g''\right), f'\right)\right)$ equals $\mathord{\text{tripleWeil}}\left(a, b, \left(g, g', g''\right), \mathord{\text{arrowProduct}}\left(f, f'\right)\right)$.

$$
\begin{gathered}
\forall\, g, g', g'', \\
\mathord{\text{arrowProduct}}\left(\mathord{\text{twistedPairWeil}}\left(\mathord{\text{rankTwist}}\left(a\right), \left(g, g'\right), f\right), \mathord{\text{twistedPairWeil}}\left(\mathord{\text{rankTwist}}\left(b\right), \left(g', g''\right), f'\right)\right) = \mathord{\text{tripleWeil}}\left(a, b, \left(g, g', g''\right), \mathord{\text{arrowProduct}}\left(f, f'\right)\right)
\end{gathered}
$$

**Lean declaration (line 133)**

```lean
lemma arrowProduct_twistedPairWeil g g' g'' : arrowProduct (twistedPairWeil (rankTwist a) (g, g') f)
  (twistedPairWeil (rankTwist b) (g', g'') f') = tripleWeil a b (g, g', g'')
  (arrowProduct f f')
```

## `leftInverse_arrowTensor`

**Lemma**

$\mathord{\text{arrowTensor.leftInverse}}\left(\mathord{\text{arrowTensor}}\left(t\right)\right)$ equals $t$.

$$
\mathord{\text{arrowTensor.leftInverse}}\left(\mathord{\text{arrowTensor}}\left(t\right)\right) = t
$$

**Lean declaration (line 137)**

```lean
lemma leftInverse_arrowTensor : arrowTensor.leftInverse (arrowTensor t) = t
```

## `range_arrowTensor`

**Lemma**

$\mathord{\text{arrowTensor.range}}$ equals $\mathord{\text{V'.hom}}\left(\mathord{\text{flipSum}}\left(V, V''\right)\right).\mathord{\text{finitePart}}$.

$$
\mathord{\text{arrowTensor.range}} = \mathord{\text{V'.hom}}\left(\mathord{\text{flipSum}}\left(V, V''\right)\right).\mathord{\text{finitePart}}
$$

**Lean declaration (line 145)**

```lean
lemma range_arrowTensor : arrowTensor.range = (V'.hom (flipSum V V'')).finitePart
```

## `arrowTensor_map_liftWeilFin`

**Lemma**

For any parameter $p$, $q$, $r$, $\mathord{\text{arrowTensor}}\left(\mathord{\text{.map}}\left(\mathord{\text{liftWeilFin}}\left(a, \left(p, q\right)\right), \mathord{\text{liftWeilFin}}\left(b, \left(q, r\right)\right), t\right)\right)$ equals $\mathord{\text{tripleWeil}}\left(a, b, \left(\left(1, p\right), \left(1, q\right), 1, r\right), \mathord{\text{arrowTensor}}\left(t\right)\right)$.

$$
\begin{gathered}
\forall\, p, q, r, \\
\mathord{\text{arrowTensor}}\left(\mathord{\text{.map}}\left(\mathord{\text{liftWeilFin}}\left(a, \left(p, q\right)\right), \mathord{\text{liftWeilFin}}\left(b, \left(q, r\right)\right), t\right)\right) = \mathord{\text{tripleWeil}}\left(a, b, \left(\left(1, p\right), \left(1, q\right), 1, r\right), \mathord{\text{arrowTensor}}\left(t\right)\right)
\end{gathered}
$$

**Lean declaration (line 151)**

```lean
lemma arrowTensor_map_liftWeilFin p q r : arrowTensor
  (.map (liftWeilFin a (p, q)) (liftWeilFin b (q, r)) t) = tripleWeil a b ((1, p), (1, q), 1, r)
  (arrowTensor t)
```

## `theta_tripleWeil_rat_mul`

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 155)**

```lean
lemma theta_tripleWeil_rat_mul f : let F x := (V'.hom (flipSum V V'')).θ (tripleWeil a b x f); ∀ γ ∈
    V.Γ, ∀ δ ∈ V'.Γ, ∀ g g' k, F (γ * g, δ * g', k) = F (g, g', k) := fun γ h@⟨_, e⟩ δ k@⟨_, d⟩ g g'
  l ↦ by simpa [pairWeil, ← e, ← d, ← G.sum.map_mul] using (pairThetaKer _ _ 1 1).4 (γ' := .sum
  (γ.neg, 1)) k (by simpa [↓sum_mem_Γ, mem_Gamma_iff_ratCoordMatrix] using h) g' (.sum (g.neg, l)) f
```

## Lean context

```lean
section

open Matrix Kronecker Space Splitting Subtype WeilData MatMul

variable {E n n₀ : Type} [Field E] [CMType E] [Fintype n] [Fintype n₀]
  {t t₀ m g g₀ u N s} {U : Space E n t} {V₀ : Space E n₀ t₀} {wt : n → ℤ}
  (D : U.Splitting V₀ {i // 0 < wt i}) (hD : D.k = inclMatrix E val)

attribute [local simp] ratCoordMatrix_eq map_inclMatrix kAdelic iAdelic HasDegreeGe
  toSquareBlockProp_def

include hD

end

open Fintype LinearMap MatMul Matrix Space Submodule TensorProduct Weil WeilData

attribute [local simp ←] smul_eq_diagonal_mul smul_eq_mul_diagonal mul_smul Std.map_ϱ map_inv

variable {E ι ι' ι'' : Type} [Field E] [CMType E] [WeilData E] [Fintype ι] [Fintype ι'] [Fintype
  ι''] {ε ε' ε''} {V : Space E ι ε} {V' : Space E ι' ε'} {V'' : Space E ι'' ε''} (f : 𝒮 (V.hom V'))
  (f' : 𝒮 (V'.hom V'')) (a b : AutChar E) (g) (t :
  (V.hom V').finitePart ⊗[ℂ] (V'.hom V'').finitePart)

attribute [local simp] rho_boxProd flipSpace_x arrowTensor arrowProduct tripleWeil

variable (V V' V'') in
```
