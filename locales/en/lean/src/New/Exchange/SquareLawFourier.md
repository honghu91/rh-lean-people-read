# Mathematical notes on `SquareLawFourier.lean`

Source file `src/New/Exchange/SquareLawFourier.lean`

Declarations identified: 20.
Declarations shown in the original Lean: 10.

See the Lean context at the end for file-level parameters and notation.

> Part of: Lift then descent is proportional to descent then lift (see New.Exchange.OneSquare).
> 
> Part of: Injectivity and norm of a chain of theta lifts (see New.Exchange.TriangleArrows).
> 
> This file: Theta integrals under change to an isometric or opposite hermitian space. Finite-ring
> algebra of partner functions: shear identity and kernel with root-of-unity coefficients. Square
> identity for Fourier-transformed data over a finite ring, via matrix Gauss sums.

## `isForm_neg_iff_and_integral_neg`

> Let W, S have opposite signs and the same rational points under `G.neg`. Then F is a
> form of type typeKernel l on S iff its pull-back is one on W, and integrals over the two quotients
> agree under pull-back.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 29)**

```lean
lemma isForm_neg_iff_and_integral_neg (S : Space E _ (-s)) (Γ : ∀ g, G.neg g ∈ S.Γ ↔ g ∈ W.Γ := by
  simp [Space.neg, flipSpace, Space.mem_Γ_iff_range, ← map_inv, ← smul_one_eq_diagonal, ← mul_assoc,
    ← star_mul]) : (∀ l F, W.IsForm (typeKernel l s) (F <| G.neg ·) ↔ S.IsForm (typeKernel l (-s))
  F) ∧ ∀ F : _ → ℂ, integral S.quotMeasure F = ∫ g, F g.neg ∂W.quotMeasure := by
  have m h :=
    measurePreserving_haarU 1 1 (-1) (.subtypeEquivRight h : USign s ≃ USign (-s)) (by simp)
  simp_rw [isForm_iff, isAutomorphic_iff, quotMeasure]; generalize W.Γ = Γ' at *
  delta HasLevel realConv typeKernel dsKernel formalDegree dsCoeff blockDiagPart flenstedJensen
    kTypeNormSq lowestKType haarK maxCompactU G.neg USign G GInf measureSpaceU at *
  simp_rw [Pi.neg_apply, neg_inj]; generalize_proofs at *
  generalize U (signMatrix s) = H, haarU (signMatrix s) = quotMeasure at *
  subst_vars; cases Subgroup.ext Γ; cases Measure.map_id ▸ (m (by simp)).2; bound
```

## `thetaLarge_move`

> If the points of W and W₁ differ by a rational matrix and k in G, and V, V₁ have the same
> signs, the theta integral for (W, V) at g is that for (W₁, V₁) at kg times a constant of
> modulus 1.

**Lemma**

For any parameter of type $\mathord{\text{GL}}\left(n, E\right)$ $c$, parameter of type $G\left(E, s\right)$ $k$, parameter $\mu$, parameter of type $\mathord{\text{SplitTameChar}}\left(E, \mu\right)$ $\mathord{\text{𝔠}}$, assuming an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available and $\mathord{\text{W.x}}$ equals $\mathord{\text{c.map}}\left(\mathord{\text{toAdele}}\right)^{-1} \cdot \mathord{\text{W₁.x}} \cdot \mathord{\text{k.toUnitary}}$ (denoted by $\mathord{\text{hk}}$), There exists parameter of type $\mathord{\text{Circle}}$ $u$ such that For any parameter $v$, $\Phi$, $g$, $\mathord{\text{thetaLarge}}\left(W, V, \mathord{\text{𝔠}}, v, \Phi, g\right)$ equals $u \cdot \mathord{\text{thetaLarge}}\left(\mathord{\text{W₁}}, \mathord{\text{V₁}}, \mathord{\text{𝔠}}, v, \Phi, k \cdot g\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{WeilData}}\left(E\right)\right],\; c : \mathord{\text{GL}}\left(n, E\right),\; k : G\left(E, s\right),\; \mathord{\text{hk}} : \mathord{\text{W.x}} = \mathord{\text{c.map}}\left(\mathord{\text{toAdele}}\right)^{-1} \cdot \mathord{\text{W₁.x}} \cdot \mathord{\text{k.toUnitary}},\; \mu,\; \mathord{\text{𝔠}} : \mathord{\text{SplitTameChar}}\left(E, \mu\right), \\
\exists\, u : \mathord{\text{Circle}},\quad \forall\, v, \Phi, g,\quad \mathord{\text{thetaLarge}}\left(W, V, \mathord{\text{𝔠}}, v, \Phi, g\right) = u \cdot \mathord{\text{thetaLarge}}\left(\mathord{\text{W₁}}, \mathord{\text{V₁}}, \mathord{\text{𝔠}}, v, \Phi, k \cdot g\right)
\end{gathered}
$$

**Lean declaration (line 45)**

```lean
lemma thetaLarge_move [WeilData E] (c : GL n E) (k : G E s) (hk : W.x =
  (c.map toAdele)⁻¹ * W₁.x * k.toUnitary) {μ} (𝔠 : SplitTameChar E μ) : ∃ u : Circle, ∀ v Φ g,
  thetaLarge W V 𝔠 v Φ g = u * thetaLarge W₁ V₁ 𝔠 v Φ (k * g)
```

## `SquareLaw`

> L and L′ transform by χ∘det under left, respectively right, multiplication by invertible
> matrices, and ΣΨL′ = c·ΣΦL for all partners Φ, Ψ (`IsPartner`).

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 69)**

```lean
structure SquareLaw σ c (L : Matrix a n R → ℂ) (L' : Matrix n b R → ℂ) where
  left_mul (k : GL a R) x : L (k.1 * x) = χ k.1.det * L x
  right_mul (k : GL b R) y : L' (y * k.1) = χ k.1.det * L' y
  partners Φ Ψ : IsPartner ⊤ σ χ Φ Ψ → ∑ y, Ψ y * L' y = c * ∑ x, Φ x * L x
```

## `inclusionDatum`

> The point datum: the indicator function of the block matrix (1; 0) among (a⊕b)×a matrices over
> R.

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 76)**

```lean
abbrev inclusionDatum (R : Type) [CommRing R] {a b : Type} : Matrix (a ⊕ b) a R → ℂ :=
  Pi.single (inclMatrix R .inl) 1
```

## `nextDatum`

> From p on n×a matrices, the function on (n⊕b)×(a⊕b) matrices sending [[y,*],[0,1]] to p(−y)
> divided by the number of n×b matrices, and other matrices to 0.

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 81)**

```lean
def nextDatum (p : _ → ℂ) (y : Matrix (n ⊕ b) (a ⊕ b) R) := if y.toBlocks₂₂ = 1 ∧
  y.toBlocks₂₁ = 0 then p (-y.toBlocks₁₁) / card (Matrix n b R) else 0
```

## `swapFirstTwo`

> The bijection a⊕(n⊕b) → n⊕(a⊕b) that exchanges the first two summands.

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 85)**

```lean
def swapFirstTwo : a ⊕ n ⊕ b ≃ n ⊕ a ⊕ b := (sumAssoc ..).symm.trans
    (((sumComm ..).sumCongr (.refl _)).trans (sumAssoc ..))
```

## `sum_eq_sum_fromRows`

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 89)**

```lean
lemma sum_eq_sum_fromRows (f : Matrix (N ⊕ n) a R → ℂ) :
    ∑ w, f w = ∑ y, ∑ z, f (fromRows y z) := (sumPiEquivProdPi _).symm.sum_comp f ▸ sum_prod_type _
```

## `sum_eq_sum_fromCols`

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 93)**

```lean
lemma sum_eq_sum_fromCols (f : Matrix a (N ⊕ n) R → ℂ) : ∑ w, f w = ∑ z, ∑ y, f (fromCols y z) :=
  Bijective.sum_comp ⟨fromCols_inj.uncurry, (⟨(_, _), ·.fromCols_toCols⟩)⟩ f ▸ sum_prod_type_right _
```

## `injective_gl_inv_mul_mul`

**Lemma**

For any parameter of type $\mathord{\text{GL}}\left(a, R\right)$ $f$, parameter of type $\mathord{\text{GL}}\left(b, R\right)$ $g$, $\mathord{\text{Injective}}\left(\left(\left(f^{-1}.1 \cdot \mathord{\cdot} \cdot \mathord{\text{g.1}} : \mathord{\text{Matrix}}\left(a, b, R\right) \to \mathord{\text{\_}}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, f : \mathord{\text{GL}}\left(a, R\right),\; g : \mathord{\text{GL}}\left(b, R\right), \\
\mathord{\text{Injective}}\left(\left(\left(f^{-1}.1 \cdot \mathord{\cdot} \cdot \mathord{\text{g.1}} : \mathord{\text{Matrix}}\left(a, b, R\right) \to \mathord{\text{\_}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 97)**

```lean
lemma injective_gl_inv_mul_mul (f : GL a R) (g : GL b R) : Injective (f⁻¹.1 * · * g.1 : Matrix a b
  R → _)
```

## `inclMatrix_inl`

**Lemma**

$\mathord{\text{inclMatrix}}\left(R, \mathord{\text{.inl}}\right)$ equals $\mathord{\text{fromRows}}\left(1, \left(0 : \mathord{\text{Matrix}}\left(b, a, R\right)\right)\right)$.

$$
\mathord{\text{inclMatrix}}\left(R, \mathord{\text{.inl}}\right) = \mathord{\text{fromRows}}\left(1, \left(0 : \mathord{\text{Matrix}}\left(b, a, R\right)\right)\right)
$$

**Lean declaration (line 106)**

```lean
lemma inclMatrix_inl : inclMatrix R .inl = fromRows 1 (0 : Matrix b a R)
```

## `SquareLaw.sum_eq_nextDatum`

> If c, L, L′ satisfy `SquareLaw`, then |GL_a(R)|·Σ_y p(y)L′(y; 1₀) = c·|GL_{n⊕b}(R)|·Σ_x
> p⁺(x)L(1₀, x) for all p, where 1₀ is the standard inclusion matrix in the other block and
> p⁺ = `nextDatum` p.

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 111)**

```lean
lemma SquareLaw.sum_eq_nextDatum {χ c L L'} (h : SquareLaw χ (@swapFirstTwo a b n) c L L') p :
  card (GL a R) * ∑ y, p y * L' (fromRows y (inclMatrix R .inl)) = c * card (GL (n ⊕ b) R) * ∑ x,
  nextDatum p x * L (fromCols (inclMatrix R .inl) x) := by
  rw [← neg_bijective.sum_comp, ← Fintype.expect_const (ι := Matrix n b R) (_ * _), expect]
  simp [sum_eq_sum_fromRows, ite_and, mul_sum, -sum_const]
  congr! 2 with s _ x
  set w := x.fromRows 0
  set σ := swapFirstTwo
  obtain ⟨t, l, r⟩ := h.partners _ _ (partner_block σ χ (Pi.single w 1)),
    (submatrix_mul_equiv _ (w.fromCols 1) id (.refl _) σ.symm ▸ h.left_mul · _),
    ((fromRows 1 (-w)).submatrix_mul_equiv _ σ.symm (.refl _) id ▸ h.right_mul · _)
  simp_all [reindex_equiv (Matrix.reindex σ (.refl _)),
    sum_eq_sum_fromRows (N := a), ↓reindex_equiv (Matrix.reindex (.refl _) σ),
    ← fun m [Fintype m] (f : Matrix m m R → ℂ) ↦ sum_of_injective _ Units.val_injective _ (fun u ↦
    (χ u.det)⁻¹ * f u) (by simp [mt ·.isUnit_iff_isUnit_det.2 ·]) (by tauto), ← mul_sum, -mul_ite]
  erw [congr(L $(?_)).trans (l (.mk'' (fromBlocks 1 s 0 1) _)), congr(L' $(?_)).trans (r 1)] <;>
    simp_all [← ext_iff, w, σ, swapFirstTwo]; grind
```

## `blockInlGL`

> The homomorphism g ↦ diag(g, 1) from GL_b(R) to GL_n(R), the indices matched by e.

**Abbreviation**

define $\mathord{\text{blockInlGL}}$ as $\mathord{\text{reindexGL}}\left(e\right).\mathord{\text{toMonoidHom.comp}}\left(\mathord{\text{blockGL}}\left(\left(R := R\right).\mathord{\text{comp}}, \mathord{\text{.inl}}\,\ldots\right)\right)$.

$$
\mathord{\text{blockInlGL}} = \mathord{\text{reindexGL}}\left(e\right).\mathord{\text{toMonoidHom.comp}}\left(\mathord{\text{blockGL}}\left(\left(R := R\right).\mathord{\text{comp}}, \mathord{\text{.inl}}\,\ldots\right)\right)
$$

**Lean declaration (line 130)**

```lean
abbrev blockInlGL := (reindexGL e).toMonoidHom.comp (blockGL (R := R).comp (.inl ..))
```

## `graphKernel`

> The kernel with δ(x_k, y_k) = χ(det k)/|GL_b(R)| for k in GL_n(R), x_k = `invLastRows`, y_k =
> `firstCols`, and δ = 0 on all other pairs of matrices.

**Definition**

Given parameter $x$, $y$, define $\mathord{\text{graphKernel}}\left(x, y\right)$ as $\mathord{\text{Function.extend}}\left(\mathord{\text{Function.prod}}\left(\mathord{\text{invLastRows}}\left(e\right), \mathord{\text{firstCols}}\left(e\right)\right), \left(\frac{\chi\left(\mathord{\cdot}.1.\mathord{\text{det}}\right)}{\mathord{\text{card}}\left(\mathord{\text{GL}}\left(b, R\right)\right)}\right), 0, \left(x, y\right)\right)$.

$$
\mathord{\text{graphKernel}}\left(x, y\right) = \mathord{\text{Function.extend}}\left(\mathord{\text{Function.prod}}\left(\mathord{\text{invLastRows}}\left(e\right), \mathord{\text{firstCols}}\left(e\right)\right), \left(\frac{\chi\left(\mathord{\cdot}.1.\mathord{\text{det}}\right)}{\mathord{\text{card}}\left(\mathord{\text{GL}}\left(b, R\right)\right)}\right), 0, \left(x, y\right)\right)
$$

**Lean declaration (line 134)**

```lean
def graphKernel x y :=
  Function.extend (Function.prod (invLastRows e) (firstCols e)) (χ ·.1.det / card (GL b R)) 0 (x, y)
```

## `graphKernel_invLastRows_firstCols`

**Lemma**

For any parameter $k$, $\mathord{\text{graphKernel}}\left(\chi, e, \mathord{\text{invLastRows}}\left(e, k\right), \mathord{\text{firstCols}}\left(e, k\right)\right)$ equals $\frac{\chi\left(\mathord{\text{k.1.det}}\right)}{\mathord{\text{card}}\left(\mathord{\text{GL}}\left(b, R\right)\right)}$.

$$
\begin{gathered}
\forall\, k, \\
\mathord{\text{graphKernel}}\left(\chi, e, \mathord{\text{invLastRows}}\left(e, k\right), \mathord{\text{firstCols}}\left(e, k\right)\right) = \frac{\chi\left(\mathord{\text{k.1.det}}\right)}{\mathord{\text{card}}\left(\mathord{\text{GL}}\left(b, R\right)\right)}
\end{gathered}
$$

**Lean declaration (line 137)**

```lean
@[local simp] lemma graphKernel_invLastRows_firstCols k : graphKernel χ e (invLastRows e k)
  (firstCols e k) = χ k.1.det / card (GL b R)
```

## `exists_eq_of_graphKernel_ne_zero`

**Lemma**

For any parameter $x$, $y$, if $\mathord{\text{graphKernel}}\left(\chi, e, x, y\right)$ does not equal $0$, then There exists parameter $k$ such that $\left(\mathord{\text{invLastRows}}\left(e, k\right), \mathord{\text{firstCols}}\left(e, k\right)\right)$ equals $\left(x, y\right)$.

$$
\begin{gathered}
\forall\, x, y, \\
\mathord{\text{graphKernel}}\left(\chi, e, x, y\right) \ne 0\;\Longrightarrow \\
\exists\, k,\quad \left(\mathord{\text{invLastRows}}\left(e, k\right), \mathord{\text{firstCols}}\left(e, k\right)\right) = \left(x, y\right)
\end{gathered}
$$

**Lean declaration (line 142)**

```lean
lemma exists_eq_of_graphKernel_ne_zero x y : graphKernel χ e x y ≠ 0 → ∃ k,
  (invLastRows e k, firstCols e k) = (x, y)
```

## `graphKernel_equivariant`

> Equivariance of the kernel δ = `graphKernel`: δ(x, y) = χ(det g · (det f)⁻¹ · (det q)⁻¹)
> δ(f⁻¹xg, g⁻¹yq) for g in GL_n(R), f in GL_a(R), q in GL_b(R).

**Lemma**

For any parameter of type $\mathord{\text{GL}}\left(n, R\right)$ $g$, parameter of type $\mathord{\text{GL}}\left(a, R\right)$ $f$, parameter of type $\mathord{\text{GL}}\left(b, R\right)$ $q$, parameter $x$, $y$, $\mathord{\text{graphKernel}}\left(\chi, e, x, y\right)$ equals $\frac{\frac{\chi\left(\mathord{\text{g.1.det}}\right)}{\chi\left(\mathord{\text{f.1.det}}\right)}}{\chi\left(\mathord{\text{q.1.det}}\right)} \cdot \mathord{\text{graphKernel}}\left(\chi, e, f^{-1}.1 \cdot x \cdot \mathord{\text{g.1}}, g^{-1}.1 \cdot y \cdot \mathord{\text{q.1}}\right)$.

$$
\begin{gathered}
\forall\, g : \mathord{\text{GL}}\left(n, R\right),\; f : \mathord{\text{GL}}\left(a, R\right),\; q : \mathord{\text{GL}}\left(b, R\right),\; x, y, \\
\mathord{\text{graphKernel}}\left(\chi, e, x, y\right) = \frac{\frac{\chi\left(\mathord{\text{g.1.det}}\right)}{\chi\left(\mathord{\text{f.1.det}}\right)}}{\chi\left(\mathord{\text{q.1.det}}\right)} \cdot \mathord{\text{graphKernel}}\left(\chi, e, f^{-1}.1 \cdot x \cdot \mathord{\text{g.1}}, g^{-1}.1 \cdot y \cdot \mathord{\text{q.1}}\right)
\end{gathered}
$$

**Lean declaration (line 147)**

```lean
lemma graphKernel_equivariant (g : GL n R) (f : GL a R) (q : GL b R) x y : graphKernel χ e x y =
  χ g.1.det / χ f.1.det / χ q.1.det * graphKernel χ e (f⁻¹.1 * x * g.1) (g⁻¹.1 * y * q.1)
```

## `graphKernel_mul_right`

**Lemma**

For any parameter $x$, $y$, parameter of type $\mathord{\text{GL}}\left(b, R\right)$ $g$, $\mathord{\text{graphKernel}}\left(\chi, e, x, y \cdot \mathord{\text{g.1}}\right)$ equals $\chi\left(\mathord{\text{g.1.det}}\right) \cdot \mathord{\text{graphKernel}}\left(\chi, e, x, y\right)$.

$$
\begin{gathered}
\forall\, x, y,\; g : \mathord{\text{GL}}\left(b, R\right), \\
\mathord{\text{graphKernel}}\left(\chi, e, x, y \cdot \mathord{\text{g.1}}\right) = \chi\left(\mathord{\text{g.1.det}}\right) \cdot \mathord{\text{graphKernel}}\left(\chi, e, x, y\right)
\end{gathered}
$$

**Lean declaration (line 155)**

```lean
@[local simp] lemma graphKernel_mul_right x y (g : GL b R) : graphKernel χ e x (y * g.1) =
  χ g.1.det * graphKernel χ e x y
```

## `sum_graphKernel_mul`

> If Ψ(yg) = χ⁻¹(det g)Ψ(y) for all y and all g in GL_b(R), then ∑_y δ(x_k, y)Ψ(y) = χ(det
> k)Ψ(y_k) for every k in GL_n(R), with δ = `graphKernel`.

**Lemma**

For any parameter of type $\mathord{\text{\_}} \to \mathbb{C}$ $\Psi$, parameter $k$, assuming For any parameter $y$, parameter of type $\mathord{\text{GL}}\left(b, R\right)$ $g$, $\Psi\left(y \cdot \mathord{\text{g.1}}\right)$ equals $\chi^{-1}\left(\mathord{\text{g.1.det}}\right) \cdot \Psi\left(y\right)$ (denoted by $h$), $\sum_{y} \mathord{\text{graphKernel}}\left(\chi, e, \mathord{\text{invLastRows}}\left(e, k\right), y\right) \cdot \Psi\left(y\right)$ equals $\chi\left(\mathord{\text{k.1.det}}\right) \cdot \Psi\left(\mathord{\text{firstCols}}\left(e, k\right)\right)$.

$$
\begin{gathered}
\forall\, \Psi : \mathord{\text{\_}} \to \mathbb{C},\; h : \forall\, y,\;g : \mathord{\text{GL}}\left(b, R\right),\quad \Psi\left(y \cdot \mathord{\text{g.1}}\right) = \chi^{-1}\left(\mathord{\text{g.1.det}}\right) \cdot \Psi\left(y\right),\; k, \\
\sum_{y} \mathord{\text{graphKernel}}\left(\chi, e, \mathord{\text{invLastRows}}\left(e, k\right), y\right) \cdot \Psi\left(y\right) = \chi\left(\mathord{\text{k.1.det}}\right) \cdot \Psi\left(\mathord{\text{firstCols}}\left(e, k\right)\right)
\end{gathered}
$$

**Lean declaration (line 160)**

```lean
lemma sum_graphKernel_mul (Ψ : _ → ℂ) (h : ∀ y (g : GL b R), Ψ (y * g.1) = χ⁻¹ g.1.det * Ψ y) k :
    ∑ y, graphKernel χ e (invLastRows e k) y * Ψ y = χ k.1.det * Ψ (firstCols e k)
```

## `exists_partner_kernel`

> For finite R with `IsValuationPair`, δ = `graphKernel`: for some d, nonzero d(y)δ(x,y) are
> roots of unity passing left inverses from blocks of y to opposite blocks of x; d(yk)δ(x,y)
> averages to δ; `SquareLaw` gives L'(y) = c∑δ(x,y)L(x) when y has a left invertible block.

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 171)**

```lean
lemma exists_partner_kernel (e : b ⊕ a ≃ N ⊕ n) (val : @IsValuationPair R _ ⊤) : ∃ d : _ → ℂ,
  (∀ x y, (d y * graphKernel χ e x y ≠ 0 → IsOfFinOrder (d y * graphKernel χ e x y) ∧ (HasLeftInv
  y.toRows₁ → HasLeftInv x.toCols₂) ∧ (HasLeftInv y.toRows₂ → HasLeftInv x.toCols₁)) ∧ 𝔼 k : GL b R,
  d (y * k.1) * graphKernel χ e x y = graphKernel χ e x y) ∧ ∀ c L L', SquareLaw χ e c L L' → ∀ y,
  HasLeftInv y.toRows₁ ∨ HasLeftInv y.toRows₂ → L' y = c * ∑ x, graphKernel χ e x y * L x := by
  use fun y ↦ ite (y = (@Set.range_nonempty _ (GL b R) _ (y * ·.1)).some) (card (GL b R)) 0,
    fun x y ↦ ?_, fun c L L' h y i ↦ ?_
  · generalize_proofs o
    have F (k : GL b R) := by simpa [comp_def] using (mul_left_surjective k).range_comp (y * ·.1)
    obtain ⟨⟨l, p⟩, h | ⟨k, ⟨⟩⟩⟩ := o.some_mem,
      or_not.imp_right (exists_eq_of_graphKernel_ne_zero χ e x y)
    · simp [h]
    have Y s h : HasLeftInv _ := ⟨_, (submatrix_id_mul_right ..).trans (nonsing_inv_mul _
      (.of_mul_eq_one _ (det_fromRows_invLastRows e k s ▸ congr(Matrix.det $h).trans det_one)))⟩
    refine ⟨fun _ ↦ ⟨cast ?_ (χ.1.isOfFinOrder k.det.isUnit.isOfFinOrder),
      fun ⟨L, h⟩ ↦ (Y (L.fromCols 0) ?_).imp' toBlocks₂₂ ?_, fun ⟨L, h⟩ ↦ (Y
      (fromCols 0 L) ?_).imp' toBlocks₁₂ ?_⟩, by simp [← p, F, (mul_right_injective_of_inv _ _
      (invFirstRows_mul_firstCols ..)).eq_iff]⟩ <;> simp_all [← ext_iff, toBlocks₁₂, toBlocks₂₂]
  obtain ⟨j, -, rfl⟩ := (val.exists_firstCols_iff (y := y) e).2 (by refine ⟨?_, i.elim (.imp'
                 (·.fromCols 0) ?_) (.imp' (fromCols 0) ?_)⟩ <;> simp [IsIntMatrix, ← ext_iff])
  have := (fun Ψ ↦ h.partners (graphKernel χ e · ⬝ᵥ Ψ) Ψ) (graphKernel χ⁻¹ e (invLastRows e j))
    ⟨?_, ?_, ?_⟩ <;> simp_all [↓sum_graphKernel_mul, h.right_mul, mul_left_comm c, ← mul_sum,
    mul_comm (graphKernel χ ..)] <;> grind [exists_eq_of_graphKernel_ne_zero]
```

## `SquareLaw.sum_fourier_eq_nextDatum`

> For ψ, χ primitive, some γ with |γ|²|R|^{t(t+2n)} = 1 (n = #N, t = #T) has Σ_y 𝓕(p̄)(y)L′(y;
> 1₀) = γc·Σ_x 𝓕(conj p⁺)(x)L(1₀, x) for all p and c, L, L′ satisfying `SquareLaw`; 1₀ is
> the standard inclusion, p⁺ = `nextDatum` p.

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 202)**

```lean
lemma SquareLaw.sum_fourier_eq_nextDatum {R} [CommRing R] [Fintype R] N T [Fintype N] [Fintype T]
  {χ ψ} (hψ : AddChar.IsPrimitive ψ) (hχ : IsPrimitiveMulChar χ) : ∃ γ, ‖γ‖ ^ 2 * card R ^ (card T *
  (card T + card N * 2)) = 1 ∧ ∀ {c L L'} p, SquareLaw χ (@swapFirstTwo (N ⊕ T) T N) c L L' → ∑ y,
  matrixFourier ψ (star p) y * L' (fromRows y (inclMatrix R .inl)) = γ * c * ∑ x, matrixFourier ψ
  (star (nextDatum p)) x * L (fromCols (inclMatrix R .inl) x) := ⟨star _ / card (Matrix (T ⊕ N) T
  R), by simpa [card_congr of.symm, field] using
  congr(‖$((matrix_gauss_sum (a := T) hψ hχ _ (by simp)).2)‖), @fun c L _ p h ↦ by
  rcases h.sum_eq_nextDatum (matrixFourier ψ (star p)), fun x y ↦
    (matrix_gauss_sum hψ hχ (L ∘ fromCols (inclMatrix R .inl) ∘ fromBlocks x
    y 0) fun g d ↦ by convert! h.left_mul (blockGL (1, g)) _ <;> simp [inclMatrix_inl]).2.symm
  conv_rhs =>
    enter [2, 2, x]
    rw [← x.fromBlocks_toBlocks, matrixFourier, sum_eq_sum_fromRows]
    simp [apply_ite, sum_eq_sum_fromCols, ← mul_assoc, ψ.map_add_eq_mul, ← sum_mul, ← mul_sum]
    erw [sum_addChar_trace_mul hψ, mul_right_comm, ← neg_bijective.sum_comp]
  simp_all [matrixFourier, mul_left_comm c, sum_eq_sum_fromRows (a := _ ⊕ _),
    sum_eq_sum_fromCols (N := _ ⊕ _), div_eq_inv_mul,
   ← mul_sum, ← eq_div_iff, card_congr of.symm, mul_comm (∑ _, starRingEnd _ (p _) * _)]
  simp [sum_mul]⟩
```

## Lean context

```lean
noncomputable section

open Matrix MeasureTheory Space G MatMul Finset BigOperators Equiv Fintype Function MulChar
  IsPartner

section

variable {E} [Field E] [CMType E] {n a} [Fintype n] [Fintype a] {s t}
  (W W₁ : Space E n s) (V V₁ : Space E a t)

attribute [mk_iff] IsForm Space.IsAutomorphic

variable {R : Type} [CommRing R] [Fintype R] {a b N n : Type} [Fintype a] [Fintype b] [Fintype N]
  [Fintype n] (χ : MulChar R ℂ) (e : b ⊕ a ≃ n)

omit [CommRing R] in

omit [CommRing R] in

omit [Fintype R] in

attribute [local simp] inv_mul_eq_iff_eq_mul_of_invertible Matrix.mul_apply
  mul_inv_eq_iff_eq_mul_of_invertible apply_eq_zero_iff inv_apply_eq_inv' NNRat.smul_def
  Units.val_inj div_eq_inv_mul dotProduct inclMatrix mem_intGL mul_assoc neg_eq_iff_eq_neg nextDatum
  sum_eq_sum_fromCols

omit [Fintype R] [Fintype a] [Fintype b] in

omit [Fintype a] in

end

attribute [local simp] nextDatum trace ite_and mul_assoc pow_add pow_mul
```
