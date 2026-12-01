# Mathematical notes on `BigCell.lean`

Source file `src/Lib/DiscreteSeries/Bruhat/BigCell.lean`

Declarations identified: 81.
Declarations shown in the original Lean: 40.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of measure and integration (textbook or folklore).
> 
> Part of: Isotropic flags in unitary groups: Heisenberg radicals, big Bruhat cell, Haar measure
> (known result; see Lib.DiscreteSeries.Bruhat.ComplexPlace).
> 
> This file: Product integrals, measurability, and L² bounds of integral operators multiply over
> products. The unipotent character written as a trace against a matrix. Heisenberg floors, their
> measures, quadric charts and convolution towers over an abstract place. Open Bruhat cell of a
> unitary group: existence from nonzero minors, and uniqueness.

## `lintegral_pi_prod`

> Tonelli's theorem for finite products: for σ-finite measures μ_i on nonempty spaces and
> measurable [0, ∞]-valued functions f_i, the integral of x ↦ ∏ f_i(x_i) against the product
> measure is the product of the integrals of the f_i.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 24)**

```lean
lemma lintegral_pi_prod {ι} [Fintype ι] {X : ι → _} [∀ i, MeasurableSpace (X i)] [∀ i, Nonempty
    (X i)] μ [∀ i, SigmaFinite (μ i)] {f : ∀ i, X i → _} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := (lintegral_eq_lmarginal_univ
  ofNonempty).trans (Finset.univ.induction (by simp) (by simp +contextual (disch := first
  | fun_prop | grind) [↓lmarginal_insert', lmarginal, lintegral_mul_const]))
```

## `enorm_toReal_smul_le`

**Lemma**

For any parameter $x$, parameter of type $V$ $v$, $\left\lVert \mathord{\text{x.toReal}} \cdot v \right\rVert\left(\mathord{\text{ₑ}}\right)$ is less than or equal to $x \cdot \left\lVert v \right\rVert\left(\mathord{\text{ₑ}}\right)$.

$$
\begin{gathered}
\forall\, x,\; v : V, \\
\left\lVert \mathord{\text{x.toReal}} \cdot v \right\rVert\left(\mathord{\text{ₑ}}\right) \le x \cdot \left\lVert v \right\rVert\left(\mathord{\text{ₑ}}\right)
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma enorm_toReal_smul_le x (v : V) : ‖x.toReal • v‖ₑ ≤ x * ‖v‖ₑ
```

## `integrable_toReal_smul`

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 33)**

```lean
lemma integrable_toReal_smul {φ} {F : _ → V} : Measurable φ → AEStronglyMeasurable F μ →
    ∫⁻ y, φ y * ‖F y‖ₑ ∂μ < ⊤ → Integrable (fun y ↦ (φ y).toReal • F y) μ := (⟨·.ennreal_toReal
  |>.aestronglyMeasurable.smul ·, by grw [HasFiniteIntegral, enorm_toReal_smul_le, ·]⟩)
```

## `measurable_integral`

This declaration is shown in the original Lean. Unsupported symbol ↿.

**Lean declaration (line 37)**

```lean
@[fun_prop] lemma measurable_integral [SFinite μ] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] {f : X → Y → V} : Measurable ↿f → Measurable (∫ y, f · y ∂μ) :=
    (·.stronglyMeasurable.integral_prod_right.measurable)
```

## `IsL2Contraction`

> The L² bound ∫ ∑ᵢ |∫ φ(y) kᵢ(x, y) dμ(y)|² dm(x) ≤ ∫ |φ|² dn holds for every bounded
> measurable φ : Y → ℂ.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 43)**

```lean
def IsL2Contraction [Fintype I] m (μ n : Measure Y) (k : I → X → Y → ℂ) := ∀ φ C, Measurable φ →
  (∀ y, ‖φ y‖ ≤ C) → ∫⁻ x, ∑ i, ‖∫ y, φ y * k i x y ∂μ‖ₑ ^ 2 ∂m ≤ ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂n
```

## `IsL2Contraction.pi`

> L² bounds of integral operators multiply: if finitely many measurable kernels k_v,
> integrable in y, satisfy `IsL2Contraction` for σ-finite measures, so do the product kernels ∏_v
> k_v(x_v, y_v) for the product measures.

This declaration is shown in the original Lean. Unsupported symbol ↿.

**Lean declaration (line 49)**

```lean
lemma IsL2Contraction.pi {ι : Type} [Fintype ι] {I : ι → _} [∀ v, Fintype (I v)] {m μ n} [∀ v,
  SigmaFinite (m v)] [∀ v, SigmaFinite (μ v)] [∀ v, SigmaFinite (n v)] {k : ∀ _ _, X → Y → _} (hk :
  ∀ v i, Measurable ↿(k v i)) (hi : ∀ v i x, Integrable (k v i x) (μ v)) (h : ∀ v,
  IsL2Contraction (m v) (μ v) (n v) (k v)) :
  IsL2Contraction (.pi m) (.pi μ) (.pi n) fun (i : ∀ v, I v) x y ↦ ∏ v, k v (i v) (x v) (y v) := by
  have ⟨e⟩ := Finite.of_fintype ι
  induction' ‹ℕ› with _ ih generalizing ι <;> repeat intro
  have := e.isEmpty; simp [pi_of_empty _, prod_empty]
  simp_rw [← pi_map_piCongrLeft e.symm, ← (measurePreserving_piFinSuccAbove _ 0).symm.2,
    lintegral_map_equiv, integral_map_equiv]
  refine' (fun φ C _ hC ↦ _ : IsL2Contraction ..) _ ‹_› ..
  simp (disch := exact (((hi ..).mul_prod (.fintype_prod (by tauto))).bdd_mul (by fun_prop)
    (.of_forall hC))) [← ((consEquiv _).trans (e.symm.piCongrLeft I)).sum_comp, ← e.symm.prod_comp,
    integral_prod_symm, prod_univ_succ, sum_prod_type, MeasurableEquiv.piCongrLeft]
  grw [lintegral_prod_le, lintegral_prod_symm, ← h _ _ C, (lintegral_finsetSum ..).le,
    lintegral_lintegral_swap (Measurable.aemeasurable _), ← (lintegral_finsetSum ..).ge,
    ← ih _ _ (by tauto) 1 _ _ _ fun _ ↦ norm_integral_le_of_norm_le
    ((hi ..).norm.const_mul _) (.of_forall (by grw [norm_mul, hC ⟨·, _⟩]))]
  repeat first | fun_prop | grind [integral_mul_const]
```

## `padTuple`

> The sequence indexed by ℕ that is the tuple c at indices below n, t at index n, and 1 at
> indices above n.

**Definition**

Given parameter $C$, $n$, an instance of $\mathord{\text{One}}\left(C\right)$ is available, parameter of type $\mathord{\text{Fin}}\left(n\right) \to C$ $c$, parameter $t$, $a$, define $\mathord{\text{padTuple}}\left(C, n, c, t, a\right)$ as $\mathord{\text{dite}}\left(\mathord{\text{\_}}, \left(c\left(\left\langle a, \mathord{\cdot} \right\rangle\right)\right), \mathord{\text{\_}} \mapsto \mathord{\text{ite}}\left(a = n, t, 1\right)\right)$.

$$
\mathord{\text{padTuple}}\left(C, n, c, t, a\right) = \mathord{\text{dite}}\left(\mathord{\text{\_}}, \left(c\left(\left\langle a, \mathord{\cdot} \right\rangle\right)\right), \mathord{\text{\_}} \mapsto \mathord{\text{ite}}\left(a = n, t, 1\right)\right)
$$

**Lean declaration (line 71)**

```lean
def padTuple {C n} [One C] (c : Fin n → C) t a := dite _ (c ⟨a, ·⟩) fun _ ↦ ite (a = n) t 1
```

## `unitOrOne`

> The element c as a unit if it is invertible, and the unit 1 otherwise.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 74)**

```lean
def unitOrOne (c : A) := if h : IsUnit c then h.unit else 1
```

## `unitOrOne_val`

**Lemma**

$\mathord{\text{unitOrOne}}\left(\uparrow c\right)$ equals $c$.

$$
\mathord{\text{unitOrOne}}\left(\uparrow c\right) = c
$$

**Lean declaration (line 76)**

```lean
@[simp] lemma unitOrOne_val : unitOrOne ↑c = c
```

## `continuousAt_unitOrOne`

**Lemma**

assuming an instance of $\mathord{\text{TopologicalSpace}}\left(A\right)$ is available and an instance of $\mathord{\text{IsOpenUnits}}\left(A\right)$ is available, $\mathord{\text{ContinuousAt}}\left(\mathord{\text{unitOrOne}}, \mathord{\text{c.1}}\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{TopologicalSpace}}\left(A\right)\right],\; \left[h : \mathord{\text{IsOpenUnits}}\left(A\right)\right], \\
\mathord{\text{ContinuousAt}}\left(\mathord{\text{unitOrOne}}, \mathord{\text{c.1}}\right)
\end{gathered}
$$

**Lean declaration (line 78)**

```lean
lemma continuousAt_unitOrOne [TopologicalSpace A] [h : IsOpenUnits A] :
  ContinuousAt unitOrOne c.1
```

## `besselCharMatrix`

> The chain matrix C of T: the matrix for which tr(Cu) = σ(u) + conj σ(u⁻¹) on isometries u,
> where σ(u) = ∑ u_{j,j+1} on the frame.

**Definition**

define $\mathord{\text{besselCharMatrix}}$ as $\mathord{\text{of}}\left(y, x \mapsto \sum_{a} \left(\mathord{\text{ite}}\left(\mathord{\text{.inl}}\left(a\right) = x, \mathord{\text{ite}}\left(\mathord{\text{𝔰.besselFrame}}\left(\mathord{\text{a.succ}}\right) = y, 1, 0\right), 0\right) + \mathord{\text{ite}}\left(\mathord{\text{eStar}}\left(a\right) = y, \mathord{\text{T.splitGram}}\left(\mathord{\text{𝔰.besselFrame}}\left(\mathord{\text{a.succ}}\right), x\right), 0\right)\right)\right)$.

$$
\mathord{\text{besselCharMatrix}} = \mathord{\text{of}}\left(y, x \mapsto \sum_{a} \left(\mathord{\text{ite}}\left(\mathord{\text{.inl}}\left(a\right) = x, \mathord{\text{ite}}\left(\mathord{\text{𝔰.besselFrame}}\left(\mathord{\text{a.succ}}\right) = y, 1, 0\right), 0\right) + \mathord{\text{ite}}\left(\mathord{\text{eStar}}\left(a\right) = y, \mathord{\text{T.splitGram}}\left(\mathord{\text{𝔰.besselFrame}}\left(\mathord{\text{a.succ}}\right), x\right), 0\right)\right)\right)
$$

**Lean declaration (line 88)**

```lean
def besselCharMatrix := of fun y x ↦ ∑ a, (ite (.inl a = x) (ite (𝔰.besselFrame a.succ = y) 1 0) 0 +
  ite (eStar a = y) (T.splitGram (𝔰.besselFrame a.succ) x) 0)
```

## `trace_besselCharMatrix_mul`

**Lemma**

$\left(\mathord{\text{besselCharMatrix}}\left(T\right) \cdot \mathord{\text{u.1.1}}\right).\mathord{\text{trace}}$ equals $\mathord{\text{simpleRootSum}}\left(u\right) + \mathord{\text{star}}\left(\mathord{\text{simpleRootSum}}\left(u^{-1}\right)\right)$.

$$
\left(\mathord{\text{besselCharMatrix}}\left(T\right) \cdot \mathord{\text{u.1.1}}\right).\mathord{\text{trace}} = \mathord{\text{simpleRootSum}}\left(u\right) + \mathord{\text{star}}\left(\mathord{\text{simpleRootSum}}\left(u^{-1}\right)\right)
$$

**Lean declaration (line 93)**

```lean
lemma trace_besselCharMatrix_mul : (besselCharMatrix T * u.1.1).trace =
  simpleRootSum u + star (simpleRootSum u⁻¹)
```

## `simpleRootSum_inv`

**Lemma**

if $u$ belongs to $\mathord{\text{besselS}}$, then $\mathord{\text{simpleRootSum}}\left(u^{-1}\right)$ equals $-\mathord{\text{simpleRootSum}}\left(u\right)$.

$$
\begin{gathered}
u \in \mathord{\text{besselS}}\;\Longrightarrow \\
\mathord{\text{simpleRootSum}}\left(u^{-1}\right) = -\mathord{\text{simpleRootSum}}\left(u\right)
\end{gathered}
$$

**Lean declaration (line 99)**

```lean
lemma simpleRootSum_inv : u ∈ besselS → simpleRootSum u⁻¹ = -simpleRootSum u
```

## `TraceOne.heisenbergElem`

> The isometry ν(v, β) of floor a: the Eichler transformation with e*_{a+1} ↦ e*_{a+1} + v +
> (β − τh(v,v))e_{a+1}, for β skew and v projected to V_{a+1}.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 123)**

```lean
def TraceOne.heisenbergElem := let v := inclMatrix A (↑) *ᵥ p.1; U.of H.2
    (eichlerMap T.splitGram (Pi.single (inl a) 1) (-v) (τ * star v ⬝ᵥ T.splitGram *ᵥ v - p.2))
    (by apply (exists_unitary_eq_eichlerMap ..).elim fun e ↦ (· ▸ e.2) <;> simp [v]; grind)
```

## `heisenbergElem_mulVec`

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 127)**

```lean
@[local simp ↓] lemma heisenbergElem_mulVec w : let v := inclMatrix A (↑) *ᵥ p.1; heisenbergElem
    (T := T) a p *ᵥ w = w + w (eStar a) • v + ((p.2 - τ * star v ⬝ᵥ T.splitGram *ᵥ v) * w
    (eStar a) - star v ⬝ᵥ T.splitGram *ᵥ w) • Pi.single (inl
    a) 1 := by simp [heisenbergElem, eichlerMap_mulVec, -eichlerMap]; module
```

## `heisenbergElem_mem_floorUnipotent`

> Every Heisenberg element ν(v, β) of floor a < ϱ lies in the group 𝒩_a = H_a ∩ 𝒩_{<a+1}.

**Lemma**

$\mathord{\text{heisenbergElem}}\left(\left(T := T\right), a, p\right)$ belongs to $\mathord{\text{floorUnipotent}}\left(a\right)$.

$$
\mathord{\text{heisenbergElem}}\left(\left(T := T\right), a, p\right) \in \mathord{\text{floorUnipotent}}\left(a\right)
$$

**Lean declaration (line 133)**

```lean
lemma heisenbergElem_mem_floorUnipotent : heisenbergElem (T := T) a p ∈ floorUnipotent a
```

## `mul_heisenbergElem`

**Lemma**

assuming $s$ belongs to $\mathord{\text{GT}}\left(a + 1\right)$ (denoted by $h$), $s \cdot \mathord{\text{heisenbergElem}}\left(a, p\right)$ equals $\mathord{\text{heisenbergElem}}\left(a, \left(\mathord{\text{s.1.1.toSquareBlockProp}}\left(\mathord{\text{\_}}\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{p.1}}\right), \mathord{\text{p.2}}\right)\right) \cdot s$.

$$
\begin{gathered}
\forall\, h : s \in \mathord{\text{GT}}\left(a + 1\right), \\
s \cdot \mathord{\text{heisenbergElem}}\left(a, p\right) = \mathord{\text{heisenbergElem}}\left(a, \left(\mathord{\text{s.1.1.toSquareBlockProp}}\left(\mathord{\text{\_}}\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{p.1}}\right), \mathord{\text{p.2}}\right)\right) \cdot s
\end{gathered}
$$

**Lean declaration (line 138)**

```lean
lemma mul_heisenbergElem (h : s ∈ GT (a + 1)) : s * heisenbergElem a p =
  heisenbergElem a (s.1.1.toSquareBlockProp _ *ᵥ p.1, p.2) * s
```

## `heisenbergElem_mul`

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 144)**

```lean
lemma heisenbergElem_mul : (heisenbergElem a p * heisenbergElem a q : T.G) =
  heisenbergElem a (p.1 + q.1, p.2 + q.2 + skewPart (τ * star (inclMatrix A (↑) *ᵥ q.1) ⬝ᵥ
  T.splitGram *ᵥ inclMatrix A (↑) *ᵥ p.1)) := by ext : 2; simp [funext_iff]; grind
```

## `exists_col_eq_heisenbergElem`

> Let g lie in H_a and x be e_{a+1} or e*_{a+1}. If c·gx has coordinate 1 at e*_{a+1}, then
> c·gx = ν(v, β)e*_{a+1} for some Heisenberg element ν(v, β) of floor a.

**Lemma**

For any parameter $i$, $c$, assuming $g$ belongs to $\mathord{\text{GT}}\left(a\right)$ (denoted by $h$) and $\mathord{\text{floorOf}}\left(i\right)$ equals $a$ (denoted by $k$) and $\mathord{\text{g.1}}\left(\mathord{\text{eStar}}\left(a\right), i\right) \cdot c$ equals $1$ (denoted by $e$), There exists parameter $p$ such that $g \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{Pi.single}}, i, c\right)$ equals $\mathord{\text{heisenbergElem}}\left(\left(T := T\right), a, p\right).1.1 \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{Pi.single}}, \mathord{\text{eStar}}\left(a\right), 1\right)$.

$$
\begin{gathered}
\forall\, i, c,\; h : g \in \mathord{\text{GT}}\left(a\right),\; k : \mathord{\text{floorOf}}\left(i\right) = a,\; e : \mathord{\text{g.1}}\left(\mathord{\text{eStar}}\left(a\right), i\right) \cdot c = 1, \\
\exists\, p,\quad g \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{Pi.single}}, i, c\right) = \mathord{\text{heisenbergElem}}\left(\left(T := T\right), a, p\right).1.1 \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{Pi.single}}, \mathord{\text{eStar}}\left(a\right), 1\right)
\end{gathered}
$$

**Lean declaration (line 150)**

```lean
lemma exists_col_eq_heisenbergElem i c (h : g ∈ GT a) (k : floorOf i = a) (e : g.1 (eStar a) i * c =
  1) : ∃ p, g *ᵥ Pi.single i c = (heisenbergElem (T := T) a p).1.1 *ᵥ Pi.single (eStar a) 1
```

## `exists_heisenbergElem_mem_floorGroup`

> For a < ϱ and g in Q_{a+1} ∩ H_a, there is a Heisenberg element ν(v, β) of floor a such that
> g⁻¹ν(v, β) lies in H_{a+1}.

**Lemma**

assuming $g$ belongs to $\mathord{\text{unitriGroup}}\left(a + 1\right) \sqcap \mathord{\text{GT}}\left(a\right)$ (denoted by $h$), There exists parameter $p$ such that $g^{-1} \cdot \mathord{\text{heisenbergElem}}\left(a, p\right)$ belongs to $\mathord{\text{GT}}\left(a + 1\right)$.

$$
\begin{gathered}
\forall\, h : g \in \mathord{\text{unitriGroup}}\left(a + 1\right) \sqcap \mathord{\text{GT}}\left(a\right), \\
\exists\, p,\quad g^{-1} \cdot \mathord{\text{heisenbergElem}}\left(a, p\right) \in \mathord{\text{GT}}\left(a + 1\right)
\end{gathered}
$$

**Lean declaration (line 161)**

```lean
lemma exists_heisenbergElem_mem_floorGroup (h : g ∈ unitriGroup (a + 1) ⊓ GT a) : ∃ p,
  g⁻¹ * heisenbergElem a p ∈ GT (a + 1)
```

## `exists_floorGroup_mul_floorUnipotent`

**Lemma**

assuming $s$ belongs to $\mathord{\text{unitriGroup}}\left(l + 1\right) \sqcap \mathord{\text{GT}}\left(l\right)$ (denoted by $h$), There exists parameter $g$ such that $g$ belongs to $\mathord{\text{GT}}\left(l + 1\right)$ and (There exists parameter $\nu$ such that $\nu$ belongs to $\mathord{\text{floorUnipotent}}\left(l\right)$ and $s$ equals $g \cdot \nu$).

$$
\begin{gathered}
\forall\, h : s \in \mathord{\text{unitriGroup}}\left(l + 1\right) \sqcap \mathord{\text{GT}}\left(l\right), \\
\exists\, g,\quad g \in \mathord{\text{GT}}\left(l + 1\right) \land \left(\exists\, \nu,\quad \nu \in \mathord{\text{floorUnipotent}}\left(l\right) \land s = g \cdot \nu\right)
\end{gathered}
$$

**Lean declaration (line 169)**

```lean
lemma exists_floorGroup_mul_floorUnipotent (h : s ∈ unitriGroup (l + 1) ⊓ GT l) : ∃ g ∈ GT (l + 1),
  ∃ ν ∈ floorUnipotent l, s = g * ν
```

## `exists_floorGroup_mul_unipotentBelow`

**Lemma**

For any parameter $j$, if $s$ belongs to $\mathord{\text{unitriGroup}}\left(j\right)$, then There exists parameter $\gamma$ such that $\gamma$ belongs to $\mathord{\text{GT}}\left(j\right)$ and (There exists parameter $\nu$ such that $\nu$ belongs to $\mathord{\text{unipotentBelow}}\left(j\right)$ and $s$ equals $\gamma \cdot \nu$).

$$
\begin{gathered}
\forall\, j, \\
s \in \mathord{\text{unitriGroup}}\left(j\right)\;\Longrightarrow \\
\exists\, \gamma,\quad \gamma \in \mathord{\text{GT}}\left(j\right) \land \left(\exists\, \nu,\quad \nu \in \mathord{\text{unipotentBelow}}\left(j\right) \land s = \gamma \cdot \nu\right)
\end{gathered}
$$

**Lean declaration (line 174)**

```lean
lemma exists_floorGroup_mul_unipotentBelow {j} : s ∈ unitriGroup j → ∃ γ ∈ GT j,
  ∃ ν ∈ unipotentBelow j, s = γ * ν
```

## `mem_besselS`

> 𝖲 = 𝖴𝖧: when the Gram matrix of the whole space is hermitian and invertible, s lies in the
> Bessel subgroup 𝖲 if and only if s = uh with u in 𝖴 and h in 𝖧, the subgroup fixing all e_j,
> e*_j and z.

**Lemma**

$s$ belongs to $\mathord{\text{besselS}}$ if and only if (There exists parameter $u$ such that $u$ belongs to $\mathord{\text{besselU}}$ and (There exists parameter $h$ such that $h$ belongs to $\mathord{\text{besselH}}$ and $s$ equals $u \cdot h$)).

$$
s \in \mathord{\text{besselS}} \iff \left(\exists\, u,\quad u \in \mathord{\text{besselU}} \land \left(\exists\, h,\quad h \in \mathord{\text{besselH}} \land s = u \cdot h\right)\right)
$$

**Lean declaration (line 184)**

```lean
lemma mem_besselS : s ∈ besselS ↔ ∃ u ∈ besselU, ∃ h ∈ besselH, s = u * h
```

## `besselS_le_normalizer_besselU0`

> If the Gram matrix of the whole space is hermitian and invertible, the Bessel subgroup 𝖲 of
> the unitary group normalises the subgroup 𝖴⁰ of elements of 𝖴 fixing the frame.

**Lemma**

$\mathord{\text{T.besselS}}$ is less than or equal to $\mathord{\text{.normalizer}}\left(\mathord{\text{T.besselU0}}\right)$.

$$
\mathord{\text{T.besselS}} \le \mathord{\text{.normalizer}}\left(\mathord{\text{T.besselU0}}\right)
$$

**Lean declaration (line 191)**

```lean
lemma besselS_le_normalizer_besselU0 : T.besselS ≤ .normalizer T.besselU0
```

## `unipotentBelow_induction`

> Induction on the groups 𝒩_{<j}, for a hermitian invertible Gram matrix: if C 0 1 holds, and
> C j ν implies C (j+1) (γν) for all γ in 𝒩_j, then C j s holds for every s in 𝒩_{<j}.

**Lemma**

For any parameter of type $\mathbb{N} \to \mathord{\text{T.G}} \to \mathord{\text{Prop}}$ $C$, parameter of type $C\left(0, 1\right)$ $o$, parameter of type $\forall\, j,\quad \forall\, \gamma,\quad \gamma \in \mathord{\text{floorUnipotent}}\left(j\right) \Longrightarrow \left(\forall\, \nu,\quad C\left(j, \nu\right) \Longrightarrow C\left(j + 1, \gamma \cdot \nu\right)\right)$ $h$, parameter $j$, For any parameter $s$, if $s$ belongs to $\mathord{\text{unipotentBelow}}\left(j\right)$, then $C\left(j, s\right)$ holds.

$$
\begin{gathered}
\forall\, C : \mathbb{N} \to \mathord{\text{T.G}} \to \mathord{\text{Prop}},\; o : C\left(0, 1\right),\; h : \forall\, j,\quad \forall\, \gamma,\quad \gamma \in \mathord{\text{floorUnipotent}}\left(j\right) \Longrightarrow \left(\forall\, \nu,\quad C\left(j, \nu\right) \Longrightarrow C\left(j + 1, \gamma \cdot \nu\right)\right),\; j, \\
\forall\, s, \\
s \in \mathord{\text{unipotentBelow}}\left(j\right)\;\Longrightarrow \\
C\left(j, s\right)
\end{gathered}
$$

**Lean declaration (line 199)**

```lean
lemma unipotentBelow_induction {C : ℕ → T.G → Prop} (o : C 0 1) (h : ∀ j, ∀ γ ∈ floorUnipotent j,
  ∀ ν, C j ν → C (j + 1) (γ * ν)) j : ∀ s ∈ unipotentBelow j, C j s
```

## `exists_eq_heisenbergElem_of_mem`

> For a < ϱ, every element of 𝒩_a is a Heisenberg element ν(v, β) of floor a.

**Lemma**

assuming $g$ belongs to $\mathord{\text{floorUnipotent}}\left(a\right)$ (denoted by $h$), There exists parameter $p$ such that $g$ equals $\mathord{\text{heisenbergElem}}\left(a, p\right)$.

$$
\begin{gathered}
\forall\, h : g \in \mathord{\text{floorUnipotent}}\left(a\right), \\
\exists\, p,\quad g = \mathord{\text{heisenbergElem}}\left(a, p\right)
\end{gathered}
$$

**Lean declaration (line 206)**

```lean
lemma exists_eq_heisenbergElem_of_mem (h : g ∈ floorUnipotent a) : ∃ p, g = heisenbergElem a p
```

## `heisenbergElem_inv`

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 211)**

```lean
lemma heisenbergElem_inv : (heisenbergElem (T := T) a p)⁻¹ = heisenbergElem a (-p.1,
  skewPart (τ * star (inclMatrix A (↑) *ᵥ p.1) ⬝ᵥ T.splitGram *ᵥ inclMatrix A (↑) *ᵥ p.1) - p.2) :=
  inv_eq_of_mul_eq_one_right (by ext; simp [↓heisenbergElem_mul, heisenbergElem])
```

## `simpleRootSum_conj_heisenbergElem`

> For s in H_{a+1} and v in V_{a+1}, the sum of the entries just above the diagonal of the
> frame block of sν(v, β)s⁻¹ equals −h(v, s⁻¹f_{a+2}).

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 217)**

```lean
lemma simpleRootSum_conj_heisenbergElem (k : s ∈ GT (a + 1)) : simpleRootSum (s * heisenbergElem a
  p * s⁻¹) = -(star (inclMatrix A (↑) *ᵥ p.1) ⬝ᵥ T.splitGram *ᵥ orbitPoint a.succ s) := by
  rw [← form_mulVec_mulVec s, mul_heisenbergElem k, mul_inv_cancel_right,
    ← inclMatrix_mulVec_floor_block a.2 k, orbitPoint_eq_iff.1 rfl, simpleRootSum, sum_eq_single a
    (floorUnipotent_superdiag_eq_zero · (heisenbergElem_mem_floorUnipotent ..) ∘ by lia)]
  simp [heisenbergElem, ↓dotProduct_mulVec, neg_vecMul]; grind [floorOf, floorOf_besselFrame]
```

## `floorVolume`

> The Haar measure of V_l, as a measure on V: the image of the volume on the coordinates of
> floor at least l under the inclusion.

**Abbreviation**

Given natural number $l$, define $\mathord{\text{floorVolume}}\left(l\right)$ as $\mathord{\text{map}}\left(\left(\mathord{\text{inclMatrix}}\left(A, \left(\mathord{@}\mathord{\text{Subtype.val}}\left(\mathord{\text{\_}}, \left(l \le \mathord{\text{floorOf}}\left(\mathord{\cdot}\right)\right)\right)\right)\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right), \mathord{\text{volume}}\right)$ with values of type $\mathord{\text{Measure}}\left(\mathord{\text{𝔰.BesselIndex}} \to A\right)$.

$$
\mathord{\text{floorVolume}}\left(l\right) = \mathord{\text{map}}\left(\left(\mathord{\text{inclMatrix}}\left(A, \left(\mathord{@}\mathord{\text{Subtype.val}}\left(\mathord{\text{\_}}, \left(l \le \mathord{\text{floorOf}}\left(\mathord{\cdot}\right)\right)\right)\right)\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right), \mathord{\text{volume}}\right)
$$

**Lean declaration (line 231)**

```lean
abbrev floorVolume (l : ℕ) : Measure (𝔰.BesselIndex → A) :=
  map (inclMatrix A (@Subtype.val _ (l ≤ floorOf ·)) *ᵥ ·) volume
```

## `HyperbolicBasis`

> A volume-preserving basis of V_ϱ = X₀ ⊕ Az made of m+1 hyperbolic pairs and an orthonormal
> part indexed by ι.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 236)**

```lean
structure HyperbolicBasis where
  basisMatrix : Matrix 𝔰.MiddleIndex (_ ⊕ SplitIndex m ι) A
  gram_eq : basisMatrixᴴ * T * basisMatrix = planeSumGram (hyperbolicGram _ 1)
  card_eq : 𝔰.k + 1 = card ι + 2 * m + 2
  md_det : P.md T.det = 1
```

## `Place.weylLaw`

> The law of w_l(c)⁻¹, w_l(c) the Weyl element of floor l, when c in A has the measure
> md(c)^{d_l} dc, d_l = |κ| + 1 + 2(ϱ − l − 1).

**Abbreviation**

Given natural number $l$, define $\mathord{\text{Place.weylLaw}}\left(l\right)$ as $\left(\mathord{\text{volume.withDensity}}\left(\left(\mathord{\text{md}}\left(\mathord{\cdot}\right)^{\mathord{\text{𝔰.k}} + 1 + 2 \cdot \left(\mathord{\text{𝔰.ϱ}} - \left(l + 1\right)\right)}\right)\right)\right).\mathord{\text{map}}\left(c \mapsto \mathord{\text{floorWeyl}}\left(l, c\right)^{-1}\right)$ with values of type $\mathord{\text{Measure}}\left(\mathord{\text{T.G}}\right)$.

$$
\mathord{\text{Place.weylLaw}}\left(l\right) = \left(\mathord{\text{volume.withDensity}}\left(\left(\mathord{\text{md}}\left(\mathord{\cdot}\right)^{\mathord{\text{𝔰.k}} + 1 + 2 \cdot \left(\mathord{\text{𝔰.ϱ}} - \left(l + 1\right)\right)}\right)\right)\right).\mathord{\text{map}}\left(c \mapsto \mathord{\text{floorWeyl}}\left(l, c\right)^{-1}\right)
$$

**Lean declaration (line 248)**

```lean
abbrev Place.weylLaw (l : ℕ) : Measure T.G :=
  (volume.withDensity (md · ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (l + 1))))).map fun c ↦ (floorWeyl l c)⁻¹
```

## `measurePreserving_inclMatrix`

**Lemma**

For any parameter of type $n \simeq k$ $g$, $\mathord{\text{MeasurePreserving}}\left(\left(\mathord{\text{inclMatrix}}\left(A, g\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, g : n \simeq k, \\
\mathord{\text{MeasurePreserving}}\left(\left(\mathord{\text{inclMatrix}}\left(A, g\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 251)**

```lean
lemma measurePreserving_inclMatrix (g : n ≃ k) : MeasurePreserving (inclMatrix A g *ᵥ ·)
```

## `gram_inclMatrix`

**Lemma**

For any parameter $n$, parameter of type $n \to k$ $g$, parameter of type $\mathord{\text{Matrix}}\left(k, k, A\right)$ $J$, $\mathord{\text{inclMatrix}}\left(A, g, \mathord{\text{ᴴ}}\right) \cdot J \cdot \mathord{\text{inclMatrix}}\left(A, g\right)$ equals $\mathord{\text{J.submatrix}}\left(g, g\right)$.

$$
\begin{gathered}
\forall\, n,\; g : n \to k,\; J : \mathord{\text{Matrix}}\left(k, k, A\right), \\
\mathord{\text{inclMatrix}}\left(A, g, \mathord{\text{ᴴ}}\right) \cdot J \cdot \mathord{\text{inclMatrix}}\left(A, g\right) = \mathord{\text{J.submatrix}}\left(g, g\right)
\end{gathered}
$$

**Lean declaration (line 255)**

```lean
lemma gram_inclMatrix {n} (g : n → k) (J : Matrix k k A) : (inclMatrix A g)ᴴ * J * inclMatrix A g =
  J.submatrix g g
```

## `map_inclMatrix_eq_floorVolume`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 258)**

```lean
lemma map_inclMatrix_eq_floorVolume (f : n → 𝔰.BesselIndex) (hf : Injective f := by intro; simp)
  (h : ∀ i, i ∈ Set.range f ↔ l ≤ floorOf i := by simp) : volume.map (inclMatrix A f *ᵥ ·) =
  floorVolume l := by simp (disch := fun_prop) [floorVolume, ← (measurePreserving_inclMatrix
  (.trans (.ofInjective f hf) (.subtypeEquivRight h))).2, Measure.map_map, mul_inclMatrix]; rfl
```

## `FloorPairs`

> The index set of the hyperbolic pairs of the chart of V_b other than the first: the m
> further pairs of V_ϱ and the pairs (e_a, e*_a), a > b.

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 265)**

```lean
abbrev FloorPairs m := Fin m ⊕ {i : Fin 𝔰.ϱ // b.1 ≤ i}
```

## `HyperbolicBasis.floorBasis`

> The matrix whose columns are the basis of V_b formed by the given basis of V_ϱ and the pairs
> e_a, e*_a with a > b.

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 269)**

```lean
def HyperbolicBasis.floorBasis :
  Matrix 𝔰.BesselIndex (Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m) A := inclMatrix A (inr ∘ inl ⊕ᵥ
  .map (↑) (inr ∘ (↑))) * F.basisMatrix.fromBlocks 0 0 (diagonal 1) * inclMatrix A (inl ∘ inl ⊕ᵥ
  (.map (inr ∘ inl) inl ⊕ᵥ (inl ∘ inr ∘ inr ∘ inl ⊕ᵥ .map (inr ∘ inr ∘ inr) inr)))
```

## `HyperbolicBasis.gram_floorBasis`

**Lemma**

$\mathord{\text{F.floorBasis}}\left(b, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{T.splitGram}} \cdot \mathord{\text{F.floorBasis}}\left(b\right)$ equals $\mathord{\text{planeSumGram}}\left(\mathord{\text{hyperbolicGram}}\left(\mathord{\text{\_}}, 1\right)\right)$.

$$
\mathord{\text{F.floorBasis}}\left(b, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{T.splitGram}} \cdot \mathord{\text{F.floorBasis}}\left(b\right) = \mathord{\text{planeSumGram}}\left(\mathord{\text{hyperbolicGram}}\left(\mathord{\text{\_}}, 1\right)\right)
$$

**Lean declaration (line 274)**

```lean
lemma HyperbolicBasis.gram_floorBasis : (F.floorBasis b)ᴴ * T.splitGram * F.floorBasis b =
  planeSumGram (hyperbolicGram _ 1)
```

## `HyperbolicBasis.measurePreserving_mulVec`

> The linear map v ↦ Ev given by the matrix E of a basis `HyperbolicBasis` of V_ϱ preserves
> volume.

**Lemma**

$\mathord{\text{MeasurePreserving}}\left(\left(\mathord{\text{F.basisMatrix}} \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right)\right)$ holds.

$$
\mathord{\text{MeasurePreserving}}\left(\left(\mathord{\text{F.basisMatrix}} \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right)\right)
$$

**Lean declaration (line 281)**

```lean
lemma HyperbolicBasis.measurePreserving_mulVec : MeasurePreserving (F.basisMatrix *ᵥ ·)
```

## `HyperbolicBasis.map_floorBasis_volume`

**Lemma**

$\mathord{\text{volume.map}}\left(\left(\mathord{\text{F.floorBasis}}\left(b\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right)\right)$ equals $\mathord{\text{floorVolume}}\left(b\right)$.

$$
\mathord{\text{volume.map}}\left(\left(\mathord{\text{F.floorBasis}}\left(b\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right)\right) = \mathord{\text{floorVolume}}\left(b\right)
$$

**Lean declaration (line 290)**

```lean
lemma HyperbolicBasis.map_floorBasis_volume : volume.map (F.floorBasis b *ᵥ ·) = floorVolume b
```

## `Place.heisenbergMeasure`

> The measure η_l on the unitary group: for l < ϱ the image of dv dβ on V_{l+1} × A⁻ under (v,
> β) ↦ ν(v, β), otherwise the unit mass at 1.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 302)**

```lean
def Place.heisenbergMeasure [H : IsHermUnit T.splitGram] l := if h :
  l < 𝔰.ϱ then (volume.prod P.skewMeasure).map (heisenbergElem (T := T) ⟨l, h⟩) else dirac 1
```

## `measurableSet_floorGroup`

**Lemma**

$\mathord{\text{MeasurableSet}}\left(\left(\mathord{\text{T.GT}}\left(l\right) : \mathord{\text{Set}}\left(\mathord{\text{T.G}}\right)\right)\right)$ holds.

$$
\mathord{\text{MeasurableSet}}\left(\left(\mathord{\text{T.GT}}\left(l\right) : \mathord{\text{Set}}\left(\mathord{\text{T.G}}\right)\right)\right)
$$

**Lean declaration (line 305)**

```lean
lemma measurableSet_floorGroup : MeasurableSet (T.GT l : Set T.G)
```

## `heisenbergMeasure_eq_dirac_one`

**Lemma**

assuming an instance of $\mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)$ is available and $\mathord{\text{𝔰.ϱ}}$ is less than or equal to $l$ (denoted by $h$), $\mathord{\text{heisenbergMeasure}}\left(l\right)$ equals $\mathord{\text{dirac}}\left(\left(1 : \mathord{\text{T.G}}\right)\right)$.

$$
\begin{gathered}
\forall\, \left[H : \mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)\right],\; h : \mathord{\text{𝔰.ϱ}} \le l, \\
\mathord{\text{heisenbergMeasure}}\left(l\right) = \mathord{\text{dirac}}\left(\left(1 : \mathord{\text{T.G}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 308)**

```lean
@[simp] lemma heisenbergMeasure_eq_dirac_one [H : IsHermUnit T.splitGram]
    (h : 𝔰.ϱ ≤ l) : heisenbergMeasure l = dirac (1 :
  T.G)
```

## `continuous_orbitPoint`

**Lemma**

$\mathord{\text{Continuous}}\left(\left(\mathord{\text{orbitPoint}}\left(b\right) : \mathord{\text{T.G}} \to \mathord{\text{\_}}\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\left(\mathord{\text{orbitPoint}}\left(b\right) : \mathord{\text{T.G}} \to \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 312)**

```lean
@[fun_prop] lemma continuous_orbitPoint : Continuous (orbitPoint b : T.G →
  _)
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{SFinite}}\left(\left(\mathord{\text{heisenbergMeasure}}\left(l\right) : \mathord{\text{Measure}}\left(\mathord{\text{T.G}}\right)\right)\right)$.

$$
\mathord{\text{SFinite}}\left(\left(\mathord{\text{heisenbergMeasure}}\left(l\right) : \mathord{\text{Measure}}\left(\mathord{\text{T.G}}\right)\right)\right)
$$

**Lean declaration (line 316)**

```lean
instance :
  SFinite (heisenbergMeasure l : Measure T.G)
```

## `isClosedEmbedding_unitary_coe`

**Lemma**

assuming an instance of $\mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)$ is available, $\mathord{\text{Topology.IsClosedEmbedding}}\left(\left(\left(\mathord{\cdot}.1.1 : \mathord{\text{T.G}} \to \mathord{\text{\_}}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[H : \mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)\right], \\
\mathord{\text{Topology.IsClosedEmbedding}}\left(\left(\left(\mathord{\cdot}.1.1 : \mathord{\text{T.G}} \to \mathord{\text{\_}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 319)**

```lean
lemma isClosedEmbedding_unitary_coe [H : IsHermUnit T.splitGram] :
    Topology.IsClosedEmbedding (·.1.1 : T.G → _)
```

## `measurable_unitary_of_coe`

**Lemma**

For any parameter of type $Z \to \mathord{\text{T.G}}$ $f$, assuming an instance of $\mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)$ is available, if $\mathord{\text{Measurable}}\left(\left(f\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1.1}}\right)\right)$ holds, then $\mathord{\text{Measurable}}\left(f\right)$ holds.

$$
\begin{gathered}
\forall\, \left[H : \mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)\right],\; f : Z \to \mathord{\text{T.G}}, \\
\mathord{\text{Measurable}}\left(\left(f\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1.1}}\right)\right)\;\Longrightarrow \\
\mathord{\text{Measurable}}\left(f\right)
\end{gathered}
$$

**Lean declaration (line 323)**

```lean
lemma measurable_unitary_of_coe [H : IsHermUnit T.splitGram]
    {f : Z → T.G} : Measurable (f · |>.1.1) → Measurable f
```

## `continuous_weylElem`

**Lemma**

assuming an instance of $\mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)$ is available, $\mathord{\text{Continuous}}\left(\left(\mathord{\text{weylElem}}\left(\mathord{\text{𝔰.ϱ}}\right) : \mathord{\text{\_}} \to \mathord{\text{T.G}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[H : \mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)\right], \\
\mathord{\text{Continuous}}\left(\left(\mathord{\text{weylElem}}\left(\mathord{\text{𝔰.ϱ}}\right) : \mathord{\text{\_}} \to \mathord{\text{T.G}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 327)**

```lean
@[fun_prop] lemma continuous_weylElem [H : IsHermUnit T.splitGram] :
    Continuous (weylElem 𝔰.ϱ : _ → T.G)
```

## `measurable_floorWeyl`

> For a place A and any l, the map from A to the unitary group sending c to the Weyl element
> w_l(c) (`floorWeyl`) is measurable.

**Lemma**

assuming an instance of $\mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)$ is available, $\mathord{\text{Measurable}}\left(\left(\mathord{\text{floorWeyl}}\left(l\right) : A \to \mathord{\text{T.G}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[H : \mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)\right], \\
\mathord{\text{Measurable}}\left(\left(\mathord{\text{floorWeyl}}\left(l\right) : A \to \mathord{\text{T.G}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 334)**

```lean
@[fun_prop] lemma measurable_floorWeyl [H : IsHermUnit T.splitGram] :
    Measurable (floorWeyl l : A → T.G)
```

## `continuous_heisenbergElem`

**Lemma**

For any parameter $a$, assuming an instance of $\mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)$ is available, $\mathord{\text{Continuous}}\left(\mathord{\text{heisenbergElem}}\left(\left(T := T\right), a\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[H : \mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)\right],\; a, \\
\mathord{\text{Continuous}}\left(\mathord{\text{heisenbergElem}}\left(\left(T := T\right), a\right)\right)
\end{gathered}
$$

**Lean declaration (line 341)**

```lean
@[fun_prop] lemma continuous_heisenbergElem [H : IsHermUnit T.splitGram]
    {a} : Continuous (heisenbergElem (T := T) a)
```

## `measurePreserving_floor_block_mulVec`

**Lemma**

assuming an instance of $\mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)$ is available and $s$ belongs to $\mathord{\text{GT}}\left(l\right)$ (denoted by $h$), $\mathord{\text{MeasurePreserving}}\left(\left(\mathord{\text{s.1.1.toSquareBlockProp}}\left(\left(l \le \mathord{\text{floorOf}}\left(\mathord{\cdot}\right)\right)\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[H : \mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)\right],\; h : s \in \mathord{\text{GT}}\left(l\right), \\
\mathord{\text{MeasurePreserving}}\left(\left(\mathord{\text{s.1.1.toSquareBlockProp}}\left(\left(l \le \mathord{\text{floorOf}}\left(\mathord{\cdot}\right)\right)\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 345)**

```lean
lemma measurePreserving_floor_block_mulVec [H : IsHermUnit T.splitGram] (h : s ∈ GT l) :
  MeasurePreserving (s.1.1.toSquareBlockProp (l ≤ floorOf ·) *ᵥ ·)
```

## `ae_mem_floorUnipotent`

This declaration is shown in the original Lean. Unsupported symbol ∂.

**Lean declaration (line 351)**

```lean
lemma ae_mem_floorUnipotent [H : IsHermUnit T.splitGram] : ∀ᵐ x : T.G ∂heisenbergMeasure l,
  x ∈ floorUnipotent l := by fun_cases heisenbergMeasure; exacts [(ae_map_iff (by fun_prop)
  (measurableSet_floorGroup.inter (isClosed_of_entries_eq_one
  mem_unipotentBelow).measurableSet)).2 (.of_forall (heisenbergElem_mem_floorUnipotent _)), by simp]
```

## `heisenbergMeasure_mconv_dirac`

This declaration is shown in the original Lean. Unsupported symbol ∗.

**Lean declaration (line 356)**

```lean
lemma heisenbergMeasure_mconv_dirac [H : IsHermUnit T.splitGram]
    (h : s ∈ floorUnipotent l) : heisenbergMeasure l ∗ₘ dirac s =
  heisenbergMeasure l ∧ dirac s ∗ₘ heisenbergMeasure l = heisenbergMeasure l := by
  fun_cases heisenbergMeasure; obtain ⟨⟨v, t⟩, rfl⟩ := exists_eq_heisenbergElem_of_mem (a :=
    ⟨_, ‹_›⟩) h; constructor <;> apply ext_of_lintegral <;> intro Φ _ <;> simp (disch := fun_prop)
    [heisenbergElem_mul, add_assoc, add_comm
    t, fun w ↦ lintegral_add_right_eq_self (μ := skewMeasure) (Φ <| heisenbergElem _ ⟨w, ·⟩)] <;> rw
    [← lintegral_add_right_eq_self _ (-v)] <;> simp
  simp_all [eq_one_of_mem_floorGroup_inf h]
```

## `dirac_mconv_heisenbergMeasure_comm`

This declaration is shown in the original Lean. Unsupported symbol ∗.

**Lean declaration (line 366)**

```lean
lemma dirac_mconv_heisenbergMeasure_comm [H : IsHermUnit T.splitGram]
    (h : s ∈ GT (l + 1)) : dirac s ∗ₘ heisenbergMeasure l =
  heisenbergMeasure l ∗ₘ dirac s := by fun_cases heisenbergMeasure; nth_rw 2
  [← ((measurePreserving_floor_block_mulVec h).prod (.id _)).2]; repeat simp (disch :=
  fun_prop) [↓Measure.map_map, mul_heisenbergElem (a := ⟨l, _⟩) h, Prod.map_def]
```

## `descConv`

> For measures σ_l on a group, the convolution σ_{a+i−1} ∗ ⋯ ∗ σ_a in descending order of i
> consecutive terms; the Dirac measure at 1 if i = 0.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 374)**

```lean
def descConv | _, 0 => dirac 1 | a, i + 1 => descConv (a + 1) i ∗ₘ σ a
```

## `ascConv`

> For measures σ_l on a group, the convolution σ_0 ∗ ⋯ ∗ σ_{j−1} in ascending order; the Dirac
> measure at 1 if j = 0.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 378)**

```lean
def ascConv | 0 => dirac 1 | j + 1 => ascConv j ∗ₘ σ j
```

## `Instance 2`

**Typeclass instance**

Given parameter $a$, $i$, provide an instance of $\mathord{\text{SFinite}}\left(\mathord{\text{descConv}}\left(\sigma, a, i\right)\right)$.

$$
\mathord{\text{SFinite}}\left(\mathord{\text{descConv}}\left(\sigma, a, i\right)\right)
$$

**Lean declaration (line 380)**

```lean
instance (a i) : SFinite (descConv σ a i)
```

## `Instance 3`

**Typeclass instance**

provide an instance of $\mathord{\text{SFinite}}\left(\mathord{\text{ascConv}}\left(\sigma, j\right)\right)$.

$$
\mathord{\text{SFinite}}\left(\mathord{\text{ascConv}}\left(\sigma, j\right)\right)
$$

**Lean declaration (line 382)**

```lean
instance : SFinite (ascConv σ j)
```

## `lintegral_mconv_dirac`

This declaration is shown in the original Lean. Expected ), found ∗.

**Lean declaration (line 386)**

```lean
lemma lintegral_mconv_dirac f : lintegral (μ ∗ₘ dirac s) f = ∫⁻ x, f (x * s) ∂μ :=
  by simpa using lintegral_map_equiv f (.mulRight s)
```

## `lintegral_dirac_mconv`

This declaration is shown in the original Lean. Expected ), found ∗.

**Lean declaration (line 389)**

```lean
lemma lintegral_dirac_mconv f s : lintegral (dirac s ∗ₘ μ) f = ∫⁻ x, f (s * x) ∂μ :=
  by simpa using lintegral_map_equiv f (.mulLeft s)
```

## `lintegral_eq_of_dirac_mconv_eq`

This declaration is shown in the original Lean. Unsupported symbol ∗.

**Lean declaration (line 392)**

```lean
lemma lintegral_eq_of_dirac_mconv_eq {t} (h : dirac s ∗ₘ μ = μ ∗ₘ dirac t) : lintegral μ f = ∫⁻ x,
  f (s⁻¹ * x * t) ∂μ := by simpa [↓lintegral_dirac_mconv, ↓lintegral_mconv_dirac,
  mul_assoc] using congr(∫⁻ x, f (s⁻¹ * x) ∂$h)
```

## `lintegral_mconv_symm`

This declaration is shown in the original Lean. Expected ), found ∗.

**Lean declaration (line 396)**

```lean
lemma lintegral_mconv_symm (hf : Measurable f) : lintegral (μ ∗ₘ ν) f = ∫⁻ y, ∫⁻ x,
  f (x * y) ∂μ ∂ν := (lintegral_mconv hf).trans (lintegral_lintegral_swap (by fun_prop))
```

## `mconv_apply_eq_lintegral`

This declaration is shown in the original Lean. Expected ), found ∗.

**Lean declaration (line 399)**

```lean
lemma mconv_apply_eq_lintegral {Y} (o : MeasurableSet Y) : (μ ∗ₘ ν) Y = ∫⁻ y,
  μ {x | x * y ∈ Y} ∂ν := map_apply measurable_mul o ▸ prod_apply_symm (measurable_mul o)
```

## `ae_mem_mconv`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 403)**

```lean
lemma ae_mem_mconv (h : ∀ᵐ x ∂μ, x ∈ S) (k : ∀ᵐ x ∂ν, x ∈ S) (m : MeasurableSet S.carrier := by
    exact measurableSet_floorGroup) : ∀ᵐ x ∂μ ∗ₘ ν, x ∈ S := (ae_map_iff (by fun_prop) m).2
  (.mono (measure_prod_compl_eq_zero h k) fun _ ↦ And.elim S.mul_mem)
```

## `mconv_comm_of_ae`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 407)**

```lean
lemma mconv_comm_of_ae (h : ∀ᵐ s ∂μ, dirac s ∗ₘ ν = ν ∗ₘ dirac s) : μ ∗ₘ ν = ν ∗ₘ μ :=
  ext_of_lintegral _
  fun f a ↦ by rw [lintegral_mconv a, lintegral_mconv_symm a, lintegral_congr_of_ae_imp h]
               simp +contextual [← lintegral_dirac_mconv, ← lintegral_mconv_dirac]
```

## `descConv_add`

This declaration is shown in the original Lean. Unsupported symbol ∗.

**Lean declaration (line 412)**

```lean
lemma descConv_add i j a : descConv σ a (i + j) = descConv σ (a + i) j ∗ₘ descConv σ a i := by
  fun_induction descConv <;> simp_all +arith [descConv, mconv_assoc]
```

## `descConv_succ`

This declaration is shown in the original Lean. Unsupported symbol ∗.

**Lean declaration (line 415)**

```lean
lemma descConv_succ i : descConv σ 0 (i + 1) =
  σ i ∗ₘ descConv σ 0 i := by simp [↓descConv_add, descConv]
```

## `exists_ne_zero_of_ae`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 419)**

```lean
lemma exists_ne_zero_of_ae {p : _ → _} (h : ∀ᵐ x ∂μ, p x) (k : lintegral μ f ≠ 0) : ∃ x, p x ∧
  f x ≠ 0 := by contrapose! k; simp [lintegral_congr_of_ae_imp h k]
```

## `HyperbolicBasis.floorQuadric`

> The measure δ^(b) on the quadric h(v, v) = h(f_{b+1}, f_{b+1}) in V_b: the flat chart
> measure `Place.quadricMeasure` carried over by the basis of V_b.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 424)**

```lean
abbrev HyperbolicBasis.floorQuadric [H : IsHermUnit T.splitGram]
    (β := skewUnitMul (T.splitGram (𝔰.besselFrame b)
  (𝔰.besselFrame b))) := (quadricMeasure (hyperbolicGram _ 1) β).map (F.floorBasis b *ᵥ ·)
```

## `HyperbolicBasis.isDisintegration_floorVolume`

**Lemma**

For any parameter $\mu$, assuming an instance of $\mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)$ is available and $\mu$ equals $\mathord{\text{floorVolume}}\left(b\right)$ (denoted by $v$), $\mathord{\text{IsDisintegration}}\left(\mu, \mathord{\text{T.splitGram}}, \left(\mathord{\text{F.floorQuadric}}\left(b, \mathord{\cdot}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[H : \mathord{\text{IsHermUnit}}\left(\mathord{\text{T.splitGram}}\right)\right],\; \mu,\; v : \mu = \mathord{\text{floorVolume}}\left(b\right), \\
\mathord{\text{IsDisintegration}}\left(\mu, \mathord{\text{T.splitGram}}, \left(\mathord{\text{F.floorQuadric}}\left(b, \mathord{\cdot}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 428)**

```lean
lemma HyperbolicBasis.isDisintegration_floorVolume [H : IsHermUnit T.splitGram]
    {μ} (v : μ = floorVolume b) :
  IsDisintegration μ T.splitGram (F.floorQuadric b ·)
```

## `exists_factor_orbitPoint`

**Lemma**

For any parameter of type $\mathord{\text{T.G}} \to Z$ $\Phi$, parameter of type $\mathord{\text{Measurable}}\left(\Phi\right)$ $\mathord{\text{hF}}$, parameter of type $\left(\mathord{\text{unitriGroup}}\left(b + 1\right) \sqcap \mathord{\text{GT}}\left(b\right)\right).\mathord{\text{FixesLeft}}\left(\Phi\right)$ $\mathord{\text{hi}}$, assuming an instance of $\mathord{\text{StandardBorelSpace}}\left(Z\right)$ is available and an instance of $\mathord{\text{Nonempty}}\left(Z\right)$ is available, There exists parameter $A$ such that $\mathord{\text{Measurable}}\left(A\right)$ holds and (For any parameter $\sigma$, if $\sigma$ belongs to $\mathord{\text{GT}}\left(b\right)$, then $\Phi\left(\sigma\right)$ equals $A\left(\mathord{\text{orbitPoint}}\left(b, \sigma\right)\right)$).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{StandardBorelSpace}}\left(Z\right)\right],\; \left[\mathord{\text{Nonempty}}\left(Z\right)\right],\; \Phi : \mathord{\text{T.G}} \to Z,\; \mathord{\text{hF}} : \mathord{\text{Measurable}}\left(\Phi\right),\; \mathord{\text{hi}} : \left(\mathord{\text{unitriGroup}}\left(b + 1\right) \sqcap \mathord{\text{GT}}\left(b\right)\right).\mathord{\text{FixesLeft}}\left(\Phi\right), \\
\exists\, A,\quad \mathord{\text{Measurable}}\left(A\right) \land \left(\forall\, \sigma,\quad \sigma \in \mathord{\text{GT}}\left(b\right) \Longrightarrow \Phi\left(\sigma\right) = A\left(\mathord{\text{orbitPoint}}\left(b, \sigma\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 434)**

```lean
lemma exists_factor_orbitPoint [StandardBorelSpace Z] [Nonempty Z] {Φ : T.G → Z} (hF : Measurable Φ)
    (hi : (unitriGroup (b + 1) ⊓ GT b).FixesLeft Φ) : ∃ A, Measurable A ∧ ∀ σ ∈ GT b, Φ σ =
  A (orbitPoint b σ)
```

## `ae_descConv_mem`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 442)**

```lean
lemma ae_descConv_mem (h : ∀ {l}, ∀ᵐ x ∂σ l, x ∈ GT l) : ∀ᵐ x ∂descConv σ l i, x ∈ GT l := by
  fun_induction descConv; simp; exact ae_mem_mconv (.mono ‹_› (by grind)) h
```

## `ascConv_heisenbergMeasure_dirac_comm`

This declaration is shown in the original Lean. Unsupported symbol ∗.

**Lean declaration (line 447)**

```lean
lemma ascConv_heisenbergMeasure_dirac_comm : ∀ s ∈ T.GT j, dirac s ∗ₘ ascConv heisenbergMeasure j =
  ascConv heisenbergMeasure j ∗ₘ dirac s := j.rec (by simp [ascConv]) (by grind [ascConv,
  _=_ mconv_assoc, dirac_mconv_heisenbergMeasure_comm])
```

## `ascConv_heisenbergMeasure_succ`

This declaration is shown in the original Lean. Unsupported symbol ∗.

**Lean declaration (line 451)**

```lean
lemma ascConv_heisenbergMeasure_succ : (ascConv heisenbergMeasure (j + 1) : Measure T.G) =
  heisenbergMeasure j ∗ₘ ascConv heisenbergMeasure j :=
  (mconv_comm_of_ae (ae_mem_floorUnipotent.mono (ascConv_heisenbergMeasure_dirac_comm · ·.1))).symm
```

## `ascConv_heisenbergMeasure_invariant`

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 455)**

```lean
lemma ascConv_heisenbergMeasure_invariant : s ∈ unipotentBelow
  j → let α := ascConv heisenbergMeasure j; α ∗ₘ dirac s = α ∧ dirac s ∗ₘ α = α := by
  apply unipotentBelow_induction; simp; grind [ascConv, ascConv_heisenbergMeasure_succ,
    _=_ mconv_assoc, =_ dirac_mconv_dirac, → heisenbergMeasure_mconv_dirac]
```

## `ae_ascConv_mem_unipotentBelow`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 460)**

```lean
lemma ae_ascConv_mem_unipotentBelow : ∀ᵐ x ∂ascConv heisenbergMeasure j, x ∈ T.unipotentBelow j :=
  j.rec (by simp [ascConv]) fun _ h ↦ ae_mem_mconv (h.mono (by grind)) (ae_mem_floorUnipotent.mono
  fun _ ↦ (·.2)) (isClosed_of_entries_eq_one mem_unipotentBelow).measurableSet
```

## `Place.plancherel_inequality`

> Plancherel's inequality at a place: for a unit η and f measurable and integrable on A^ι, ∫
> |∫ ψ(η v*w) f(w) dw|² dv ≤ (c/md η)^{|ι|} ∫ |f|².

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 466)**

```lean
lemma Place.plancherel_inequality (η : Aˣ) {f : (ι → A) → ℂ} (hf : Integrable f) (k :
  Measurable f) : ∫⁻ v, ‖∫ w, P.ψ
  (η * star v ⬝ᵥ w) * f w‖ₑ ^ 2 ≤ (P.c / P.md η) ^ card ι * ∫⁻ w, ‖f w‖ₑ ^ 2 := by
  obtain ⟨G, m, i, p, o, b⟩ := P.exists_plancherel_kernel
  grw [lintegral_mono fun v ↦ ((by fun_prop : Continuous fun x ↦ ‖(‖∫ w, P.ψ (η * star v ⬝ᵥ w) *
    f w‖ ^ 2 * ∏ i, G (star x * v i) : ℂ)‖ₑ).tendsto' 0 _ (by simp [enorm, o])).liminf_eq.ge,
    lintegral_liminf_le, liminf_le_of_frequently_le' ((mem_closure_iff_frequently.1
    (dense_of_ae ae_isUnit 0)).mono _)]; rintro _ ⟨u, rfl⟩; let g v (x : _ × _) :=
         (∏ i, G (v i)) * ψ (η * u⁻¹ * star v ⬝ᵥ (x.2 - x.1)) * (star (f x.1) * f x.2)
  have J : Integrable g.uncurry := .mono (.smul_prod (.fintype_prod fun _ ↦ i) (hf.mul_prod
    hf)) (Measurable.aestronglyMeasurable (by fun_prop)) (by simp [g, uncurry])
  have e v : ‖∫ w, P.ψ (η * u⁻¹ * star v ⬝ᵥ w) * f w‖ ^ 2 * ∏ i, ↑(G (v i)) = ∫ x, g v x := by
    simp [← Complex.conj_mul', ← integral_conj, ← integral_prod_mul, mul_assoc,
      g, mul_sub, ψ.map_sub_eq_div, division_def, Complex.inv_eq_conj]; ac_rfl
  grw [lintegral_eq_mul_lintegral_map (map_mulVec_volume _ (star u⁻¹.1 • 1) _), lintegral_map, ← b,
    lintegral_eq_mul_lintegral_map (map_mul_volume (η * u⁻¹)) (md_ne_zero_and_ne_top
    _), lintegral_map] <;> try simp [← mul_assoc, mul_pow,
    ENNReal.mul_div_right_comm, ENNReal.div_self, ← star_mul, e, IsUnit.pow]
  grw [← ofReal_integral_norm_eq_lintegral_enorm (by exact J.integral_prod_left), mul_assoc, card,
    Real.ofReal_le_enorm, show ‖_‖ₑ = ‖∫ (v) (x), g v x‖ₑ by
    simp [← e, abs_of_nonneg (p _), enorm]; norm_cast,
    integral_integral_swap J, enorm_integral_le_lintegral_enorm, volume_eq_prod,
    ← (measurePreserving_prod_add_swap ..).lintegral_comp, lintegral_prod_le,
    ← Finset.prod_const (lintegral ..), ← lintegral_pi_prod, ← lintegral_mul_const]
  gcongr _ * ∫⁻ z, ?_; any_goals fun_prop
  simpa [g, lintegral_add_right_eq_self (‖f ·‖ₑ ^ 2), lintegral_const_mul',
    ← sq, ← rpow_mul_natCast] using mul_le_mul' (by simp [enorm, ← ofNNReal_finsetProd, dotProduct,
    ← nnnorm_prod, ← integral_fintype_prod_volume_eq_prod, -AddChar.toMonoidHom_apply, mul_assoc,
    Finset.mul_sum, mul_left_comm, show ⇑ψ = ψ.toMonoidHom ∘ .ofAdd from
    rfl]) (lintegral_mul_le_Lp_mul_Lq _ .two_two hf.1.enorm (hf.comp_add_right z).1.enorm)
```

## `measurePreserving_shuffle_coords`

> For ζ s-finite, the regrouping (((t, x), w), (y, z)) ↦ ((t, (x, w, y)), z), with t in A, x, y in
> A^n, w in A^ι, preserves the products of volumes and ζ.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 499)**

```lean
lemma measurePreserving_shuffle_coords [SFinite ζ] : MeasurePreserving (fun (((t, x), w), y, z) ↦
  (((t, x ⊕ᵥ (w ⊕ᵥ y)) : A × (n ⊕ ι ⊕ n → A)), z)) ((volume.prod volume).prod (volume.prod ζ))
  (volume.prod ζ) := ⟨by fun_prop, ext_of_lintegral _ fun f _ ↦ by simp (disch :=
  with_unfolding_all fun_prop) [volume_eq_prod, ← measurePreserving_sumElim.lintegral_comp]⟩
```

## `exists_big_cell_decomp`

> Bruhat's big cell: over a field with involution and an element of trace 1, if all leading
> minors of Z(γ) are nonzero, then γ = u⁻¹w_pσu' with u, u' in 𝖴, w_p a Weyl element of length
> ϱ and σ in U(X₀ ⊕ Az).
> 
> Known result: Isotropic flags in unitary groups: Heisenberg radicals, big Bruhat cell, Haar
> measure.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 517)**

```lean
lemma exists_big_cell_decomp [IsHermUnit T.splitGram]
    [TraceOne A] (h : ∀ l, leadingMinor (T.frameGram γ) l ≠ 0) (j :
  Fin 𝔰.n := ⟨_, .refl⟩) : ∃ᵉ (u ∈ besselU) (u' ∈ besselU) (p) (σ ∈ GT j), γ =
  u⁻¹ * (weylElem j p * σ) * u' := j.induction ⟨1, by simp, 1, by simp⟩ (by
  rintro j ⟨u, a, u', a', p, σ, s, rfl⟩
  let x := Units.mk0 (σ.1 (eStar j) (inl j)) fun z ↦ h ⟨_, by lia⟩
    ((leadingMinor_frameGram_besselU_mul a a' _).trans (det_eq_zero_of_column_eq_zero ⊤ ((show ∀ c ≤
    j, T.frameGram _ c.castSucc j.castSucc = 0 by simp_all [le_iff_eq_or_lt, ↓(commute_weylElem
    s).eq, weylElem, floorGroup_apply s]) ⟨_, by lia⟩ ·.is_le)))
  have ⟨v, e⟩ := exists_col_eq_heisenbergElem _ _ s rfl x.3
  have ⟨q, k⟩ := exists_heisenbergElem_mem_floorGroup (inv_mul_mem_of_orbitPoint_eq s
    (mul_mem (heisenbergElem_mem_floorUnipotent j v).1 (floorWeyl_mem_floorGroup (c := ↑x)))
    (by simp_all [orbitPoint, floorWeyl, funext_iff, field]) :)
  exact ⟨_, mul_mem (inv_mem (unipotentBelow_le_besselU (heisenbergElem_mem_floorUnipotent j v).2))
    a, _, mul_mem (inv_mem (unipotentBelow_le_besselU (heisenbergElem_mem_floorUnipotent j
    q).2)) a', update p j x, _, k, by simp [weylElem_succ, weylElem_mul_left_comm,
    Subgroup.mem_inf.1 (heisenbergElem_mem_floorUnipotent ..)]⟩)
```

## `coe_weylElem_mul`

**Lemma**

$\left(\mathord{\text{weylElem}}\left(\mathord{\text{𝔰.ϱ}}, p\right) \cdot \sigma\right).1.1$ equals $\mathord{\text{fromBlocks}}\left(0, \mathord{\text{fromCols}}\left(0, \mathord{\text{diagonal}}\left(a \mapsto \mathord{\text{star}}\left(p\left(\mathord{\text{a.1}}\right).1\right)^{-1}\right)\right), \left(\mathord{\text{fromRows}}\left(0, \left(\mathord{\text{diagonal}}\left(\left(p\left(\mathord{\cdot}.1\right)\right)\right)\right)\right)\right), \mathord{\text{σ.1.1.toBlocks₂₂.toBlocks₁₁.fromBlocks}}\left(0, 0, 0\right)\right)$.

$$
\left(\mathord{\text{weylElem}}\left(\mathord{\text{𝔰.ϱ}}, p\right) \cdot \sigma\right).1.1 = \mathord{\text{fromBlocks}}\left(0, \mathord{\text{fromCols}}\left(0, \mathord{\text{diagonal}}\left(a \mapsto \mathord{\text{star}}\left(p\left(\mathord{\text{a.1}}\right).1\right)^{-1}\right)\right), \left(\mathord{\text{fromRows}}\left(0, \left(\mathord{\text{diagonal}}\left(\left(p\left(\mathord{\cdot}.1\right)\right)\right)\right)\right)\right), \mathord{\text{σ.1.1.toBlocks₂₂.toBlocks₁₁.fromBlocks}}\left(0, 0, 0\right)\right)
$$

**Lean declaration (line 537)**

```lean
lemma coe_weylElem_mul : (weylElem 𝔰.ϱ p * σ).1.1 =
  fromBlocks 0 (fromCols 0 (diagonal fun a ↦ (star (p a.1).1)⁻¹)) (fromRows 0 (diagonal (p ·.1)))
  (σ.1.1.toBlocks₂₂.toBlocks₁₁.fromBlocks 0 0 0)
```

## `frameGram_weylElem_mul`

**Lemma**

$\mathord{\text{T.frameGram}}\left(\left(\mathord{\text{weylElem}}\left(\mathord{\text{𝔰.ϱ}}, p\right) \cdot \sigma\right).1\right)$ equals $\mathord{\text{diagonal}}\left(\left(n := \mathord{\text{Fin}}\left(\mathord{\text{𝔰.ϱ}} + 1\right)\right), \left(\mathord{\text{snoc}}\left(\left(p\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}\right), \mathord{\text{T.frameGram}}\left(\sigma, \mathord{\text{𝔰.top}}, \mathord{\text{𝔰.top}}\right)\right)\right)\right)$.

$$
\mathord{\text{T.frameGram}}\left(\left(\mathord{\text{weylElem}}\left(\mathord{\text{𝔰.ϱ}}, p\right) \cdot \sigma\right).1\right) = \mathord{\text{diagonal}}\left(\left(n := \mathord{\text{Fin}}\left(\mathord{\text{𝔰.ϱ}} + 1\right)\right), \left(\mathord{\text{snoc}}\left(\left(p\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}\right), \mathord{\text{T.frameGram}}\left(\sigma, \mathord{\text{𝔰.top}}, \mathord{\text{𝔰.top}}\right)\right)\right)\right)
$$

**Lean declaration (line 541)**

```lean
lemma frameGram_weylElem_mul : T.frameGram (weylElem 𝔰.ϱ p * σ).1 = diagonal (n :=
  Fin (𝔰.ϱ + 1)) (snoc (p · |>.1)
  (T.frameGram σ 𝔰.top 𝔰.top))
```

## `big_cell_unique`

**Lemma**

For any parameter of type $\mathord{\text{besselU}} \times \mathord{\text{besselU}}$ $v$, $w$, assuming $\mathord{\text{v.1.1}} \cdot \left(\mathord{\text{weylElem}}\left(\mathord{\text{𝔰.ϱ}}, p\right) \cdot \sigma\right) \cdot \mathord{\text{v.2.1}}^{-1}$ equals $\mathord{\text{w.1.1}} \cdot \left(\mathord{\text{weylElem}}\left(\mathord{\text{𝔰.ϱ}}, q\right) \cdot \sigma\right) \cdot \mathord{\text{w.2.1}}^{-1}$ (denoted by $e$), (For any parameter of type $\mathord{\text{Fin}}\left(\mathord{\text{𝔰.ϱ}}\right)$ $a$, $p\left(a\right)$ equals $q\left(a\right)$) and $v$ equals $w$.

$$
\begin{gathered}
\forall\, v, w : \mathord{\text{besselU}} \times \mathord{\text{besselU}},\; e : \mathord{\text{v.1.1}} \cdot \left(\mathord{\text{weylElem}}\left(\mathord{\text{𝔰.ϱ}}, p\right) \cdot \sigma\right) \cdot \mathord{\text{v.2.1}}^{-1} = \mathord{\text{w.1.1}} \cdot \left(\mathord{\text{weylElem}}\left(\mathord{\text{𝔰.ϱ}}, q\right) \cdot \sigma\right) \cdot \mathord{\text{w.2.1}}^{-1}, \\
\left(\forall\, a : \mathord{\text{Fin}}\left(\mathord{\text{𝔰.ϱ}}\right),\quad p\left(a\right) = q\left(a\right)\right) \land v = w
\end{gathered}
$$

**Lean declaration (line 545)**

```lean
lemma big_cell_unique {v w : besselU × besselU} (e : v.1.1 * (weylElem 𝔰.ϱ p * σ) * v.2.1⁻¹ =
    w.1.1 * (weylElem 𝔰.ϱ q * σ) * w.2.1⁻¹) : (∀ a : Fin 𝔰.ϱ, p a = q a) ∧ v = w
```

## Lean context

```lean
noncomputable section

open MeasureTheory Measure Fin Classical Fintype

variable {V Y X I A} [MeasurableSpace Y] {μ : Measure Y} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace X] [Monoid A] (c : Aˣ)

namespace Filling

open Matrix Finset

variable {A : _} {𝔰 : Shape} [CommRing A] (T : 𝔰.Form A)

variable {T} [StarRing A] (u : T.G)

end Filling

seal CStarMatrix

open Matrix Sum Function ENNReal Filter TraceOne Place U Subgroup

variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {l}

attribute [local simp ↓] star_form mconv_dirac dirac_mconv lintegral_prod lintegral_map comp_def

section

variable [TraceOne A] {T : 𝔰.Form A} (a : Fin 𝔰.ϱ) {g s : T.G} [H : IsHermUnit T.splitGram]
  (p q : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A)

attribute [local simp] ext_iff_mulVec mulVec_neg IsHermUnit.conjTranspose_eq inclMatrix_val_mulVec
  eichlerMap vecMulVec FI.level

attribute [local simp ←] mulVec_mulVec

variable {a p q}

end

variable [TopologicalSpace A] [MeasureSpace A] [P : Place A] (ι : Type) [Fintype ι] (T : 𝔰.Form A)
  (m : ℕ) {n k Z : Type} [Fintype n] [Fintype k]

attribute [local simp ←] Matrix.ext_iff

variable {ι T m} (F : HyperbolicBasis ι T m) (b : Fin 𝔰.n) [MeasurableSpace Z] {ζ : Measure Z}

omit [TopologicalSpace A] [MeasureSpace A] [Place A] in

variable {μ ν : Measure T.G} [SFinite μ] [SFinite ν] (σ : ℕ →
  Measure T.G) [∀ l, SFinite (σ l)] {i j} {s : T.G} {S : Subgroup T.G} {f : T.G → ℝ≥0∞}

variable [H : IsHermUnit T.splitGram] in

variable {σ}

omit [SFinite μ] in

omit [TopologicalSpace A] [Place A] [SFinite μ] in

variable [H : IsHermUnit T.splitGram]

namespace Filling

variable {A : _} [Field A] [StarRing A] {𝔰 : Shape} {T : 𝔰.Form A} {γ σ :
  T.G} {p q : ℕ → Aˣ} (hσ : σ ∈ GT 𝔰.ϱ)

attribute [local simp] entrywise weylOn FI.level frameGram diagonal toBlocks₂₂ toBlocks₁₁ mul_assoc

include hσ
```
