# Mathematical notes on `GoodIdempotent.lean`

Source file `src/New/Trace/GoodIdempotent.lean`

Declarations identified: 31.
Declarations shown in the original Lean: 8.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: records of the data and parameters of this proof, names for its objects.
> 
> Set-up for this proof: general results applied to the objects of this proof.
> 
> This file: Spaces Y_j, W_j, ideles, levels, rows, auxiliary pairs on the proof's data. Signs and
> weight gaps of the data; cusp kernel and finite-dimensionality instances.

## `Shape.besselIndexEquiv`

> The bijection from κ ⊔ {0, …, 2ϱ} to the basis indices: κ is kept, and 0, …, 2ϱ go to e_0,
> …, e_{ϱ−1}, z, e*_{ϱ−1}, …, e*_0.

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 16)**

```lean
def Shape.besselIndexEquiv (𝔰 : Shape) :
  𝔰.κ ⊕ Fin (2 * 𝔰.ϱ + 1) ≃ 𝔰.BesselIndex := by refine .symm (.ofBijective
  (.elim (.inr ⟨·, ?_⟩) (.elim (.elim .inl fun _ ↦ .inr ⟨𝔰.ϱ, ?_⟩) (.inr ⟨2 * 𝔰.ϱ - ·, ?_⟩)))
  ?_) <;> simp [↓Fintype.bijective_iff_injective_and_card, Function.Injective] <;> grind
```

## `m_eq_two_mul_varrho_add_two`

> The number of lifts satisfies m = 2ϱ + 2, where ϱ = `Data.ϱ` is ⌊m/2⌋ − 1 truncated at
> zero; so m is even and at least 2.

**Lemma**

$\mathord{\text{D.m}}$ equals $2 \cdot \mathord{\text{D.ϱ}} + 2$.

$$
\mathord{\text{D.m}} = 2 \cdot \mathord{\text{D.ϱ}} + 2
$$

**Lean declaration (line 27)**

```lean
@[grind! .] lemma m_eq_two_mul_varrho_add_two : D.m = 2 * D.ϱ + 2
```

## `Instance 1`

**Typeclass instance**

Given parameter $u$, provide an instance of $\mathord{\text{D.HasLogBound}}\left(u, \mathord{\text{D.ϱ}}, \frac{\mathord{\text{D.logX}}}{2} + \mathord{\text{ite}}\left(u, 2, -4\right)\right)$.

$$
\mathord{\text{D.HasLogBound}}\left(u, \mathord{\text{D.ϱ}}, \frac{\mathord{\text{D.logX}}}{2} + \mathord{\text{ite}}\left(u, 2, -4\right)\right)
$$

**Lean declaration (line 29)**

```lean
instance {u} : D.HasLogBound u D.ϱ (D.logX / 2 + ite u 2 (-4))
```

## `levelNorm_mem_and_notMem_of_mem_Q`

**Lemma**

For any parameter $w$, if ($w$ belongs to $\mathord{\text{ϑ.Q}}$ or $\mathord{\text{star}}\left(w\right)$ belongs to $\mathord{\text{ϑ.Q}}$), then $\uparrow \mathord{\text{ϑ.levelNorm}}$ belongs to $\mathord{\text{w.1}}$ and ($\mathord{\text{D.piGBar}}$ does not belong to $\mathord{\text{w.1}}$ and $\uparrow \mathord{\text{D.N}}$ does not belong to $\mathord{\text{w.1}}$).

$$
\begin{gathered}
\forall\, w, \\
w \in \mathord{\text{ϑ.Q}} \lor \mathord{\text{star}}\left(w\right) \in \mathord{\text{ϑ.Q}}\;\Longrightarrow \\
\uparrow \mathord{\text{ϑ.levelNorm}} \in \mathord{\text{w.1}} \land \mathord{\text{D.piGBar}} \notin \mathord{\text{w.1}} \land \uparrow \mathord{\text{D.N}} \notin \mathord{\text{w.1}}
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma levelNorm_mem_and_notMem_of_mem_Q {w} : w ∈ ϑ.Q ∨ star w ∈ ϑ.Q → ↑ϑ.levelNorm ∈ w.1 ∧ D.piGBar
  ∉ w.1 ∧ ↑D.N ∉ w.1
```

## `levelPlaces`

> The system of places (`LevelPlaces`) formed by the chosen places above g₀, g₁ and the places of
> the modulus Q of ϑ.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 40)**

```lean
def levelPlaces := LevelPlaces.mk _ ϑ.Q D.chosen (↑) (by
  use D.isConjApart_chosen.1.sumElim (by simp) ?_ <;> grind [D.isConjApart_chosen.2, →
    levelNorm_mem_and_notMem_of_mem_Q, chosen, ϑ.6, star_star])
```

## `𝔪`

> The modulus M^c Q, or M^c if b is false; M is the product of the chosen places, Q the
> product of the places of the tame character ϑ.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 46)**

```lean
abbrev 𝔪 c (b := true) := (D.levelPlaces ϑ).levelModulus c b
```

## `nonempty_modulus_places`

**Lemma**

For any parameter $D$, $\mathord{\text{ϑ}}$, $c$, $b$, assuming $c$ is nonzero, $\mathord{\text{Nonempty}}\left(\mathord{@}\mathord{\text{𝔪}}\left(P, D, \mathord{\text{ϑ}}, c, b\right).\mathord{\text{places}}\right)$ holds.

$$
\begin{gathered}
\forall\, D, \mathord{\text{ϑ}}, c, b,\; \left[c\ne 0\right], \\
\mathord{\text{Nonempty}}\left(\mathord{@}\mathord{\text{𝔪}}\left(P, D, \mathord{\text{ϑ}}, c, b\right).\mathord{\text{places}}\right)
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
lemma nonempty_modulus_places {D ϑ c b} [NeZero c] : Nonempty (@𝔪 P D ϑ c b).places
```

## `chosenIdele`

> A chosen finite idele generating the ideal of π̄₀π̄₁ = `Data.piGBar` in Ô, with component 1
> at every place not dividing π̄₀π̄₁.

This declaration is shown in the original Lean. Expected ,, found {.

**Lean declaration (line 54)**

```lean
def chosenIdele :=
  Modulus.generator ⟨span {D.piGBar}, by simp, by simpa [IsChosen] using fun _ ↦ IsChosen.not_star⟩
```

## `ideleA`

> The finite idele α/π_g, with π_g generating (π₀π₁) at the conjugates of the chosen places and 1
> elsewhere; it generates the fractional ideal 𝔞 = 𝔞₀/π₀π₁.

**Definition**

define $\mathord{\text{ideleA}}$ as $\frac{\mathord{\text{WeilData.α}}}{\mathord{\text{star}}\left(\mathord{\text{D.chosenIdele}}\right)}$.

$$
\mathord{\text{ideleA}} = \frac{\mathord{\text{WeilData.α}}}{\mathord{\text{star}}\left(\mathord{\text{D.chosenIdele}}\right)}
$$

**Lean declaration (line 59)**

```lean
def ideleA := WeilData.α / star D.chosenIdele
```

## `piIdele`

> The principal finite idele of E given by the nonzero element π.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 62)**

```lean
def piIdele := principalIdele (.mk0 D.π (by simp) : D.Eˣ)
```

## `piIdele_spec`

**Lemma**

$\mathord{\text{IsSplitSquarefree}}\left(\mathord{\text{D.piPlaces}}, \mathord{\text{D.N}}, \mathord{\text{D.piIdele}}\right)$ holds.

$$
\mathord{\text{IsSplitSquarefree}}\left(\mathord{\text{D.piPlaces}}, \mathord{\text{D.N}}, \mathord{\text{D.piIdele}}\right)
$$

**Lean declaration (line 64)**

```lean
lemma piIdele_spec : IsSplitSquarefree D.piPlaces D.N D.piIdele
```

## `latticeScale`

> For index j, the finite idele (a/ā) raised to ⌈(m−j)/2⌉, exponent zero for j ≥ m, where a is the
> idele `Data.ideleA` = α/π_g.

**Definition**

define $\mathord{\text{latticeScale}}$ as $\mathord{\text{divStar}}\left(\mathord{\text{D.ideleA}}\right)^{\frac{\mathord{\text{D.m}} - j + 1}{2}}$.

$$
\mathord{\text{latticeScale}} = \mathord{\text{divStar}}\left(\mathord{\text{D.ideleA}}\right)^{\frac{\mathord{\text{D.m}} - j + 1}{2}}
$$

**Lean declaration (line 70)**

```lean
def latticeScale := divStar D.ideleA ^ ((D.m - j + 1) / 2)
```

## `indexEquivY`

> For j<m, a bijection from the indices of X_j plus 2ϱ+1−j string indices to those of Y_j:
> explicit for j=0, arbitrary by cardinality otherwise.

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 74)**

```lean
def indexEquivY : ∀ j < D.m, D.X j ⊕ Fin (2 * D.ϱ + 1 - j) ≃ D.Y j
  | 0, _ => D.shape.besselIndexEquiv | _ + 1, _ => Fintype.equivOfCardEq (by simp; grind [n])
```

## `exists_spaceY`

> There is a space with the signs of Y_j that has J = 1 and x = 1 if j ≥ m, and for j < m has
> Gram matrix `gradedGram` and finite frame `gradedLatticeBasis`·k, with k integral and ≡ 1 at the
> chosen places above g.

**Lemma**

There exists parameter of type $\mathord{\text{Space}}\left(\mathord{\text{D.E}}, \mathord{\text{\_}}, \mathord{\text{D.signsY}}\left(j\right)\right)$ $V$ such that (if $\mathord{\text{D.m}}$ is less than or equal to $j$, then $\mathord{\text{V.IsStd}}$ holds) and (For any parameter $h$, $\mathord{\text{V.J}}$ equals $\mathord{\text{gradedGram}}\left(\mathord{\text{D.indexEquivY}}\left(j, h\right), \uparrow \mathord{\text{D.N}}\right)$ and (There exists parameter $k$ such that (For any parameter $x$, $\mathord{\text{intGL.map}}\left(\mathord{\text{reduceAt}}\left(\mathord{\text{D.chosen}}\left(x\right)\right), k\right)$ equals $1$) and $\mathord{\text{V.xFin.1}}$ equals $\mathord{\text{gradedLatticeBasis}}\left(\mathord{\text{D.indexEquivY}}\left(j, h\right), \mathord{\text{D.ideleA}}, \mathord{\text{D.piIdele}}, \mathord{\text{D.latticeScale}}\left(j\right)\right) \cdot \mathord{\text{k.1.1}}$)).

$$
\exists\, V : \mathord{\text{Space}}\left(\mathord{\text{D.E}}, \mathord{\text{\_}}, \mathord{\text{D.signsY}}\left(j\right)\right),\quad \left(\mathord{\text{D.m}} \le j \Longrightarrow \mathord{\text{V.IsStd}}\right) \land \left(\forall\, h,\quad \mathord{\text{V.J}} = \mathord{\text{gradedGram}}\left(\mathord{\text{D.indexEquivY}}\left(j, h\right), \uparrow \mathord{\text{D.N}}\right) \land \left(\exists\, k,\quad \left(\forall\, x,\quad \mathord{\text{intGL.map}}\left(\mathord{\text{reduceAt}}\left(\mathord{\text{D.chosen}}\left(x\right)\right), k\right) = 1\right) \land \mathord{\text{V.xFin.1}} = \mathord{\text{gradedLatticeBasis}}\left(\mathord{\text{D.indexEquivY}}\left(j, h\right), \mathord{\text{D.ideleA}}, \mathord{\text{D.piIdele}}, \mathord{\text{D.latticeScale}}\left(j\right)\right) \cdot \mathord{\text{k.1.1}}\right)\right)
$$

**Lean declaration (line 80)**

```lean
lemma exists_spaceY : ∃ V : Space D.E _ (D.signsY j), (D.m ≤ j → V.IsStd) ∧ ∀ h, V.J = gradedGram
  (D.indexEquivY j h) ↑D.N ∧ ∃ k, (∀ x, intGL.map (reduceAt (D.chosen x)) k = 1) ∧ V.xFin.1 =
  gradedLatticeBasis (D.indexEquivY j h) D.ideleA D.piIdele (D.latticeScale j) * k.1.1
```

## `spaceY`

> The hermitian space Y_j with its adelic frame, hence its lattice 𝖬_j, chosen as in
> `Data.exists_spaceY`.

**Definition**

define $\mathord{\text{spaceY}}$ as $\mathord{\text{D.exists\_spaceY}}\left(j\right).\mathord{\text{choose}}$.

$$
\mathord{\text{spaceY}} = \mathord{\text{D.exists\_spaceY}}\left(j\right).\mathord{\text{choose}}
$$

**Lean declaration (line 95)**

```lean
def spaceY := (D.exists_spaceY j).choose
```

## `isStd_spaceY`

**Typeclass instance**

provide an instance of $\mathord{\text{D.spaceY}}\left(\mathord{\text{D.m}}\right).\mathord{\text{IsStd}}$.

$$
\mathord{\text{D.spaceY}}\left(\mathord{\text{D.m}}\right).\mathord{\text{IsStd}}
$$

**Lean declaration (line 97)**

```lean
instance isStd_spaceY : (D.spaceY D.m).IsStd
```

## `spaceW`

> For index j, the rank r diagonal hermitian space W_j over E whose diagonal entries are the
> signs `Data.signsW` j.

**Abbreviation**

define $\mathord{\text{spaceW}}$ as $\mathord{\text{signedSpace}}\left(\mathord{\text{D.E}}, \mathord{\text{D.signsW}}\left(j\right)\right)$.

$$
\mathord{\text{spaceW}} = \mathord{\text{signedSpace}}\left(\mathord{\text{D.E}}, \mathord{\text{D.signsW}}\left(j\right)\right)
$$

**Lean declaration (line 101)**

```lean
abbrev spaceW := signedSpace D.E (D.signsW j)
```

## `principalForms`

> The space of forms on V of parameter ς (`Data.paramW` = 2ς) fixed by the principal level at
> the chosen places above the primes g₀, g₁ (`Data.g`).

**Abbreviation**

define $\mathord{\text{principalForms}}$ as $\mathord{\text{levelSpace}}\left(\mathord{\text{V.formRep}}\left(\mathord{\text{typeKernel}}\left(\mathord{\text{D.paramW}}, s\right)\right), \mathord{\text{\_}}, \mathord{\text{.comp}}\left(1, \mathord{\text{levelOf.reduction}}\left(\mathord{\text{D.chosen}}, \bot\right)\right)\right)$.

$$
\mathord{\text{principalForms}} = \mathord{\text{levelSpace}}\left(\mathord{\text{V.formRep}}\left(\mathord{\text{typeKernel}}\left(\mathord{\text{D.paramW}}, s\right)\right), \mathord{\text{\_}}, \mathord{\text{.comp}}\left(1, \mathord{\text{levelOf.reduction}}\left(\mathord{\text{D.chosen}}, \bot\right)\right)\right)
$$

**Lean declaration (line 105)**

```lean
abbrev principalForms :=
  levelSpace (V.formRep (typeKernel D.paramW s)) _ (.comp 1 (levelOf.reduction D.chosen ⊥))
```

## `principalRep`

> The complex representation of G = ∏ GL_r(k_w), over the chosen places w above g (k_w the residue
> field), on the forms on V of principal level
> K(g), acting through reduction at these places.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 111)**

```lean
def principalRep : Representation ℂ D.G (D.principalForms V) := levelRep _ _ (.id _) (by simp)
```

## `goodForms`

> The good forms on V: the image of the idempotent e₀ of ℂ[𝖦] acting on forms of principal
> level at the chosen places above g.

**Definition**

define $\mathord{\text{goodForms}}$ as $\mathord{\text{D.principalRep}}\left(V\right).\mathord{\text{asAlgebraHom}}\left(\mathord{\text{D.e₀}}\right).\mathord{\text{range}}$.

$$
\mathord{\text{goodForms}} = \mathord{\text{D.principalRep}}\left(V\right).\mathord{\text{asAlgebraHom}}\left(\mathord{\text{D.e₀}}\right).\mathord{\text{range}}
$$

**Lean declaration (line 115)**

```lean
def goodForms := ((D.principalRep V).asAlgebraHom D.e₀).range
```

## `rows`

> The rows: the good forms (`Data.goodForms`) on the space Y_0.

**Abbreviation**

define $\mathord{\text{rows}}$ as $\mathord{\text{D.goodForms}}\left(\mathord{\text{D.spaceY}}\left(0\right)\right)$.

$$
\mathord{\text{rows}} = \mathord{\text{D.goodForms}}\left(\mathord{\text{D.spaceY}}\left(0\right)\right)
$$

**Lean declaration (line 118)**

```lean
abbrev rows := D.goodForms (D.spaceY 0)
```

## `rowDim`

> The complex dimension of the space of rows (`Data.rows`), the good forms on Y₀.

**Abbreviation**

define $\mathord{\text{rowDim}}$ as $\mathord{\text{Module.finrank}}\left(\mathbb{C}, \mathord{\text{D.rows}}\right)$.

$$
\mathord{\text{rowDim}} = \mathord{\text{Module.finrank}}\left(\mathbb{C}, \mathord{\text{D.rows}}\right)
$$

**Lean declaration (line 121)**

```lean
abbrev rowDim := Module.finrank ℂ D.rows
```

## `auxPair`

> The j-th auxiliary pair (`AuxPair`) for ϑ: W = W_j, V = I_{r+t}, character μ_j⁰ϑ, places
> `Data.levelPlaces`, and weights read off from ς and w_j.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 125)**

```lean
def auxPair := AuxPair.mk (D.levelPlaces ϑ) _ (D.spaceW j) (.inl (β := Fin D.t)) (fun c ↦
  ite (D.signsW j c = 1) (D.basisNumber c) (D.r - 1 - D.basisNumber c)) (fun τ h ↦
  (D.rowParameter τ (h - 1) - D.rowParameter τ h ⊔ (D.t / 2 - D.w j τ) - 1).toNat)
  (fun τ h ↦ (D.rowParameter τ (D.r - h - 1) ⊓ (-D.w j τ - D.t / 2) - D.rowParameter τ
  (D.r - h) - 1).toNat) (D.liftChar ϑ j) _ _ D.hasWeight_liftChar (by simp_all [liftTamePart,
  levelPlaces, ϑ.5, range_chosen]) (by simp [D.t_odd.pos])
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{D.spaceW}}\left(\mathord{\text{D.m}}\right).\mathord{\text{IsStd}}$.

$$
\mathord{\text{D.spaceW}}\left(\mathord{\text{D.m}}\right).\mathord{\text{IsStd}}
$$

**Lean declaration (line 134)**

```lean
instance : (D.spaceW D.m).IsStd
```

## `varsigma_add_w_gap`

> −w_j(τ) is at distance at least h₂ from the entries of the row parameter: ς(τ,p) + w_j(τ) ≥
> h₂ if p + 1 < k + j, and ≤ −h₂ otherwise.

**Lemma**

For any parameter $\tau$, $p$, $\mathord{\text{ite}}\left(p < \mathord{\text{D.posRank}}\left(j\right), \mathord{\text{D.h₂}} \le \mathord{\text{D.rowParameter}}\left(\tau, p\right) + \mathord{\text{D.w}}\left(j, \tau\right), \mathord{\text{D.rowParameter}}\left(\tau, p\right) + \mathord{\text{D.w}}\left(j, \tau\right) \le -\mathord{\text{D.h₂}}\right)$ holds.

$$
\begin{gathered}
\forall\, \tau, p, \\
\mathord{\text{ite}}\left(p < \mathord{\text{D.posRank}}\left(j\right), \mathord{\text{D.h₂}} \le \mathord{\text{D.rowParameter}}\left(\tau, p\right) + \mathord{\text{D.w}}\left(j, \tau\right), \mathord{\text{D.rowParameter}}\left(\tau, p\right) + \mathord{\text{D.w}}\left(j, \tau\right) \le -\mathord{\text{D.h₂}}\right)
\end{gathered}
$$

**Lean declaration (line 138)**

```lean
lemma varsigma_add_w_gap τ p : ite (p < D.posRank j) (D.h₂ ≤
  D.rowParameter τ p + D.w j τ) (D.rowParameter τ p + D.w j τ ≤ -D.h₂)
```

## `hasGap_signsY_paramW`

**Typeclass instance**

provide an instance of $\mathord{@}\mathord{\text{toHCParam}}\left(\mathord{\text{D.RowIndex}}, \mathord{\text{D.signsY}}\left(0\right), \mathord{\text{D.paramW}}\left(v\right)\right).\mathord{\text{HasGap}}\left(\mathord{\text{D.h}}\right)$.

$$
\mathord{@}\mathord{\text{toHCParam}}\left(\mathord{\text{D.RowIndex}}, \mathord{\text{D.signsY}}\left(0\right), \mathord{\text{D.paramW}}\left(v\right)\right).\mathord{\text{HasGap}}\left(\mathord{\text{D.h}}\right)
$$

**Lean declaration (line 145)**

```lean
instance hasGap_signsY_paramW : (@toHCParam D.RowIndex (D.signsY 0) (D.paramW v)).HasGap D.h
```

## `hasGap_paramW`

**Typeclass instance**

provide an instance of $\mathord{\text{toHCParam}}\left(\mathord{\text{D.signsW}}\left(j\right), \mathord{\text{D.paramW}}\left(v\right)\right).\mathord{\text{HasGap}}\left(\mathord{\text{D.h}}\right)$.

$$
\mathord{\text{toHCParam}}\left(\mathord{\text{D.signsW}}\left(j\right), \mathord{\text{D.paramW}}\left(v\right)\right).\mathord{\text{HasGap}}\left(\mathord{\text{D.h}}\right)
$$

**Lean declaration (line 148)**

```lean
instance hasGap_paramW : (toHCParam (D.signsW j) (D.paramW v)).HasGap D.h
```

## `isCuspKernel_paramW`

> If the doubled parameter `Data.paramW` v has gap h for the signs s at every infinite place
> v, then the product function `typeKernel` on G_∞ for this parameter and s is a cusp kernel
> (`IsCuspKernel`) of order h₂.

**Lemma**

$\mathord{\text{IsCuspKernel}}\left(\mathord{\text{D.h₂}}, \mathord{\text{typeKernel}}\left(\mathord{\text{D.paramW}}, s\right)\right)$ holds.

$$
\mathord{\text{IsCuspKernel}}\left(\mathord{\text{D.h₂}}, \mathord{\text{typeKernel}}\left(\mathord{\text{D.paramW}}, s\right)\right)
$$

**Lean declaration (line 154)**

```lean
lemma isCuspKernel_paramW : IsCuspKernel D.h₂ (typeKernel D.paramW s)
```

## `Instance 3`

**Typeclass instance**

Given parameter $V$, provide an instance of $\mathord{\text{Module.Finite}}\left(\mathbb{C}, \mathord{@}\mathord{\text{D.principalForms}}\left(\mathord{\text{\_}}, s, V\right)\right)$.

$$
\mathord{\text{Module.Finite}}\left(\mathbb{C}, \mathord{@}\mathord{\text{D.principalForms}}\left(\mathord{\text{\_}}, s, V\right)\right)
$$

**Lean declaration (line 157)**

```lean
instance {V} : Module.Finite ℂ (@D.principalForms _ s V)
```

## `Data.isCentralProj_e₀`

> The good idempotent e₀ of the data D is a central self-adjoint idempotent of its group
> algebra.

**Lemma**

For any parameter $P$, parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, $\mathord{\text{IsCentralProj}}\left(\mathord{\text{D.e₀}}\right)$ holds.

$$
\begin{gathered}
\forall\, P,\; D : \mathord{\text{Data}}\left(P\right), \\
\mathord{\text{IsCentralProj}}\left(\mathord{\text{D.e₀}}\right)
\end{gathered}
$$

**Lean declaration (line 166)**

```lean
lemma Data.isCentralProj_e₀ {P} (D : Data P) : IsCentralProj D.e₀
```

## `Data.reflectionSum_mul_e₀`

> Let χ^{M_ω} = 1 and l ≠ 0. A pure tensor over the chosen places above g with one factor ∑
> χ(det h)⁻¹h, summed over the invertible h = 1 + u l, has product zero with the good
> idempotent e₀.

**Lemma**

For any parameter $P$, parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, parameter $x$, parameter $i$, parameter $\chi$, $l$, assuming $\chi^{\mathord{\text{P.Mω}}\left(\mathord{\text{D.s}}\right)}$ equals $1$ (denoted by $\mathord{\text{hχ}}$) and $l$ does not equal $0$ (denoted by $\mathord{\text{hl}}$) and $x\left(i\right)$ equals $\mathord{\text{reflectionSum}}\left(\chi, l\right)$ (denoted by $e$), $\mathord{\text{piTensorElem}}\left(x\right) \cdot \mathord{\text{D.e₀}}$ equals $0$.

$$
\begin{gathered}
\forall\, P,\; D : \mathord{\text{Data}}\left(P\right),\; x,\; i,\; \chi, l,\; \mathord{\text{hχ}} : \chi^{\mathord{\text{P.Mω}}\left(\mathord{\text{D.s}}\right)} = 1,\; \mathord{\text{hl}} : l \ne 0,\; e : x\left(i\right) = \mathord{\text{reflectionSum}}\left(\chi, l\right), \\
\mathord{\text{piTensorElem}}\left(x\right) \cdot \mathord{\text{D.e₀}} = 0
\end{gathered}
$$

**Lean declaration (line 171)**

```lean
lemma Data.reflectionSum_mul_e₀ {P} (D : Data P) {x} i {χ l} (hχ : χ ^ P.Mω D.s = 1) (hl : l ≠ 0)
    (e : x i = reflectionSum χ l) : piTensorElem x * D.e₀ = 0
```

## Lean context

```lean
noncomputable section

variable {P} (D : Data P) (ϑ : D.TameChar) (j : ℕ) {s} (V : Space D.E D.RowIndex s)

namespace Data

open Ideal

variable {P : _} (D : Data P) (j : _) (v) {s : _} [hs : ∀ v, (toHCParam s (D.paramW v)).HasGap D.h]

end Data

open Finset Fint
```
