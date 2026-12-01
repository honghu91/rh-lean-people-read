# Mathematical notes on `FitTwists.lean`

Source file `src/New/Selmer/FitTwists.lean`

Declarations identified: 33.
Declarations shown in the original Lean: 9.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: records of the data and parameters of this proof, names for its objects.
> 
> Set-up for this proof: general results applied to the objects of this proof.
> 
> This file: Adjoint of the Hecke polynomial operator in each Galois-conjugate Petersson product.
> Projecting tested forms to lifts does not increase any conjugate norm. Hecke algebra off the level,
> eigenspaces and their projections on the proof's spaces. Auxiliary theta descent as a map of forms,
> its equivariance and adjoint. Spaces of lifts, ramified and rank-one pairs, budget; what a good
> twist family satisfies.

## `LevelPlaces.LevelForm.innerAt_heckePolyOnForms`

> For a place w ≠ w̄ at which the Hecke polynomial operators `AuxPair.heckePolyOnForms` are
> defined, the adjoint of H_w(X) for the σ-conjugate pairing `LevelPlaces.LevelForm.innerAt` on forms
> on V is H_{w̄}(X'), where X' = σ⁻¹(conj(σX)).

**Lemma**

For any parameter $E$, $r$, $n$, parameter of type $\mathord{\text{AuxPair}}\left(E, r, n\right)$ $O$, parameter $\sigma$, $\varphi$, $\mathord{\text{φ'}}$, parameter $w$, parameter $\mathord{\text{hS}}$, $\mathord{\text{hS'}}$, $X$, assuming $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available and an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available and $r$ is a finite type and $n$ is a finite type and $\mathord{\text{\_}}$ does not equal $w$ (denoted by $\mathord{\text{hw}}$), $\mathord{\text{innerAt}}\left(\sigma, \mathord{\text{O.heckePolyOnForms}}\left(\mathord{\text{hw}}, \mathord{\text{hS}}, X, \varphi\right), \mathord{\text{φ'}}\right)$ equals $\mathord{\text{innerAt}}\left(\sigma, \varphi, \mathord{\text{O.heckePolyOnForms}}\left(\mathord{\text{star\_injective.ne}}\left(\mathord{\text{hw}}\right), \mathord{\text{hS'}}, \mathord{\text{σ.symm}}\left(\mathord{\text{star}}\left(\sigma\left(X\right)\right)\right), \mathord{\text{φ'}}\right)\right)$.

$$
\begin{gathered}
\forall\, E, r, n,\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; \left[\mathord{\text{WeilData}}\left(E\right)\right],\; \left[\mathord{\text{Fintype}}\left(r\right)\right],\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; O : \mathord{\text{AuxPair}}\left(E, r, n\right),\; \sigma, \varphi, \mathord{\text{φ'}},\; w,\; \mathord{\text{hw}} : \mathord{\text{\_}} \ne w,\; \mathord{\text{hS}}, \mathord{\text{hS'}}, X, \\
\mathord{\text{innerAt}}\left(\sigma, \mathord{\text{O.heckePolyOnForms}}\left(\mathord{\text{hw}}, \mathord{\text{hS}}, X, \varphi\right), \mathord{\text{φ'}}\right) = \mathord{\text{innerAt}}\left(\sigma, \varphi, \mathord{\text{O.heckePolyOnForms}}\left(\mathord{\text{star\_injective.ne}}\left(\mathord{\text{hw}}\right), \mathord{\text{hS'}}, \mathord{\text{σ.symm}}\left(\mathord{\text{star}}\left(\sigma\left(X\right)\right)\right), \mathord{\text{φ'}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
lemma LevelPlaces.LevelForm.innerAt_heckePolyOnForms {E r n} [Field E] [CMType E] [WeilData E]
  [Fintype r] [Fintype n] {O : AuxPair E r n} σ φ φ' {w} (hw : _ ≠ w) hS hS' X :
  innerAt σ (O.heckePolyOnForms hw hS X φ) φ' =
  innerAt σ φ (O.heckePolyOnForms (star_injective.ne hw) hS' (σ.symm (star (σ X))) φ')
```

## `AuxPair.groupAlgAction`

> The operator by which e₀, in the group algebra of ∏_{w ∈ M} GL_r(k_w), acts on forms on V
> through the representation `AuxPair.formAction`.

**Abbreviation**

define $\mathord{\text{AuxPair.groupAlgAction}}$ as $\mathord{\text{O.formAction.asAlgebraHom}}\left(\mathord{\text{e₀}}\right)$.

$$
\mathord{\text{AuxPair.groupAlgAction}} = \mathord{\text{O.formAction.asAlgebraHom}}\left(\mathord{\text{e₀}}\right)
$$

**Lean declaration (line 35)**

```lean
noncomputable abbrev AuxPair.groupAlgAction := O.formAction.asAlgebraHom e₀
```

## `AuxPair.IsTested`

> y is orthogonal to Z ∩ im e₀ ∩ ker H_w(X), X = `AuxPair.testValue` w, for every split place w
> off the chosen places, the places of the twist and their conjugates.

**Definition of the proposition**

For any parameter $y$, For any parameter $w$, $\mathord{\text{hw}}$, $\mathord{\text{hS}}$, $y$ belongs to $\left(\mathord{\text{O.groupAlgAction}}\left(\mathord{\text{e₀}}\right).\mathord{\text{range}} \sqcap \mathord{\text{O.heckePolyOnForms}}\left(\left(w := w\right), \mathord{\text{hw}}, \mathord{\text{hS}}, \mathord{\text{O.testValue}}\left(w\right)\right).\mathord{\text{ker}} \sqcap Z\right)\left(\mathord{\text{ᗮ}}\right)$.

$$
\begin{gathered}
\forall\, y, \\
\forall\, w, \mathord{\text{hw}}, \mathord{\text{hS}}, \\
y \in \left(\mathord{\text{O.groupAlgAction}}\left(\mathord{\text{e₀}}\right).\mathord{\text{range}} \sqcap \mathord{\text{O.heckePolyOnForms}}\left(\left(w := w\right), \mathord{\text{hw}}, \mathord{\text{hS}}, \mathord{\text{O.testValue}}\left(w\right)\right).\mathord{\text{ker}} \sqcap Z\right)\left(\mathord{\text{ᗮ}}\right)
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
def AuxPair.IsTested y := ∀ w hw hS,
  y ∈ ((O.groupAlgAction e₀).range ⊓ (O.heckePolyOnForms (w := w) hw hS (O.testValue w)).ker ⊓ Z)ᗮ
```

## `AuxPair.IsTestForm`

> Ξ is integral at every embedding ℂ → ℂ_l and tested (`AuxPair.IsTested`) by Y, the image of the
> idempotent with label X − 1 at each place of M, and Z = ker θ.

**Definition of the proposition**

For any parameter $l$, parameter $\Xi$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{Nat.Prime}}\left(l\right)\right)$ is available, (For any parameter of type $\mathord{\text{PadicPlace}}\left(l\right)$ $j$, $\Xi$ belongs to $\mathord{\text{integralForms}}\left(j\right)$) and $\mathord{\text{O.IsTested}}\left(\mathord{\text{tupleIdem}}\left(r, \mathord{\text{\_}} \mapsto \mathord{\text{.X}} - 1\right), \mathord{\text{O.θ.ker}}, \Xi\right)$ holds.

$$
\begin{gathered}
\forall\, l,\; \left[\mathord{\text{Fact}}\left(\mathord{\text{Nat.Prime}}\left(l\right)\right)\right],\; \Xi, \\
\left(\forall\, j : \mathord{\text{PadicPlace}}\left(l\right),\quad \Xi \in \mathord{\text{integralForms}}\left(j\right)\right) \land \mathord{\text{O.IsTested}}\left(\mathord{\text{tupleIdem}}\left(r, \mathord{\text{\_}} \mapsto \mathord{\text{.X}} - 1\right), \mathord{\text{O.θ.ker}}, \Xi\right)
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
def AuxPair.IsTestForm l [Fact (Nat.Prime l)] Ξ := (∀ j : PadicPlace l, Ξ ∈ integralForms j) ∧
  O.IsTested (tupleIdem r fun _ ↦ .X - 1) O.θ.ker Ξ
```

## `DenominatorLe`

> ‖ι det⟨pr_Z y_a, pr_Z y'_b⟩‖ ≤ exp(rβ dim Z), r = rank W, for all families of dim Z forms
> with y_a integral at every embedding ℂ → ℂ_ℓ, y'_b integral at ι and satisfying `AuxPair.IsTested`
> for e₀ and Z^⊥.

**Definition of the proposition**

For any parameter $\beta$, For any parameter $d$, if $\mathord{\text{finrank}}\left(\mathbb{C}, Z\right)$ equals $d$, then For any parameter of type $\mathord{\text{Fin}}\left(d\right) \to \mathord{\text{\_}}$ $y$, $y'$, if (For any parameter $a$, parameter of type $\mathord{\text{PadicPlace}}\left(\mathord{\text{ℓ}}\right)$ $j$, $y\left(a\right)$ belongs to $\mathord{\text{integralForms}}\left(j\right)$) and (For any parameter $b$, $y'\left(b\right)$ belongs to $\mathord{\text{integralForms}}\left(\left\langle \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{ℂ\_}}\left[\mathord{\text{ℓ}}\right]\right).\mathord{\text{comp}}\left(\mathord{\text{ι.toRingHom}}\right) \right\rangle\right)$ and $\mathord{\text{O.IsTested}}\left(\mathord{\text{e₀}}, \mathord{\text{Zᗮ}}, y'\left(b\right)\right)$ holds), then $\left\lVert \iota\left(\mathord{\text{of}}\left(a, b \mapsto \mathord{\text{inner}}\left(\mathbb{C}, y\left(a\right), \mathord{\text{Z.starProjection}}\left(y'\left(b\right)\right)\right)\right).\mathord{\text{det}}\right) \right\rVert$ is less than or equal to $\mathord{\text{.exp}}\left(d \cdot \left(\mathord{\text{Fintype.card}}\left(r\right) \cdot \beta\right)\right)$.

$$
\begin{gathered}
\forall\, \beta, \\
\forall\, d, \\
\mathord{\text{finrank}}\left(\mathbb{C}, Z\right) = d\;\Longrightarrow \\
\forall\, y, y' : \mathord{\text{Fin}}\left(d\right) \to \mathord{\text{\_}}, \\
\left(\forall\, a,\;j : \mathord{\text{PadicPlace}}\left(\mathord{\text{ℓ}}\right),\quad y\left(a\right) \in \mathord{\text{integralForms}}\left(j\right)\right)\;\Longrightarrow \\
\left(\forall\, b,\quad y'\left(b\right) \in \mathord{\text{integralForms}}\left(\left\langle \mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{ℂ\_}}\left[\mathord{\text{ℓ}}\right]\right).\mathord{\text{comp}}\left(\mathord{\text{ι.toRingHom}}\right) \right\rangle\right) \land \mathord{\text{O.IsTested}}\left(\mathord{\text{e₀}}, \mathord{\text{Zᗮ}}, y'\left(b\right)\right)\right)\;\Longrightarrow \\
\left\lVert \iota\left(\mathord{\text{of}}\left(a, b \mapsto \mathord{\text{inner}}\left(\mathbb{C}, y\left(a\right), \mathord{\text{Z.starProjection}}\left(y'\left(b\right)\right)\right)\right).\mathord{\text{det}}\right) \right\rVert \le \mathord{\text{.exp}}\left(d \cdot \left(\mathord{\text{Fintype.card}}\left(r\right) \cdot \beta\right)\right)
\end{gathered}
$$

**Lean declaration (line 50)**

```lean
def DenominatorLe β := ∀ d, finrank ℂ Z = d → ∀ y y' : Fin d → _,
  (∀ a (j : PadicPlace ℓ), y a ∈ integralForms j) →
  (∀ b, y' b ∈ integralForms ⟨(algebraMap _ ℂ_[ℓ]).comp ι.toRingHom⟩ ∧ O.IsTested e₀ Zᗮ (y' b)) → ‖ι
  (of fun a b ↦ inner ℂ (y a) (Z.starProjection (y' b))).det‖ ≤ .exp (d * (Fintype.card r * β))
```

## `AuxPair.isOfFinOrder_prod_psi_det`

**Lemma**

For any parameter of type $\mathord{\text{O.ChosenGL}}\left(r\right)$ $g$, $\mathord{\text{IsOfFinOrder}}\left(\prod_{i} \mathord{\text{O.ψ}}\left(\mathord{\text{\_}}, g\left(i\right).1.\mathord{\text{det}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, g : \mathord{\text{O.ChosenGL}}\left(r\right), \\
\mathord{\text{IsOfFinOrder}}\left(\prod_{i} \mathord{\text{O.ψ}}\left(\mathord{\text{\_}}, g\left(i\right).1.\mathord{\text{det}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 59)**

```lean
lemma AuxPair.isOfFinOrder_prod_psi_det (g : O.ChosenGL r) :
  IsOfFinOrder (∏ i, O.ψ _ (g i).1.det)
```

## `AuxPair.innerAt_formAction`

> For every automorphism σ of ℂ, the pairing `LevelPlaces.LevelForm.innerAt` at σ on the forms
> `AuxPair.FormV` is invariant under the action `AuxPair.formAction` of the finite group ∏_{w ∈ M}
> GL_r(k_w), k_w the residue field: ⟨gx, gy⟩_σ = ⟨x, y⟩_σ.

**Lemma**

For any parameter $\sigma$, $g$, $x$, $y$, $\mathord{\text{innerAt}}\left(\sigma, \mathord{\text{O.formAction}}\left(g, x\right), \mathord{\text{O.formAction}}\left(g, y\right)\right)$ equals $\mathord{\text{innerAt}}\left(\sigma, x, y\right)$.

$$
\begin{gathered}
\forall\, \sigma, g, x, y, \\
\mathord{\text{innerAt}}\left(\sigma, \mathord{\text{O.formAction}}\left(g, x\right), \mathord{\text{O.formAction}}\left(g, y\right)\right) = \mathord{\text{innerAt}}\left(\sigma, x, y\right)
\end{gathered}
$$

**Lean declaration (line 66)**

```lean
lemma AuxPair.innerAt_formAction σ g x y : innerAt σ (O.formAction g x) (O.formAction g y) =
  innerAt σ x y
```

## `AuxPair.range_groupAlgAction_mem_invtSubmodule`

**Lemma**

For any parameter $f$, assuming For any parameter $g$, $y$, $f\left(\mathord{\text{O.formAction}}\left(g, y\right)\right).1$ equals $\mathord{\text{O.formAction}}\left(g, f\left(y\right)\right).1$ (denoted by $h$), $\mathord{\text{O.groupAlgAction}}\left(\mathord{\text{e₀'}}\right).\mathord{\text{range}}$ belongs to $\mathord{\text{End.invtSubmodule}}\left(f\right)$.

$$
\begin{gathered}
\forall\, f,\; h : \forall\, g, y,\quad f\left(\mathord{\text{O.formAction}}\left(g, y\right)\right).1 = \mathord{\text{O.formAction}}\left(g, f\left(y\right)\right).1, \\
\mathord{\text{O.groupAlgAction}}\left(\mathord{\text{e₀'}}\right).\mathord{\text{range}} \in \mathord{\text{End.invtSubmodule}}\left(f\right)
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma AuxPair.range_groupAlgAction_mem_invtSubmodule {f} (h : ∀ g y, (f (O.formAction g y)).1 =
  (O.formAction g (f y)).1) : (O.groupAlgAction e₀').range ∈
  End.invtSubmodule f
```

## `AuxPair.heckePolyOnForms_comm`

> For places w ≠ w̄ and u ≠ ū at which the Hecke polynomial operators `AuxPair.heckePolyOnForms`
> are defined, H_w(X) and H_u(Y) commute on forms on V, for all X and Y.

**Lemma**

For any parameter $u$, parameter $s$, $X$, $Y$, $y$, assuming $\mathord{\text{star}}\left(u\right)$ does not equal $u$ (denoted by $h$), $\mathord{\text{O.heckePolyOnForms}}\left(\mathord{\text{hw}}, \mathord{\text{hS}}, X, \mathord{\text{O.heckePolyOnForms}}\left(h, s, Y, y\right)\right)$ equals $\mathord{\text{O.heckePolyOnForms}}\left(h, s, Y, \mathord{\text{O.heckePolyOnForms}}\left(\mathord{\text{hw}}, \mathord{\text{hS}}, X, y\right)\right)$.

$$
\begin{gathered}
\forall\, u,\; h : \mathord{\text{star}}\left(u\right) \ne u,\; s, X, Y, y, \\
\mathord{\text{O.heckePolyOnForms}}\left(\mathord{\text{hw}}, \mathord{\text{hS}}, X, \mathord{\text{O.heckePolyOnForms}}\left(h, s, Y, y\right)\right) = \mathord{\text{O.heckePolyOnForms}}\left(h, s, Y, \mathord{\text{O.heckePolyOnForms}}\left(\mathord{\text{hw}}, \mathord{\text{hS}}, X, y\right)\right)
\end{gathered}
$$

**Lean declaration (line 78)**

```lean
lemma AuxPair.heckePolyOnForms_comm {u} (h : star u ≠ u) s X Y y : O.heckePolyOnForms hw hS X
  (O.heckePolyOnForms h s Y y) = O.heckePolyOnForms h s Y (O.heckePolyOnForms hw hS X
  y)
```

## `AuxPair.innerAt_groupAlgAction`

> A central idempotent e₀ of the group algebra of ∏_{w ∈ M} GL_r(k_w) acts on forms on V
> self-adjointly for the class sum metric at every σ: ⟨e₀x, y⟩_σ = ⟨x, e₀y⟩_σ.

**Lemma**

For any parameter of type $\mathord{\text{IsCentralProj}}\left(\mathord{\text{e₀'}}\right)$ $\mathord{\text{he}}$, parameter $\sigma$, $x$, $y$, $\mathord{\text{innerAt}}\left(\sigma, \mathord{\text{O.groupAlgAction}}\left(\mathord{\text{e₀'}}, x\right), y\right)$ equals $\mathord{\text{innerAt}}\left(\sigma, x, \mathord{\text{O.groupAlgAction}}\left(\mathord{\text{e₀'}}, y\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{he}} : \mathord{\text{IsCentralProj}}\left(\mathord{\text{e₀'}}\right),\; \sigma, x, y, \\
\mathord{\text{innerAt}}\left(\sigma, \mathord{\text{O.groupAlgAction}}\left(\mathord{\text{e₀'}}, x\right), y\right) = \mathord{\text{innerAt}}\left(\sigma, x, \mathord{\text{O.groupAlgAction}}\left(\mathord{\text{e₀'}}, y\right)\right)
\end{gathered}
$$

**Lean declaration (line 86)**

```lean
lemma AuxPair.innerAt_groupAlgAction (he : IsCentralProj e₀') σ x y :
    innerAt σ (O.groupAlgAction e₀' x) y = innerAt σ x (O.groupAlgAction e₀' y)
```

## `AuxPair.normSqAt_starProjection_le`

> Let e₀ be a central idempotent and Z a subspace of im e₀ killed by the Hecke polynomial
> H_w(X), X = `AuxPair.testValue` w, w split off the level.
> For a test form y (`AuxPair.IsTested`), orthogonal projection
> onto Z does not increase the class sum norm at any σ.

**Lemma**

For any parameter of type $\mathord{\text{IsCentralProj}}\left(\mathord{\text{e₀'}}\right)$ $\mathord{\text{he}}$, parameter $y$, parameter of type $\mathord{\text{O.IsTested}}\left(\mathord{\text{e₀'}}, \mathord{\text{Z'ᗮ}}, y\right)$ $h$, parameter $\sigma$, assuming $Z'$ is less than or equal to $\mathord{\text{O.groupAlgAction}}\left(\mathord{\text{e₀'}}\right).\mathord{\text{range}} \sqcap \mathord{\text{O.heckePolyOnForms}}\left(\mathord{\text{hw}}, \mathord{\text{hS}}, \mathord{\text{O.testValue}}\left(w\right)\right).\mathord{\text{ker}}$ (denoted by $\mathord{\text{hZ}}$), $\mathord{\text{normSqAt}}\left(\mathord{\text{Z'.starProjection}}\left(y\right), \sigma\right)$ is less than or equal to $\mathord{\text{normSqAt}}\left(y, \sigma\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{he}} : \mathord{\text{IsCentralProj}}\left(\mathord{\text{e₀'}}\right),\; \mathord{\text{hZ}} : Z' \le \mathord{\text{O.groupAlgAction}}\left(\mathord{\text{e₀'}}\right).\mathord{\text{range}} \sqcap \mathord{\text{O.heckePolyOnForms}}\left(\mathord{\text{hw}}, \mathord{\text{hS}}, \mathord{\text{O.testValue}}\left(w\right)\right).\mathord{\text{ker}},\; y,\; h : \mathord{\text{O.IsTested}}\left(\mathord{\text{e₀'}}, \mathord{\text{Z'ᗮ}}, y\right),\; \sigma, \\
\mathord{\text{normSqAt}}\left(\mathord{\text{Z'.starProjection}}\left(y\right), \sigma\right) \le \mathord{\text{normSqAt}}\left(y, \sigma\right)
\end{gathered}
$$

**Lean declaration (line 96)**

```lean
lemma AuxPair.normSqAt_starProjection_le (he : IsCentralProj e₀') (hZ : Z' ≤
  (O.groupAlgAction e₀').range ⊓ (O.heckePolyOnForms hw hS (O.testValue w)).ker) {y} (h :
  O.IsTested e₀' Z'ᗮ y) σ : normSqAt (Z'.starProjection y) σ ≤ normSqAt y σ
```

## `Data.IsSplitOffLevel`

> w is a split place (w̄ ≠ w), and neither w nor w̄ is one of the chosen places over g.

**Definition of the proposition**

For any parameter $w$, $\mathord{\text{w.IsSplit}}$ holds and $w$ does not belong to $\mathord{\text{Set.range}}\left(\mathord{\text{D.chosen}}\right).\mathord{\text{conjClosure}}$.

$$
\begin{gathered}
\forall\, w, \\
\mathord{\text{w.IsSplit}} \land w \notin \mathord{\text{Set.range}}\left(\mathord{\text{D.chosen}}\right).\mathord{\text{conjClosure}}
\end{gathered}
$$

**Lean declaration (line 117)**

```lean
def Data.IsSplitOffLevel w := w.IsSplit ∧ w ∉ (Set.range D.chosen).conjClosure
```

## `Data.heckeAlgebra`

> The Hecke algebra away from g: the families of operators on level g forms of all spaces V
> given by one element of the group algebra of the elements of G_f trivial at the chosen
> places.

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 122)**

```lean
def Data.heckeAlgebra : Subalgebra ℂ (∀ {s} (V : Space _ _ s), End ℂ (D.principalForms V)) where
  carrier := {p | ∃ a, ∀ s V y, asAlgebraHom
    ((V.formRep _).comp (trivialOn _ (.range D.chosen)).subtype) a y.1 = @p s V y}
  mul_mem' | ⟨a, _⟩, ⟨b, _⟩ => ⟨a * b, by simp [*]⟩
  add_mem' | ⟨a, _⟩, ⟨b, _⟩ => ⟨a + b, by simp [*]⟩
  algebraMap_mem' := (⟨· • 1, by simp⟩)
```

## `Data.heckeOperator`

> For x = (w, j), the element of `Data.heckeAlgebra` acting on level g forms of every V by
> T_{w,j}, if w ≠ w̄ and neither is a chosen place; otherwise 0.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 131)**

```lean
noncomputable def Data.heckeOperator (x : FinPlace D.E × ℕ) : D.heckeAlgebra := if h :
  D.IsSplitOffLevel x.1 then ⟨fun _ ↦ .restrict _ fun _ m ↦ heckeSplit_mem_levelSpace h.1 x.2
  (levelSpace_anti (maxCompactAt_le_levelOf h.2) m) levelOf_le_Kf m, heckeGL ((leftRegular ℂ
  _).comp ((atSplit h.1).codRestrict _ (by grind [mem_trivialOn, atPlace_atSplit_of_ne, star_star,
  IsSplitOffLevel])))
  x.2 1, by simp [heckeSplit, heckeGL, heckeFun_sum, MonoidAlgebra.one_def]⟩ else 0
```

## `Data.eigenPart`

> The p-part: forms on V of principal level g on which each Hecke element `Data.heckeOperator` x
> acts by the scalar p(x).

This declaration is shown in the original Lean. Unsupported term ⨅.

**Lean declaration (line 140)**

```lean
noncomputable def Data.eigenPart (p : _ → ℂ) := ⨅ x, ((D.heckeOperator x).1 V).eigenspace (p x)
```

## `Data.isSphericalWith_of_mem_eigenPart`

> If y has Hecke eigensystem p on V, w ≠ w̄ and neither w nor w̄ is a chosen place, then y is
> spherical at w and the Hecke polynomial at X acts on it by ∑_i (−X)^i q^{i(i−1)/2} p(w,i), q
> the norm of w.

**Lemma**

For any parameter of type $\mathord{\text{D.IsSplitOffLevel}}\left(w\right)$ $h$, assuming $y$ belongs to $\mathord{\text{D.eigenPart}}\left(V, p\right)$ (denoted by $\mathord{\text{hy}}$), $\mathord{\text{IsSphericalWith}}\left(\mathord{\text{V.formRep}}\left(\mathord{\text{\_}}\right), \mathord{\text{h.1}}, \left(\mathord{\text{heckePolyEval}}\left(\mathord{\text{D.RowIndex}}, w, \left(p\left(\left\langle w, \mathord{\cdot} \right\rangle\right)\right)\right)\right), \mathord{\text{y.1}}\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hy}} : y \in \mathord{\text{D.eigenPart}}\left(V, p\right),\; h : \mathord{\text{D.IsSplitOffLevel}}\left(w\right), \\
\mathord{\text{IsSphericalWith}}\left(\mathord{\text{V.formRep}}\left(\mathord{\text{\_}}\right), \mathord{\text{h.1}}, \left(\mathord{\text{heckePolyEval}}\left(\mathord{\text{D.RowIndex}}, w, \left(p\left(\left\langle w, \mathord{\cdot} \right\rangle\right)\right)\right)\right), \mathord{\text{y.1}}\right)
\end{gathered}
$$

**Lean declaration (line 145)**

```lean
lemma Data.isSphericalWith_of_mem_eigenPart (hy : y ∈ D.eigenPart V p) (h : D.IsSplitOffLevel w) :
  IsSphericalWith (V.formRep _) h.1 (heckePolyEval D.RowIndex w (p ⟨w, ·⟩)) y.1
```

## `Data.occurringLabels`

> The primitive labels c of degree the rank of V whose idempotent e_c, acting at the place x
> over g, does not kill the p-part of V.

**Definition**

Given parameter $p$, $x$, define $\mathord{\text{Data.occurringLabels}}\left(p, x\right)$ as $\left\{ c \;\middle|\; \mathord{\text{IsPrimitiveLabel}}\left(\mathord{\text{Fintype.card}}\left(\mathord{\text{D.RowIndex}}\right), c\right) \land \left(\exists\, y,\quad y \in \mathord{\text{D.eigenPart}}\left(V, p\right) \land \mathord{\text{asAlgebraHom}}\left(\mathord{\text{D.principalRep}}\left(V\right).\mathord{\text{comp}}\left(\mathord{\text{.mulSingle}}\left(\mathord{\text{\_}}, x\right)\right), \mathord{\text{labelIdem}}\left(\mathord{\text{\_}}, c\right), y\right) \ne 0\right) \right\}$.

$$
\mathord{\text{Data.occurringLabels}}\left(p, x\right) = \left\{ c \;\middle|\; \mathord{\text{IsPrimitiveLabel}}\left(\mathord{\text{Fintype.card}}\left(\mathord{\text{D.RowIndex}}\right), c\right) \land \left(\exists\, y,\quad y \in \mathord{\text{D.eigenPart}}\left(V, p\right) \land \mathord{\text{asAlgebraHom}}\left(\mathord{\text{D.principalRep}}\left(V\right).\mathord{\text{comp}}\left(\mathord{\text{.mulSingle}}\left(\mathord{\text{\_}}, x\right)\right), \mathord{\text{labelIdem}}\left(\mathord{\text{\_}}, c\right), y\right) \ne 0\right) \right\}
$$

**Lean declaration (line 152)**

```lean
def Data.occurringLabels p x := {c | IsPrimitiveLabel (Fintype.card D.RowIndex) c ∧ ∃ y ∈
  D.eigenPart V p, asAlgebraHom ((D.principalRep V).comp (.mulSingle _ x)) (labelIdem _ c) y ≠ 0}
```

## `Data.dvd_card_resField_sub_one`

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 155)**

```lean
lemma Data.dvd_card_resField_sub_one x : let q := .card (ResField (D.chosen x)); 3 ^ 2 ∣ q - 1 ∧
    P.Mω D.s ^ 2 ∣ q - 1 ∧ P.Mω D.s + 1 < q := (card_ResField _).trans (D.q_eq_g x.2.2.2) ▸
  ⟨by grw [← dvd_g_sub_one, Parameters.Mω, ← P.3, pow_add]; lia, D.dvd_g_sub_one _,
  D.nat_lt_of_hasLogBound⟩
```

## `Data.exists_hecke_proj_eigenPart`

> For a system q and finitely many other systems, one Hecke element is 1 on the q-part and 0 on
> the other parts, on all spaces V at once.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 162)**

```lean
lemma Data.exists_hecke_proj_eigenPart q (F : Finset _) : ∃ b : D.heckeAlgebra, ∀ d ∈ insert q F,
  ∀ {s} {V : Space _ _ s}, ∀ y ∈ D.eigenPart V d, b.1 V y = if d = q then y else 0 := F.induction
  ⟨1, by simp⟩ fun e F _ ⟨b, h⟩ ↦ (forall_imp_iff_exists_imp.1 (@funext _ _ e q)).elim fun x m ↦
  ⟨b - (e x - q x)⁻¹ • (b * D.heckeOperator x - q x • b), fun d k _ _ y l ↦ by
    by_cases n : d ∈ insert q F <;> simp +contextual [by simpa [eigenPart] using l, h d, *]
    clear * - k n m; simp_all [← sub_smul]⟩
```

## `Data.commute_heckeAlgebra_principalRep`

**Lemma**

For any parameter of type $\mathord{\text{D.heckeAlgebra}}$ $p$, parameter $x$, $\mathord{\text{Commute}}\left(\mathord{\text{p.1}}\left(V\right), \mathord{\text{D.principalRep}}\left(V\right).\mathord{\text{asAlgebraHom}}\left(x\right)\right)$ holds.

$$
\begin{gathered}
\forall\, p : \mathord{\text{D.heckeAlgebra}},\; x, \\
\mathord{\text{Commute}}\left(\mathord{\text{p.1}}\left(V\right), \mathord{\text{D.principalRep}}\left(V\right).\mathord{\text{asAlgebraHom}}\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 169)**

```lean
lemma Data.commute_heckeAlgebra_principalRep (p : D.heckeAlgebra) x :
  Commute (p.1 V) ((D.principalRep V).asAlgebraHom x)
```

## `Data.heckeOnGood`

> The action of the Hecke algebra `Data.heckeAlgebra` on the good forms of V, the image of e₀, as
> a monoid homomorphism.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 177)**

```lean
noncomputable def Data.heckeOnGood : D.heckeAlgebra →* End ℂ (D.goodForms V) :=
  ⟨⟨fun p ↦ (p.1 V).restrict fun
  | _, ⟨y, rfl⟩ => ⟨_, congr($(commute_heckeAlgebra_principalRep ..) y).symm⟩, rfl⟩, fun _ _ ↦ rfl⟩
```

## `Data.principalRep_mem_eigenPart`

**Lemma**

For any parameter $x$, assuming $y$ belongs to $\mathord{\text{D.eigenPart}}\left(V, p\right)$ (denoted by $\mathord{\text{hy}}$), $\mathord{\text{D.principalRep}}\left(V\right).\mathord{\text{asAlgebraHom}}\left(x, y\right)$ belongs to $\mathord{\text{D.eigenPart}}\left(V, p\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hy}} : y \in \mathord{\text{D.eigenPart}}\left(V, p\right),\; x, \\
\mathord{\text{D.principalRep}}\left(V\right).\mathord{\text{asAlgebraHom}}\left(x, y\right) \in \mathord{\text{D.eigenPart}}\left(V, p\right)
\end{gathered}
$$

**Lean declaration (line 181)**

```lean
lemma Data.principalRep_mem_eigenPart (hy : y ∈ D.eigenPart V p) x :
  (D.principalRep V).asAlgebraHom x y ∈ D.eigenPart V p
```

## `Data.finite_eigenPart`

**Lemma**

For any parameter $N$, $\left\{ p \;\middle|\; N \sqcap \mathord{\text{D.eigenPart}}\left(V, p\right) \ne \bot \right\}.\mathord{\text{Finite}}$ holds.

$$
\begin{gathered}
\forall\, N, \\
\left\{ p \;\middle|\; N \sqcap \mathord{\text{D.eigenPart}}\left(V, p\right) \ne \bot \right\}.\mathord{\text{Finite}}
\end{gathered}
$$

**Lean declaration (line 187)**

```lean
lemma Data.finite_eigenPart N : {p | N ⊓ D.eigenPart V p ≠ ⊥}.Finite
```

## `Data.iSup_eigenPart`

> If the space of forms on V of principal level g is finite-dimensional, it is the sum of its
> simultaneous Hecke eigenspaces, the p-parts.

This declaration is shown in the original Lean. Unsupported term ⨆.

**Lean declaration (line 192)**

```lean
lemma Data.iSup_eigenPart : ⨆ p, D.eigenPart V p = ⊤ := (_root_.map_eq_top_iff (mapIic _)).1
  (top_unique ((IsUnitary.le_span_hecke_eigenvectors (B := innerₛₗ ℂ) ⟨by simp_all,
  V.inner_formRep⟩ (p := D.IsSplitOffLevel) (by grind [IsSplitOffLevel, star_star]) (fun _ h ↦
  levelSpace_anti (maxCompactAt_le_levelOf h.2)) fun w h j ↦ by simpa [heckeOperator, h] using
  ((D.heckeOperator (w, j)).1 V · |>.2)).trans (span_le.2 fun z ⟨h, c, a⟩ ↦ ⟨⟨z, h⟩, mem_iSup_of_mem
  (∑ᶠ h, c ⟨⟨·, h⟩, ·⟩).uncurry (by aesop (add simp [eigenPart, heckeOperator])), rfl⟩)))
```

## `AuxPair.theta_mul_eq_theta_formAction`

> If k stabilises the standard lattice of W and has reduction s at the chosen places above g,
> then (θΞ)(gk) = θ(sΞ)(g) for every form Ξ on V and every adelic g.

**Lemma**

For any parameter $k$, parameter $s$, parameter $\Xi$, $g$, assuming $\mathord{\text{reduceFamily}}\left(\mathord{\text{\_}}, k\right)$ equals $s$ (denoted by $\mathord{\text{hk}}$), $\mathord{\text{O.θ}}\left(\Xi, g \cdot \left(1, \mathord{\text{k.1}}\right)\right)$ equals $\mathord{\text{O.θ}}\left(\mathord{\text{O.formAction}}\left(s, \Xi\right), g\right)$.

$$
\begin{gathered}
\forall\, k,\; s,\; \mathord{\text{hk}} : \mathord{\text{reduceFamily}}\left(\mathord{\text{\_}}, k\right) = s,\; \Xi, g, \\
\mathord{\text{O.θ}}\left(\Xi, g \cdot \left(1, \mathord{\text{k.1}}\right)\right) = \mathord{\text{O.θ}}\left(\mathord{\text{O.formAction}}\left(s, \Xi\right), g\right)
\end{gathered}
$$

**Lean declaration (line 205)**

```lean
lemma AuxPair.theta_mul_eq_theta_formAction k {s} (hk : reduceFamily _ k = s) Ξ g :
  O.θ Ξ (g * (1, k.1)) = O.θ (O.formAction s Ξ) g
```

## `Data.exists_theta_to_principalForms`

> For each j there is a ℂ-linear map from the forms on V_j to the forms of principal level g
> on W_j which, when 1 ≤ j ≤ m, sends Ξ to the auxiliary theta lift θ_jΞ.

**Lemma**

There exists parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{D.principalForms}}\left(\mathord{\text{D.spaceW}}\left(j\right)\right)$ $L$ such that if $j$ belongs to $\mathord{\text{D.LiftIndex}}$, then For any parameter $\Xi$, $L\left(\Xi\right).1.1$ equals $\mathord{\text{D.auxPair}}\left(\mathord{\text{ϑ}}, j\right).\theta\left(\Xi\right)$.

$$
\exists\, L : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{D.principalForms}}\left(\mathord{\text{D.spaceW}}\left(j\right)\right),\quad j \in \mathord{\text{D.LiftIndex}} \Longrightarrow \left(\forall\, \Xi,\quad L\left(\Xi\right).1.1 = \mathord{\text{D.auxPair}}\left(\mathord{\text{ϑ}}, j\right).\theta\left(\Xi\right)\right)
$$

**Lean declaration (line 216)**

```lean
lemma Data.exists_theta_to_principalForms : ∃ L : _ →ₗ[ℂ] D.principalForms (D.spaceW j),
  j ∈ D.LiftIndex → ∀ Ξ, (L Ξ).1.1 = (D.auxPair ϑ j).θ Ξ
```

## `Data.auxLift`

> The map θ_j^* from forms of parameter ς and principal level g on W_j to algebraic forms on V_j,
> adjoint to a map θ_j given by `exists_theta_to_principalForms`; 2ς = `Data.paramW`.

**Definition**

define $\mathord{\text{Data.auxLift}}$ as $\mathord{\text{exists\_theta\_to\_principalForms}}\,\ldots.\mathord{\text{choose.adjoint}}$ with values of type $\mathord{\text{D.principalForms}}\left(\mathord{\text{D.spaceW}}\left(j\right)\right) \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{D.auxPair}}\left(\mathord{\text{ϑ}}, j\right).\mathord{\text{FormV}}$.

$$
\mathord{\text{Data.auxLift}} = \mathord{\text{exists\_theta\_to\_principalForms}}\,\ldots.\mathord{\text{choose.adjoint}}
$$

**Lean declaration (line 226)**

```lean
noncomputable def Data.auxLift : D.principalForms (D.spaceW j) →ₗ[ℂ] (D.auxPair ϑ j).FormV :=
  (exists_theta_to_principalForms ..).choose.adjoint
```

## `Data.RankOneIndex`

> An index set for U(2z): blocks of 12, 4, 4 and 2z − 20 indices, so of 2z elements when z ≥
> 10.

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 231)**

```lean
abbrev Data.RankOneIndex z := (Fin 12 ⊕ Fin 4 ⊕ Fin 4) ⊕ Fin (2 * z - 20)
```

## `Data.goodLift`

> The map θ_j^* for the twist ϑ (`Data.auxLift`), restricted to the good forms of parameter ς
> and principal level g on W_j, with values in forms on V_j.

**Abbreviation**

Given parameter $\mathord{\text{ϑ}}$, $j$, define $\mathord{\text{Data.goodLift}}\left(\mathord{\text{ϑ}}, j\right)$ as $\mathord{\text{D.auxLift}}\left(\mathord{\text{ϑ}}, j\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{D.goodForms}}\left(\mathord{\text{\_}}\right).\mathord{\text{subtype}}\right)$.

$$
\mathord{\text{Data.goodLift}}\left(\mathord{\text{ϑ}}, j\right) = \mathord{\text{D.auxLift}}\left(\mathord{\text{ϑ}}, j\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{D.goodForms}}\left(\mathord{\text{\_}}\right).\mathord{\text{subtype}}\right)
$$

**Lean declaration (line 237)**

```lean
noncomputable abbrev Data.goodLift ϑ j := D.auxLift ϑ j ∘ₗ (D.goodForms _).subtype
```

## `Data.Pair.IsRamified`

> The pair p = (ν, z) is ramified: the tame part of ν is non-trivial exactly
> at the chosen places.

**Definition of the proposition**

For any parameter $D$, parameter of type $\mathord{@}\mathord{\text{Pair}}\left(P, D\right)$ $p$, For any parameter $w$, $\mathord{\text{p.ψ}}\left(w\right)$ does not equal $1$ if and only if $\mathord{\text{D.IsChosen}}\left(w\right)$ holds.

$$
\begin{gathered}
\forall\, D,\; p : \mathord{@}\mathord{\text{Pair}}\left(P, D\right), \\
\forall\, w, \\
\mathord{\text{p.ψ}}\left(w\right) \ne 1 \iff \mathord{\text{D.IsChosen}}\left(w\right)
\end{gathered}
$$

**Lean declaration (line 241)**

```lean
def Data.Pair.IsRamified {D} (p : @Pair P D) := ∀ w, p.ψ w ≠ 1 ↔ D.IsChosen w
```

## `Data.Pair.IsRankOne`

> The pair p = (ν, z) is of rank one for j: m < z ≤ r, 1 ≤ j ≤ m, ν has tame part ω^j, and w_j
> + r − t ≤ c ≤ w_j, where −c is the weight of ν and w_j = `Data.w` j.

**Definition of the proposition**

For any parameter $D$, parameter of type $\mathord{@}\mathord{\text{Pair}}\left(P, D\right)$ $p$, parameter $j$, $\mathord{\text{p.HasLiftRank}}\left(\mathord{\text{RankOneIndex}}\left(\mathord{\text{p.z}}\right)\right)$ holds and ($\mathord{\text{p.z}}$ belongs to $\mathord{\text{Set.Ioc}}\left(\mathord{\text{D.m}}, \mathord{\text{D.r}}\right)$ and (($j$ belongs to $\mathord{\text{D.LiftIndex}}$ and $\mathord{\text{p.ψ}}$ equals $\mathord{\text{D.ω}}^{\left(j : \mathbb{Z}\right)}$) and (For any parameter $v$, $\mathord{\text{p.c}}\left(v\right)$ is less than or equal to $\mathord{\text{D.w}}\left(j, v\right)$ and $\mathord{\text{D.w}}\left(j, v\right) + \mathord{\text{D.r}}$ is less than or equal to $\mathord{\text{p.c}}\left(v\right) + \mathord{\text{D.t}}$))).

$$
\begin{gathered}
\forall\, D,\; p : \mathord{@}\mathord{\text{Pair}}\left(P, D\right),\; j, \\
\mathord{\text{p.HasLiftRank}}\left(\mathord{\text{RankOneIndex}}\left(\mathord{\text{p.z}}\right)\right) \land \mathord{\text{p.z}} \in \mathord{\text{Set.Ioc}}\left(\mathord{\text{D.m}}, \mathord{\text{D.r}}\right) \land \left(j \in \mathord{\text{D.LiftIndex}} \land \mathord{\text{p.ψ}} = \mathord{\text{D.ω}}^{\left(j : \mathbb{Z}\right)}\right) \land \left(\forall\, v,\quad \mathord{\text{p.c}}\left(v\right) \le \mathord{\text{D.w}}\left(j, v\right) \land \mathord{\text{D.w}}\left(j, v\right) + \mathord{\text{D.r}} \le \mathord{\text{p.c}}\left(v\right) + \mathord{\text{D.t}}\right)
\end{gathered}
$$

**Lean declaration (line 245)**

```lean
def Data.Pair.IsRankOne {D} (p : @Pair P D) j := p.HasLiftRank (RankOneIndex p.z) ∧
  p.z ∈ Set.Ioc D.m D.r ∧
  (j ∈ D.LiftIndex ∧ p.ψ = D.ω ^ (j : ℤ)) ∧ ∀ v, p.c v ≤ D.w j v ∧ D.w j v + D.r ≤ p.c v + D.t
```

## `Data.B₀`

> The budget for congruences B₀ = f·a·(log b)³/(mk), a = `Data.a`.

**Abbreviation**

define $\mathord{\text{Data.B₀}}$ as $\frac{\mathord{\text{D.budget}}}{\mathord{\text{D.m}} \cdot \mathord{\text{D.k}}}$.

$$
\mathord{\text{Data.B₀}} = \frac{\mathord{\text{D.budget}}}{\mathord{\text{D.m}} \cdot \mathord{\text{D.k}}}
$$

**Lean declaration (line 250)**

```lean
noncomputable abbrev Data.B₀ := D.budget / (D.m * D.k)
```

## `Data.IsFitFamily`

> Q_ι is prime to ℓ, and for 1 ≤ j ≤ m, at the twists ϑ_ι^j: 𝒵_j and the rank-one lines ℂΞ_p
> of index j have denominators ≤ rγ_ℓ, γ_ℓ with ∑γ_ℓ ≤ B₀; inverse ratios of ramified pairs
> have height ≤ x⁹⁹⁹. Here 𝒵_j is the image of `Data.goodLift`, Ξ_p = `LValueData.trivialLift`,
> denominators are as in `DenominatorLe`, and ratios as in `Data.Pair.ratio`.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 256)**

```lean
structure Data.IsFitFamily (θ : PrimePadicIso → D.MFoldTwist) where
  coprime ι : Nat.Coprime ι.1.1 (θ ι).levelNorm
  denominator_le j : ∃ γ, (∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → T.sum γ ≤ D.B₀) ∧ ∀ ι, DenominatorLe
    ι.2 _ D.e₀ (D.goodLift ((θ ι).powTwist j) j).range (γ ι.1) ∧ ∀ p : D.Pair, ∀ H : p.IsRankOne j,
    DenominatorLe ι.2 _ (tupleIdem _ fun _ ↦
    .X - 1) (ℂ ∙ (p.lValueData H.1 ((θ ι).powTwist j)).trivialLift) (γ ι.1)
  height_le j (p : D.Pair) s : p.IsRamified → HeightLe (D.x ^ 999) fun ι ↦
    (p.ratio ((θ ι).powTwist j) s)⁻¹
```

## Lean context

```lean
open Module Complex Fint LinearMap Matrix MonoidHom Submodule LevelPlaces.LevelForm ComplexOrder Gf
  Representation

variable {E r n} [Field E] [CMType E] [WeilData E] [Fintype r] [Fintype n] {ℓ : ℕ} [Fact ℓ.Prime]
  (ι : ℂ ≃+* PadicAlgCl ℓ) (O : AuxPair E r n) {w} (hw : _ ≠ w) (hS :
  w ∉ O.places.conjClosure) (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV) {e₀' :
  MonoidAlgebra ℂ (O.ChosenGL r)} {Z' : Submodule ℂ O.FormV}

section

omit [WeilData E]

end

variable {P} (D : Data P) {s} (V : Space D.E D.RowIndex s) {p y} {w : _}

variable [Module.Finite ℂ (D.principalForms V)]

open Set MulChar Space Kf AuxPair

variable {E r n : _} [Field E] [CMType E] [WeilData E] [Fintype r] [Fintype n] (O :
  AuxPair E r n) {P : _} (D : Data P) (ϑ : D.TameChar) (j)

variable {P : _} (D : Data P)
```
