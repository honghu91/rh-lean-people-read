# Mathematical notes on `AdelicSum.lean`

Source file `src/Lib/Weil/MixedModel/AdelicSum.lean`

Declarations identified: 35.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
> (known result; see Lib.Weil.MixedModel.ZeroTermLaw).
> 
> This file: Schwartz–Bruhat functions at split places, Schrödinger action, spanned by translates of
> the lattice indicator. Adelic Heisenberg datum with vacuum splits as real part plus finite part.

## `integralBox`

> The additive group of finite adelic n-vectors that are integral at every place of S.

**Definition**

define $\mathord{\text{integralBox}}$ as $\mathord{\text{stdLattice}}\left(E, n\right).\mathord{\text{comap}}\left(\mathord{\text{idem}}\left(S\right) \cdot \mathord{\text{.id}}\left(\mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{integralBox}} = \mathord{\text{stdLattice}}\left(E, n\right).\mathord{\text{comap}}\left(\mathord{\text{idem}}\left(S\right) \cdot \mathord{\text{.id}}\left(\mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 28)**

```lean
def integralBox := (stdLattice E n).comap (idem S • .id _)
```

## `boxIndicator`

> The complex-valued indicator function of the finite adelic n-vectors that are integral at
> every place of S.

**Definition**

Given parameter $x$, define $\mathord{\text{boxIndicator}}\left(x\right)$ as $\mathord{\text{ite}}\left(x \in \mathord{\text{integralBox}}\left(n, S\right), \left(1 : \mathbb{C}\right), 0\right)$.

$$
\mathord{\text{boxIndicator}}\left(x\right) = \mathord{\text{ite}}\left(x \in \mathord{\text{integralBox}}\left(n, S\right), \left(1 : \mathbb{C}\right), 0\right)
$$

**Lean declaration (line 32)**

```lean
def boxIndicator x := ite (x ∈ integralBox n S) (1 : ℂ) 0
```

## `IsSchwartzBruhat`

> Ψ is Schwartz–Bruhat above S: it depends only on the components at S, is locally constant,
> and the S-parts of its support lie in a compact set.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 38)**

```lean
@[local grind] class IsSchwartzBruhat (Ψ : (n → 𝔸f E) → ℂ) where
  idem_smul x : Ψ (idem S • x) = Ψ x
  locally_constant : IsLocallyConstant Ψ
  compact_support : ∃ C, IsCompact C ∧ ∀ x, Ψ x ≠ 0 → idem S • x ∈ C
```

## `detOn`

> The homomorphism sending g in GL_n of the finite adeles to the idele equal to det g at the
> places of S and 1 elsewhere.

**Definition**

define $\mathord{\text{detOn}}$ as $\mathord{\text{finIdeleIncl.comp}}\left(\mathord{\text{GeneralLinearGroup.det.comp}}\left(\mathord{\text{cutGL}}\left(\mathord{\text{idem\_mul\_self}}\left(S\right)\right)\right)\right)$ with values of type $\mathord{\text{GL}}\left(n, \mathord{\text{𝔸f}}\left(E\right)\right) \mathbin{\text{→*}} \mathord{\text{𝔸}}\left(E, \mathord{\text{ˣ}}\right)$.

$$
\mathord{\text{detOn}} = \mathord{\text{finIdeleIncl.comp}}\left(\mathord{\text{GeneralLinearGroup.det.comp}}\left(\mathord{\text{cutGL}}\left(\mathord{\text{idem\_mul\_self}}\left(S\right)\right)\right)\right)
$$

**Lean declaration (line 45)**

```lean
@[simps! apply_val_fst] def detOn : GL n (𝔸f E) →* (𝔸 E)ˣ := finIdeleIncl.comp
  (GeneralLinearGroup.det.comp (cutGL (idem_mul_self S)))
```

## `cosetIndicator`

> The indicator function of the finite adelic vectors x such that t⁻¹(x − z) is integral at
> every place of S.

**Abbreviation**

Given parameter of type $\mathord{\text{𝔸f}}\left(E, \mathord{\text{ˣ}}\right)$ $t$, parameter $z$, $x$, define $\mathord{\text{cosetIndicator}}\left(t, z, x\right)$ as $\mathord{\text{boxIndicator}}\left(n, S, t^{-1}.1 \cdot \left(x - z\right)\right)$.

$$
\mathord{\text{cosetIndicator}}\left(t, z, x\right) = \mathord{\text{boxIndicator}}\left(n, S, t^{-1}.1 \cdot \left(x - z\right)\right)
$$

**Lean declaration (line 50)**

```lean
abbrev cosetIndicator (t : (𝔸f E)ˣ) z x := boxIndicator n S (t⁻¹.1 • (x - z))
```

## `boxIndicator_apply`

**Lemma**

For any parameter $x$, $\mathord{\text{boxIndicator}}\left(n, S, x\right)$ equals $\mathord{\text{ite}}\left(x \in \mathord{\text{integralBox}}\left(n, S\right), 1, 0\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{boxIndicator}}\left(n, S, x\right) = \mathord{\text{ite}}\left(x \in \mathord{\text{integralBox}}\left(n, S\right), 1, 0\right)
\end{gathered}
$$

**Lean declaration (line 55)**

```lean
@[simp] lemma boxIndicator_apply x : boxIndicator n S x = ite (x ∈ integralBox n S) 1 0
```

## `mem_integralBox`

**Lemma**

For any parameter $x$, $x$ belongs to $\mathord{\text{integralBox}}\left(n, S\right)$ if and only if (For any parameter $i$, $\mathord{\text{idem}}\left(S\right) \cdot x\left(i\right)$ belongs to $\mathord{\text{Ô}}\left(E\right)$).

$$
\begin{gathered}
\forall\, x, \\
x \in \mathord{\text{integralBox}}\left(n, S\right) \iff \left(\forall\, i,\quad \mathord{\text{idem}}\left(S\right) \cdot x\left(i\right) \in \mathord{\text{Ô}}\left(E\right)\right)
\end{gathered}
$$

**Lean declaration (line 61)**

```lean
lemma mem_integralBox {x} : x ∈ integralBox n S ↔ ∀ i, idem S * x i ∈ Ô E
```

## `isOpen_integralBox`

**Lemma**

$\mathord{\text{integralBox}}\left(n, S\right).\mathord{\text{IsOpen}}$ holds.

$$
\mathord{\text{integralBox}}\left(n, S\right).\mathord{\text{IsOpen}}
$$

**Lean declaration (line 64)**

```lean
lemma isOpen_integralBox : (integralBox n S).IsOpen
```

## `detOn_apply`

**Lemma**

For any parameter $w$, $\mathord{\text{detOn}}\left(S, \mathord{\text{g.1}}\right).1.2\left(w\right)$ equals $\mathord{\text{ite}}\left(w \in S, \mathord{\text{g.atPlace}}\left(w\right).1.\mathord{\text{det}}, 1\right)$.

$$
\begin{gathered}
\forall\, w, \\
\mathord{\text{detOn}}\left(S, \mathord{\text{g.1}}\right).1.2\left(w\right) = \mathord{\text{ite}}\left(w \in S, \mathord{\text{g.atPlace}}\left(w\right).1.\mathord{\text{det}}, 1\right)
\end{gathered}
$$

**Lean declaration (line 66)**

```lean
@[simp] lemma detOn_apply w : (detOn S g.1).1.2 w = ite (w ∈ S) (g.atPlace w).1.det 1
```

## `detOn_eq_prod`

**Lemma**

For any parameter of type $\mathord{\text{Finset}}\left(\mathord{\text{\_}}\right)$ $S$, $\mathord{\text{detOn}}\left(S, \mathord{\text{g.1}}\right)$ equals $\prod_{w \in S} \mathord{\text{locFullIdele}}\left(w, \mathord{\text{g.atPlace}}\left(w\right).\mathord{\text{det}}\right)$.

$$
\begin{gathered}
\forall\, S : \mathord{\text{Finset}}\left(\mathord{\text{\_}}\right), \\
\mathord{\text{detOn}}\left(S, \mathord{\text{g.1}}\right) = \prod_{w \in S} \mathord{\text{locFullIdele}}\left(w, \mathord{\text{g.atPlace}}\left(w\right).\mathord{\text{det}}\right)
\end{gathered}
$$

**Lean declaration (line 70)**

```lean
lemma detOn_eq_prod (S : Finset _) : detOn S g.1 = ∏ w ∈ S, locFullIdele w (g.atPlace w).det
```

## `schrodingerAct`

> The Schrödinger model above S: y acts on functions by Ψ ↦ (x ↦ χ(½ y*(2x + y)_S) Ψ(x + y)),
> where χ(z) = ψ_f(ȷ α ᾱ z).

This declaration is shown in the original Lean. Expected ), found ⬝.

**Lean declaration (line 90)**

```lean
def schrodingerAct [WeilData E] (y : n → 𝔸f E) : Module.End ℂ ((n → 𝔸f E) → ℂ) :=
  .pi fun x ↦ psi₀ E (half * star y ⬝ᵥ idem S • (x + (x + y))) • .proj (x + y)
```

## `schrodingerComb`

> The linear map sending finitely supported coefficients c_y to the function ∑ c_y
> `schrodingerAct` S y applied to the indicator of vectors integral on S.

**Abbreviation**

Given an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available, define $\mathord{\text{schrodingerComb}}$ as $\mathord{\text{Finsupp.lift}}\left(\mathord{\text{\_}}, \mathbb{C}, \mathord{\text{\_}}, \left(\mathord{\text{schrodingerAct}}\left(S, \mathord{\cdot}, \mathord{\text{boxIndicator}}\left(n, S\right)\right)\right)\right)$.

$$
\mathord{\text{schrodingerComb}} = \mathord{\text{Finsupp.lift}}\left(\mathord{\text{\_}}, \mathbb{C}, \mathord{\text{\_}}, \left(\mathord{\text{schrodingerAct}}\left(S, \mathord{\cdot}, \mathord{\text{boxIndicator}}\left(n, S\right)\right)\right)\right)
$$

**Lean declaration (line 95)**

```lean
abbrev schrodingerComb [WeilData E] := Finsupp.lift _ ℂ _ (schrodingerAct S · (boxIndicator n S))
```

## `localInner`

> The inner product ∫ conj(Ψ) Ψ′ over the finite adelic vectors integral off S, for the Haar
> measure giving Ô^n mass one.

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 99)**

```lean
def localInner (Ψ Ψ' : _ → ℂ) := ∫ x in integralBox n Sᶜ, conj (Ψ x) * Ψ' x ∂latticeMeasure E n
```

## `integralBox_compl_inter`

**Lemma**

$\mathord{\text{SetLike.coe}}\left(\mathord{\text{integralBox}}\left(n, \mathord{\text{Sᶜ}}\right)\right) \cap \mathord{\text{integralBox}}\left(n, S\right)$ equals $\mathord{\text{stdLattice}}\left(E, n\right)$.

$$
\mathord{\text{SetLike.coe}}\left(\mathord{\text{integralBox}}\left(n, \mathord{\text{Sᶜ}}\right)\right) \cap \mathord{\text{integralBox}}\left(n, S\right) = \mathord{\text{stdLattice}}\left(E, n\right)
$$

**Lean declaration (line 104)**

```lean
lemma integralBox_compl_inter : SetLike.coe (integralBox n Sᶜ) ∩ integralBox n S =
  stdLattice E n
```

## `isLocallyConstant_psi₀`

**Lemma**

assuming an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available, $\mathord{\text{IsLocallyConstant}}\left(\mathord{\text{psi₀}}\left(E\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{WeilData}}\left(E\right)\right], \\
\mathord{\text{IsLocallyConstant}}\left(\mathord{\text{psi₀}}\left(E\right)\right)
\end{gathered}
$$

**Lean declaration (line 107)**

```lean
lemma isLocallyConstant_psi₀ [WeilData E] :
    IsLocallyConstant (psi₀ E)
```

## `isSchwartzBruhat_boxIndicator`

**Typeclass instance**

provide an instance of $\mathord{\text{IsSchwartzBruhat}}\left(S, \mathord{\text{boxIndicator}}\left(n, S\right)\right)$.

$$
\mathord{\text{IsSchwartzBruhat}}\left(S, \mathord{\text{boxIndicator}}\left(n, S\right)\right)
$$

**Lean declaration (line 111)**

```lean
instance isSchwartzBruhat_boxIndicator : IsSchwartzBruhat S (boxIndicator n S)
```

## `comp`

**Lemma**

For any parameter $m$, parameter of type $\mathord{\text{Matrix}}\left(n, m, \mathord{\text{\_}}\right)$ $A$, parameter $B$, parameter $y$, assuming $m$ is a finite type and For any parameter $y$, $B \cdot \mathord{\text{ᵥ}}\left(A\right) \cdot \mathord{\text{ᵥ}}\left(y\right)$ equals $y$ (denoted by $k$), $\mathord{\text{IsSchwartzBruhat}}\left(S, \left(\Psi \mathbin{<\!|} A \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right) + y\right)\right)$ holds.

$$
\begin{gathered}
\forall\, m,\; \left[\mathord{\text{Fintype}}\left(m\right)\right],\; A : \mathord{\text{Matrix}}\left(n, m, \mathord{\text{\_}}\right),\; B,\; k : \forall\, y,\quad B \cdot \mathord{\text{ᵥ}}\left(A\right) \cdot \mathord{\text{ᵥ}}\left(y\right) = y,\; y, \\
\mathord{\text{IsSchwartzBruhat}}\left(S, \left(\Psi \mathbin{<\!|} A \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right) + y\right)\right)
\end{gathered}
$$

**Lean declaration (line 117)**

```lean
lemma comp {m} [Fintype m] {A : Matrix n m _} B (k : ∀ y, B *ᵥ A *ᵥ y = y) y :
    IsSchwartzBruhat S (Ψ <| A *ᵥ · + y)
```

## `comp_add`

**Typeclass instance**

Given parameter $y$, provide an instance of $\mathord{\text{IsSchwartzBruhat}}\left(S, \left(\Psi \mathbin{<\!|} \mathord{\cdot} + y\right)\right)$.

$$
\mathord{\text{IsSchwartzBruhat}}\left(S, \left(\Psi \mathbin{<\!|} \mathord{\cdot} + y\right)\right)
$$

**Lean declaration (line 121)**

```lean
instance comp_add y :
  IsSchwartzBruhat S (Ψ <| · + y)
```

## `comp_mulVec`

**Typeclass instance**

Given parameter of type $\mathord{\text{GL}}\left(n, \mathord{\text{\_}}\right)$ $g$, provide an instance of $\mathord{\text{IsSchwartzBruhat}}\left(S, \left(\Psi \mathbin{<\!|} \mathord{\text{g.1}} \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right)\right)$.

$$
\mathord{\text{IsSchwartzBruhat}}\left(S, \left(\Psi \mathbin{<\!|} \mathord{\text{g.1}} \cdot \mathord{\text{ᵥ}}\left(\mathord{\cdot}\right)\right)\right)
$$

**Lean declaration (line 124)**

```lean
instance comp_mulVec (g : GL n _) :
  IsSchwartzBruhat S (Ψ <| g.1 *ᵥ ·)
```

## `eq_sum_cosetIndicator`

> Let Ψ be Schwartz–Bruhat above S and t a finite idele, with Ψ(x+y) = Ψ(x) when Ψ(x) ≠ 0 and
> t⁻¹y is integral on S. Then Ψ is a finite sum of Ψ(q) times the coset functions `cosetIndicator`
> S t q, all Ψ(q) ≠ 0.

**Lemma**

For any parameter $t$, assuming For any parameter $x$, if $\Psi\left(x\right)$ does not equal $0$, then For any parameter $y$, if $t^{-1}.1 \cdot \left(y - x\right)$ belongs to $\mathord{\text{integralBox}}\left(n, S\right)$, then $\Psi\left(y\right)$ equals $\Psi\left(x\right)$ (denoted by $\mathord{\text{per}}$), There exists parameter $A$ such that (For any parameter $q$, if $q$ belongs to $A$, then $\Psi\left(q\right)$ does not equal $0$) and $\Psi$ equals $\sum_{q \in A} \Psi\left(q\right) \cdot \mathord{\text{cosetIndicator}}\left(S, t, q\right)$.

$$
\begin{gathered}
\forall\, t,\; \mathord{\text{per}} : \forall\, x,\quad \Psi\left(x\right) \ne 0 \Longrightarrow \left(\forall\, y,\quad t^{-1}.1 \cdot \left(y - x\right) \in \mathord{\text{integralBox}}\left(n, S\right) \Longrightarrow \Psi\left(y\right) = \Psi\left(x\right)\right), \\
\exists\, A,\quad \left(\forall\, q,\quad q \in A \Longrightarrow \Psi\left(q\right) \ne 0\right) \land \Psi = \sum_{q \in A} \Psi\left(q\right) \cdot \mathord{\text{cosetIndicator}}\left(S, t, q\right)
\end{gathered}
$$

**Lean declaration (line 130)**

```lean
lemma eq_sum_cosetIndicator t (per : ∀ x, Ψ x ≠ 0 → ∀ y, t⁻¹.1 • (y - x) ∈ integralBox n S → Ψ y =
  Ψ x) :
  ∃ A, (∀ q ∈ A, Ψ q ≠ 0) ∧ Ψ = ∑ q ∈ A, Ψ q • cosetIndicator S t q
```

## `integrableOn`

**Lemma**

For any parameter $F$, parameter of type $\mathord{\text{Continuous}}\left(F\right)$ $f$, $\mathord{\text{IntegrableOn}}\left(x \mapsto F\left(x\right) \cdot \Psi\left(x\right), \mathord{\text{integralBox}}\left(n, \mathord{\text{Sᶜ}}\right), \mathord{\text{latticeMeasure}}\,\ldots\right)$ holds.

$$
\begin{gathered}
\forall\, F,\; f : \mathord{\text{Continuous}}\left(F\right), \\
\mathord{\text{IntegrableOn}}\left(x \mapsto F\left(x\right) \cdot \Psi\left(x\right), \mathord{\text{integralBox}}\left(n, \mathord{\text{Sᶜ}}\right), \mathord{\text{latticeMeasure}}\,\ldots\right)
\end{gathered}
$$

**Lean declaration (line 143)**

```lean
lemma integrableOn {F} (f : Continuous F) : IntegrableOn (fun x ↦ F x * Ψ x) (integralBox n Sᶜ)
  (latticeMeasure ..)
```

## `mem_of_cosets`

> A Schwartz–Bruhat function Ψ above S lies in a subspace P if each y with Ψ(y) ≠ 0 has a
> neighbourhood U such that P contains every coset function for (t, z), t an integral idele,
> whose coset has S-parts in U.

**Lemma**

For any parameter of type $\mathord{\text{Submodule}}\left(\mathbb{C}, \mathord{\text{\_}}\right)$ $P$, assuming For any parameter $y$, if $\Psi\left(y\right)$ does not equal $0$, then There exists parameter $U$ such that $U$ belongs to $\mathord{\text{nhds}}\left(y\right)$ and (For any parameter $t$, $z$, if $\mathord{\text{t.1}}$ belongs to $\mathord{\text{Ô}}\left(E\right)$ and (For any parameter $x$, if $t^{-1}.1 \cdot \left(x - z\right)$ belongs to $\mathord{\text{integralBox}}\left(n, S\right)$, then $\mathord{\text{idem}}\left(S\right) \cdot x$ belongs to $U$), then $\mathord{\text{cosetIndicator}}\left(S, t, z\right)$ belongs to $P$) (denoted by $h$), $\Psi$ belongs to $P$.

$$
\begin{gathered}
\forall\, P : \mathord{\text{Submodule}}\left(\mathbb{C}, \mathord{\text{\_}}\right),\; h : \forall\, y,\quad \Psi\left(y\right) \ne 0 \Longrightarrow \left(\exists\, U,\quad U \in \mathord{\text{nhds}}\left(y\right) \land \left(\forall\, t, z,\quad \mathord{\text{t.1}} \in \mathord{\text{Ô}}\left(E\right) \Longrightarrow \left(\forall\, x,\quad t^{-1}.1 \cdot \left(x - z\right) \in \mathord{\text{integralBox}}\left(n, S\right) \Longrightarrow \mathord{\text{idem}}\left(S\right) \cdot x \in U\right) \Longrightarrow \mathord{\text{cosetIndicator}}\left(S, t, z\right) \in P\right)\right), \\
\Psi \in P
\end{gathered}
$$

**Lean declaration (line 151)**

```lean
lemma mem_of_cosets (P : Submodule ℂ _) (h : ∀ y, Ψ y ≠ 0 → ∃ U ∈ nhds y, ∀ t z, t.1 ∈ Ô E → (∀ x,
  t⁻¹.1 • (x - z) ∈ integralBox n S → idem S • x ∈ U) → cosetIndicator S t z ∈ P) : Ψ ∈ P
```

## `Instance 1`

**Typeclass instance**

Given parameter $t$, parameter of type $n \to \mathord{\text{\_}}$ $z$, provide an instance of $\mathord{\text{IsSchwartzBruhat}}\left(S, \left(\mathord{\text{cosetIndicator}}\left(S, t, z, \mathord{\cdot}\right)\right)\right)$.

$$
\mathord{\text{IsSchwartzBruhat}}\left(S, \left(\mathord{\text{cosetIndicator}}\left(S, t, z, \mathord{\cdot}\right)\right)\right)
$$

**Lean declaration (line 167)**

```lean
instance (t) (z : n → _) : IsSchwartzBruhat S (cosetIndicator S t z ·)
```

## `idem_mul_star`

**Lemma**

$\mathord{\text{idem}}\left(S\right) \cdot \mathord{\text{star}}\left(\mathord{\text{idem}}\left(S\right)\right)$ equals $0$.

$$
\mathord{\text{idem}}\left(S\right) \cdot \mathord{\text{star}}\left(\mathord{\text{idem}}\left(S\right)\right) = 0
$$

**Lean declaration (line 174)**

```lean
lemma idem_mul_star : idem S * star (idem S) = 0
```

## `idem_conjClosure_eq_add_star`

**Lemma**

$\mathord{\text{idem}}\left(\mathord{\text{S.conjClosure}}\right)$ equals $\mathord{\text{idem}}\left(S\right) + \mathord{\text{star}}\left(\mathord{\text{idem}}\left(S\right)\right)$.

$$
\mathord{\text{idem}}\left(\mathord{\text{S.conjClosure}}\right) = \mathord{\text{idem}}\left(S\right) + \mathord{\text{star}}\left(\mathord{\text{idem}}\left(S\right)\right)
$$

**Lean declaration (line 176)**

```lean
lemma idem_conjClosure_eq_add_star : idem S.conjClosure = idem S + star (idem S)
```

## `schrodingerAct_schrodingerAct`

**Lemma**

For any parameter $y$, $y'$, $\Psi$, $\mathord{\text{schrodingerAct}}\left(S, y, \mathord{\text{schrodingerAct}}\left(S, y', \Psi\right)\right)$ equals $\mathord{\text{stdLattice.finHeis}}\left(E, n\right).\beta\left(\mathord{\text{idem}}\left(\mathord{\text{S.conjClosure}}\right) \cdot y, \mathord{\text{idem}}\left(\mathord{\text{S.conjClosure}}\right) \cdot y'\right) \cdot \mathord{\text{schrodingerAct}}\left(S, y + y', \Psi\right)$.

$$
\begin{gathered}
\forall\, y, y', \Psi, \\
\mathord{\text{schrodingerAct}}\left(S, y, \mathord{\text{schrodingerAct}}\left(S, y', \Psi\right)\right) = \mathord{\text{stdLattice.finHeis}}\left(E, n\right).\beta\left(\mathord{\text{idem}}\left(\mathord{\text{S.conjClosure}}\right) \cdot y, \mathord{\text{idem}}\left(\mathord{\text{S.conjClosure}}\right) \cdot y'\right) \cdot \mathord{\text{schrodingerAct}}\left(S, y + y', \Psi\right)
\end{gathered}
$$

**Lean declaration (line 182)**

```lean
lemma schrodingerAct_schrodingerAct y y' Ψ : schrodingerAct S y (schrodingerAct S y' Ψ) =
  (stdLattice.finHeis E n).β
  (idem S.conjClosure • y) (idem S.conjClosure • y') • schrodingerAct S (y + y') Ψ
```

## `schrodingerAct_boxIndicator`

**Lemma**

For any parameter $y$, assuming $y$ belongs to $\mathord{\text{integralBox}}\left(n, \mathord{\text{S.conjClosure}}\right)$ (denoted by $\mathord{\text{hy}}$), $\mathord{\text{semichar}}\left(\mathord{\text{idem}}\left(\mathord{\text{S.conjClosure}}\right) \cdot y\right) \cdot \mathord{\text{schrodingerAct}}\left(S, y, \mathord{\text{boxIndicator}}\left(n, S\right)\right)$ equals $\mathord{\text{boxIndicator}}\left(n, S\right)$.

$$
\begin{gathered}
\forall\, y,\; \mathord{\text{hy}} : y \in \mathord{\text{integralBox}}\left(n, \mathord{\text{S.conjClosure}}\right), \\
\mathord{\text{semichar}}\left(\mathord{\text{idem}}\left(\mathord{\text{S.conjClosure}}\right) \cdot y\right) \cdot \mathord{\text{schrodingerAct}}\left(S, y, \mathord{\text{boxIndicator}}\left(n, S\right)\right) = \mathord{\text{boxIndicator}}\left(n, S\right)
\end{gathered}
$$

**Lean declaration (line 188)**

```lean
lemma schrodingerAct_boxIndicator {y} (hy : y ∈ integralBox n S.conjClosure) :
  semichar (idem S.conjClosure • y) • schrodingerAct S y (boxIndicator n S) = boxIndicator n S
```

## `schrodingerAct_idem`

> Let S be disjoint from its conjugate and Ψ Schwartz–Bruhat above S. In the Schrödinger model
> above S, the part of y at the places of S acts on Ψ by translation, giving x ↦ Ψ(x + y).

**Lemma**

For any parameter $y$, $\mathord{\text{schrodingerAct}}\left(S, \mathord{\text{idem}}\left(S\right) \cdot y, \Psi\right)$ equals $\left(\Psi \mathbin{<\!|} \mathord{\cdot} + y\right)$.

$$
\begin{gathered}
\forall\, y, \\
\mathord{\text{schrodingerAct}}\left(S, \mathord{\text{idem}}\left(S\right) \cdot y, \Psi\right) = \left(\Psi \mathbin{<\!|} \mathord{\cdot} + y\right)
\end{gathered}
$$

**Lean declaration (line 200)**

```lean
lemma schrodingerAct_idem y : schrodingerAct S (idem S • y) Ψ = (Ψ <| · + y)
```

## `schrodingerAct_star`

> Let S be disjoint from its conjugate and Ψ Schwartz–Bruhat above S. In the Schrödinger model
> above S, the part of y at the conjugate places multiplies Ψ(x) by ψ_f(ȷαᾱ y*x_S), x_S the
> part of x at S.

This declaration is shown in the original Lean. Expected ), found ⬝.

**Lean declaration (line 207)**

```lean
lemma schrodingerAct_star y : schrodingerAct S (star (idem S) • y) Ψ = fun x ↦
  psi₀ E (star y ⬝ᵥ idem S • x) * Ψ x := by
  simp
  grind [zero_smul]
```

## `Instance 2`

**Typeclass instance**

Given parameter $y$, provide an instance of $\mathord{\text{IsSchwartzBruhat}}\left(S, \mathord{\text{schrodingerAct}}\left(S, y, \Psi\right)\right)$.

$$
\mathord{\text{IsSchwartzBruhat}}\left(S, \mathord{\text{schrodingerAct}}\left(S, y, \Psi\right)\right)
$$

**Lean declaration (line 212)**

```lean
instance (y) : IsSchwartzBruhat S (schrodingerAct S y Ψ)
```

## `_root_.Space.exists_schrodingerComb_eq`

> If S is disjoint from S̄, every Schwartz–Bruhat function Ψ above S is a finite linear
> combination of the functions `schrodingerAct` S y applied to the indicator of the vectors integral
> on S.

**Lemma**

For any parameter of type $\mathord{\text{IsSchwartzBruhat}}\left(S, \Phi\right)$ $h$, $\Phi$ belongs to $\mathord{\text{schrodingerComb}}\left(S\right).\mathord{\text{range}}$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsSchwartzBruhat}}\left(S, \Phi\right), \\
\Phi \in \mathord{\text{schrodingerComb}}\left(S\right).\mathord{\text{range}}
\end{gathered}
$$

**Lean declaration (line 218)**

```lean
lemma _root_.Space.exists_schrodingerComb_eq (h : IsSchwartzBruhat S Φ) :
  Φ ∈ (schrodingerComb S).range
```

## `WeilData.conj_scaleIdele_mul`

**Lemma**

For any parameter $w$, $\mathord{\text{starRingEnd}}\left(\mathbb{C}, \mathord{\text{scaleIdele}}\left(E\right).1.1\left(w\right)\right) \cdot \mathord{\text{scaleIdele}}\left(E\right).1.1\left(w\right) \cdot \left(2 \cdot \pi \cdot \Phi\left(w, j\right).\mathord{\text{im}}\right)$ equals $1$.

$$
\begin{gathered}
\forall\, w, \\
\mathord{\text{starRingEnd}}\left(\mathbb{C}, \mathord{\text{scaleIdele}}\left(E\right).1.1\left(w\right)\right) \cdot \mathord{\text{scaleIdele}}\left(E\right).1.1\left(w\right) \cdot \left(2 \cdot \pi \cdot \Phi\left(w, j\right).\mathord{\text{im}}\right) = 1
\end{gathered}
$$

**Lean declaration (line 239)**

```lean
lemma WeilData.conj_scaleIdele_mul w :
  starRingEnd ℂ ((scaleIdele E).1.1 w) * (scaleIdele E).1.1 w * (2 * π * (Φ w j).im) =
  1
```

## `realSigns`

> The sign function on pairs (infinite place, coordinate) that returns the sign of the
> coordinate, ignoring the place.

**Abbreviation**

define $\mathord{\text{realSigns}}$ as $p \mapsto s\left(\mathord{\text{p.2}}\right)$ with values of type $\mathord{\text{InfinitePlace}}\left(E\right) \times n \to \mathord{\text{ℤˣ}}$.

$$
\mathord{\text{realSigns}} = p \mapsto s\left(\mathord{\text{p.2}}\right)
$$

**Lean declaration (line 250)**

```lean
abbrev realSigns : InfinitePlace E × n → ℤˣ := fun p ↦ s p.2
```

## `adelicSum`

> The isomorphism (y,z) ↦ κ·(y,z) from complex coordinates times finite adelic vectors onto
> 𝔸^n, under which β is the product of the real and finite bicharacters.

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 254)**

```lean
def adelicSum :
  (adelicHeis E s).OrthogonalSum (realHeis (realSigns E s)) (stdLattice.finHeis E n) vacuumFn where
  equiv.toAddEquiv := by use! fun y i ↦ scaleIdele E * ((y.1 ⟨·, i⟩), y.2 i), fun x ↦
    (fun p ↦ ((scaleIdele E)⁻¹ * x p.2).1 p.1,
    ((scaleIdele E)⁻¹ * x · |>.2)) <;> simp_intro _ [funext_iff, ← mul_add, -fst_mul, -snd_mul]
  beta_equiv := by simp [adelicHeis, realHeis, stdLattice.finHeis, stdAddChar, fourierChar, stdForm,
    signMatrix, ← sum_sub_distrib, map_ofNat, ← sum_neg_distrib, re_eq_add_conj, sum_mul]; grind
    [conj_scaleIdele_mul, im_eq_sub_conj, I_sq, =_ map_star_complex, star_j, starRingEnd_apply]
  vac_equiv := by simp [vacuumFn, finVac, realVac, neg_div, mul_pow, ← conj_mul', mem_stdLattice,
        ↓sum_prod_type_right]; grind [conj_scaleIdele_mul, stdLattice.traceOneAdele]
```

## `mat_mulVec_adelicSum`

**Lemma**

For any parameter of type $G\left(E, s\right)$ $g$, parameter $y$, $\mathord{\text{g.mat}} \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{adelicSum}}\left(E, s\right).\mathord{\text{equiv}}, y\right)$ equals $\mathord{\text{adelicSum}}\left(E, s\right).\mathord{\text{equiv}}\left(\left(\mathord{\text{blockU}}\left(\mathord{\text{g.1}}\right).1.1 \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{y.1}}\right), \mathord{\text{g.2.1.1}} \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{y.2}}\right)\right)\right)$.

$$
\begin{gathered}
\forall\, g : G\left(E, s\right),\; y, \\
\mathord{\text{g.mat}} \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{adelicSum}}\left(E, s\right).\mathord{\text{equiv}}, y\right) = \mathord{\text{adelicSum}}\left(E, s\right).\mathord{\text{equiv}}\left(\left(\mathord{\text{blockU}}\left(\mathord{\text{g.1}}\right).1.1 \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{y.1}}\right), \mathord{\text{g.2.1.1}} \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{y.2}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 267)**

```lean
lemma mat_mulVec_adelicSum (g : G E s) y : g.mat *ᵥ (adelicSum E s).equiv y =
  (adelicSum E s).equiv ((blockU g.1).1.1 *ᵥ
  y.1, g.2.1.1 *ᵥ y.2)
```

## Lean context

```lean
noncomputable section

open NumberField Filter MeasureTheory Matrix ComplexConjugate AddSubgroup QuotientAddGroup
  OpenAddSubgroup Quotient stdLattice Submodule AddChar Set Prod WeilData Finset Fintype Complex
  Real

section

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] (n : Type _) [Fintype n]
  (S : Set (FinPlace E))

attribute [-instance] instIsCharPOfIsLeftCancelAddOfCharP

attribute [-simp] map_smul map_add

variable {n}

variable {S} (g : Gf E n) (hS : S.IsConjDisjoint) {Φ Ψ : (n → _) → ℂ} [hΨ : IsSchwartzBruhat S Ψ]

omit [IsCMField E] [Fintype n] in

attribute [local simp ↓, local grind .] idem_mul_self smul_smul smul_add idem_apply idem_mul_mem_Ô
  mul_add cutGL RingHom.map_det

omit [IsCMField E] [Fintype n] in

omit [IsCMField E] in

end

attribute [-instance] instIsCharPOfIsLeftCancelAddOfCharP

attribute [-simp] map_smul map_add

attribute [local grind] IsSchwartzBruhat

attribute [local simp ↓, local grind .] idem_mul_self smul_smul smul_add idem_apply idem_mul_mem_Ô
  mul_add cutGL RingHom.map_det

variable {E : Type*} [Field E] [CMType E] {n : Type _} [Fintype n] (S : Set (FinPlace E))
  (g : Gf E n) (hS : S.IsConjDisjoint) {Φ Ψ : (n → _) → ℂ} [hΨ : IsSchwartzBruhat S Ψ]

variable {S}

omit [Fintype n] in

namespace IsSchwartzBruhat

end IsSchwartzBruhat

include hS

attribute [local simp] Set.disjoint_left funext_iff

variable [WeilData E]

attribute [local simp, local grind .] schrodingerAct idem_mul_star idem_conjClosure_eq_add_star

namespace IsSchwartzBruhat

end IsSchwartzBruhat

end

variable (E : Type*) [Field E] [CMType E] [WeilData E] {n : Type*}
  [Fintype n] (s : n → ℤˣ)

attribute [-simp] mul_re

attribute [local simp] dotProduct mul_sum fst_sum snd_sum val_scaleIdele_snd psi₀_apply sum_div half
  sum_prod_type

variable {E s}
```
