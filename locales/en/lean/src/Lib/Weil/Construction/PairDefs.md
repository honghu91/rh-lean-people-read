# Mathematical notes on `PairDefs.lean`

Source file `src/Lib/Weil/Construction/PairDefs.lean`

Declarations identified: 62.
Declarations shown in the original Lean: 10.

See the Lean context at the end for file-level parameters and notation.

> Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
> result; see Lib.Weil.DualPair.PairSplitting).
> 
> Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
> result; see Lib.Weil.DualPair.KernelDecay).
> 
> This file: Space of data, Heisenberg and Weil operators, vacuum, theta functional, projections.
> Heisenberg law, unitarity, continuity, vacuum coefficients, theta product formula for the Weil
> representation. Space of maps between hermitian spaces, Weil action of the pair, theta kernel.

## `𝒮`

> The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
> under the L¹ norm; it depends only on the signs of V.

This declaration is shown in the original Lean. Unsupported symbol ,.

**Lean declaration (line 23)**

```lean
def 𝒮 (_ : Space E n s) := Model (adelicHeis E s) deriving NormedAddCommGroup, NormedSpace ℂ,
  CompleteSpace
```

## `realVec`

> The additive map from ℂ^{places × n} to 𝔸^n that multiplies the coordinates at τ by (2π Im
> τȷ)^(−1/2) and puts zero at the finite places.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 28)**

```lean
def realVec : (InfinitePlace E × n → ℂ) →+ n → 𝔸 E :=
  .mk' (fun y i ↦ ((scaleIdele E).1.1 * (y ⟨·, i⟩), 0)) (by simp [mul_add, funext_iff])
```

## `realCoord`

> The archimedean part of an adelic vector y in Fock coordinates: the complex numbers (2π Im
> τ(ȷ))^{1/2}·y_{i,τ}, indexed by infinite places τ and coordinates i.

**Definition**

Given parameter of type $\mathord{\text{\_}} \times \mathord{\text{\_}}$ $p$, define $\mathord{\text{realCoord}}\left(p\right)$ as $\frac{y\left(\mathord{\text{p.2}}\right).1\left(\mathord{\text{p.1}}\right)}{\mathord{\text{scaleIdele}}\left(E\right).1.1\left(\mathord{\text{p.1}}\right)}$.

$$
\mathord{\text{realCoord}}\left(p\right) = \frac{y\left(\mathord{\text{p.2}}\right).1\left(\mathord{\text{p.1}}\right)}{\mathord{\text{scaleIdele}}\left(E\right).1.1\left(\mathord{\text{p.1}}\right)}
$$

**Lean declaration (line 33)**

```lean
def realCoord (p : _ × _) := (y p.2).1 p.1 / (scaleIdele E).1.1 p.1
```

## `finCoord`

> For an adelic vector y, the finite adelic vector with coordinates α⁻¹ times the finite part
> of y_i, α the finite idele of the Weil data.

**Abbreviation**

Given parameter $i$, define $\mathord{\text{finCoord}}\left(i\right)$ as $\alpha^{-1}.1 \cdot y\left(i\right).2$.

$$
\mathord{\text{finCoord}}\left(i\right) = \alpha^{-1}.1 \cdot y\left(i\right).2
$$

**Lean declaration (line 37)**

```lean
abbrev finCoord i := α⁻¹.1 * (y i).2
```

## `finVec`

> The adelic vector with finite part αx and zero real part, for a finite adelic vector x.

**Definition**

Given parameter of type $n \to \mathord{\text{\_}}$ $x$, parameter $i$, define $\mathord{\text{finVec}}\left(x, i\right)$ as $\left(\left(0, \mathord{\text{α.1}} \cdot x\left(i\right)\right) : \mathord{\text{𝔸}}\left(E\right)\right)$.

$$
\mathord{\text{finVec}}\left(x, i\right) = \left(\left(0, \mathord{\text{α.1}} \cdot x\left(i\right)\right) : \mathord{\text{𝔸}}\left(E\right)\right)
$$

**Lean declaration (line 40)**

```lean
def finVec (x : n → _) i := ((0, α.1 * x i) : 𝔸 E)
```

## `realVec_realCoord_add`

**Lemma**

$\mathord{\text{realVec}}\left(\mathord{\text{realCoord}}\left(y\right)\right) + \left(0, y\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.2}}\right)$ equals $y$.

$$
\mathord{\text{realVec}}\left(\mathord{\text{realCoord}}\left(y\right)\right) + \left(0, y\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.2}}\right) = y
$$

**Lean declaration (line 45)**

```lean
lemma realVec_realCoord_add : realVec (realCoord y) + (0, y · |>.2) =
  y
```

## `adelicSum_real_eq_realVec`

**Lemma**

For any parameter $s$, $y$, $\mathord{\text{adelicSum}}\left(E, \left(n := n\right), s\right).\mathord{\text{equiv}}\left(\left(y, 0\right)\right)$ equals $\mathord{\text{realVec}}\left(y\right)$.

$$
\begin{gathered}
\forall\, s, y, \\
\mathord{\text{adelicSum}}\left(E, \left(n := n\right), s\right).\mathord{\text{equiv}}\left(\left(y, 0\right)\right) = \mathord{\text{realVec}}\left(y\right)
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
@[simp] lemma adelicSum_real_eq_realVec s y : (adelicSum E (n := n) s).equiv (y, 0) =
  realVec y
```

## `adelicHeis_beta_eq_prod`

**Lemma**

$\mathord{\text{adelicHeis}}\left(E, s\right).\beta\left(x, y\right)$ equals $\prod_{i} \mathord{\text{adelicHeis}}\left(E, \mathord{\text{\_}} : \mathord{\text{Unit}} \mapsto s\left(i\right)\right).\beta\left(\mathord{\text{\_}} \mapsto x\left(i\right), \mathord{\text{\_}} \mapsto y\left(i\right)\right)$.

$$
\mathord{\text{adelicHeis}}\left(E, s\right).\beta\left(x, y\right) = \prod_{i} \mathord{\text{adelicHeis}}\left(E, \mathord{\text{\_}} : \mathord{\text{Unit}} \mapsto s\left(i\right)\right).\beta\left(\mathord{\text{\_}} \mapsto x\left(i\right), \mathord{\text{\_}} \mapsto y\left(i\right)\right)
$$

**Lean declaration (line 51)**

```lean
lemma adelicHeis_beta_eq_prod : (adelicHeis E s).β x y = ∏ i, (adelicHeis E fun _ : Unit ↦
  s i).β (fun _ ↦ x i) fun _ ↦ y i
```

## `vacuumFn_eq_prod`

**Lemma**

$\mathord{\text{vacuumFn}}\left(x\right)$ equals $\prod_{i} \mathord{\text{vacuumFn}}\left(\mathord{\text{\_}} : \mathord{\text{Unit}} \mapsto x\left(i\right)\right)$.

$$
\mathord{\text{vacuumFn}}\left(x\right) = \prod_{i} \mathord{\text{vacuumFn}}\left(\mathord{\text{\_}} : \mathord{\text{Unit}} \mapsto x\left(i\right)\right)
$$

**Lean declaration (line 55)**

```lean
lemma vacuumFn_eq_prod : vacuumFn x = ∏ i, vacuumFn fun _ : Unit ↦ x i
```

## `lineTheta`

> For a sign c and an adele a, the number θ(ϱ(a)vac), with θ a chosen theta functional of the
> standard hermitian line of sign c.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 61)**

```lean
def lineTheta c a :=
  (signedSpace E fun _ ↦ c).exists_isThetaFunctional.choose (heisOp (fun () ↦ a) IsVacuum.vacElem)
```

## `exists_isThetaFunctional_signedSpace`

> The standard space of signs s has a theta functional θ with θ(ϱ(x)vac) = ∏_i θ_i(ϱ(x_i)vac)
> for all adelic x, where θ_i is the theta functional chosen on the line of sign s_i.

**Lemma**

There exists parameter $\theta$ such that $\mathord{\text{signedSpace}}\left(E, s\right).\mathord{\text{IsThetaFunctional}}\left(\theta\right)$ holds and (For any parameter $x$, $\theta\left(\mathord{\text{heisOp}}\left(x, \mathord{\text{IsVacuum.vacElem}}\right)\right)$ equals $\prod_{i} \mathord{\text{lineTheta}}\left(s\left(i\right), x\left(i\right)\right)$).

$$
\exists\, \theta,\quad \mathord{\text{signedSpace}}\left(E, s\right).\mathord{\text{IsThetaFunctional}}\left(\theta\right) \land \left(\forall\, x,\quad \theta\left(\mathord{\text{heisOp}}\left(x, \mathord{\text{IsVacuum.vacElem}}\right)\right) = \prod_{i} \mathord{\text{lineTheta}}\left(s\left(i\right), x\left(i\right)\right)\right)
$$

**Lean declaration (line 66)**

```lean
lemma exists_isThetaFunctional_signedSpace : ∃ θ, (signedSpace E s).IsThetaFunctional θ ∧ ∀ x,
  θ (heisOp x IsVacuum.vacElem) = ∏ i,
  lineTheta (s i) (x i)
```

## `IsThetaFunctional.comp`

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 83)**

```lean
lemma IsThetaFunctional.comp {V₁ : Space E _ s'} {θ σ} [RingHomIsometric σ] [RingHomInvPair σ σ]
  (h : V.IsThetaFunctional θ) (T : _ →SL[σ] _) (φ : _ ≃ₜ+ _) (hφ : ∀ x ∈ V₁.ratVectors,
  φ x ∈ V.ratVectors) (hρ : ∀ x v, T (heisOp x v) = heisOp (φ x) (T v)) (h1 :
  modelInner (T IsVacuum.vacElem) (T IsVacuum.vacElem) = 1) : V₁.IsThetaFunctional
  (σ.toSemilinearMap.mkContinuous 1 (by simp) ∘SL θ ∘SL T) := ⟨by simp_all [IsRatInvariant,
  IsThetaFunctional], by rw [← (one_mul _).trans h1, ← h.1.quotMean_eq _ h.2, ← quotMean_comp _
  (.mk' φ _) _ hφ φ.surjective] <;> simp [*, mul_conj', ↓IsRatInvariant.isContPeriodic, h.1]⟩
```

## `heisRep`

> The Heisenberg representation y ↦ ϱ(y) of (𝔸^n, β) on the Banach space 𝒮(V).

**Definition**

define $\mathord{\text{heisRep}}$ as $\mathord{\text{IsVacuum.heisRep}}$ with values of type $\mathord{\text{adelicHeis}}\left(E, s\right).\mathord{\text{Rep}}\left(\mathord{\text{𝒮}}\left(V\right)\right)$.

$$
\mathord{\text{heisRep}} = \mathord{\text{IsVacuum.heisRep}}
$$

**Lean declaration (line 92)**

```lean
def heisRep : (adelicHeis E s).Rep (𝒮 V) := IsVacuum.heisRep
```

## `ϱ`

> For an adelic vector y, the Heisenberg operator ϱ(y) on 𝒮(V): the bounded operator sending c
> to x ↦ β(y,x)c(x−y).

**Abbreviation**

define $\mathord{\text{ϱ}}$ as $\mathord{\text{V.heisRep.ρ}}\left(y\right)$.

$$
\mathord{\text{ϱ}} = \mathord{\text{V.heisRep.ρ}}\left(y\right)
$$

**Lean declaration (line 96)**

```lean
abbrev ϱ := V.heisRep.ρ y
```

## `ω`

> The Weil representation: the homomorphism from the adelic unitary group G to bounded
> operators on 𝒮(V) given by ω(g)c = Δ(g) ∫ c(y) ϱ(gy)vac dy.

**Definition**

define $\omega$ as $\mathord{\text{weilRep}}\left(\mathord{\text{adelicAction}}\right)$ with values of type $G\left(E, s\right) \mathbin{\text{→*}} \mathord{\text{𝒮}}\left(V\right) \mathbin{\text{→L}_{\mathbb{C}}} \mathord{\text{𝒮}}\left(V\right)$.

$$
\omega = \mathord{\text{weilRep}}\left(\mathord{\text{adelicAction}}\right)
$$

**Lean declaration (line 100)**

```lean
def ω : G E s →* 𝒮 V →L[ℂ] 𝒮 V := weilRep adelicAction
```

## `dataInner`

> The bounded sesquilinear form ⟨c, c′⟩ = ∫ c̄ c′ over 𝔸^n on 𝒮(V), conjugate-linear in the
> first variable.

This declaration is shown in the original Lean. Unsupported term ⋆.

**Lean declaration (line 104)**

```lean
def dataInner : 𝒮 V →L⋆[ℂ] 𝒮 V →L[ℂ] ℂ := modelInner
```

## `vacElem`

> The vacuum: the function e (Gaussian times twisted lattice indicator) as an element of 𝒮(V).

**Definition**

define $\mathord{\text{vacElem}}$ as $\mathord{\text{IsVacuum.vacElem}}$ with values of type $\mathord{\text{𝒮}}\left(V\right)$.

$$
\mathord{\text{vacElem}} = \mathord{\text{IsVacuum.vacElem}}
$$

**Lean declaration (line 107)**

```lean
def vacElem : 𝒮 V := IsVacuum.vacElem
```

## `rawTheta`

> The functional θ_s∘ω(g) on 𝒮(V), g a chosen element carrying rational vectors of V to those
> of the standard space of signs s; any chosen theta functional if none exists.

This declaration is shown in the original Lean. Unsupported term if.

**Lean declaration (line 111)**

```lean
def rawTheta : 𝒮 V →L[ℂ] ℂ := if h : ∃ g, ∀ γ ∈ V.ratVectors,
  G.mat g *ᵥ γ ∈ (signedSpace E s).ratVectors then exists_isThetaFunctional_signedSpace.choose ∘L
  V.ω h.choose else V.exists_isThetaFunctional.choose
```

## `θ`

> The theta functional of V: the bounded functional `Space.rawTheta` composed with the
> Heisenberg operator ϱ(0), which is the identity.

**Definition**

define $\theta$ as $\mathord{\text{V.rawTheta}} \circ L\left(\mathord{\text{V.ϱ}}, 0\right)$.

$$
\theta = \mathord{\text{V.rawTheta}} \circ L\left(\mathord{\text{V.ϱ}}, 0\right)
$$

**Lean declaration (line 117)**

```lean
def θ := V.rawTheta ∘L V.ϱ 0
```

## `theta_eq_rawTheta`

> The theta functional θ of V equals the functional `Space.rawTheta`, that is, composing the
> latter with the Heisenberg operator ϱ(0) changes nothing.

**Lemma**

$\mathord{\text{V.θ}}$ equals $\mathord{\text{V.rawTheta}}$.

$$
\mathord{\text{V.θ}} = \mathord{\text{V.rawTheta}}
$$

**Lean declaration (line 121)**

```lean
lemma theta_eq_rawTheta : V.θ = V.rawTheta
```

## `isThetaFunctional_rawTheta`

> The functional `rawTheta` of V is a theta functional for the rational vectors of V: bounded,
> invariant under their Heisenberg operators, with |rawTheta(ϱ(x)vac)|² of mean one over the
> quotient.

**Lemma**

$\mathord{\text{V.IsThetaFunctional}}\left(\mathord{\text{V.rawTheta}}\right)$ holds.

$$
\mathord{\text{V.IsThetaFunctional}}\left(\mathord{\text{V.rawTheta}}\right)
$$

**Lean declaration (line 126)**

```lean
lemma isThetaFunctional_rawTheta : V.IsThetaFunctional V.rawTheta
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{FunLike}}\left(\mathord{\text{𝒮}}\left(V\right), n \to \mathord{\text{𝔸}}\left(E\right), \mathbb{C}\right)$.

$$
\mathord{\text{FunLike}}\left(\mathord{\text{𝒮}}\left(V\right), n \to \mathord{\text{𝔸}}\left(E\right), \mathbb{C}\right)
$$

**Lean declaration (line 131)**

```lean
instance : FunLike (𝒮 V) (n → 𝔸 E) ℂ
```

## `integrated`

> The bounded bilinear map (v, f) ↦ v ⊗ f = ∫ v(y) ϱ(y)f dy, for v in the Fock space, f in
> 𝒮(V), y over real vectors in Fock coordinates.

**Definition**

define $\mathord{\text{integrated}}$ as $\mathord{\text{V.heisRep.left}}\left(\mathord{\text{adelicSum}}\,\ldots\right).\mathord{\text{integrated}}$ with values of type $\mathord{\text{Model}}\left(\mathord{\text{realHeis}}\left(\mathord{\text{realSigns}}\left(E, s\right)\right)\right) \mathbin{\text{→L}_{\mathbb{C}}} \mathord{\text{𝒮}}\left(V\right) \mathbin{\text{→L}_{\mathbb{C}}} \mathord{\text{𝒮}}\left(V\right)$.

$$
\mathord{\text{integrated}} = \mathord{\text{V.heisRep.left}}\left(\mathord{\text{adelicSum}}\,\ldots\right).\mathord{\text{integrated}}
$$

**Lean declaration (line 136)**

```lean
def integrated : Model (realHeis (realSigns E s)) →L[ℂ] 𝒮 V →L[ℂ] 𝒮 V :=
  (V.heisRep.left (adelicSum ..)).integrated
```

## `finHeisOp`

> For a finite adelic vector x, the operator ψ(½c₀ȷαᾱ x*x) ϱ(αx) on 𝒮(V).

**Definition**

Given parameter $x$, define $\mathord{\text{finHeisOp}}\left(x\right)$ as $\mathord{\text{stdLattice.semichar}}\left(x\right) \cdot \mathord{\text{V.ϱ}}\left(\mathord{\text{finVec}}\left(x\right)\right)$.

$$
\mathord{\text{finHeisOp}}\left(x\right) = \mathord{\text{stdLattice.semichar}}\left(x\right) \cdot \mathord{\text{V.ϱ}}\left(\mathord{\text{finVec}}\left(x\right)\right)
$$

**Lean declaration (line 140)**

```lean
def finHeisOp x := stdLattice.semichar x • V.ϱ (finVec x)
```

## `projOn`

> For a set S of finite places, the operator P^S on 𝒮(V): the mean over y in Ô^n of
> `Space.finHeisOp` at the part of y above S ∪ S̄.

**Definition**

Given parameter of type $\mathord{\text{Set}}\left(\mathord{\text{FinPlace}}\left(E\right)\right)$ $S$, define $\mathord{\text{projOn}}\left(S\right)$ as $\mathord{\text{strongIntegral}}\left(\mathord{\text{latticeMeasure}}\left(E, n\right).\mathord{\text{restrict}}\left(\mathord{\text{stdLattice}}\left(E, n\right)\right), y \mapsto \mathord{\text{V.finHeisOp}}\left(\mathord{\text{idem}}\left(\mathord{\text{S.conjClosure}}\right) \cdot y\right)\right)$.

$$
\mathord{\text{projOn}}\left(S\right) = \mathord{\text{strongIntegral}}\left(\mathord{\text{latticeMeasure}}\left(E, n\right).\mathord{\text{restrict}}\left(\mathord{\text{stdLattice}}\left(E, n\right)\right), y \mapsto \mathord{\text{V.finHeisOp}}\left(\mathord{\text{idem}}\left(\mathord{\text{S.conjClosure}}\right) \cdot y\right)\right)
$$

**Lean declaration (line 144)**

```lean
def projOn (S : Set (FinPlace E)) := strongIntegral ((latticeMeasure E n).restrict (stdLattice E n))
  fun y ↦ V.finHeisOp (idem S.conjClosure • y)
```

## `projReal`

> The real vacuum projection: the bounded operator f ↦ ∫ exp(−|y|²/2) ϱ(y)f dy on 𝒮(V), y over
> real vectors in Fock coordinates with measure `realMeasure`.

**Abbreviation**

define $\mathord{\text{projReal}}$ as $\mathord{\text{V.integrated}}\left(\mathord{\text{vacVector}}\right)$.

$$
\mathord{\text{projReal}} = \mathord{\text{V.integrated}}\left(\mathord{\text{vacVector}}\right)
$$

**Lean declaration (line 149)**

```lean
abbrev projReal := V.integrated vacVector
```

## `ratMap`

> For a matrix i over E and spaces V, V' with adelic frames x, x', the adelic matrix x⁻¹ i x'.

**Definition**

Given parameter of type $\mathord{\text{Space}}\left(E, \mathord{\text{\_}}, s'\right)$ $V'$, parameter of type $\mathord{\text{Matrix}}\left(n, n', \mathord{\text{\_}}\right)$ $i$, define $\mathord{\text{ratMap}}\left(V', i\right)$ as $\mathord{\text{V.x}}^{-1}.1 \cdot \mathord{\text{i.map}}\left(\mathord{\text{toAdele}}\left(\left(E := E\right)\right)\right) \cdot \mathord{\text{V'.x.1}}$.

$$
\mathord{\text{ratMap}}\left(V', i\right) = \mathord{\text{V.x}}^{-1}.1 \cdot \mathord{\text{i.map}}\left(\mathord{\text{toAdele}}\left(\left(E := E\right)\right)\right) \cdot \mathord{\text{V'.x.1}}
$$

**Lean declaration (line 152)**

```lean
def ratMap (V' : Space E _ s') (i : Matrix n n' _) := V.x⁻¹.1 * i.map (toAdele (E := E)) * V'.x.1
```

## `ϱ_apply`

**Lemma**

$\mathord{\text{V.ϱ}}\left(y, f, x\right)$ equals $\mathord{\text{adelicHeis}}\left(E, s\right).\beta\left(x, y\right) \cdot f\left(x + y\right)$.

$$
\mathord{\text{V.ϱ}}\left(y, f, x\right) = \mathord{\text{adelicHeis}}\left(E, s\right).\beta\left(x, y\right) \cdot f\left(x + y\right)
$$

**Lean declaration (line 159)**

```lean
lemma ϱ_apply : V.ϱ y f x = (adelicHeis E s).β x y * f (x + y)
```

## `θ_apply`

**Lemma**

$\mathord{\text{V.θ}}\left(f\right)$ equals $f\left(0\right)$.

$$
\mathord{\text{V.θ}}\left(f\right) = f\left(0\right)
$$

**Lean declaration (line 161)**

```lean
lemma θ_apply : V.θ f = f 0
```

## `add_apply`

**Lemma**

$\left(f + f'\right)\left(x\right)$ equals $f\left(x\right) + f'\left(x\right)$.

$$
\left(f + f'\right)\left(x\right) = f\left(x\right) + f'\left(x\right)
$$

**Lean declaration (line 163)**

```lean
lemma add_apply : (f + f') x = f x + f' x
```

## `smul_apply`

**Lemma**

$\left(c \cdot f\right)\left(x\right)$ equals $c \cdot f\left(x\right)$.

$$
\left(c \cdot f\right)\left(x\right) = c \cdot f\left(x\right)
$$

**Lean declaration (line 165)**

```lean
lemma smul_apply : (c • f) x = c * f x
```

## `zero_apply`

**Lemma**

$\left(0 : \mathord{\text{𝒮}}\left(V\right)\right)\left(x\right)$ equals $0$.

$$
\left(0 : \mathord{\text{𝒮}}\left(V\right)\right)\left(x\right) = 0
$$

**Lean declaration (line 167)**

```lean
lemma zero_apply : (0 : 𝒮 V) x = 0
```

## `data_ext`

**Lemma**

For any parameter of type $\mathord{\text{𝒮}}\left(V\right)$ $f$, $f'$, if (For any parameter $x$, $f\left(x\right)$ equals $f'\left(x\right)$), then $f$ equals $f'$.

$$
\begin{gathered}
\forall\, f, f' : \mathord{\text{𝒮}}\left(V\right), \\
\left(\forall\, x,\quad f\left(x\right) = f'\left(x\right)\right)\;\Longrightarrow \\
f = f'
\end{gathered}
$$

**Lean declaration (line 169)**

```lean
@[ext] lemma data_ext {f f' : 𝒮 V} : (∀ x, f x = f' x) → f = f'
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{ContinuousEval}}\left(\mathord{\text{𝒮}}\left(V\right), \mathord{\text{\_}}, \mathbb{C}\right)$.

$$
\mathord{\text{ContinuousEval}}\left(\mathord{\text{𝒮}}\left(V\right), \mathord{\text{\_}}, \mathbb{C}\right)
$$

**Lean declaration (line 171)**

```lean
instance : ContinuousEval (𝒮 V) _ ℂ
```

## `apply_vecAtPoint_add`

> Quasi-periodicity under rational vectors: for γ in E^n, with image γ′ in standard adelic
> coordinates of V, and any adelic x, β(γ′, x) f̃(γ′ + x) = f̃(x), where f̃(x) = θ(ϱ(x)f).

**Lemma**

For any parameter $\gamma$, $x$, $\mathord{\text{adelicHeis}}\left(E, s\right).\beta\left(\mathord{\text{V.vecAtPoint}}\left(\gamma\right), x\right) \cdot f\left(\mathord{\text{V.vecAtPoint}}\left(\gamma\right) + x\right)$ equals $f\left(x\right)$.

$$
\begin{gathered}
\forall\, \gamma, x, \\
\mathord{\text{adelicHeis}}\left(E, s\right).\beta\left(\mathord{\text{V.vecAtPoint}}\left(\gamma\right), x\right) \cdot f\left(\mathord{\text{V.vecAtPoint}}\left(\gamma\right) + x\right) = f\left(x\right)
\end{gathered}
$$

**Lean declaration (line 175)**

```lean
lemma apply_vecAtPoint_add γ x : (adelicHeis E s).β (V.vecAtPoint γ) x * f (V.vecAtPoint γ + x) =
  f x
```

## `continuous_ω`

> The Weil representation is jointly continuous: the map (g, f) ↦ ω(g)f from G × 𝒮(V) to 𝒮(V)
> is continuous.

**Lemma**

$\mathord{\text{Continuous}}\left(p \mapsto \mathord{\text{V.ω}}\left(\mathord{\text{.fst}}\left(p\right), \mathord{\text{p.2}}\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(p \mapsto \mathord{\text{V.ω}}\left(\mathord{\text{.fst}}\left(p\right), \mathord{\text{p.2}}\right)\right)
$$

**Lean declaration (line 180)**

```lean
@[fun_prop] lemma continuous_ω : Continuous fun p ↦ V.ω (.fst p) p.2
```

## `ω_ϱ`

> The Weil operators intertwine the Heisenberg operators: ω(g)ϱ(x)f = ϱ(gx)ω(g)f for g in G, x
> an adelic vector and f in 𝒮(V).

**Lemma**

$\mathord{\text{V.ω}}\left(g, \mathord{\text{V.ϱ}}\left(x, f\right)\right)$ equals $\mathord{\text{V.ϱ}}\left(\mathord{\text{g.mat}} \cdot \mathord{\text{ᵥ}}\left(x\right), \mathord{\text{V.ω}}\left(g, f\right)\right)$.

$$
\mathord{\text{V.ω}}\left(g, \mathord{\text{V.ϱ}}\left(x, f\right)\right) = \mathord{\text{V.ϱ}}\left(\mathord{\text{g.mat}} \cdot \mathord{\text{ᵥ}}\left(x\right), \mathord{\text{V.ω}}\left(g, f\right)\right)
$$

**Lean declaration (line 184)**

```lean
lemma ω_ϱ : V.ω g (V.ϱ x f) = V.ϱ (g.mat *ᵥ x) (V.ω g f)
```

## `dataInner_eq_quotMean`

> The form ⟨f, f'⟩ on 𝒮(V) equals the mean of conj(f(x)) f'(x) over adelic vectors x modulo
> the rational vectors of V, data being read as functions by f(x) = θ(ϱ(x)f).

**Lemma**

$\mathord{\text{V.dataInner}}\left(f, f'\right)$ equals $\mathord{\text{quotMean}}\left(\mathord{\text{V.ratVectors}}, x \mapsto f'\left(x\right) \cdot \mathord{\text{conj}}\left(f\left(x\right)\right)\right)$.

$$
\mathord{\text{V.dataInner}}\left(f, f'\right) = \mathord{\text{quotMean}}\left(\mathord{\text{V.ratVectors}}, x \mapsto f'\left(x\right) \cdot \mathord{\text{conj}}\left(f\left(x\right)\right)\right)
$$

**Lean declaration (line 188)**

```lean
lemma dataInner_eq_quotMean : V.dataInner f f' = quotMean V.ratVectors fun x ↦ f' x * conj (f x)
```

## `dataInner_rho`

**Lemma**

$\mathord{\text{V.dataInner}}\left(\mathord{\text{V.ϱ}}\left(x, f\right), \mathord{\text{V.ϱ}}\left(x, f'\right)\right)$ equals $\mathord{\text{V.dataInner}}\left(f, f'\right)$.

$$
\mathord{\text{V.dataInner}}\left(\mathord{\text{V.ϱ}}\left(x, f\right), \mathord{\text{V.ϱ}}\left(x, f'\right)\right) = \mathord{\text{V.dataInner}}\left(f, f'\right)
$$

**Lean declaration (line 191)**

```lean
lemma dataInner_rho : V.dataInner (V.ϱ x f) (V.ϱ x f') = V.dataInner f f'
```

## `dataInner_omega`

> The Weil operators preserve the inner product: ⟨ω(g)f, ω(g)f′⟩ = ⟨f, f′⟩ for g in G and f,
> f′ in 𝒮(V).

**Lemma**

$\mathord{\text{V.dataInner}}\left(\mathord{\text{V.ω}}\left(g, f\right), \mathord{\text{V.ω}}\left(g, f'\right)\right)$ equals $\mathord{\text{V.dataInner}}\left(f, f'\right)$.

$$
\mathord{\text{V.dataInner}}\left(\mathord{\text{V.ω}}\left(g, f\right), \mathord{\text{V.ω}}\left(g, f'\right)\right) = \mathord{\text{V.dataInner}}\left(f, f'\right)
$$

**Lean declaration (line 195)**

```lean
lemma dataInner_omega : V.dataInner (V.ω g f) (V.ω g f') = V.dataInner f f'
```

## `eq_zero_of_dataInner_self`

**Lemma**

For any parameter $f$, if $\mathord{\text{V.dataInner}}\left(f, f\right)$ equals $0$, then $f$ equals $0$.

$$
\begin{gathered}
\forall\, f, \\
\mathord{\text{V.dataInner}}\left(f, f\right) = 0\;\Longrightarrow \\
f = 0
\end{gathered}
$$

**Lean declaration (line 197)**

```lean
lemma eq_zero_of_dataInner_self {f} : V.dataInner f f = 0 → f = 0
```

## `dataInner_vacElem_vacElem`

**Lemma**

$\mathord{\text{V.dataInner}}\left(\mathord{\text{V.vacElem}}, \mathord{\text{V.vacElem}}\right)$ equals $1$.

$$
\mathord{\text{V.dataInner}}\left(\mathord{\text{V.vacElem}}, \mathord{\text{V.vacElem}}\right) = 1
$$

**Lean declaration (line 199)**

```lean
lemma dataInner_vacElem_vacElem : V.dataInner V.vacElem V.vacElem = 1
```

## `dataInner_rho_of_vacElem`

> For every adelic vector y, ⟨vac, ϱ(y)vac⟩ = e(y), where e is the vacuum function `vacuumFn`.

**Lemma**

$\mathord{\text{V.dataInner}}\left(\mathord{\text{V.vacElem}}, \mathord{\text{V.ϱ}}\left(y, \mathord{\text{V.vacElem}}\right)\right)$ equals $\mathord{\text{vacuumFn}}\left(y\right)$.

$$
\mathord{\text{V.dataInner}}\left(\mathord{\text{V.vacElem}}, \mathord{\text{V.ϱ}}\left(y, \mathord{\text{V.vacElem}}\right)\right) = \mathord{\text{vacuumFn}}\left(y\right)
$$

**Lean declaration (line 203)**

```lean
lemma dataInner_rho_of_vacElem : V.dataInner V.vacElem (V.ϱ y V.vacElem) = vacuumFn y
```

## `dataInner_omega_of_vacElem`

> For every g in G, the matrix coefficient ⟨vac, ω(g)vac⟩ is the inverse of the complex
> conjugate of Δ(g).

**Lemma**

$\mathord{\text{V.dataInner}}\left(\mathord{\text{V.vacElem}}, \mathord{\text{V.ω}}\left(g, \mathord{\text{V.vacElem}}\right)\right)$ equals $\mathord{\text{conj}}\left(\mathord{\text{weilMultiplier}}\left(g\right)\right)^{-1}$.

$$
\mathord{\text{V.dataInner}}\left(\mathord{\text{V.vacElem}}, \mathord{\text{V.ω}}\left(g, \mathord{\text{V.vacElem}}\right)\right) = \mathord{\text{conj}}\left(\mathord{\text{weilMultiplier}}\left(g\right)\right)^{-1}
$$

**Lean declaration (line 208)**

```lean
lemma dataInner_omega_of_vacElem : V.dataInner V.vacElem (V.ω g V.vacElem) =
  (conj (weilMultiplier g))⁻¹
```

## `θ_ϱ`

> For f in 𝒮(V) and an adelic vector y, θ(ϱ(y)f) is the value f̃(y) of the function on 𝔸^n
> attached to f.

**Lemma**

$\mathord{\text{V.θ}}\left(\mathord{\text{V.ϱ}}\left(y, f\right)\right)$ equals $f\left(y\right)$.

$$
\mathord{\text{V.θ}}\left(\mathord{\text{V.ϱ}}\left(y, f\right)\right) = f\left(y\right)
$$

**Lean declaration (line 218)**

```lean
lemma θ_ϱ : V.θ (V.ϱ y f) = f y
```

## `norm_apply_le`

**Lemma**

$\left\lVert f\left(x\right) \right\rVert$ is less than or equal to $\left\lVert \mathord{\text{V.θ}} \right\rVert \cdot \left\lVert f \right\rVert$.

$$
\left\lVert f\left(x\right) \right\rVert \le \left\lVert \mathord{\text{V.θ}} \right\rVert \cdot \left\lVert f \right\rVert
$$

**Lean declaration (line 220)**

```lean
lemma norm_apply_le : ‖f x‖ ≤ ‖V.θ‖ * ‖f‖
```

## `hasSum_dataInner`

> For f, f' in 𝒮(V), the family ⟨f', ϱ(γ)f⟩, γ running over the rational vectors of V, is
> summable with sum θ(f) times the complex conjugate of θ(f').

**Lemma**

$\mathord{\text{HasSum}}\left(\gamma \mapsto \mathord{\text{V.dataInner}}\left(f', \mathord{\text{V.ϱ}}\left(\mathord{\text{V.vecAtPoint}}\left(\gamma\right), f\right)\right), \mathord{\text{V.θ}}\left(f\right) \cdot \mathord{\text{conj}}\left(\mathord{\text{V.θ}}\left(f'\right)\right)\right)$ holds.

$$
\mathord{\text{HasSum}}\left(\gamma \mapsto \mathord{\text{V.dataInner}}\left(f', \mathord{\text{V.ϱ}}\left(\mathord{\text{V.vecAtPoint}}\left(\gamma\right), f\right)\right), \mathord{\text{V.θ}}\left(f\right) \cdot \mathord{\text{conj}}\left(\mathord{\text{V.θ}}\left(f'\right)\right)\right)
$$

**Lean declaration (line 224)**

```lean
lemma hasSum_dataInner : HasSum (fun γ ↦ V.dataInner f' (V.ϱ (V.vecAtPoint γ) f)) (V.θ f * conj
  (V.θ f'))
```

## `ext_of_vacElem`

**Lemma**

For any parameter $Y$, parameter of type $\mathord{\text{\_}} \mathbin{\text{→L}_{\mathbb{C}}} Y$ $T$, $T'$, assuming an instance of $\mathord{\text{NormedAddCommGroup}}\left(Y\right)$ is available and an instance of $\mathord{\text{NormedSpace}}\left(\mathbb{C}, Y\right)$ is available and an instance of $\mathord{\text{CompleteSpace}}\left(Y\right)$ is available and For any parameter $y$, $T\left(\mathord{\text{V.ω}}\left(g, \mathord{\text{V.ϱ}}\left(y, \mathord{\text{V.vacElem}}\right)\right)\right)$ equals $T'\left(\mathord{\text{V.ω}}\left(g, \mathord{\text{V.ϱ}}\left(y, \mathord{\text{V.vacElem}}\right)\right)\right)$ (denoted by $h$), $T$ equals $T'$.

$$
\begin{gathered}
\forall\, Y,\; \left[\mathord{\text{NormedAddCommGroup}}\left(Y\right)\right],\; \left[\mathord{\text{NormedSpace}}\left(\mathbb{C}, Y\right)\right],\; \left[\mathord{\text{CompleteSpace}}\left(Y\right)\right],\; T, T' : \mathord{\text{\_}} \mathbin{\text{→L}_{\mathbb{C}}} Y,\; h : \forall\, y,\quad T\left(\mathord{\text{V.ω}}\left(g, \mathord{\text{V.ϱ}}\left(y, \mathord{\text{V.vacElem}}\right)\right)\right) = T'\left(\mathord{\text{V.ω}}\left(g, \mathord{\text{V.ϱ}}\left(y, \mathord{\text{V.vacElem}}\right)\right)\right), \\
T = T'
\end{gathered}
$$

**Lean declaration (line 227)**

```lean
lemma ext_of_vacElem {Y} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] {T T' :
  _ →L[ℂ] Y} (h : ∀ y, T (V.ω g (V.ϱ y V.vacElem)) = T' (V.ω g (V.ϱ y V.vacElem))) : T = T'
```

## `homSigns`

> For sign vectors s on n and s′ on n′, the sign vector on n′ × n given by the products
> s′(i)s(j).

**Abbreviation**

Given parameter $s$, $s'$, define $\mathord{\text{homSigns}}\left(s, s'\right)$ as $\left(\mathord{\text{pairSign}}\left(1, s', s\right) : n' \times n \to \mathord{\text{\_}}\right)$.

$$
\mathord{\text{homSigns}}\left(s, s'\right) = \left(\mathord{\text{pairSign}}\left(1, s', s\right) : n' \times n \to \mathord{\text{\_}}\right)
$$

**Lean declaration (line 238)**

```lean
abbrev homSigns s s' := (pairSign 1 s' s : n' × n → _)
```

## `matToVec`

> A matrix x read as the function (i, j) ↦ x_{ij} on pairs (row, column).

**Definition**

Given parameter of type $\mathord{\text{Matrix}}\left(m', m, R\right)$ $x$, parameter $p$, define $\mathord{\text{matToVec}}\left(x, p\right)$ as $x\left(\mathord{\text{Prod.fst}}\left(p\right), \mathord{\text{p.2}}\right)$.

$$
\mathord{\text{matToVec}}\left(x, p\right) = x\left(\mathord{\text{Prod.fst}}\left(p\right), \mathord{\text{p.2}}\right)
$$

**Lean declaration (line 241)**

```lean
def matToVec (x : Matrix m' m R) p := x (Prod.fst p) p.2
```

## `vecToMat`

> Turns a function y on pairs of indices into the matrix with entries y(i,j).

**Definition**

Given parameter of type $m' \times m \to R$ $y$, define $\mathord{\text{vecToMat}}\left(y\right)$ as $\mathord{\text{of}}\left(i, j \mapsto y\left(\left(i, j\right)\right)\right)$.

$$
\mathord{\text{vecToMat}}\left(y\right) = \mathord{\text{of}}\left(i, j \mapsto y\left(\left(i, j\right)\right)\right)
$$

**Lean declaration (line 244)**

```lean
def vecToMat (y : m' × m → R) := of fun i j ↦ y (i, j)
```

## `stdForm_homSigns`

This declaration is shown in the original Lean. Unsupported symbol ⊗.

**Lean declaration (line 247)**

```lean
@[simp] lemma stdForm_homSigns : stdForm _ (homSigns s s') = stdForm E' s' ⊗ₖ (stdForm _ s)ᵀ := by
  aesop (add simp [stdForm, pairSign, diagonal])
```

## `G.onHom`

> The homomorphism from G(s) × G(s′) to the adelic unitary group of the product signs sending
> (g, h) to x ↦ hxg⁻¹ on n′ × n matrices.

**Definition**

define $\mathord{\text{G.onHom}}$ as $\left(\mathord{\text{toUnitary}} : G\left(E, \mathord{\text{homSigns}}\left(s, s'\right)\right) \mathbin{\text{≃*}} \mathord{\text{\_}}\right).\mathord{\text{symm.toMonoidHom.comp}}\left(\mathord{\text{U.kron}}\left(\mathord{\text{stdForm\_mul\_self}}, \mathord{\text{stdForm\_homSigns}}\right).\mathord{\text{comp}}\left(\mathord{\text{toUnitary.toMonoidHom.prodMap}}\left(\mathord{\text{toUnitary.toMonoidHom}}\right)\right)\right)$.

$$
\mathord{\text{G.onHom}} = \left(\mathord{\text{toUnitary}} : G\left(E, \mathord{\text{homSigns}}\left(s, s'\right)\right) \mathbin{\text{≃*}} \mathord{\text{\_}}\right).\mathord{\text{symm.toMonoidHom.comp}}\left(\mathord{\text{U.kron}}\left(\mathord{\text{stdForm\_mul\_self}}, \mathord{\text{stdForm\_homSigns}}\right).\mathord{\text{comp}}\left(\mathord{\text{toUnitary.toMonoidHom.prodMap}}\left(\mathord{\text{toUnitary.toMonoidHom}}\right)\right)\right)
$$

**Lean declaration (line 257)**

```lean
def G.onHom := (toUnitary : G E (homSigns s s') ≃* _).symm.toMonoidHom.comp ((U.kron
  stdForm_mul_self stdForm_homSigns).comp (toUnitary.toMonoidHom.prodMap toUnitary.toMonoidHom))
```

## `G.det`

> The determinant, as a homomorphism from the adelic unitary group of signs s to the group of
> adeles x of E with x x̄ = 1.

**Definition**

define $\mathord{\text{G.det}}$ as $\mathord{\text{U.det}}\left(\mathord{\text{isUnit\_stdForm.map}}\left(\mathord{\text{detMonoidHom}}\right)\right).\mathord{\text{comp}}\left(\left(\mathord{\text{toUnitary}} : G\left(E, s\right) \mathbin{\text{≃*}} \mathord{\text{\_}}\right).\mathord{\text{toMonoidHom}}\right)$.

$$
\mathord{\text{G.det}} = \mathord{\text{U.det}}\left(\mathord{\text{isUnit\_stdForm.map}}\left(\mathord{\text{detMonoidHom}}\right)\right).\mathord{\text{comp}}\left(\left(\mathord{\text{toUnitary}} : G\left(E, s\right) \mathbin{\text{≃*}} \mathord{\text{\_}}\right).\mathord{\text{toMonoidHom}}\right)
$$

**Lean declaration (line 262)**

```lean
def G.det := (U.det (isUnit_stdForm.map detMonoidHom)).comp (toUnitary : G E s ≃* _).toMonoidHom
```

## `detFin`

> For g in the finite adelic unitary group, the determinant of the element (1, g) of G, as an
> adele of norm one.

**Abbreviation**

Given parameter $s$, parameter of type $\mathord{\text{Gf}}\left(E, n\right)$ $g$, define $\mathord{\text{detFin}}\left(s, g\right)$ as $\mathord{\text{G.det}}\left(\left(s := s\right), \left(1, g\right)\right)$.

$$
\mathord{\text{detFin}}\left(s, g\right) = \mathord{\text{G.det}}\left(\left(s := s\right), \left(1, g\right)\right)
$$

**Lean declaration (line 266)**

```lean
@[simp] abbrev detFin s (g : Gf E n) := G.det (s := s) (1, g)
```

## `Space.hom`

> For hermitian spaces S, T, the space Hom(S,T), with rational Gram matrix J_T ⊗ J_S^{-T} and
> adelic frame the Kronecker product x_T ⊗ x_S^{-T}.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 272)**

```lean
@[simps -isSimp J] def Space.hom : Space E _ (homSigns s s') := by
  use! T.J ⊗ₖ S.J⁻¹ᵀ, T.x ⊗ₖ S.x⁻¹.1ᵀ, ↑T.x⁻¹ ⊗ₖ S.xᵀ
  repeat simp [gram_point, map_J_inv, map_kronecker, conjTranspose_nonsing_inv]
```

## `WeilData.upsilonU1`

> The restriction of υ to the norm-one ideles, as a character of U(1)(𝔸) trivial on rational
> points.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 278)**

```lean
def WeilData.upsilonU1 :
    AutChar E := ⟨υ.1.comp ⟨Unitary.toUnits, .of_coeHom_comp (by fun_prop)⟩, fun _ ↦ (υ.2 _ ·)⟩
```

## `AutChar.spaceChar`

> For a character a of [U(1)] and a natural number k, the Hecke character x ↦ a(x/x̄)
> υ(x)^(−k) of E.

**Definition**

Given natural number $k$, define $\mathord{\text{AutChar.spaceChar}}\left(k\right)$ as $\mathord{\text{a.baseChange}} \cdot \left(\mathord{\text{SplittingChar.υ}}^{-1}\right)^{k}$.

$$
\mathord{\text{AutChar.spaceChar}}\left(k\right) = \mathord{\text{a.baseChange}} \cdot \left(\mathord{\text{SplittingChar.υ}}^{-1}\right)^{k}
$$

**Lean declaration (line 283)**

```lean
def AutChar.spaceChar (k : ℕ) := a.baseChange * SplittingChar.υ⁻¹ ^ k
```

## `rankTwist`

> For a character a of [U(1)] and a finite index set of size n, the character a·υ^⌊n/2⌋ of
> [U(1)], υ restricted to norm-one ideles.

**Definition**

Given parameter $n$, $n$ is a finite type, define $\mathord{\text{rankTwist}}\left(n\right)$ as $a \cdot \mathord{\text{WeilData.upsilonU1}}^{\frac{\mathord{\text{Fintype.card}}\left(n\right)}{2}}$.

$$
\mathord{\text{rankTwist}}\left(n\right) = a \cdot \mathord{\text{WeilData.upsilonU1}}^{\frac{\mathord{\text{Fintype.card}}\left(n\right)}{2}}
$$

**Lean declaration (line 287)**

```lean
def rankTwist n [Fintype n] := a * WeilData.upsilonU1 ^ (Fintype.card n / 2)
```

## `pairChar`

> For characters a, b of [U(1)], the complex character (g, h) ↦ a(det h) b(det g)⁻¹ of G(s) ×
> G(s′).

**Definition**

define $\mathord{\text{pairChar}}$ as $\mathord{\text{Circle.coeHom.comp}}\left(b^{-1}.1.1.\mathord{\text{comp}}\left(\mathord{\text{G.det}}\right).\mathord{\text{coprod}}\left(\mathord{\text{a.1.1.comp}}\left(\mathord{\text{G.det}}\right)\right)\right)$ with values of type $G\left(E, s\right) \times G\left(E, s'\right) \mathbin{\text{→*}} \mathbb{C}$.

$$
\mathord{\text{pairChar}} = \mathord{\text{Circle.coeHom.comp}}\left(b^{-1}.1.1.\mathord{\text{comp}}\left(\mathord{\text{G.det}}\right).\mathord{\text{coprod}}\left(\mathord{\text{a.1.1.comp}}\left(\mathord{\text{G.det}}\right)\right)\right)
$$

**Lean declaration (line 291)**

```lean
def pairChar : G E s × G E s' →* ℂ :=
  Circle.coeHom.comp ((b⁻¹.1.1.comp G.det).coprod (a.1.1.comp G.det))
```

## `pairWeil`

> The representation (g,h) ↦ a(det h) b(det g)⁻¹ ω(x ↦ hxg⁻¹) of the product of the two adelic
> unitary groups on the data space of Hom(S,T).

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 296)**

```lean
def pairWeil := MonoidHom.mk ⟨fun p ↦ pairChar a b p • (S.hom T).ω (.onHom p), by simp⟩
    (by simp [← smul_mul_smul])
```

## `pairTheta`

> The theta kernel θ^{S,T}_{a,b}(f)(g, h) = θ(ω_{a,b}(g,h)f), for f in 𝒮(Hom(S,T)) and θ the
> theta functional of Hom(S,T).

**Definition**

Given parameter $f$, $p$, define $\mathord{\text{pairTheta}}\left(f, p\right)$ as $\mathord{\text{Space.θ}}\left(\mathord{\text{\_}}, \mathord{\text{pairWeil}}\left(S, T, a, b, p, f\right)\right)$.

$$
\mathord{\text{pairTheta}}\left(f, p\right) = \mathord{\text{Space.θ}}\left(\mathord{\text{\_}}, \mathord{\text{pairWeil}}\left(S, T, a, b, p, f\right)\right)
$$

**Lean declaration (line 301)**

```lean
def pairTheta f p := Space.θ _ (pairWeil S T a b p f)
```

## Lean context

```lean
noncomputable section

open Circle Classical Complex Equiv Heisenberg Matrix NumberField Space WeilData IsVacuum Kronecker

variable {E : Type*} [Field E] [CMType E] [WeilData E] {n : Type _}
  [Fintype n] {s : n → ℤˣ} (V : Space E n s) (x y : n → 𝔸 E) {n' : Type _} [Fintype n']
  {s' : n' → ℤˣ}

attribute [local simp] Finset.mul_sum Space.vecAtPoint adelicSum dotProduct realCoord realVec

omit [Fintype n] in

namespace Space

open ComplexConjugate IsVacuum

variable {E : Type _} [Field E] [CMType E] [WeilData E]
  {n : Type _} [Fintype n] {s : n → ℤˣ} (V : Space E n s) (g : G E s) (c : ℂ) (x : n → 𝔸 E)
  (y : n → 𝔸 E) (f f' : 𝒮 V)

attribute [simp] ϱ_apply θ_apply add_apply smul_apply zero_apply dataInner_rho dataInner_omega
  dataInner_vacElem_vacElem dataInner_rho_of_vacElem dataInner_omega_of_vacElem Prod.mk_one_one
  Circle.norm_coe WeilData.j_ne_zero v_uniformizer U.norm_det

end Space

variable {n n' : Type} [Fintype n] [Fintype n'] {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s)
  (T : Space E n' s') {m m' R : Type*} (a b : AutChar E) {E' : Type*} [Field E'] [NumberField E']

omit [Fintype n] [Fintype n'] in

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n' : Type} [Fintype n] [Fintype n']
  {s : n → ℤˣ} {s' : n' → ℤˣ}

end
```
