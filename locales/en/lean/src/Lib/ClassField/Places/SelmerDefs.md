# Mathematical notes on `SelmerDefs.lean`

Source file `src/Lib/ClassField/Places/SelmerDefs.lean`

Declarations identified: 17.
Declarations shown in the original Lean: 8.

See the Lean context at the end for file-level parameters and notation.

> Part of: Bound for the odd part of a twisted Tate–Shafarevich group of an abelian CM field
> (known result; see Lib.Cyclotomic.OddSha.OddShaBound).
> 
> Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes (known
> result; see Lib.ClassField.Places.LocalFrobenius).
> 
> This file: Complex conjugation, anticyclotomic characters, Selmer cocycles, Tate twists, odd Sha:
> definitions.

## `UnramCMField`

> E is a CM number field, stably unramified (`StablyUnram`), with an embedding in the algebraic
> closure Ω of ℚ.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 23)**

```lean
class UnramCMField E [Field E] extends EmbeddedNumberField E, NumberField.IsCMField E, StablyUnram E
```

## `ellVal`

> The valuation −log_ℓ|x| in [0, ∞], normalised by v(ℓ) = 1; it is ∞ at 0, and 0 for |x| ≥ 1.

This declaration is shown in the original Lean. Expected ), found ‖.

**Lean declaration (line 26)**

```lean
def ellVal (x : PadicAlgCl ℓ) := ite (‖x‖ = 0) ⊤ (ENNReal.ofReal (-.logb ℓ ‖x‖))
```

## `cmConj`

> A complex conjugation in Gal(Ω/ℚ), chosen once and for all.

**Definition**

define $\mathord{\text{cmConj}}$ as $\mathord{\text{exists\_isComplexConj}}\left(\mathord{\text{Gal}}, \frac{\Omega}{\mathbb{Q}}, \mathord{\text{Rat.isReal\_infinitePlace}}\right).\mathord{\text{choose}}$.

$$
\mathord{\text{cmConj}} = \mathord{\text{exists\_isComplexConj}}\left(\mathord{\text{Gal}}, \frac{\Omega}{\mathbb{Q}}, \mathord{\text{Rat.isReal\_infinitePlace}}\right).\mathord{\text{choose}}
$$

**Lean declaration (line 29)**

```lean
def cmConj := (exists_isComplexConj Gal(Ω/ℚ) Rat.isReal_infinitePlace).choose
```

## `isComplexConj_cmConj`

> The chosen element c = `cmConj` of Gal(Ω/ℚ) is a complex conjugation: for some embedding j :
> Ω → ℂ, j(cx) is the complex conjugate of j(x) for all x.

**Lemma**

$\mathord{\text{IsComplexConj}}\left(\mathord{\text{cmConj}}\right)$ holds.

$$
\mathord{\text{IsComplexConj}}\left(\mathord{\text{cmConj}}\right)
$$

**Lean declaration (line 33)**

```lean
lemma isComplexConj_cmConj : IsComplexConj cmConj
```

## `placesDividing`

> For a natural number N, the set of finite places of E whose prime ideal contains N.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 36)**

```lean
def placesDividing (N : ℕ) := {v : FinPlace E | ↑N ∈ v.1}
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{Fintype}}\left(\mathord{\text{placesDividing}}\left(E, \mathord{\text{ℓ}}\right)\right)$.

$$
\mathord{\text{Fintype}}\left(\mathord{\text{placesDividing}}\left(E, \mathord{\text{ℓ}}\right)\right)
$$

**Lean declaration (line 38)**

```lean
instance : Fintype (placesDividing E ℓ)
```

## `cmConj_cmConj`

**Lemma**

For any parameter $x$, $\mathord{\text{cmConj}}\left(\mathord{\text{cmConj}}\left(x\right)\right)$ equals $x$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{cmConj}}\left(\mathord{\text{cmConj}}\left(x\right)\right) = x
\end{gathered}
$$

**Lean declaration (line 42)**

```lean
@[simp] lemma cmConj_cmConj x : cmConj (cmConj x) = x
```

## `cmConj_algebraMap`

> For a CM field E embedded in Ω, the chosen complex conjugation of Ω restricts to the complex
> conjugation of E.

**Lemma**

For any parameter $x$, $\mathord{\text{cmConj}}\left(\mathord{\text{algebraMap}}\left(E, \Omega, x\right)\right)$ equals $\mathord{\text{algebraMap}}\left(E, \Omega, \mathord{\text{star}}\left(x\right)\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{cmConj}}\left(\mathord{\text{algebraMap}}\left(E, \Omega, x\right)\right) = \mathord{\text{algebraMap}}\left(E, \Omega, \mathord{\text{star}}\left(x\right)\right)
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
@[simp] lemma cmConj_algebraMap x : cmConj (algebraMap E Ω x) = algebraMap E Ω (star x)
```

## `conjGal`

> The endomorphism g ↦ g^c = cgc of the Galois group of Ω over E, c the chosen complex
> conjugation.

This declaration is shown in the original Lean. Expected ,, found with.

**Lean declaration (line 51)**

```lean
def conjGal : Gal(Ω/E) →* Gal(Ω/E) :=
  .mk' ({cmConj * ·.restrictScalars ℚ * cmConj with commutes' := by simp}) (by aesop)
```

## `IsFromU1`

> χ is locally constant and χ(Art x) = η(x/x̄), η a character of finite ideles trivial on E^× and
> on ideles that off S ∪ S̄ are units and ≡ 1 at the places of I outside S ∪ S̄.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 56)**

```lean
structure IsFromU1 S I (χ : Gal(Ω/E) →* C) where
  isLocallyConstant : IsLocallyConstant χ
  exists_ideleChar : ∃ η : _ →* C, (∀ x, η (principalIdele x) = 1) ∧ (∀ a ∈ idelesUnitOff
    (.conjClosure S), (∀ w ∈ I \ S.conjClosure, Valued.v ((ideleAt w a).1 - 1) < 1) → η a = 1) ∧
    ∀ x (g : Gal(Ω/E)), artinMap Gal(Ω/E) x = g → χ g = η (x / star x)
```

## `twistRep`

> Given a ring map e:O→O', a character ψ:G→O' and a matrix representation ρ over O, the
> representation g ↦ ψ(g)·e(ρ(g)) over O'.

**Definition**

Given parameter of type $O \mathbin{\text{→+*}} O'$ $e$, parameter of type $G \mathbin{\text{→*}} O'$ $\psi$, parameter of type $G \mathbin{\text{→*}} \mathord{\text{Matrix}}\left(n, n, O\right)$ $\rho$, define $\mathord{\text{twistRep}}\left(e, \psi, \rho\right)$ as $\mathord{\text{smulMonoidHom.comp}}\left(\mathord{\text{ψ.prod}}\left(\mathord{\text{e.mapMatrix.1.comp}}\left(\rho\right)\right)\right)$.

$$
\mathord{\text{twistRep}}\left(e, \psi, \rho\right) = \mathord{\text{smulMonoidHom.comp}}\left(\mathord{\text{ψ.prod}}\left(\mathord{\text{e.mapMatrix.1.comp}}\left(\rho\right)\right)\right)
$$

**Lean declaration (line 64)**

```lean
def twistRep (e : O →+* O') (ψ : G →* O') (ρ : G →* Matrix n n O) :=
  smulMonoidHom.comp (ψ.prod (e.mapMatrix.1.comp ρ))
```

## `locConst`

> The O-submodule of functions from a topological space G to an O-module B consisting of the
> locally constant functions.

**Definition**

Given an instance of $\mathord{\text{TopologicalSpace}}\left(G\right)$ is available, define $\mathord{\text{locConst}}$ as $\left\langle \left\langle \left\langle \mathord{\text{Set.ofPred}}\left(\mathord{\text{IsLocallyConstant}}\right), \left(\mathord{\cdot}.\mathord{\text{add}}\right) \right\rangle, \mathord{\text{.const}}\left(\mathord{\text{\_}}\right) \right\rangle, \mathord{\text{\_}} \mapsto \left(\mathord{\cdot}.\mathord{\text{comp}}\left(\mathord{\text{\_}}\right)\right) \right\rangle$ with values of type $\mathord{\text{Submodule}}\left(O, G \to B\right)$.

$$
\mathord{\text{locConst}} = \left\langle \left\langle \left\langle \mathord{\text{Set.ofPred}}\left(\mathord{\text{IsLocallyConstant}}\right), \left(\mathord{\cdot}.\mathord{\text{add}}\right) \right\rangle, \mathord{\text{.const}}\left(\mathord{\text{\_}}\right) \right\rangle, \mathord{\text{\_}} \mapsto \left(\mathord{\cdot}.\mathord{\text{comp}}\left(\mathord{\text{\_}}\right)\right) \right\rangle
$$

**Lean declaration (line 71)**

```lean
def locConst [TopologicalSpace G] : Submodule O (G → B) :=
  ⟨⟨⟨Set.ofPred IsLocallyConstant, (·.add)⟩, .const _⟩, fun _ ↦ (·.comp _)⟩
```

## `selmerModule`

> The Selmer module: locally constant cocycles for ρ with values in B^n, unramified outside S
> and obeying the relations L.

This declaration is shown in the original Lean. Expected ), found '.

**Lean declaration (line 76)**

```lean
def selmerModule := obeying (cocycleRels ρ ∪ (.single · 1) '' inertiaAbove Sᶜ ∪ L) B ⊓ locConst _
```

## `cycInv`

> The inverse of the ℓ-adic cyclotomic character of Gal(Ω/E), with values in the ℤ_ℓ-algebra
> Λ.

**Definition**

define $\mathord{\text{cycInv}}$ as $\mathord{\text{Units.coeHom}}\left(\mathord{\text{\_}}\right).\mathord{\text{comp}}\left(\mathord{\text{cycCharIn}}\left(\left(\Gamma := \mathord{\text{Gal}}\left(\frac{\Omega}{E}\right)\right), \Lambda, \Omega, \mathord{\text{ℓ}}\right)^{-1}\right)$.

$$
\mathord{\text{cycInv}} = \mathord{\text{Units.coeHom}}\left(\mathord{\text{\_}}\right).\mathord{\text{comp}}\left(\mathord{\text{cycCharIn}}\left(\left(\Gamma := \mathord{\text{Gal}}\left(\frac{\Omega}{E}\right)\right), \Lambda, \Omega, \mathord{\text{ℓ}}\right)^{-1}\right)
$$

**Lean declaration (line 83)**

```lean
def cycInv := (Units.coeHom _).comp (cycCharIn (Γ := Gal(Ω/E)) Λ Ω ℓ)⁻¹
```

## `tateTwist`

> The rank-one representation Λ(−e): the character cyc^{−e} with values in Λ, as 1 × 1
> matrices.

**Definition**

define $\mathord{\text{tateTwist}}$ as $\mathord{\text{Matrix.scalar}}\left(\mathord{\text{Unit}}\right).1.\mathord{\text{comp}}\left(\mathord{\text{cycInv}}\left(\mathord{\text{ℓ}}, E, \Lambda\right)^{e}\right)$.

$$
\mathord{\text{tateTwist}} = \mathord{\text{Matrix.scalar}}\left(\mathord{\text{Unit}}\right).1.\mathord{\text{comp}}\left(\mathord{\text{cycInv}}\left(\mathord{\text{ℓ}}, E, \Lambda\right)^{e}\right)
$$

**Lean declaration (line 87)**

```lean
def tateTwist := (Matrix.scalar Unit).1.comp (cycInv ℓ E Λ ^ e)
```

## `shaLocalSet`

> The union over places above ℓ of the inertia groups if e = 0, and of the kernels of cyc in
> the decomposition groups if e ≠ 0.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 91)**

```lean
def shaLocalSet := {g : Gal(Ω/E) | ∃ A : ClosurePlace, A.valuation ℓ < 1 ∧
  if e = 0 then g ∈ inertiaGroup _ A else g ∈ decompGroup _ A ∧ cycChar Ω ℓ g = 1}
```

## `shaOdd`

> The locally constant cocycles z in (Λ/ℓ^νΛ)(−e), unramified outside ℓ, vanishing on
> `shaLocalSet` for e, and, if e ≠ 0, odd: z(g^c) = −z(g).

This declaration is shown in the original Lean. Unsupported term ⨅.

**Lean declaration (line 96)**

```lean
def shaOdd := .pi (shaLocalSet ℓ E e) ⊥ ⊓ (⨅ _ : e ≠ 0, LinearMap.ker (1 + .funLeft _ _ conjGal)) ⊓
  selmerModule (tateTwist ℓ E Λ e) (placesDividing E ℓ) ∅ (QuotSpan (ℓ ^ ν : Λ))
```

## Lean context

```lean
noncomputable section

variable {ℓ : ℕ} [Fact ℓ.Prime] (E : Type) [Field E] [EmbeddedNumberField E]
  [NumberField.IsCMField E] {C} [CommMonoid C]

variable {E G O O' n} [CommRing O] [CommRing O'] [Fintype n] [Monoid G]

variable (ρ : Gal(Ω/E) → Matrix n n O) (S L B) [AddCommGroup B] [Module O B]

variable (ℓ E) (Λ : Type) [CommRing Λ] [Algebra ℤ_[ℓ] Λ] (e ν : ℕ)
```
