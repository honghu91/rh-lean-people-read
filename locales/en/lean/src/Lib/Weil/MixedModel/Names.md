# Mathematical notes on `Names.lean`

Source file `src/Lib/Weil/MixedModel/Names.lean`

Declarations identified: 14.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
> (known result; see Lib.Weil.MixedModel.ZeroTermLaw).
> 
> This file: Schrödinger model at split places embedded in the vacuum model: Heisenberg action, inner
> products.

## `heisenbergComb`

> The linear map sending finitely supported c on finite adelic vectors to ∑ c(y) ϱ(αy₊) P^S on
> 𝒮(V), y₊ the part above S ∪ S̄, P^S = `Space.projOn` S.

**Definition**

Given parameter $S$, define $\mathord{\text{heisenbergComb}}\left(S\right)$ as $\mathord{\text{Finsupp.lift}}\left(\mathord{\text{\_}}, \mathbb{C}, \mathord{\text{\_}}, y \mapsto \mathord{\text{V.ϱ}}\left(\mathord{\text{finVec}}\left(\mathord{\text{idem}}\left(\mathord{\text{S.conjClosure}}\right) \cdot y\right)\right) \circ L\left(\mathord{\text{V.projOn}}, S\right)\right)$.

$$
\mathord{\text{heisenbergComb}}\left(S\right) = \mathord{\text{Finsupp.lift}}\left(\mathord{\text{\_}}, \mathbb{C}, \mathord{\text{\_}}, y \mapsto \mathord{\text{V.ϱ}}\left(\mathord{\text{finVec}}\left(\mathord{\text{idem}}\left(\mathord{\text{S.conjClosure}}\right) \cdot y\right)\right) \circ L\left(\mathord{\text{V.projOn}}, S\right)\right)
$$

**Lean declaration (line 19)**

```lean
def heisenbergComb S := Finsupp.lift _ ℂ _ fun y ↦
  V.ϱ (finVec (idem S.conjClosure • y)) ∘L V.projOn S
```

## `name`

> The linear map Ψ ↦ Ψ⊗ from functions on finite adelic vectors to operators on 𝒮(V):
> `Space.heisenbergComb` of chosen coefficients c, with `schrodingerComb` c = Ψ when such exist.

**Definition**

Given parameter $S$, define $\mathord{\text{name}}\left(S\right)$ as $\mathord{\text{V.heisenbergComb}}\left(S\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{exists\_generalized\_inverse}}\left(\mathord{\text{schrodingerComb}}\left(S\right)\right).\mathord{\text{choose}}\right)$.

$$
\mathord{\text{name}}\left(S\right) = \mathord{\text{V.heisenbergComb}}\left(S\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{exists\_generalized\_inverse}}\left(\mathord{\text{schrodingerComb}}\left(S\right)\right).\mathord{\text{choose}}\right)
$$

**Lean declaration (line 24)**

```lean
def name S := V.heisenbergComb S ∘ₗ (exists_generalized_inverse (schrodingerComb S)).choose
```

## `integrated_name`

> For v in the Fock space and f in 𝒮(V), v⊗(Ψ⊗f) = Ψ⊗(v⊗f): the operators `Space.integrated` v
> and `Space.name` S Ψ commute.

**Lemma**

For any parameter $v$, $f$, $\mathord{\text{V.integrated}}\left(v, \mathord{\text{V.name}}\left(S, \Psi, f\right)\right)$ equals $\mathord{\text{V.name}}\left(S, \Psi, \mathord{\text{V.integrated}}\left(v, f\right)\right)$.

$$
\begin{gathered}
\forall\, v, f, \\
\mathord{\text{V.integrated}}\left(v, \mathord{\text{V.name}}\left(S, \Psi, f\right)\right) = \mathord{\text{V.name}}\left(S, \Psi, \mathord{\text{V.integrated}}\left(v, f\right)\right)
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma integrated_name v f : V.integrated v (V.name S Ψ f) =
  V.name S Ψ (V.integrated v f)
```

## `name_projOn`

**Lemma**

For any parameter $f$, $\mathord{\text{V.name}}\left(S, \Psi, \mathord{\text{V.projOn}}\left(S, f\right)\right)$ equals $\mathord{\text{V.name}}\left(S, \Psi, f\right)$.

$$
\begin{gathered}
\forall\, f, \\
\mathord{\text{V.name}}\left(S, \Psi, \mathord{\text{V.projOn}}\left(S, f\right)\right) = \mathord{\text{V.name}}\left(S, \Psi, f\right)
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma name_projOn f : V.name S Ψ (V.projOn S f) = V.name S Ψ f
```

## `smul_name`

**Lemma**

For any complex number $c$, parameter $f$, $c \cdot \mathord{\text{V.name}}\left(S, \Psi, f\right)$ equals $\mathord{\text{V.name}}\left(S, c \cdot \Psi, f\right)$.

$$
\begin{gathered}
\forall\, c\in \mathbb{C},\; f, \\
c \cdot \mathord{\text{V.name}}\left(S, \Psi, f\right) = \mathord{\text{V.name}}\left(S, c \cdot \Psi, f\right)
\end{gathered}
$$

**Lean declaration (line 37)**

```lean
lemma smul_name (c : ℂ) f : c • V.name S Ψ f = V.name S (c • Ψ) f
```

## `projOn_name_vacElem`

> If T is a set of finite places disjoint from S ∪ S̄, the projection P^T fixes Ψ⊗vac, for
> every function Ψ named at the places of S.

**Lemma**

For any parameter $T$, parameter of type $\mathord{\text{Disjoint}}\left(\mathord{\text{S.conjClosure}}, T\right)$ $\mathord{\text{hT}}$, $\mathord{\text{V.projOn}}\left(T, \mathord{\text{V.name}}\left(S, \Psi, \mathord{\text{V.vacElem}}\right)\right)$ equals $\mathord{\text{V.name}}\left(S, \Psi, \mathord{\text{V.vacElem}}\right)$.

$$
\begin{gathered}
\forall\, T,\; \mathord{\text{hT}} : \mathord{\text{Disjoint}}\left(\mathord{\text{S.conjClosure}}, T\right), \\
\mathord{\text{V.projOn}}\left(T, \mathord{\text{V.name}}\left(S, \Psi, \mathord{\text{V.vacElem}}\right)\right) = \mathord{\text{V.name}}\left(S, \Psi, \mathord{\text{V.vacElem}}\right)
\end{gathered}
$$

**Lean declaration (line 41)**

```lean
lemma projOn_name_vacElem {T} (hT : Disjoint S.conjClosure T) : V.projOn T (V.name S Ψ V.vacElem) =
  V.name S Ψ V.vacElem
```

## `localInner_boxIndicator_mulVec`

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 44)**

```lean
lemma localInner_boxIndicator_mulVec (g : GL n _) : localInner S (boxIndicator n S)
  (boxIndicator n S <| g.1 *ᵥ ·) = (‖glMultiplier (cutGL (idem_mul_self S) g)‖ ^ 2 :)⁻¹ := by
  erw [← latticeMeasure_inter_eq_glMultiplier, ← integral_indicator_one
    (isOpen_stdLattice.preimage_of_continuous.inter isOpen_stdLattice).measurableSet,
    ← integral_complex_ofReal, localInner, ← integral_indicator isOpen_integralBox.measurableSet]
  simp [mem_Ô, cutGL, ↓idem_mul_mem_Ô, apply_ite, ite_apply]; grind
```

## `fourier_boxIndicator`

> Fourier transform of a translated box: over x integral off S, the integral of 1(x+m)
> χ(z*(x+m)_S) c 1(z), with 1 the indicator of integrality on S, is c if z is integral on S ∪
> S̄ and 0 otherwise.

This declaration is shown in the original Lean. Expected ), found ⬝.

**Lean declaration (line 54)**

```lean
lemma fourier_boxIndicator {F : _ → ℂ} m z c (h : ∀ x,
  boxIndicator n S (x + m) * psi₀ E (star z ⬝ᵥ idem S • (x + m)) * c * boxIndicator n S z =
  F x) : ∫ x in integralBox n Sᶜ, F x ∂latticeMeasure E n = boxIndicator n S.conjClosure z * c := by
  have := integral_psi₀_stdLattice (star (idem S) • z)
  rw [← setIntegral_add_mem (m := idem S • -m), ← funext h] <;> simp_all [↓integral_mul_const,
    ← integralBox_compl_inter (S := S), ← setIntegral_indicator isOpen_integralBox.measurableSet]
  grind
```

## `dataInner_heisenbergComb`

**Lemma**

For any parameter $c$, $c'$, $f$, $f'$, $\mathord{\text{V.dataInner}}\left(\mathord{\text{V.heisenbergComb}}\left(S, c, f\right), \mathord{\text{V.heisenbergComb}}\left(S, c', f'\right)\right)$ equals $\mathord{\text{localInner}}\left(S, \mathord{\text{schrodingerComb}}\left(S, c\right), \mathord{\text{schrodingerComb}}\left(S, c'\right)\right) \cdot \mathord{\text{V.dataInner}}\left(\mathord{\text{V.projOn}}\left(S, f\right), \mathord{\text{V.projOn}}\left(S, f'\right)\right)$.

$$
\begin{gathered}
\forall\, c, c', f, f', \\
\mathord{\text{V.dataInner}}\left(\mathord{\text{V.heisenbergComb}}\left(S, c, f\right), \mathord{\text{V.heisenbergComb}}\left(S, c', f'\right)\right) = \mathord{\text{localInner}}\left(S, \mathord{\text{schrodingerComb}}\left(S, c\right), \mathord{\text{schrodingerComb}}\left(S, c'\right)\right) \cdot \mathord{\text{V.dataInner}}\left(\mathord{\text{V.projOn}}\left(S, f\right), \mathord{\text{V.projOn}}\left(S, f'\right)\right)
\end{gathered}
$$

**Lean declaration (line 65)**

```lean
lemma dataInner_heisenbergComb c c' f f' :
  V.dataInner (V.heisenbergComb S c f) (V.heisenbergComb S c' f') = localInner S
  (schrodingerComb S c) (schrodingerComb S c') * V.dataInner (V.projOn S f) (V.projOn S f')
```

## `name_schrodingerComb`

**Lemma**

For any parameter $c$, $f$, $\mathord{\text{V.name}}\left(S, \mathord{\text{schrodingerComb}}\left(S, c\right), f\right)$ equals $\mathord{\text{V.heisenbergComb}}\left(S, c, f\right)$.

$$
\begin{gathered}
\forall\, c, f, \\
\mathord{\text{V.name}}\left(S, \mathord{\text{schrodingerComb}}\left(S, c\right), f\right) = \mathord{\text{V.heisenbergComb}}\left(S, c, f\right)
\end{gathered}
$$

**Lean declaration (line 81)**

```lean
lemma name_schrodingerComb c f : V.name S (schrodingerComb S c) f = V.heisenbergComb S c f
```

## `name_schrodingerAct_boxIndicator`

**Lemma**

For any parameter $y$, $f$, $\mathord{\text{V.name}}\left(S, \mathord{\text{schrodingerAct}}\left(S, y, \mathord{\text{boxIndicator}}\left(n, S\right)\right), f\right)$ equals $\mathord{\text{V.ϱ}}\left(\mathord{\text{finVec}}\left(\mathord{\text{idem}}\left(\mathord{\text{S.conjClosure}}\right) \cdot y\right), \mathord{\text{V.projOn}}\left(S, f\right)\right)$.

$$
\begin{gathered}
\forall\, y, f, \\
\mathord{\text{V.name}}\left(S, \mathord{\text{schrodingerAct}}\left(S, y, \mathord{\text{boxIndicator}}\left(n, S\right)\right), f\right) = \mathord{\text{V.ϱ}}\left(\mathord{\text{finVec}}\left(\mathord{\text{idem}}\left(\mathord{\text{S.conjClosure}}\right) \cdot y\right), \mathord{\text{V.projOn}}\left(S, f\right)\right)
\end{gathered}
$$

**Lean declaration (line 85)**

```lean
@[local simp] lemma name_schrodingerAct_boxIndicator y f :
  V.name S (schrodingerAct S y (boxIndicator n S)) f = V.ϱ (finVec (idem S.conjClosure • y))
  (V.projOn S f)
```

## `name_boxIndicator`

> For a set S of finite places disjoint from its conjugate, the indicator of the vectors
> integral at all places of S names the operator P^S = `Space.projOn` S.

**Lemma**

$\mathord{\text{V.name}}\left(S, \mathord{\text{boxIndicator}}\left(n, S\right)\right)$ equals $\mathord{\text{V.projOn}}\left(S\right)$.

$$
\mathord{\text{V.name}}\left(S, \mathord{\text{boxIndicator}}\left(n, S\right)\right) = \mathord{\text{V.projOn}}\left(S\right)
$$

**Lean declaration (line 91)**

```lean
lemma name_boxIndicator : V.name S (boxIndicator n S) = V.projOn S
```

## `ϱ_name`

> For S disjoint from its conjugate and Ψ Schwartz–Bruhat above S, ϱ(αy₊)(Ψ ⊗ f) = Ψ′ ⊗ f,
> where y₊ is the part of y above S ∪ S̄ and Ψ′ = `schrodingerAct` S y Ψ.

**Lemma**

For any parameter $y$, $f$, $\mathord{\text{V.ϱ}}\left(\mathord{\text{finVec}}\left(\mathord{\text{idem}}\left(\mathord{\text{S.conjClosure}}\right) \cdot y\right), \mathord{\text{V.name}}\left(S, \Psi, f\right)\right)$ equals $\mathord{\text{V.name}}\left(S, \mathord{\text{schrodingerAct}}\left(S, y, \Psi\right), f\right)$.

$$
\begin{gathered}
\forall\, y, f, \\
\mathord{\text{V.ϱ}}\left(\mathord{\text{finVec}}\left(\mathord{\text{idem}}\left(\mathord{\text{S.conjClosure}}\right) \cdot y\right), \mathord{\text{V.name}}\left(S, \Psi, f\right)\right) = \mathord{\text{V.name}}\left(S, \mathord{\text{schrodingerAct}}\left(S, y, \Psi\right), f\right)
\end{gathered}
$$

**Lean declaration (line 98)**

```lean
lemma ϱ_name y f : V.ϱ (finVec (idem S.conjClosure • y)) (V.name S Ψ f) =
  V.name S (schrodingerAct S y Ψ) f
```

## `dataInner_name`

> For S disjoint from its conjugate and Ψ, Ψ′ Schwartz–Bruhat above S, ⟨Ψ ⊗ f, Ψ′ ⊗ f′⟩ equals the
> inner product of Ψ and Ψ′ above S times ⟨P^S f, P^S f′⟩.

**Lemma**

For any parameter $f$, $f'$, assuming an instance of $\mathord{\text{IsSchwartzBruhat}}\left(S, \mathord{\text{Ψ'}}\right)$ is available, $\mathord{\text{V.dataInner}}\left(\mathord{\text{V.name}}\left(S, \Psi, f\right), \mathord{\text{V.name}}\left(S, \mathord{\text{Ψ'}}, f'\right)\right)$ equals $\mathord{\text{localInner}}\left(S, \Psi, \mathord{\text{Ψ'}}\right) \cdot \mathord{\text{V.dataInner}}\left(\mathord{\text{V.projOn}}\left(S, f\right), \mathord{\text{V.projOn}}\left(S, f'\right)\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsSchwartzBruhat}}\left(S, \mathord{\text{Ψ'}}\right)\right],\; f, f', \\
\mathord{\text{V.dataInner}}\left(\mathord{\text{V.name}}\left(S, \Psi, f\right), \mathord{\text{V.name}}\left(S, \mathord{\text{Ψ'}}, f'\right)\right) = \mathord{\text{localInner}}\left(S, \Psi, \mathord{\text{Ψ'}}\right) \cdot \mathord{\text{V.dataInner}}\left(\mathord{\text{V.projOn}}\left(S, f\right), \mathord{\text{V.projOn}}\left(S, f'\right)\right)
\end{gathered}
$$

**Lean declaration (line 103)**

```lean
lemma dataInner_name [IsSchwartzBruhat S Ψ'] f f' : V.dataInner (V.name S Ψ f) (V.name S Ψ' f') =
  localInner S Ψ Ψ' * V.dataInner (V.projOn S f) (V.projOn S f')
```

## Lean context

```lean
noncomputable section

namespace Space

open NumberField MeasureTheory stdLattice Finset Complex AddChar Matrix IsSchwartzBruhat

variable {E} [Field E] [CMType E] [WeilData E] {n} [Fintype n] {s}
  {S : Set (FinPlace E)} (hS : S.IsConjDisjoint) (V : Space E n s) {Ψ Ψ' : (n → _) → ℂ}

attribute [-simp] map_add

attribute [local simp] finHeisOp idem_apply mem_integralBox idem_mul_self localInner Set.indicator
  Finsupp.sum smul_smul idem_mul_mem_Ô heisenbergComb schrodingerAct_schrodingerAct mem_stdLattice
  star_idem integral_finsetSum integrable_finsetSum mul_sum sum_mul finVec.eq_1

include hS

attribute [local simp ←] heisRep_right_rho add_assoc map_neg_eq_inv map_add_eq_mul inv_eq_conj

variable [IsSchwartzBruhat S Ψ]

attribute [irreducible] name
```
