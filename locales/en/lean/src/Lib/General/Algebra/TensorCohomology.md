# Mathematical notes on `TensorCohomology.lean`

Source file `src/Lib/General/Algebra/TensorCohomology.lean`

Declarations identified: 10.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of commutative and general algebra (textbook or folklore).
> 
> This file: Flat change of coefficients in Ext cohomology is a map of delta-functors.

## `baseChangeMap_tmul`

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 17)**

```lean
@[simp] lemma baseChangeMap_tmul m x : baseChangeMap T M N Φ n (m ⊗ₜ x) =
  push N (tensorWith.mk T m Φ) n x := (rfl)
```

## `Comparison.pullₗ`

> For β: Φ∘φ → Φ' of functors to S-modules and α: N' → N∘φ, the comparison map H^n(N, Φ) →
> H^n(N', Φ') as an S-linear map.

This declaration is shown in the original Lean. Expected ,, found with.

**Lean declaration (line 22)**

```lean
noncomputable def Comparison.pullₗ n : H N (moduleCoeff Φ) n →ₗ[S] H N' (moduleCoeff Φ') n :=
  {(ofModuleHom _ β).pull α n
  with map_smul' _ := by apply pull_push ⟨φ, _⟩; ext; apply_rules [ULift.ext, LinearMap.map_smul]}
```

## `baseChangeMap_pull`

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 26)**

```lean
lemma baseChangeMap_pull x : baseChangeMap T M _ _ n ((pullₗ β α n).lTensor M x) = pullₗ
    (by exact whiskerRight β (tensorWith T M)) α n (baseChangeMap T M N Φ n x) := by
  induction x <;> simp_all; symm; apply pull_push ⟨φ, _⟩; rfl
```

## `push_homReprEquiv_symm`

**Lemma**

For any parameter $\beta$, $A$, $x$, $\mathord{\text{push}}\left(\mathord{\text{\_}}, \beta, 0, \mathord{\text{mk₀}}\left(\mathord{\text{homReprEquiv}}\left(A, K\right).\mathord{\text{symm}}\left(x\right)\right)\right)$ equals $\mathord{\text{mk₀}}\left(\mathord{\text{homReprEquiv}}\left(A, N\right).\mathord{\text{symm}}\left(\beta\left(A, x\right)\right)\right)$.

$$
\begin{gathered}
\forall\, \beta, A, x, \\
\mathord{\text{push}}\left(\mathord{\text{\_}}, \beta, 0, \mathord{\text{mk₀}}\left(\mathord{\text{homReprEquiv}}\left(A, K\right).\mathord{\text{symm}}\left(x\right)\right)\right) = \mathord{\text{mk₀}}\left(\mathord{\text{homReprEquiv}}\left(A, N\right).\mathord{\text{symm}}\left(\beta\left(A, x\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma push_homReprEquiv_symm β A x : push _ β 0 (mk₀ ((homReprEquiv A K).symm x)) =
  mk₀ ((homReprEquiv A N).symm (β A x))
```

## `Ten.freeAb_reprBy`

**Lemma**

For any parameter $A$, $\mathord{\text{AllBijective}}\left(\left(\mathord{\text{baseChangeMap}}\left(T, M, \mathord{\text{freeAb}}\left(\mathord{\text{reprBy}}\left(A\right)\right), \Phi, \mathord{\cdot}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, A, \\
\mathord{\text{AllBijective}}\left(\left(\mathord{\text{baseChangeMap}}\left(T, M, \mathord{\text{freeAb}}\left(\mathord{\text{reprBy}}\left(A\right)\right), \Phi, \mathord{\cdot}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma Ten.freeAb_reprBy A : AllBijective (baseChangeMap T M (freeAb (reprBy A)) Φ ·)
```

## `hasFlatBaseChange_reprFunctor`

**Lemma**

For any parameter of type $C$ $A$, $\mathord{\text{FP}}\left(\mathord{\text{freeAb}}\left(\mathord{\text{reprBy}}\left(A\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, A : C, \\
\mathord{\text{FP}}\left(\mathord{\text{freeAb}}\left(\mathord{\text{reprBy}}\left(A\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
lemma hasFlatBaseChange_reprFunctor (A : C) :
  FP (freeAb (reprBy A))
```

## `Ten.devissage`

> For M flat over S, the maps M ⊗_S Ext^n(N, Φ) → Ext^n(N, M ⊗ Φ) admit dévissage in N
> (`Devissage`): the four and five lemmas apply to them along short exact sequences.

**Lemma**

assuming an instance of $\mathord{\text{Flat}}\left(S, M\right)$ is available, $\mathord{\text{Devissage}}\left(\left(\mathord{\text{baseChangeMap}}\left(T, M, \mathord{\cdot}, \Phi, \mathord{\cdot}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Flat}}\left(S, M\right)\right], \\
\mathord{\text{Devissage}}\left(\left(\mathord{\text{baseChangeMap}}\left(T, M, \mathord{\cdot}, \Phi, \mathord{\cdot}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 45)**

```lean
lemma Ten.devissage [Flat S M] : Devissage (baseChangeMap T M · Φ ·)
```

## `IsAcyclicAt`

> Restriction along φ from H^n(h_B, F) to the cohomology of Hom(B, φ –) with coefficients F∘φ
> is bijective for all n; so the latter is F(B), in degree 0.

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 60)**

```lean
abbrev IsAcyclicAt (φ : C' ⥤ C) F B := IsBijective (.restrict φ F) (freeAbMap (𝟙 (φ ⋙ reprBy B)))
```

## `CoeffCompBij`

> For β: Ψ∘φ → Ψ', α: N' → N∘φ and a functor F to S-modules, the statement that H^n(N, F∘Ψ) →
> H^n(N', F∘Ψ') is bijective for all n.

**Abbreviation**

Given parameter $\mathord{\text{Ψ'}}$, parameter of type $\varphi \mathbin{\text{⋙}} \Psi \longrightarrow \mathord{\text{Ψ'}}$ $\beta$, parameter of type $N' \longrightarrow \varphi \mathbin{\text{⋙}} N$ $\alpha$, parameter $F$, define $\mathord{\text{CoeffCompBij}}\left(\mathord{\text{Ψ'}}, \beta, \alpha, F\right)$ as $\mathord{\text{ofModuleHom}}\left(\left(S := S\right), \varphi, \left(\Phi := \Psi \mathbin{\text{⋙}} F\right), \mathord{\text{whiskerRight}}\left(\beta, F\right)\right).\mathord{\text{IsBijective}}\left(\alpha\right)$.

$$
\mathord{\text{CoeffCompBij}}\left(\mathord{\text{Ψ'}}, \beta, \alpha, F\right) = \mathord{\text{ofModuleHom}}\left(\left(S := S\right), \varphi, \left(\Phi := \Psi \mathbin{\text{⋙}} F\right), \mathord{\text{whiskerRight}}\left(\beta, F\right)\right).\mathord{\text{IsBijective}}\left(\alpha\right)
$$

**Lean declaration (line 66)**

```lean
abbrev CoeffCompBij {Ψ'} (β : φ ⋙ Ψ ⟶ Ψ') (α : N' ⟶ φ ⋙ N) F :=
  (ofModuleHom (S := S) φ (Φ := Ψ ⋙ F) (whiskerRight β F)).IsBijective α
```

## `Comparison.IsBijective.baseChangeMap_bijective_iff`

**Lemma**

For any parameter of type $\mathord{\text{ofModuleHom}}\left(\varphi, \beta\right).\mathord{\text{IsBijective}}\left(\alpha\right)$ $H$, parameter of type $\mathord{\text{FP}}\left(N\right)$ $h$, assuming an instance of $\mathord{\text{Flat}}\left(S, M\right)$ is available, $\mathord{\text{AllBijective}}\left(\left(\mathord{\text{baseChangeMap}}\left(T, M, N', \mathord{\text{Φ'}}, \mathord{\cdot}\right)\right)\right)$ holds if and only if $\mathord{\text{CoeffCompBij}}\left(\beta, \alpha, \mathord{\text{\_root\_.tensorWith}}\left(T, M\right)\right)$ holds.

$$
\begin{gathered}
\forall\, H : \mathord{\text{ofModuleHom}}\left(\varphi, \beta\right).\mathord{\text{IsBijective}}\left(\alpha\right),\; \left[\mathord{\text{Flat}}\left(S, M\right)\right],\; h : \mathord{\text{FP}}\left(N\right), \\
\mathord{\text{AllBijective}}\left(\left(\mathord{\text{baseChangeMap}}\left(T, M, N', \mathord{\text{Φ'}}, \mathord{\cdot}\right)\right)\right) \iff \mathord{\text{CoeffCompBij}}\left(\beta, \alpha, \mathord{\text{\_root\_.tensorWith}}\left(T, M\right)\right)
\end{gathered}
$$

**Lean declaration (line 69)**

```lean
lemma Comparison.IsBijective.baseChangeMap_bijective_iff (H : (ofModuleHom φ β).IsBijective α) [Flat
  S M] (h : FP N) : AllBijective (baseChangeMap T M N' Φ' ·) ↔ CoeffCompBij β α (_root_.tensorWith T
  M)
```

## Lean context

```lean
open CategoryTheory TensorProduct Function Module Flat Abelian.Ext H Comparison LongExactSeq Functor

variable {C C'} [Category C] [Category C'] {S T M} [CommRing S] [CommRing T] [Algebra S T]
  [AddCommGroup M] [Module S M] [Module T M] [IsScalarTower S T M] {Φ : C ⥤ ModuleCat S} {Φ' φ}
  {N K : AbFunctor C} {N' : AbFunctor C'} {n} (β : φ ⋙ Φ ⟶ Φ') (α : N' ⟶ φ ⋙ N)

variable {β α D} [Category D] {Ψ : C ⥤ D}
```
