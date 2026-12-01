# Mathematical notes on `EllAdicCohomology.lean`

Source file `src/Lib/Cohomology/Etale/EllAdicCohomology.lean`

Declarations identified: 11.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
> result; see Lib.Cohomology.Etale.ContinuityAtlas).
> 
> Part of: Derived completeness for a principal ideal: Nakayama, finiteness, completed base change
> (known result; see Lib.PadicComparison.Completion.RootSystems).
> 
> This file: Geometric l-adic cohomology with Galois action; reduction from Z_l to F_l
> coefficients.

## `ellAdicCoeff`

> The coefficient functor ℤ_ℓ on test rings: A goes to the ring of ℓ-typical Witt vectors of
> the locally constant functions Spec A → 𝔽_ℓ.

**Abbreviation**

define $\mathord{\text{ellAdicCoeff}}$ as $\mathord{\text{moduleCoeff}}\left(\mathord{\text{asModules}}\left(\left(\mathord{\text{testIncl}} \mathbin{\text{⋙}} \mathord{\text{locConstAlg}}\right) \mathbin{\text{⋙}} \mathord{\text{wittFunctor}}\left(\mathord{\text{ℤ\_}}\left[\mathord{\text{ℓ}}\right]\right)\right)\right)$.

$$
\mathord{\text{ellAdicCoeff}} = \mathord{\text{moduleCoeff}}\left(\mathord{\text{asModules}}\left(\left(\mathord{\text{testIncl}} \mathbin{\text{⋙}} \mathord{\text{locConstAlg}}\right) \mathbin{\text{⋙}} \mathord{\text{wittFunctor}}\left(\mathord{\text{ℤ\_}}\left[\mathord{\text{ℓ}}\right]\right)\right)\right)
$$

**Lean declaration (line 22)**

```lean
abbrev ellAdicCoeff := moduleCoeff (asModules ((testIncl ⋙ locConstAlg) ⋙ wittFunctor ℤ_[ℓ]))
```

## `ellAdicPull`

> For functors M,N on tests, the additive map sending α: M→N to the ℚ_ℓ-linear pull-back
> ℚ_ℓ⊗Ext^n(N,F)→ℚ_ℓ⊗Ext^n(M,F), F the ℤ_ℓ coefficient functor.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 26)**

```lean
def ellAdicPull n {M N} := AddMonoidHom.mk' (fun α : M ⟶ N ↦ (H.mapₗ ℤ_[ℓ] ellAdicCoeff α
  n).baseChange ℚ_[ℓ]) (by aesop (add simp [H.mapₗ, H.map, Abelian.Ext.mk₀_add, tmul_add]))
```

## `ellAdicPull.comp`

**Lemma**

For any parameter $M$, $N$, $K$, parameter $\alpha$, $\beta$, $x$, $\mathord{@}\mathord{\text{ellAdicPull}}\left(\mathord{\text{ℓ}}, \mathord{\text{\_}}, n, M, N, \alpha, \mathord{@}\mathord{\text{ellAdicPull}}\left(\mathord{\text{ℓ}}, \mathord{\text{\_}}, n, N, K, \beta, x\right)\right)$ equals $\mathord{\text{ellAdicPull}}\left(n, \alpha \gg \beta, x\right)$.

$$
\begin{gathered}
\forall\, M, N, K,\; \alpha, \beta, x, \\
\mathord{@}\mathord{\text{ellAdicPull}}\left(\mathord{\text{ℓ}}, \mathord{\text{\_}}, n, M, N, \alpha, \mathord{@}\mathord{\text{ellAdicPull}}\left(\mathord{\text{ℓ}}, \mathord{\text{\_}}, n, N, K, \beta, x\right)\right) = \mathord{\text{ellAdicPull}}\left(n, \alpha \gg \beta, x\right)
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
lemma ellAdicPull.comp {M N K} α β x : @ellAdicPull ℓ _ n M N α (@ellAdicPull ℓ _ n N K β x) =
  ellAdicPull n (α ≫ β) x
```

## `geomPoints`

> The functor sending an R-scheme X to the functor of points X_Ω, whose points in B are pairs
> x ∈ X(B), ω: Ω → B compatible over R.

This declaration is shown in the original Lean. Expected ,, found :=.

**Lean declaration (line 36)**

```lean
def geomPoints : Over (Spec R) ⥤ PointFunctor :=
  .mk (pointsToBase ·.hom |> baseChangeOf <| ofHom (algebraMap R Ω)) fun f ↦
  {app _ := ↾fun x ↦ ⟨(⟨x.1.1.1 ≫ f.1⟩, _), .trans congr(⟨Spec.preimage $(by simp)⟩) x.2⟩}
```

## `ellAdicCohom`

> ℓ-adic cohomology: the contravariant functor X ↦ V^n(X) = ℚ_ℓ ⊗ Hⁿ(X_Ω, ℤ_ℓ) from R-schemes
> to ℚ_ℓ-vector spaces, computed on test rings.

**Definition**

Given parameter $n$, define $\mathord{\text{ellAdicCohom}}\left(n\right)$ as $\mathord{\text{geomPoints}}\left(R, \Omega\right).\mathord{\text{op}} \mathbin{\text{⋙}} \mathord{\text{.mk}}\left(\mathord{\text{\_}}, u \mapsto \mathord{\text{ModuleCat.ofHom}}\left(\mathord{\text{ellAdicPull}}\left(n, \mathord{\text{freeAb.map}}\left(\mathord{\text{mapOnTests}}\left(\mathord{\text{u.unop}}\right)\right)\right)\right)\right)$.

$$
\mathord{\text{ellAdicCohom}}\left(n\right) = \mathord{\text{geomPoints}}\left(R, \Omega\right).\mathord{\text{op}} \mathbin{\text{⋙}} \mathord{\text{.mk}}\left(\mathord{\text{\_}}, u \mapsto \mathord{\text{ModuleCat.ofHom}}\left(\mathord{\text{ellAdicPull}}\left(n, \mathord{\text{freeAb.map}}\left(\mathord{\text{mapOnTests}}\left(\mathord{\text{u.unop}}\right)\right)\right)\right)\right)
$$

**Lean declaration (line 42)**

```lean
def ellAdicCohom n := (geomPoints R Ω).op ⋙ .mk _ fun u ↦
  ModuleCat.ofHom (ellAdicPull n (freeAb.map (mapOnTests u.unop)))
```

## `ellAdicCohom.galoisAction`

> The representation of Γ on V^n(X), Γ acting on Ω over R, in which g acts by pull-back along
> (ω, x) ↦ (ω∘g, x) on X_Ω.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 47)**

```lean
def ellAdicCohom.galoisAction X n : Representation ℚ_[ℓ] Γ (ellAdicCohom R Ω n ⟨X⟩) :=
  .comp ⟨⟨fun g : Ω ≃ₐ[R] Ω ↦ ellAdicPull n (freeAb.map (mapOnTests
  (baseChangeTransition _ (ofHom g) (by aesop)))), congr($((ellAdicCohom ..).map_id _).1)⟩,
  by intros; ext; erw [ellAdicPull.comp, ← freeAb.4]; rfl⟩ (MulSemiringAction.toAlgAut ..)
```

## `ellAdicCohom.map_galoisAction`

**Lemma**

For any parameter $X$, $Y$, parameter of type $X \longrightarrow Y$ $f$, parameter of type $\Gamma$ $g$, parameter $x$, $\mathord{\text{ellAdicCohom}}\left(R, \Omega, n\right).\mathord{\text{map}}\left(\mathord{\text{f.op}}, \mathord{\text{galoisAction}}\,\ldots\left(g, x\right)\right)$ equals $\mathord{\text{galoisAction}}\,\ldots\left(g, \mathord{\text{ellAdicCohom}}\,\ldots.\mathord{\text{map}}\left(\mathord{\text{f.op}}, x\right)\right)$.

$$
\begin{gathered}
\forall\, X, Y,\; f : X \longrightarrow Y,\; g : \Gamma,\; x, \\
\mathord{\text{ellAdicCohom}}\left(R, \Omega, n\right).\mathord{\text{map}}\left(\mathord{\text{f.op}}, \mathord{\text{galoisAction}}\,\ldots\left(g, x\right)\right) = \mathord{\text{galoisAction}}\,\ldots\left(g, \mathord{\text{ellAdicCohom}}\,\ldots.\mathord{\text{map}}\left(\mathord{\text{f.op}}, x\right)\right)
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma ellAdicCohom.map_galoisAction {X Y} (f : X ⟶ Y) (g : Γ) x :
  (ellAdicCohom R Ω n).map f.op ((galoisAction ..) g x) = (galoisAction ..) g ((ellAdicCohom
  ..).map f.op x)
```

## `exists_ellAdicCoeff_modShortExact_pow`

> For every k there is a map q from the coefficient functor ℤ_ℓ on test rings to the locally
> constant functions with values in W_k(𝔽_ℓ) making 0 → ℤ_ℓ → ℤ_ℓ → W_k(𝔽_ℓ) → 0 exact, the
> first map being multiplication by ℓ^k.

**Lemma**

For any parameter $k$, There exists parameter of type $\mathord{\text{ellAdicCoeff}} \longrightarrow \mathord{\text{locConstCoeff}}\left(\left\langle \mathord{\text{TruncatedWittVector}}\left(\mathord{\text{ℓ}}, k, \mathord{\text{ZMod}}\left(\mathord{\text{ℓ}}\right)\right) \right\rangle\right)$ $q$ such that $\mathord{\text{ModShortExact}}\left(\uparrow \left(\mathord{\text{ℓ}}^{k}\right), q\right)$ holds.

$$
\begin{gathered}
\forall\, k, \\
\exists\, q : \mathord{\text{ellAdicCoeff}} \longrightarrow \mathord{\text{locConstCoeff}}\left(\left\langle \mathord{\text{TruncatedWittVector}}\left(\mathord{\text{ℓ}}, k, \mathord{\text{ZMod}}\left(\mathord{\text{ℓ}}\right)\right) \right\rangle\right),\quad \mathord{\text{ModShortExact}}\left(\uparrow \left(\mathord{\text{ℓ}}^{k}\right), q\right)
\end{gathered}
$$

**Lean declaration (line 59)**

```lean
lemma exists_ellAdicCoeff_modShortExact_pow k : ∃ q :
  ellAdicCoeff ⟶ locConstCoeff ⟨TruncatedWittVector ℓ k (ZMod ℓ)⟩, ModShortExact ↑(ℓ ^ k) q
```

## `exists_ellAdicCoeff_modShortExact`

> On test rings there is q: ℤ_ℓ → 𝔽_ℓ (Witt vectors of locally constant 𝔽_ℓ-valued functions,
> to these functions) making 0 → ℤ_ℓ → ℤ_ℓ → 𝔽_ℓ → 0 exact, the first map being ℓ; and every
> Ext^n(N, ℤ_ℓ) is ℓ-complete (`IsDerivedComplete`).

**Lemma**

There exists parameter of type $\mathord{\text{ellAdicCoeff}} \longrightarrow \mathord{\text{locConstCoeff}}\left(\left\langle \mathord{\text{ZMod}}\left(\mathord{\text{ℓ}}\right) \right\rangle\right)$ $q$ such that $\mathord{\text{ModShortExact}}\left(\uparrow \mathord{\text{ℓ}}, q\right)$ holds and (For any parameter $N$, $n$, $\mathord{\text{IsDerivedComplete}}\left(\left(\mathord{\text{ℓ}} : \mathord{\text{ℤ\_}}\left[\mathord{\text{ℓ}}\right]\right), H\left(N, \mathord{\text{ellAdicCoeff}}, n\right)\right)$ holds).

$$
\exists\, q : \mathord{\text{ellAdicCoeff}} \longrightarrow \mathord{\text{locConstCoeff}}\left(\left\langle \mathord{\text{ZMod}}\left(\mathord{\text{ℓ}}\right) \right\rangle\right),\quad \mathord{\text{ModShortExact}}\left(\uparrow \mathord{\text{ℓ}}, q\right) \land \left(\forall\, N, n,\quad \mathord{\text{IsDerivedComplete}}\left(\left(\mathord{\text{ℓ}} : \mathord{\text{ℤ\_}}\left[\mathord{\text{ℓ}}\right]\right), H\left(N, \mathord{\text{ellAdicCoeff}}, n\right)\right)\right)
$$

**Lean declaration (line 71)**

```lean
lemma exists_ellAdicCoeff_modShortExact : ∃ q : ellAdicCoeff ⟶ locConstCoeff ⟨ZMod ℓ⟩,
  ModShortExact ↑ℓ q ∧ ∀ N n, IsDerivedComplete (ℓ : ℤ_[ℓ]) (H N ellAdicCoeff n)
```

## `finite_H_ellAdicCoeff`

> For a functor N from test rings to abelian groups: if Ext^n(N, 𝔽_ℓ) is finite, then Ext^n(N,
> ℤ_ℓ) is a finitely generated ℤ_ℓ-module, the coefficients being the locally constant
> 𝔽_ℓ-valued functions on Spec and their Witt vectors.

**Lemma**

For any parameter $N$, parameter of type $\mathord{\text{Finite}}\left(H\left(N, \mathord{\text{locConstCoeff}}\left(\left\langle \mathord{\text{ZMod}}\left(\mathord{\text{ℓ}}\right) \right\rangle\right), n\right)\right)$ $\mathord{\text{\_}}$, $\mathord{\text{Module.Finite}}\left(\mathord{\text{ℤ\_}}\left[\mathord{\text{ℓ}}\right], H\left(N, \mathord{\text{ellAdicCoeff}}, n\right)\right)$ holds.

$$
\begin{gathered}
\forall\, N,\; \mathord{\text{\_}} : \mathord{\text{Finite}}\left(H\left(N, \mathord{\text{locConstCoeff}}\left(\left\langle \mathord{\text{ZMod}}\left(\mathord{\text{ℓ}}\right) \right\rangle\right), n\right)\right), \\
\mathord{\text{Module.Finite}}\left(\mathord{\text{ℤ\_}}\left[\mathord{\text{ℓ}}\right], H\left(N, \mathord{\text{ellAdicCoeff}}, n\right)\right)
\end{gathered}
$$

**Lean declaration (line 81)**

```lean
lemma finite_H_ellAdicCoeff {N} (_ : Finite (H N (locConstCoeff ⟨ZMod ℓ⟩) n)) :
  Module.Finite ℤ_[ℓ] (H N ellAdicCoeff n)
```

## `IsCohomEquiv.bijective_ellAdicPull`

> If α: M → N induces bijections on all Ext groups with coefficients the locally constant
> 𝔽_ℓ-valued functions on test rings, then the pull-back ℚ_ℓ ⊗ Ext^n(N, ℤ_ℓ) → ℚ_ℓ ⊗ Ext^n(M,
> ℤ_ℓ) is bijective for every n.

**Lemma**

For any parameter $M$, $N$, $\alpha$, parameter of type $\mathord{\text{IsCohomEquiv}}\left(\mathord{\text{locConstCoeff}}\left(\left\langle \mathord{\text{ZMod}}\left(\mathord{\text{ℓ}}\right) \right\rangle\right), \alpha\right)$ $h$, $\mathord{\text{Bijective}}\left(\mathord{@}\mathord{\text{ellAdicPull}}\left(\mathord{\text{ℓ}}, \mathord{\text{\_}}, n, M, N, \alpha\right)\right)$ holds.

$$
\begin{gathered}
\forall\, M, N, \alpha,\; h : \mathord{\text{IsCohomEquiv}}\left(\mathord{\text{locConstCoeff}}\left(\left\langle \mathord{\text{ZMod}}\left(\mathord{\text{ℓ}}\right) \right\rangle\right), \alpha\right), \\
\mathord{\text{Bijective}}\left(\mathord{@}\mathord{\text{ellAdicPull}}\left(\mathord{\text{ℓ}}, \mathord{\text{\_}}, n, M, N, \alpha\right)\right)
\end{gathered}
$$

**Lean declaration (line 91)**

```lean
lemma IsCohomEquiv.bijective_ellAdicPull {M N α} (h : IsCohomEquiv (locConstCoeff ⟨ZMod ℓ⟩) α) :
  Bijective (@ellAdicPull ℓ _ n M N α)
```

## Lean context

```lean
noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat LocallyConstant WittVector Function AddCommGrpCat
  TensorProduct Pi

variable {ℓ} [ThePrime ℓ] {n : ℕ} (R : CommRingCat) (Ω) [CommRing Ω] [Algebra R Ω] (Γ) [Group Γ]
  [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]

attribute [local simp] ellAdicPull H.mapₗ H.map_comp
```
