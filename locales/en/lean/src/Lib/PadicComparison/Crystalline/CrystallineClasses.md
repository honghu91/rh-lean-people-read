# Mathematical notes on `CrystallineClasses.lean`

Source file `src/Lib/PadicComparison/Crystalline/CrystallineClasses.lean`

Declarations identified: 6.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Known result: Crystalline comparison, which says that p-adic étale cohomology with good
> reduction is crystalline. Only crystallinity is proved here, with no filtration and no
> identification with crystalline cohomology. The invariants come from p-complete torsion-free rings
> modulo elements with divided powers, and they are compared on toric towers one coordinate at a time.
> Source: Bhatt, Morrow, Scholze, Integral p-adic Hodge theory, 2018, Publ. IHÉS 128, Thm 1.1(i)
> (first: Faltings, Crystalline cohomology and p-adic Galois representations, 1989); for the site,
> Bhatt, Prismatic F-gauges, 2022, Rem. 2.5.12; for the line lemma, Andreatta–Brinon, Acyclicité
> géométrique de B_cris relatif, 2013, Comment. Math. Helv. 88.
> 
> This file: Crystalline comparison on charts étale over tori, by adjoining roots of coordinates.
> Čech–Alexander flat base change; crystalline classes span period-ring cohomology.

## `Comparison.IsBijective.isBijectiveOn_of_rootSystems`

> Let t₁,…,t_n be unit-valued functions on U, and let T represent the points y of U with root
> systems of all t_i(y). If root systems of units form lines (`RootSystemsAreLines`) on both
> sides, bijectivity of the comparison on h_T implies it on U.

**Lemma**

For any parameter $n$, $U$, $T$, parameter of type $\mathord{\text{RootSystemsAreLines}}\left(F, \psi\right)$ $l$, parameter of type $\mathord{\text{RootSystemsAreLines}}\left(F', \mathord{\text{ψ'}}\right)$ $l'$, parameter of type $\mathord{\text{c.IsBijectiveOn}}\left(\eta, \mathord{\text{reprBy}}\left(T\right)\right)$ $k$, parameter of type $\mathord{\text{Fin}}\left(n\right) \to \left(U \longrightarrow \mathord{\text{underlyingSet}}\right)$ $t$, parameter $x$, parameter of type $\mathord{\text{\_}} \to \mathord{\text{\_}} \mathbin{\text{→*}} T$ $r$, parameter of type $\forall\, i, A, y,\quad \mathord{\text{IsUnit}}\left(t\left(i, A, y\right).1\right)$ $u$, assuming For any parameter $i$, $\left\langle r\left(i, \mathord{\text{.ofAdd}}\left(1\right)\right) \right\rangle$ equals $t\left(i, T, x\right)$ (denoted by $e$) and For any parameter of type $\mathord{\text{CommAlg}}\left(\mathord{\text{\_}}\right)$ $A$, parameter $y$, parameter of type $\mathord{\text{\_}} \to \mathord{\text{Multiplicative}}\left(\mathbb{Q}\right) \ge 0 \mathbin{\text{→*}} A$ $s$, if (For any parameter $i$, $\left\langle s\left(i, \mathord{\text{.ofAdd}}\left(1\right)\right) \right\rangle$ equals $t\left(i, A, y\right)$), then There is a unique parameter $f$ such that $\mathord{\text{pointMap}}\left(x, A, f\right)$ equals $y$ and (For any parameter $i$, $\mathord{\text{.comp}}\left(\mathord{\text{f.1.hom}}, r\left(i\right)\right)$ equals $s\left(i\right)$) (denoted by $H$), $\mathord{\text{c.IsBijectiveOn}}\left(\eta, U\right)$ holds.

$$
\begin{gathered}
\forall\, n, U, T,\; l : \mathord{\text{RootSystemsAreLines}}\left(F, \psi\right),\; l' : \mathord{\text{RootSystemsAreLines}}\left(F', \mathord{\text{ψ'}}\right),\; k : \mathord{\text{c.IsBijectiveOn}}\left(\eta, \mathord{\text{reprBy}}\left(T\right)\right),\; t : \mathord{\text{Fin}}\left(n\right) \to \left(U \longrightarrow \mathord{\text{underlyingSet}}\right),\; x,\; r : \mathord{\text{\_}} \to \mathord{\text{\_}} \mathbin{\text{→*}} T,\; u : \forall\, i, A, y,\quad \mathord{\text{IsUnit}}\left(t\left(i, A, y\right).1\right),\; e : \forall\, i,\quad \left\langle r\left(i, \mathord{\text{.ofAdd}}\left(1\right)\right) \right\rangle = t\left(i, T, x\right),\; H : \forall\, A : \mathord{\text{CommAlg}}\left(\mathord{\text{\_}}\right),\;y,\;s : \mathord{\text{\_}} \to \mathord{\text{Multiplicative}}\left(\mathbb{Q}\right) \ge 0 \mathbin{\text{→*}} A,\quad \left(\forall\, i,\quad \left\langle s\left(i, \mathord{\text{.ofAdd}}\left(1\right)\right) \right\rangle = t\left(i, A, y\right)\right) \Longrightarrow \left(\exists!\, f,\quad \mathord{\text{pointMap}}\left(x, A, f\right) = y \land \left(\forall\, i,\quad \mathord{\text{.comp}}\left(\mathord{\text{f.1.hom}}, r\left(i\right)\right) = s\left(i\right)\right)\right), \\
\mathord{\text{c.IsBijectiveOn}}\left(\eta, U\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
lemma Comparison.IsBijective.isBijectiveOn_of_rootSystems {n U T} (l : RootSystemsAreLines F ψ)
  (l' : RootSystemsAreLines F' ψ') (k : c.IsBijectiveOn η (reprBy T)) (t : Fin n → (U ⟶
  underlyingSet)) x (r : _ → _ →* T) (u : ∀ i A y, IsUnit (t i A y).1) (e : ∀ i, ⟨r i (.ofAdd 1)⟩ =
  t i T x) (H : ∀ (A : CommAlg _) y (s : _ → Multiplicative ℚ≥0 →* A), (∀ i, ⟨s i (.ofAdd 1)⟩ =
  t i A y) → ∃! f, pointMap x A f = y ∧ ∀ i, .comp f.1.hom (r i) = s i) : c.IsBijectiveOn η U
```

## `hasCrysComparison_chart`

> Crystalline comparison on a chart. Given `CrysPeriodAlgebra`, O_C an R-algebra, and B étale
> over R[X_1,…,X_d] by X_i ↦ t_i with all t_i units, the functor D ↦ Hom_R(B, D) on
> O_C-algebras satisfies `HasCrysComparison`.
> 
> Known result: Crystalline comparison: p-adic étale cohomology with good reduction is crystalline.

**Lemma**

For any parameter $R$, parameter $d$, parameter of type $\mathord{\text{CommAlg}}\left(R\right)$ $B$, parameter of type $\mathord{\text{Fin}}\left(d\right) \to B$ $t$, parameter of type $\mathord{\text{Etale}}\left(\mathord{\text{polyEval}}\left(t\right)\right)$ $\mathord{\text{ht}}$, parameter of type $\forall\, i,\quad \mathord{\text{IsUnit}}\left(t\left(i\right)\right)$ $\mathord{\text{hu}}$, assuming an instance of $\mathord{\text{CrysPeriodAlgebra}}$ is available and $R$ is a commutative ring and an instance of $\mathord{\text{Algebra}}\left(R, \mathord{\text{OC}}\right)$ is available, $\mathord{\text{HasCrysComparison}}\left(\mathord{\text{restrictAlg}}\left(R, \mathord{\text{\_}}\right) \mathbin{\text{⋙}} \mathord{\text{reprBy}}\left(B\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[h : \mathord{\text{CrysPeriodAlgebra}}\right],\; R,\; \left[\mathord{\text{CommRing}}\left(R\right)\right],\; \left[\mathord{\text{Algebra}}\left(R, \mathord{\text{OC}}\right)\right],\; d,\; B : \mathord{\text{CommAlg}}\left(R\right),\; t : \mathord{\text{Fin}}\left(d\right) \to B,\; \mathord{\text{ht}} : \mathord{\text{Etale}}\left(\mathord{\text{polyEval}}\left(t\right)\right),\; \mathord{\text{hu}} : \forall\, i,\quad \mathord{\text{IsUnit}}\left(t\left(i\right)\right), \\
\mathord{\text{HasCrysComparison}}\left(\mathord{\text{restrictAlg}}\left(R, \mathord{\text{\_}}\right) \mathbin{\text{⋙}} \mathord{\text{reprBy}}\left(B\right)\right)
\end{gathered}
$$

**Lean declaration (line 50)**

```lean
lemma hasCrysComparison_chart [h : CrysPeriodAlgebra] {R} [CommRing R] [Algebra R OC] {d} {B :
  CommAlg R} (t : Fin d → B) (ht : Etale (polyEval t)) (hu : ∀ i, IsUnit (t i)) :
  HasCrysComparison (restrictAlg R _ ⋙ reprBy B)
```

## `FP.pdReduction_reprBy`

> For an algebra G over S/𝔡(S), the functor B ↦ Hom(G, B/𝔡(B)) on p-torsion-free p-complete
> S-algebras has flat base change: its cohomology commutes with flat extension of the
> coefficients.

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 81)**

```lean
lemma FP.pdReduction_reprBy [CommRing S] G :
  FP (freeAb.obj (pdReduction (.id (S ⧸ _)) ⋙ reprBy G)) := let L : CrysTest S ⥤ _ :=
    (.mk (fun B ↦ {x : ULift (G ⟶ _) × (G → B) // ∀ g, (x.2 g : _ ⧸ pdIdeal B) = x.1.1 g}) fun f ↦
    ↾fun x ↦ ⟨(⟨_ ≫ (pdReduction (.id _)).2 f⟩, _), (congr((pdReduction _).2 f $(x.2 ·)))⟩)
  isClosedClass.of_bijective (Subfunctor.range (.mk fun _ ↦ ↾(·.1.1) : L ⟶ _)).ι (fun B ↦
    (Equiv.subtypeUnivEquiv
    fun y ↦ ⟨⟨(y, _), (Quot.out_eq <| y.1.1 ·)⟩, rfl⟩).bijective) fun _ _ _ ↦ fun _ ↦ by
    refine Ten.devissage.bijective_range_of_cech _ fun m ↦ have hy :=
        ((eval₂Hom (G.3.2.comp (pdQuotientMk S)) Prod.snd).liftOfSurjective_comp_apply
        (⟨.X ⟨0, ·⟩, by simp⟩) ⟨(pdQuotientMk _).comp _, fun _ ↦
        eq_zero_iff_mem.2 ∘ algebraMap_mem_pdIdeal S _⟩); Ten.devissage.isClosedClass.of_bijective
        (pointMap ⟨fun i ↦ ⟨(⟨CommAlg.homOfRingHom _ (Quot.ind (by simpa using! hy <| C ·))⟩, _),
        (.X ⟨i, ·⟩ |> hy |>.symm.trans (congrArg _ (by simp)))⟩, by tauto⟩) (fun B ↦
        .of_existsUnique _ fun e ↦ (Equiv.ulift.existsUnique_congr fun g ↦ ?_).2 (existsUnique_lift
        _ _ (aeval fun (i, g) ↦ (e.1 i).1.2 g) fun f h ↦ ?_)) (Ten.freeAb_reprBy _)
    have h : Function.Injective (·.1.2 : L B → _) := fun a b h ↦ by ext <;> simp_all [← a.2, b.2]
    erw [Subtype.ext_iff]; simp [← h.eq_iff, funext_iff, MvPolynomial.algHom_ext_iff]; rfl
    erw [← eq_zero_iff_mem, ← map_zero (e.1 0).1.1.1.1, ← h]; apply f.induction_on <;>
      simp_all [(e.1 _).2, show ∀ i, (e.1 i).1.1 = _ from (e.2 · 0)] <;> tauto
```

## `crysComparison`

> The comparison along the functor sending a p-adic test c to D = completed A_max ⊗ W(c^♭),
> viewed over S, from coefficients D to B_max ⊗ D by x ↦ 1 ⊗ x.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 107)**

```lean
noncomputable abbrev crysComparison :=
  Comparison.of (F := moduleCoeff (asModules (ι _))) (crysThickening ⋙ CrysTest.restrictScalars S :)
  (tensorWith.mk Bcris (1 : Bcris) (asModules (crysThickening ⋙ ι _)))
```

## `toCrysPoints`

> The natural map V(c) → V(D/𝔡(D)) on p-adic tests c induced by `testToThickening`, D the
> completion of A_max ⊗ W(c^♭) viewed over S.

**Definition**

define $\mathord{\text{toCrysPoints}}$ as $\mathord{\text{whiskerRight}}\left(\mathord{\text{whiskerRight}}\left(\mathord{\text{testToThickening}}, \mathord{\text{restrictAlg}}\,\ldots\right) \gg \mathord{\text{crysThickening.whiskerLeft}}\left(i\right), \mathord{\text{V.toFunctor}}\right)$ with values of type $\mathord{\text{PadicTest.algFunctor}} \mathbin{\text{⋙}} \mathord{\text{restrictAlg}}\left(R, \mathord{\text{\_}}\right) \mathbin{\text{⋙}} \mathord{\text{V.toFunctor}} \longrightarrow \left(\mathord{\text{crysThickening}} \mathbin{\text{⋙}} \mathord{\text{CrysTest.restrictScalars}}\left(\mathord{\text{\_}}\right)\right) \mathbin{\text{⋙}} \mathord{\text{pdReduction}}\left(r\right) \mathbin{\text{⋙}} \mathord{\text{V.toFunctor}}$.

$$
\mathord{\text{toCrysPoints}} = \mathord{\text{whiskerRight}}\left(\mathord{\text{whiskerRight}}\left(\mathord{\text{testToThickening}}, \mathord{\text{restrictAlg}}\,\ldots\right) \gg \mathord{\text{crysThickening.whiskerLeft}}\left(i\right), \mathord{\text{V.toFunctor}}\right)
$$

**Lean declaration (line 113)**

```lean
noncomputable def toCrysPoints : PadicTest.algFunctor ⋙ restrictAlg R _ ⋙ V.toFunctor ⟶
  (crysThickening ⋙ CrysTest.restrictScalars _) ⋙ pdReduction r ⋙ V.toFunctor := whiskerRight
  (whiskerRight testToThickening (restrictAlg ..) ≫ crysThickening.whiskerLeft i) V.toFunctor
```

## `span_range_crysComparison_pull_eq_top`

> Let S be a p-complete DVR, uniformiser p, r: R → S/𝔡(S) compatible with O_C → A_max/𝔡, V as
> in `IsCharting`. If the period cohomology of V on p-adic tests is finite over B_max,
> restrictions from H^n(V(D/𝔡), D), D over S, span it.
> 
> Known result: Crystalline comparison: p-adic étale cohomology with good reduction is crystalline.

**Lemma**

For any parameter of type $\mathord{\text{IsIso}}\left(i\right)$ $\mathord{\text{\_}}$, parameter of type $\mathord{\text{IsCompleteTorsionFree}}\left(S\right)$ $\mathord{\text{hS}}$, parameter of type $\mathord{\text{IsCharting}}\left(V\right)$ $\mathord{\text{hV}}$, parameter of type $\mathord{\text{Irreducible}}\left(\left(p : S\right)\right)$ $\mathord{\text{hp}}$, parameter of type $\forall\, n,\quad \mathord{\text{Module.Finite}}\left(\mathord{\text{Bcris}}, H\left(\mathord{\text{freeAb.obj}}\left(\mathord{\text{PadicTest.algFunctor}} \mathbin{\text{⋙}} \mathord{\text{restrictAlg}}\left(R, \mathord{\text{\_}}\right) \mathbin{\text{⋙}} \mathord{\text{V.toFunctor}}\right), \mathord{\text{moduleCoeff}}\left(\mathord{\text{asModules}}\left(\mathord{\text{crysThickening}} \mathbin{\text{⋙}} \iota\left(\mathord{\text{\_}}\right)\right) \mathbin{\text{⋙}} \mathord{\text{tensorWith}}\left(\mathord{\text{Bcris}}, \mathord{\text{Bcris}}\right)\right), n\right)\right)$ $F$, parameter $n$, assuming an instance of $\mathord{\text{IsDomain}}\left(S\right)$ is available and an instance of $\mathord{\text{IsDiscreteValuationRing}}\left(S\right)$ is available, $\mathord{\text{span}}\left(\mathord{\text{Bcris}}, \mathord{\text{.range}}\left(\mathord{\text{crysComparison.pull}}\left(\mathord{\text{freeAbMap}}\left(\mathord{\text{toCrysPoints}}\left(V, i\right)\right), n\right)\right)\right)$ equals $\top$.

$$
\begin{gathered}
\forall\, \mathord{\text{\_}} : \mathord{\text{IsIso}}\left(i\right),\; \left[\mathord{\text{IsDomain}}\left(S\right)\right],\; \left[\mathord{\text{IsDiscreteValuationRing}}\left(S\right)\right],\; \mathord{\text{hS}} : \mathord{\text{IsCompleteTorsionFree}}\left(S\right),\; \mathord{\text{hV}} : \mathord{\text{IsCharting}}\left(V\right),\; \mathord{\text{hp}} : \mathord{\text{Irreducible}}\left(\left(p : S\right)\right),\; F : \forall\, n,\quad \mathord{\text{Module.Finite}}\left(\mathord{\text{Bcris}}, H\left(\mathord{\text{freeAb.obj}}\left(\mathord{\text{PadicTest.algFunctor}} \mathbin{\text{⋙}} \mathord{\text{restrictAlg}}\left(R, \mathord{\text{\_}}\right) \mathbin{\text{⋙}} \mathord{\text{V.toFunctor}}\right), \mathord{\text{moduleCoeff}}\left(\mathord{\text{asModules}}\left(\mathord{\text{crysThickening}} \mathbin{\text{⋙}} \iota\left(\mathord{\text{\_}}\right)\right) \mathbin{\text{⋙}} \mathord{\text{tensorWith}}\left(\mathord{\text{Bcris}}, \mathord{\text{Bcris}}\right)\right), n\right)\right),\; n, \\
\mathord{\text{span}}\left(\mathord{\text{Bcris}}, \mathord{\text{.range}}\left(\mathord{\text{crysComparison.pull}}\left(\mathord{\text{freeAbMap}}\left(\mathord{\text{toCrysPoints}}\left(V, i\right)\right), n\right)\right)\right) = \top
\end{gathered}
$$

**Lean declaration (line 124)**

```lean
lemma span_range_crysComparison_pull_eq_top (_ : IsIso i) [IsDomain S] [IsDiscreteValuationRing S]
  (hS : IsCompleteTorsionFree S) (hV : IsCharting V) (hp : Irreducible (p : S)) (F : ∀ n,
  Module.Finite Bcris (H (freeAb.obj (PadicTest.algFunctor ⋙ restrictAlg R _ ⋙ V.toFunctor))
  (moduleCoeff (asModules (crysThickening ⋙ ι _) ⋙ tensorWith Bcris Bcris)) n)) n :
  span Bcris (.range (crysComparison.pull (freeAbMap (toCrysPoints V i)) n)) = ⊤
```

## Lean context

```lean
open Algebra.TensorProduct ULift TimesBNat CategoryTheory Comparison CommRingCat Envelope Fin
  IsDiscreteValuationRing LinearEquiv MvPolynomial RingHom Submodule TensorProduct
  CategoryTheory.Functor ObjectProperty Ideal.Quotient Module.Flat

variable {p : ℕ} [ThePrime p] {C C'} [Category C] [Category C'] {F F'} {c :
  @Comparison C C' _ _ F F'} {ψ : C ⥤ CommAlg OC} {ψ'} {η : ψ' ⟶ c.φ ⋙ ψ} {S : Type}

variable {R} [CommRing S] [CommRing R] {r : R →+* _ ⧸ pdIdeal S} {X : CommAlg R ⥤ Type 1} (V :
  Subfunctor X) [h : CrysPeriodAlgebra] [Algebra R OC] [Algebra S Amax] (i :
  pdReduction ocToAmaxModPd ⋙ restrictAlg R OC ⟶ CrysTest.restrictScalars S ⋙ pdReduction r)

attribute [-instance] addCommGroupH
```
