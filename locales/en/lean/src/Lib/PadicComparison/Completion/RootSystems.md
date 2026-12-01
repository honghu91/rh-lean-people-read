# Mathematical notes on `RootSystems.lean`

Source file `src/Lib/PadicComparison/Completion/RootSystems.lean`

Declarations identified: 36.
Declarations shown in the original Lean: 14.

See the Lean context at the end for file-level parameters and notation.

> Known result: Derived completeness for a principal ideal, with Nakayama, finiteness and
> completed base change. Only a principal ideal, modules and Ext groups are treated here, and
> completeness is the bijectivity of x_n - a x_(n+1) on sequences. Base change is for modules of
> finite rank over a discrete valuation ring, where bounded torsion is shown by hand. Source: Stacks
> Project 091N, 091P, 0G1U, 09BA, 0CQY; B. Bhatt, Torsion completions are bounded, JPAA (2019); L.
> Positselski, Contraadjusted modules, contramodules, and reduced cotorsion modules, arXiv 1605.03934.
> 
> This file: Derived completeness: Nakayama, retracts, cohomology, comparison mod a, completed base
> change. Tilting preserves products of two p-adic tests; product-preserving functors keep bijective
> pairs. Period pairs; period sheaf on p-adic tests is additive; p♭ kills coefficients modulo p.
> Functor of root systems with generator acting through roots of unity.

## `IsDerivedComplete`

> The W-module X is π-complete: the map (x_n) ↦ (x_n − π x_{n+1}) on sequences in X is
> bijective.

**Abbreviation**

define $\mathord{\text{IsDerivedComplete}}$ as $\mathord{\text{Bijective}}\left(\mathord{\text{shiftDiff}}\left(X, \pi\right)\right)$.

$$
\mathord{\text{IsDerivedComplete}} = \mathord{\text{Bijective}}\left(\mathord{\text{shiftDiff}}\left(X, \pi\right)\right)
$$

**Lean declaration (line 30)**

```lean
abbrev IsDerivedComplete := Bijective (shiftDiff X π)
```

## `IsDerivedComplete.of_isAdicComplete`

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 32)**

```lean
lemma IsDerivedComplete.of_isAdicComplete (_ : IsAdicComplete (span {π}) X) :
  IsDerivedComplete π X := ⟨out, out⟩
```

## `IsDerivedComplete.exists_eq_of_approx`

**Lemma**

For any parameter of type $\mathord{\text{IsDerivedComplete}}\left(\pi, X\right)$ $\mathord{\text{hD}}$, parameter of type $\mathord{\text{IsDerivedComplete}}\left(\pi, E\right)$ $\mathord{\text{hF}}$, parameter of type $E \mathbin{\text{→ₗ}_{W}} X$ $f$, parameter of type $F \to X$ $g$, parameter $x$, assuming For any parameter $x$, There exists parameter $n$, $y$ such that $g\left(x\right)$ equals $f\left(n\right) + \pi \cdot g\left(y\right)$ (denoted by $h$), There exists parameter $n$ such that $f\left(n\right)$ equals $g\left(x\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hD}} : \mathord{\text{IsDerivedComplete}}\left(\pi, X\right),\; \mathord{\text{hF}} : \mathord{\text{IsDerivedComplete}}\left(\pi, E\right),\; f : E \mathbin{\text{→ₗ}_{W}} X,\; g : F \to X,\; h : \forall\, x,\quad \exists\, n, y,\quad g\left(x\right) = f\left(n\right) + \pi \cdot g\left(y\right),\; x, \\
\exists\, n,\quad f\left(n\right) = g\left(x\right)
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma IsDerivedComplete.exists_eq_of_approx (hD : IsDerivedComplete π X) (hF :
  IsDerivedComplete π E) (f : E →ₗ[W] X) (g : F → X) (h : ∀ x, ∃ n y, g x = f n +
  π • g y) x : ∃ n, f n = g x
```

## `IsDerivedComplete.pi`

**Lemma**

For any parameter $\iota$, parameter of type $\mathord{\text{IsDerivedComplete}}\left(\pi, X\right)$ $h$, $\mathord{\text{IsDerivedComplete}}\left(\pi, \iota \to X\right)$ holds.

$$
\begin{gathered}
\forall\, \iota,\; h : \mathord{\text{IsDerivedComplete}}\left(\pi, X\right), \\
\mathord{\text{IsDerivedComplete}}\left(\pi, \iota \to X\right)
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
lemma IsDerivedComplete.pi {ι} (h : IsDerivedComplete π X) : IsDerivedComplete π (ι → X)
```

## `IsDerivedComplete.of_retract`

> If E is π-complete and linear maps a: E → X, b: X → E have ab = π^m, then X is π-complete.

**Lemma**

For any parameter of type $\mathord{\text{IsDerivedComplete}}\left(\pi, E\right)$ $\mathord{\text{hF}}$, parameter $m$, parameter of type $E \mathbin{\text{→ₗ}_{W}} X$ $a$, parameter of type $X \mathbin{\text{→ₗ}_{W}} E$ $b$, assuming For any parameter $x$, $a\left(b\left(x\right)\right)$ equals $\pi^{m} \cdot x$ (denoted by $h$), $\mathord{\text{IsDerivedComplete}}\left(\pi, X\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hF}} : \mathord{\text{IsDerivedComplete}}\left(\pi, E\right),\; m,\; a : E \mathbin{\text{→ₗ}_{W}} X,\; b : X \mathbin{\text{→ₗ}_{W}} E,\; h : \forall\, x,\quad a\left(b\left(x\right)\right) = \pi^{m} \cdot x, \\
\mathord{\text{IsDerivedComplete}}\left(\pi, X\right)
\end{gathered}
$$

**Lean declaration (line 45)**

```lean
lemma IsDerivedComplete.of_retract (hF : IsDerivedComplete π E) m (a : E →ₗ[W] X) (b :
  X →ₗ[W] E) (h : ∀ x, a (b x) = π ^ m • x) :
  IsDerivedComplete π X
```

## `IsDerivedComplete.congr`

**Lemma**

For any parameter of type $E \mathbin{\text{≃ₗ}_{W}} X$ $e$, parameter of type $\mathord{\text{IsDerivedComplete}}\left(\pi, E\right)$ $h$, $\mathord{\text{IsDerivedComplete}}\left(\pi, X\right)$ holds.

$$
\begin{gathered}
\forall\, e : E \mathbin{\text{≃ₗ}_{W}} X,\; h : \mathord{\text{IsDerivedComplete}}\left(\pi, E\right), \\
\mathord{\text{IsDerivedComplete}}\left(\pi, X\right)
\end{gathered}
$$

**Lean declaration (line 53)**

```lean
lemma IsDerivedComplete.congr (e : E ≃ₗ[W] X) (h : IsDerivedComplete π E) : IsDerivedComplete π X
```

## `IsDerivedComplete.baseChange`

> Let W be a discrete valuation ring with uniformiser π, S a W-algebra, a the image of π. If W and
> the W-module X are π-complete, S is a-complete and linearly independent subsets of X are finite,
> then S ⊗_W X is a-complete (`IsDerivedComplete`).

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 59)**

```lean
lemma IsDerivedComplete.baseChange [IsDomain W] [IsDiscreteValuationRing W] (h :
  Irreducible π) (hD : IsDerivedComplete π X) (hW : IsDerivedComplete π W) (hS :
  IsDerivedComplete (algebraMap W S π) S) (hf : Module.rank W X < .aleph0) : IsDerivedComplete
  (algebraMap W S π) (S ⊗[W] X) := have ⟨s, hs, hs'⟩ := exists_maximal_linearIndepOn W id
  have ⟨_⟩ := Cardinal.lt_aleph0_iff_fintype.1 (hs.cardinal_le_rank.trans_lt hf)
  let τ := Fintype.linearCombination W _
  have ⟨m, r, H⟩ : ∃ j r, ∀ y, ∃ z, π ^ j • (r + π ^ j • (y + π • z)) ∈ τ.range := by
    by_contra! y; choose y hy using y
    let t := (Nat.fold · (fun j _ s ↦ s + π ^ j • y j s) 0)
    have ⟨u, hu⟩ := hD.2 fun j ↦ y j (t j)
    have ⟨a, o, ha⟩ := dite _ (fun _ ↦ ⟨1, by aesop⟩) (hs' (u 0))
    obtain ⟨n, c, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible o h
    use hy n (t n) (u n.succ) (by simpa [τ, ← congrFun hu, mul_smul, ← (by
      induction · <;> simp [t, ← congrFun hu, *]; module : ∀ j, u 0 = t j + π ^ j • u j)] using ha)
  .of_retract (hS.pi.congr (piScalarRight ..).symm) (m + m) (τ.baseChange S) (.baseChange _
    (.codRestrictOfInjective (π ^ (m + m) • 1) τ hs.fintypeLinearCombination_injective (id
    (hD.exists_eq_of_approx hW.pi τ _
    fun y ↦ by choose z u e using H; use u y - u 0, z 0 - z y; simp [e]; module
    )))) (by induction · <;> simp_all [← map_pow])
```

## `IsDerivedComplete.cohomology`

> If every value of the functor Φ to S-modules is a-complete (`IsDerivedComplete`), then the
> cohomology H^n(N, Φ) is a-complete for every N and every degree n.

**Lemma**

For any parameter of type $\forall\, A,\quad \mathord{\text{IsDerivedComplete}}\left(a, \Phi\left(A\right)\right)$ $h$, parameter $N$, $n$, $\mathord{\text{IsDerivedComplete}}\left(a, \mathord{\text{\_root\_.H}}\left(N, \mathord{\text{moduleCoeff}}\left(\Phi\right), n\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \forall\, A,\quad \mathord{\text{IsDerivedComplete}}\left(a, \Phi\left(A\right)\right),\; N, n, \\
\mathord{\text{IsDerivedComplete}}\left(a, \mathord{\text{\_root\_.H}}\left(N, \mathord{\text{moduleCoeff}}\left(\Phi\right), n\right)\right)
\end{gathered}
$$

**Lean declaration (line 81)**

```lean
lemma IsDerivedComplete.cohomology (h : ∀ A, IsDerivedComplete a (Φ A)) N n :
  IsDerivedComplete a (_root_.H N (moduleCoeff Φ) n)
```

## `ModShortExact`

> The sequence 0 → Φ → Φ → G → 0 of coefficient functors, formed by multiplication by a and by
> q, is short exact.

**Definition of the proposition**

For any parameter of type $S$ $a$, parameter of type $\mathord{\text{moduleCoeff}}\left(\Phi\right) \longrightarrow G$ $q$, There exists parameter $w$ such that $\mathord{\text{ShortComplex.mk}}\left(\mathord{\text{End.asHom}}\left(\mathord{\text{act}}\left(a\right)\right), q, w\right).\mathord{\text{ShortExact}}$ holds.

$$
\begin{gathered}
\forall\, a : S,\; q : \mathord{\text{moduleCoeff}}\left(\Phi\right) \longrightarrow G, \\
\exists\, w,\quad \mathord{\text{ShortComplex.mk}}\left(\mathord{\text{End.asHom}}\left(\mathord{\text{act}}\left(a\right)\right), q, w\right).\mathord{\text{ShortExact}}
\end{gathered}
$$

**Lean declaration (line 89)**

```lean
abbrev ModShortExact (a : S) (q : moduleCoeff Φ ⟶ G) := ∃ w,
  (ShortComplex.mk (End.asHom (act a)) q w).ShortExact
```

## `modShortExact_of_isReductionMod`

> Let q: Φ → F be a natural additive map and m a natural number. If each Φ(A) has no m-torsion
> and each q_A is onto with kernel mΦ(A), then 0 → Φ → Φ → F → 0, formed by m and q, is exact.

**Lemma**

For any parameter $F$, parameter of type $\Phi \mathbin{\text{⋙}} \mathord{\text{forget₂}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}\right) \longrightarrow F$ $q$, natural number $m$, assuming For any parameter $A$, $\mathord{\text{IsSMulRegular}}\left(\Phi\left(A\right), m\right)$ holds and $\mathord{\text{IsReductionMod}}\left(m, q\left(A\right)\right)$ holds (denoted by $h$), $\mathord{\text{ModShortExact}}\left(\uparrow m, \mathord{\text{whiskerRight}}\left(q, \mathord{\text{\_}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, F,\; q : \Phi \mathbin{\text{⋙}} \mathord{\text{forget₂}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}\right) \longrightarrow F,\; m\in \mathbb{N},\; h : \forall\, A,\quad \mathord{\text{IsSMulRegular}}\left(\Phi\left(A\right), m\right) \land \mathord{\text{IsReductionMod}}\left(m, q\left(A\right)\right), \\
\mathord{\text{ModShortExact}}\left(\uparrow m, \mathord{\text{whiskerRight}}\left(q, \mathord{\text{\_}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 94)**

```lean
lemma modShortExact_of_isReductionMod {F} {q : Φ ⋙ forget₂ _ _ ⟶ F} {m : ℕ} (h : ∀ A,
  IsSMulRegular (Φ A) m ∧ IsReductionMod m (q A)) : ModShortExact ↑m (whiskerRight q _)
```

## `ModShortExact.exists_smul_eq_of_push_eq_zero`

**Lemma**

For any parameter of type $\mathord{\text{ModShortExact}}\left(a, q\right)$ $h$, parameter $n$, parameter $x$, if $\mathord{\text{push}}\left(N, q, n, x\right)$ equals $0$, then There exists parameter $y$ such that $a \cdot y$ equals $x$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{ModShortExact}}\left(a, q\right),\; n,\; x, \\
\mathord{\text{push}}\left(N, q, n, x\right) = 0\;\Longrightarrow \\
\exists\, y,\quad a \cdot y = x
\end{gathered}
$$

**Lean declaration (line 100)**

```lean
lemma ModShortExact.exists_smul_eq_of_push_eq_zero (h : ModShortExact a q) {n} x :
  push N q n x = 0 → ∃ y, a • y = x
```

## `Comparison.IsBijective.of_mod`

> Let Φ, Φ' be a-torsion-free with quotients G, G' by a, and β: Φ∘φ → Φ' induce γ. Assume all
> H^n(N', Φ') are a-complete, and H^n(N, Φ) too whenever the comparison's kernel is
> a-divisible. If the comparison by γ is bijective, so is that by β.
> 
> Known result: Derived completeness for a principal ideal: Nakayama, finiteness, completed base
> change.

**Lemma**

For any parameter $q'$, parameter of type $\mathord{\text{\_}} \longrightarrow G'$ $\gamma$, parameter of type $\mathord{\text{ModShortExact}}\left(a, q\right)$ $h$, parameter of type $\mathord{\text{ModShortExact}}\left(a, q'\right)$ $h'$, parameter of type $\forall\, n,\quad \mathord{\text{Surjective}}\left(\left(\left(a \cdot \mathord{\cdot} : \mathord{\text{pullₗ}}\left(\beta, \alpha, n\right).\mathord{\text{ker}} \to \mathord{\text{\_}}\right)\right)\right) \Longrightarrow \mathord{\text{IsDerivedComplete}}\left(a, H\left(N, \mathord{\text{moduleCoeff}}\left(\Phi\right), n\right)\right)$ $d$, parameter of type $\forall\, n,\quad \mathord{\text{IsDerivedComplete}}\left(a, H\left(N', \mathord{\text{moduleCoeff}}\left(\mathord{\text{Φ'}}\right), n\right)\right)$ $d'$, parameter of type $\mathord{\text{of}}\left(\varphi, \gamma\right).\mathord{\text{IsBijective}}\left(\alpha\right)$ $k$, assuming $\mathord{\text{coeffMap}}\left(\beta\right) \gg q'$ equals $\mathord{\text{φ.whiskerLeft}}\left(q\right) \gg \gamma$ (denoted by $w$), $\mathord{\text{ofModuleHom}}\left(\varphi, \beta\right).\mathord{\text{IsBijective}}\left(\alpha\right)$ holds.

$$
\begin{gathered}
\forall\, q',\; \gamma : \mathord{\text{\_}} \longrightarrow G',\; h : \mathord{\text{ModShortExact}}\left(a, q\right),\; h' : \mathord{\text{ModShortExact}}\left(a, q'\right),\; w : \mathord{\text{coeffMap}}\left(\beta\right) \gg q' = \mathord{\text{φ.whiskerLeft}}\left(q\right) \gg \gamma,\; d : \forall\, n,\quad \mathord{\text{Surjective}}\left(\left(\left(a \cdot \mathord{\cdot} : \mathord{\text{pullₗ}}\left(\beta, \alpha, n\right).\mathord{\text{ker}} \to \mathord{\text{\_}}\right)\right)\right) \Longrightarrow \mathord{\text{IsDerivedComplete}}\left(a, H\left(N, \mathord{\text{moduleCoeff}}\left(\Phi\right), n\right)\right),\; d' : \forall\, n,\quad \mathord{\text{IsDerivedComplete}}\left(a, H\left(N', \mathord{\text{moduleCoeff}}\left(\mathord{\text{Φ'}}\right), n\right)\right),\; k : \mathord{\text{of}}\left(\varphi, \gamma\right).\mathord{\text{IsBijective}}\left(\alpha\right), \\
\mathord{\text{ofModuleHom}}\left(\varphi, \beta\right).\mathord{\text{IsBijective}}\left(\alpha\right)
\end{gathered}
$$

**Lean declaration (line 109)**

```lean
lemma Comparison.IsBijective.of_mod {q'} {γ : _ ⟶ G'} (h : ModShortExact a q) (h' :
  ModShortExact a q') (w : coeffMap β ≫ q' = φ.whiskerLeft q ≫ γ) (d : ∀ n,
  Surjective (a • · : (pullₗ β α n).ker → _) → IsDerivedComplete a (H N (moduleCoeff Φ) n))
  (d' : ∀ n, IsDerivedComplete a (H N' (moduleCoeff Φ') n)) (k : (of φ γ).IsBijective α) :
  (ofModuleHom φ β).IsBijective α
```

## `IsCompleteTorsionFree.isDerivedComplete`

**Lemma**

For any parameter of type $\mathord{\text{IsCompleteTorsionFree}}\left(B\right)$ $h$, $\mathord{\text{IsDerivedComplete}}\left(\left(p : S\right), B\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsCompleteTorsionFree}}\left(B\right), \\
\mathord{\text{IsDerivedComplete}}\left(\left(p : S\right), B\right)
\end{gathered}
$$

**Lean declaration (line 121)**

```lean
lemma IsCompleteTorsionFree.isDerivedComplete (h : IsCompleteTorsionFree B) :
  IsDerivedComplete (p : S) B
```

## `IsCompleteTorsionFree.isSMulRegular_natCast`

**Lemma**

For any parameter of type $\mathord{\text{IsCompleteTorsionFree}}\left(B\right)$ $h$, $\mathord{\text{IsSMulRegular}}\left(B, \left(p : S\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsCompleteTorsionFree}}\left(B\right), \\
\mathord{\text{IsSMulRegular}}\left(B, \left(p : S\right)\right)
\end{gathered}
$$

**Lean declaration (line 124)**

```lean
lemma IsCompleteTorsionFree.isSMulRegular_natCast (h : IsCompleteTorsionFree B) :
  IsSMulRegular B (p : S)
```

## `IsBijOnCompletion`

> The map j: X → E is bijective modulo every p^k: each y is some j(x) modulo p^k E, and j(x) ∈
> p^k E implies x ∈ p^k X.

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 131)**

```lean
abbrev IsBijOnCompletion (p : ℕ) (j : X →ₗ[W] E) := Bijective (map (span {↑p}) j)
```

## `IsBijOnCompletion.of_dvd_sub_of_pow_dvd`

**Lemma**

For any parameter $C$, parameter of type $B \mathbin{\text{→ₐ}_{S}} C$ $\kappa$, assuming $C$ is a commutative ring and an instance of $\mathord{\text{Algebra}}\left(S, C\right)$ is available and For any parameter $y$, There exists parameter $x$ such that $\uparrow p$ divides $y - \kappa\left(x\right)$ (denoted by $h$) and For any parameter $n$, $x$, if $\left(p : C\right)^{n}$ divides $\kappa\left(x\right)$, then $\left(p : B\right)^{n}$ divides $x$ (denoted by $k$), $\mathord{\text{IsBijOnCompletion}}\left(p, \mathord{\text{κ.toLinearMap}}\right)$ holds.

$$
\begin{gathered}
\forall\, C,\; \left[\mathord{\text{CommRing}}\left(C\right)\right],\; \left[\mathord{\text{Algebra}}\left(S, C\right)\right],\; \kappa : B \mathbin{\text{→ₐ}_{S}} C,\; h : \forall\, y,\quad \exists\, x,\quad \uparrow p \mid y - \kappa\left(x\right),\; k : \forall\, n, x,\quad \left(p : C\right)^{n} \mid \kappa\left(x\right) \Longrightarrow \left(p : B\right)^{n} \mid x, \\
\mathord{\text{IsBijOnCompletion}}\left(p, \mathord{\text{κ.toLinearMap}}\right)
\end{gathered}
$$

**Lean declaration (line 137)**

```lean
lemma IsBijOnCompletion.of_dvd_sub_of_pow_dvd {C} [CommRing C] [Algebra S C] (κ : B →ₐ[S] C) (h :
  ∀ y, ∃ x, ↑p ∣ y - κ x) (k : ∀
  n x, (p : C) ^ n ∣ κ x → (p : B) ^ n ∣ x) : IsBijOnCompletion p κ.toLinearMap
```

## `isBijOnCompletion_completion`

**Lemma**

$\mathord{\text{IsBijOnCompletion}}\left(p, \mathord{\text{toAlgHom}}\left(S, B, \mathord{\text{PadicCompletion}}\left(B, p\right)\right).\mathord{\text{toLinearMap}}\right)$ holds.

$$
\mathord{\text{IsBijOnCompletion}}\left(p, \mathord{\text{toAlgHom}}\left(S, B, \mathord{\text{PadicCompletion}}\left(B, p\right)\right).\mathord{\text{toLinearMap}}\right)
$$

**Lean declaration (line 145)**

```lean
lemma isBijOnCompletion_completion :
  IsBijOnCompletion p (toAlgHom S B (PadicCompletion B p)).toLinearMap
```

## `IsBijOnCompletion.linearMap_comp_bijective`

> Let the W-linear map j: X → E be bijective modulo every power of p, and let the W-module Y
> be p-adically complete. Then every W-linear map X → Y extends uniquely along j to a W-linear
> map E → Y.

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 152)**

```lean
lemma IsBijOnCompletion.linearMap_comp_bijective {j : X →ₗ[W] E} (h :
  IsBijOnCompletion p j) [Module W Y] [IsAdicComplete (span {(p : W)}) Y] :
  Bijective (· ∘ₗ j : (E →ₗ[W] Y) → _) := bijective_iff_has_inverse.2 ⟨fun g ↦ (ofLinearEquiv
  ..).symm.1 ∘ₗ (AdicCompletion.map _ g ∘ₗ (ofBijective _ h).symm.1).restrictScalars _ ∘ₗ of .., by
  constructor <;> intro <;> ext <;> simp [← map_of, ← AdicCompletion.map_comp_apply, symm_apply_eq]⟩
```

## `IsReductionMod.comp_algebraMap`

> If an additive map q on the p-adic completion of a ring B is onto with kernel the multiples
> of p, the same holds for its composite with the natural map from B.

**Lemma**

For any parameter of type $\mathord{\text{PadicCompletion}}\left(B, p\right) \mathbin{\text{→+}} X$ $q$, parameter of type $\mathord{\text{IsReductionMod}}\left(p, q\right)$ $h$, $\mathord{\text{IsReductionMod}}\left(p, \mathord{\text{q.comp}}\left(\mathord{\text{algebraMap}}\left(B, \mathord{\text{\_}}\right).\mathord{\text{toAddMonoidHom}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, q : \mathord{\text{PadicCompletion}}\left(B, p\right) \mathbin{\text{→+}} X,\; h : \mathord{\text{IsReductionMod}}\left(p, q\right), \\
\mathord{\text{IsReductionMod}}\left(p, \mathord{\text{q.comp}}\left(\mathord{\text{algebraMap}}\left(B, \mathord{\text{\_}}\right).\mathord{\text{toAddMonoidHom}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 160)**

```lean
lemma IsReductionMod.comp_algebraMap {q : PadicCompletion B p →+ X} (h : IsReductionMod p q) :
    IsReductionMod p (q.comp (algebraMap B _).toAddMonoidHom)
```

## `FP.isBijective_of_isReductionMod`

> Let W (a DVR, uniformiser p), flat S, and values of Θ, X be p-torsion-free, p-complete; N of
> flat base change; j: S⊗_W Θ → X bijective mod p. If each H^n(N,Θ) has finite rank once ker
> H^n(j) is p-divisible, all H^n(j) are bijective.
> 
> Known result: Derived completeness for a principal ideal: Nakayama, finiteness, completed base
> change.

This declaration is shown in the original Lean. Unsupported term 𝟭.

**Lean declaration (line 173)**

```lean
lemma FP.isBijective_of_isReductionMod {Θ : C ⥤ CommAlg W} (hN : FP N) (hW : IsCompleteTorsionFree
  W) (hS : IsCompleteTorsionFree S) (hΘ : ∀ A, IsCompleteTorsionFree (Θ.obj A))
  [IsDomain W] [IsDiscreteValuationRing W] [Module.Flat W S] (h : Irreducible (p : W)) {X} (j : 𝟭
  _ ⋙ asModules Θ ⋙ tensorWith S S ⟶ asModules X) (hf : ∀ n, Surjective ((p : S) • · :
  (pullₗ j (𝟙 N) n).ker → _) → Module.rank W (H N (moduleCoeff (asModules Θ)) n) < .aleph0) (hX :
  ∀ A, IsCompleteTorsionFree (X.obj A)) (hj : ∀ A {Y : Type} [AddCommGroup Y] (q : _ →+ Y),
  IsReductionMod p q → IsReductionMod p (q ∘ j.app A)) : (ofModuleHom _ j).IsBijective (𝟙 N) := by
  let q := (asModules X).whiskerLeft ({app _ := ↟(Submodule.mkQ _)} :
    𝟭 _ ⟶ .mk _ (ofHom <| QuotSMulTop.map ↑p ·.1))
  have E {A} : IsReductionMod p (q A).1.toAddMonoidHom := ⟨Quot.exists_rep, by
    simpa [← Nat.cast_smul_eq_nsmul S] using! exact_lsmul_mkQ_smul_top _ _⟩
  use .of_mod (q := coeffMap (j ≫ q)) (q' := coeffMap q) (modShortExact_of_isReductionMod fun A ↦
    ⟨fun _ _ e ↦ (hΘ A).isSMulRegular_natCast.lTensor S (mod_cast e), hj A _ E⟩)
    (modShortExact_of_isReductionMod (⟨hX · |>.1, E⟩)) rfl (.congr (.ofBijective _ (hN ..)) <| by
    simpa using IsDerivedComplete.baseChange h (.cohomology (hΘ · |>.isDerivedComplete) ..)
      hW.isDerivedComplete (mod_cast hS.isDerivedComplete) <| hf · ·)
    (.cohomology (hX · |>.isDerivedComplete) _) (IsCohomEquiv.of_isIso _).bij
```

## `algCompletion.of`

> The natural transformation from the identity functor on commutative S-algebras to the p-adic
> completion functor, given by the canonical map from B to its completion.

This declaration is shown in the original Lean. Unsupported term 𝟭.

**Lean declaration (line 195)**

```lean
def algCompletion.of : 𝟭 _ ⟶ algCompletion S p :=
  ⟨fun _ ↦ CommAlgCat.ofHom (toAlgHom ..), by delta algCompletion; aesop⟩
```

## `moduleCompletion`

> The functor sending an S-module to its p-adic completion.

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 199)**

```lean
def moduleCompletion : ModuleCat S ⥤ ModuleCat S :=
  .mk _ (ofHom <| .restrictScalars _ <| map (span {↑p}) ·.1)
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{moduleCompletion}}\left(S, p\right).\mathord{\text{Additive}}$.

$$
\mathord{\text{moduleCompletion}}\left(S, p\right).\mathord{\text{Additive}}
$$

**Lean declaration (line 202)**

```lean
instance : (moduleCompletion S p).Additive
```

## `moduleCompletionIso`

> For commutative S-algebras B, the p-adic completion of the S-module B is naturally
> isomorphic to the S-module underlying the p-adic completion of the algebra B.

This declaration is shown in the original Lean. Unsupported term 𝟭.

**Lean declaration (line 206)**

```lean
def moduleCompletionIso : asModules (𝟭 _) ⋙ moduleCompletion S p ≅ asModules (algCompletion S p) :=
  isoOfAppBijective (whiskerRight (whiskerRight (algCompletion.of ..) _) _)
  (isBijOnCompletion_completion (B := ·)) ≪≫ .symm (NatIso.ofComponents fun _ ↦
  (@ofLinearEquiv _ _ _ _ _ _ (isAdicComplete_over_base _root_.isAdicComplete)).toModuleIso)
```

## `Function.Bijective.map_prod`

> If S-linear maps f : X → Y and g : X → Z give a bijection X → Y × Z, and U from S-modules to
> sets preserves finite products, then U(X) → U(Y) × U(Z) is bijective.

**Lemma**

For any parameter $S$, parameter of type $\mathord{\text{ModuleCat}}\left(S\right)$ $X$, $Y$, $Z$, parameter of type $X \longrightarrow Y$ $f$, parameter of type $X \longrightarrow Z$ $g$, parameter of type $\mathord{\text{Bijective}}\left(x \mapsto \left(f\left(x\right), g\left(x\right)\right)\right)$ $b$, parameter of type $\mathord{\text{\_}} \mathbin{\text{⥤}} \mathord{\text{Type*}}$ $U$, assuming $S$ is a ring and an instance of $\mathord{\text{PreservesFiniteProducts}}\left(U\right)$ is available, $\mathord{\text{Bijective}}\left(x \mapsto \left(\mathord{\text{U.map}}\left(f, x\right), \mathord{\text{U.map}}\left(g, x\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, S,\; \left[\mathord{\text{Ring}}\left(S\right)\right],\; X, Y, Z : \mathord{\text{ModuleCat}}\left(S\right),\; f : X \longrightarrow Y,\; g : X \longrightarrow Z,\; b : \mathord{\text{Bijective}}\left(x \mapsto \left(f\left(x\right), g\left(x\right)\right)\right),\; U : \mathord{\text{\_}} \mathbin{\text{⥤}} \mathord{\text{Type*}},\; \left[\mathord{\text{PreservesFiniteProducts}}\left(U\right)\right], \\
\mathord{\text{Bijective}}\left(x \mapsto \left(\mathord{\text{U.map}}\left(f, x\right), \mathord{\text{U.map}}\left(g, x\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 218)**

```lean
lemma Function.Bijective.map_prod {S} [Ring S] {X Y Z : ModuleCat S} {f : X ⟶ Y}
  {g : X ⟶ Z} (b : Bijective fun x ↦ (f x, g x)) (U : _ ⥤ Type*) [PreservesFiniteProducts U] :
  Bijective fun x ↦ (U.map f x, U.map g x)
```

## `bijective_prod_tilt`

> The functor sending a p-adic test S to its tilt S^♭, as an O^♭-module, preserves binary products
> of tests.

**Lemma**

For any parameter $p$, parameter of type $\mathord{\text{PadicTest}}$ $c$, $d$, $d'$, parameter of type $c \longrightarrow d$ $f$, parameter of type $c \longrightarrow d'$ $g$, parameter of type $\mathord{\text{Bijective}}\left(x \mapsto \left(\mathord{\text{f.1}}\left(x\right), \mathord{\text{g.1}}\left(x\right)\right)\right)$ $b$, assuming an instance of $\mathord{\text{ThePrime}}\left(p\right)$ is available, $\mathord{\text{Bijective}}\left(x \mapsto \left(\mathord{\text{asModules}}\left(\mathord{\text{tilt}}\right).\mathord{\text{map}}\left(f, x\right), \mathord{\text{asModules}}\left(\mathord{\text{\_}}\right).\mathord{\text{map}}\left(g, x\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, p,\; \left[\mathord{\text{ThePrime}}\left(p\right)\right],\; c, d, d' : \mathord{\text{PadicTest}},\; f : c \longrightarrow d,\; g : c \longrightarrow d',\; b : \mathord{\text{Bijective}}\left(x \mapsto \left(\mathord{\text{f.1}}\left(x\right), \mathord{\text{g.1}}\left(x\right)\right)\right), \\
\mathord{\text{Bijective}}\left(x \mapsto \left(\mathord{\text{asModules}}\left(\mathord{\text{tilt}}\right).\mathord{\text{map}}\left(f, x\right), \mathord{\text{asModules}}\left(\mathord{\text{\_}}\right).\mathord{\text{map}}\left(g, x\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 226)**

```lean
lemma bijective_prod_tilt {p} [ThePrime p] {c d d' : PadicTest} (f : c ⟶ d) (g : c ⟶ d') (b :
  Bijective fun x ↦ (f.1 x, g.1 x)) : Bijective fun x ↦
  ((asModules tilt).map f x, (asModules _).map g x)
```

## `IsPeriodRingPair`

> The A_inf-algebra S is p-torsion-free and p-adically complete, p divides the image of ξ in
> S, and the image of τ in the S-algebra K is a unit.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 239)**

```lean
structure IsPeriodRingPair extends isCompleteTorsionFree : IsCompleteTorsionFree S where
  dvd_xi : ↑p ∣ algebraMap _ S xi
  isUnit_tau : IsUnit (algebraMap S K (algebraMap _ S tau))
```

## `isPeriodRingPair_OC`

**Lemma**

$\mathord{\text{IsPeriodRingPair}}\left(p, \mathord{\text{OC}}, \mathord{\text{ℂ\_}}\left[p\right]\right)$ holds.

$$
\mathord{\text{IsPeriodRingPair}}\left(p, \mathord{\text{OC}}, \mathord{\text{ℂ\_}}\left[p\right]\right)
$$

**Lean declaration (line 245)**

```lean
lemma isPeriodRingPair_OC : IsPeriodRingPair p OC ℂ_[p]
```

## `hasPartitions_periodAlg`

> If Ψ is isomorphic to c ↦ K ⊗_S (S ⊗_{A_inf} W(c^♭))^ on p-adic tests, then
> `HasPartitions` holds: tests can be cut along idempotents e ≠ 1, and Ψ turns products of
> two tests into products.

This declaration is shown in the original Lean. Unsupported symbol ≅.

**Lean declaration (line 251)**

```lean
lemma hasPartitions_periodAlg (θ : asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K ≅ Ψ) :
  HasPartitions ringFunctor (moduleCoeff Ψ) := let e {R} := mk WittVector.coeff .mk'
  let θ := Functor.isoWhiskerRight
    ((_ ⋙ _ ⋙ algBaseChange S).isoWhiskerLeft (moduleCompletionIso ..)) _ ≪≫ θ
  have i {A} := (θ.symm.app A).toLinearEquiv.bijective
  ⟨exists_isIdemQuotient, fun f g b ↦ .map_prod
    ((Comparison.bijective_iff_of_comm_sq (by simp; tauto) i (i.prodMap i)).2 (((@id (Function.prod
  ((asModules (_ ⋙ wittFunctor)).2 f) ((asModules _).2 g)).Bijective
    (((arrowProdEquivProdArrow ..).trans (e.prodCongr e).symm).bijective.comp ((bijective_prod_tilt
    f g b).comp_left.comp e.bijective))).map_prod (tensorWith .. ⋙ forget _)).map_prod
    (moduleCompletion .. ⋙ tensorWith .. ⋙ forget _))) (forget _ ⋙ uliftFunctor)⟩
```

## `IsPeriodRingPair.pFlat_smul_eq_zero`

> If `IsPeriodRingPair` holds for (S, K), in particular p divides ξ in S, then π = ξ mod p
> annihilates O^♭ ⊗ S, the tensor product over A_inf.

This declaration is shown in the original Lean. Unsupported symbol ⊗.

**Lean declaration (line 267)**

```lean
lemma IsPeriodRingPair.pFlat_smul_eq_zero (h : IsPeriodRingPair p S K) (x : OFlat ⊗[Ainf] S) :
  pFlat • x = 0 := (smul_def xi x).trans
  (by simpa [p_eq_zero_of_algebra_oFlat] using! (map_dvd includeRight h.2).mul_right x)
```

## `epsNonneg`

> The character s ↦ ε^s of ℚ≥0 with values in O^♭, the restriction of the chosen character
> `epsPow` of ℚ.

**Abbreviation**

define $\mathord{\text{epsNonneg}}$ as $\mathord{\text{epsPow.comp}}\left(\mathord{\text{NNRat.coeHom.toAddMonoidHom.toMultiplicative}}\right)$.

$$
\mathord{\text{epsNonneg}} = \mathord{\text{epsPow.comp}}\left(\mathord{\text{NNRat.coeHom.toAddMonoidHom.toMultiplicative}}\right)
$$

**Lean declaration (line 277)**

```lean
abbrev epsNonneg := epsPow.comp NNRat.coeHom.toAddMonoidHom.toMultiplicative
```

## `underlyingSet`

> The functor sending a commutative O_C-algebra to its underlying set, lifted one universe.

**Abbreviation**

define $\mathord{\text{underlyingSet}}$ as $\mathord{\text{forget}}\left(\mathord{\text{CommAlg}}\left(\mathord{\text{OC}}\right)\right) \mathbin{\text{⋙}} \mathord{\text{uliftFunctor}}$.

$$
\mathord{\text{underlyingSet}} = \mathord{\text{forget}}\left(\mathord{\text{CommAlg}}\left(\mathord{\text{OC}}\right)\right) \mathbin{\text{⋙}} \mathord{\text{uliftFunctor}}
$$

**Lean declaration (line 280)**

```lean
abbrev underlyingSet := forget (CommAlg OC) ⋙ uliftFunctor
```

## `rootSystems`

> The functor on O_C-algebras times Bℕ sending A to the characters ℚ≥0 → A; the map (f, k)
> applies f, then multiplies by the k-th power of a ↦ (ε^a)^♯.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 284)**

```lean
def rootSystems : TimesBNat (CommAlg OC) ⥤ Type 1 := by refine ⟨(ULift <| _ →* ·.1), fun f ↦
  ↾(⟨((algebraMap ..).1.comp (untilt.comp epsNonneg) * ·)^[f.2.toAdd] <| .comp f.1.hom ·.1⟩),
  ?_, ?_⟩ <;> intros <;> ext <;> simp [id_as_one, comp_as_mul, @toAdd_mul ℕ, pow_add]; ring
```

## `rootSystems.atOne`

> The natural map, on O_C-algebras times Bℕ, sending a character ℚ≥0 → A to its value at 1.

This declaration is shown in the original Lean. Unsupported term ↾.

**Lean declaration (line 289)**

```lean
def rootSystems.atOne : rootSystems ⟶ fst _ ⋙ underlyingSet := ⟨fun _ ↦ ↾(⟨·.1 (.ofAdd 1)⟩), by
  intros; ext; simp [rootSystems]; erw [ULift.up_inj, MonoidHom.mul_apply]; aesop⟩
```

## `rootSystemsAt`

> For y in ψ(A), the functor on C × Bℕ of pairs: a map f: A → B and a character r of ℚ≥0 in
> ψ(B) with r(1) = ψ(f)(y).

This declaration is shown in the original Lean. Unsupported term 𝟭.

**Lean declaration (line 294)**

```lean
abbrev rootSystemsAt {A} y := fibreProd ((ψ.prod (𝟭 _)).whiskerLeft rootSystems.atOne)
    ((fst C).whiskerLeft (@pointMap _ _ (ψ ⋙ _) A y))
```

## `RootSystemsAreLines`

> For every object A and unit y of ψ(A), the root systems of y (`rootSystemsAt`), modulo the
> action of ℕ, have the cohomology of Hom(A, −) with coefficients F.

**Abbreviation**

define $\mathord{\text{RootSystemsAreLines}}$ as $\forall\, A,\;y : \left(\psi \mathbin{\text{⋙}} \mathord{\text{underlyingSet}}\right)\left(A\right),\quad \mathord{\text{IsUnit}}\left(\mathord{\text{y.1}}\right) \Longrightarrow \mathord{\text{IsLine}}\left(F, \left(Y := \mathord{\text{rootSystemsAt}}\left(\psi, y\right)\right), \mathord{\text{fibreProd.snd}}\,\ldots\right)$.

$$
\mathord{\text{RootSystemsAreLines}} = \forall\, A,\;y : \left(\psi \mathbin{\text{⋙}} \mathord{\text{underlyingSet}}\right)\left(A\right),\quad \mathord{\text{IsUnit}}\left(\mathord{\text{y.1}}\right) \Longrightarrow \mathord{\text{IsLine}}\left(F, \left(Y := \mathord{\text{rootSystemsAt}}\left(\psi, y\right)\right), \mathord{\text{fibreProd.snd}}\,\ldots\right)
$$

**Lean declaration (line 299)**

```lean
abbrev RootSystemsAreLines := ∀ A (y : (ψ ⋙ underlyingSet) A), IsUnit y.1 →
  IsLine F (Y := rootSystemsAt ψ y) (fibreProd.snd ..)
```

## Lean context

```lean
noncomputable section

section

open CoeffAction CategoryTheory Function Ideal TensorProduct Functor ModuleCat ULift H Finset Fact

variable {C C'} [Category C] [Category C'] {S} [CommRing S] {N G : AbFunctor C} {N' G' : AbFunctor
  C'} {φ} {α : N' ⟶ φ ⋙ N} {Φ : C ⥤ ModuleCat S} {Φ'} {β : φ ⋙ Φ ⟶ Φ'} {a : S} {q : moduleCoeff Φ ⟶
  G} {p} [ThePrime p] {B} [CommRing B] [Algebra S B] {W} [CommRing W] {π : W} {X E Y F : Type*}
  [Algebra W S] [AddCommGroup X] [Module W X] [AddCommGroup E] [Module W E] [AddCommGroup Y]

variable (π X) in

attribute [local simp] shiftDiff smul_eq_push smul_sub funext_iff

open AdicCompletion Submodule.Quotient LinearMap IsScalarTower Comparison LinearEquiv

section

omit [ThePrime p]

end

variable (S p)

end

open CategoryTheory Limits PadicTest Perfection Equiv Function Algebra TensorProduct TimesBNat
  PreTilt SingleObj

section

variable (p S) [CommRing S] (K) [CommRing K] [Algebra S K] [ThePrime p] [Algebra Ainf S] {Ψ}

variable {p S}

variable {K}

end

variable {p} [ThePrime p] {C} [Category C] (F : AbFunctor C) (ψ : C ⥤ CommAlg OC)
```
