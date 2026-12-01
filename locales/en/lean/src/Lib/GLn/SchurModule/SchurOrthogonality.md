# Mathematical notes on `SchurOrthogonality.lean`

Source file `src/Lib/GLn/SchurModule/SchurOrthogonality.lean`

Declarations identified: 13.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Lemmas on Weyl representations, their Gram form and the highest vector, used to turn algebraic
> forms into functions on G.
> 
> Part of: Contravariant form on Weyl's lattice, Fischer product, irreducibility under U(n) (known
> result; see Lib.Adelic.CuspForms.DeltaForms).
> 
> Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms (known
> result; see Lib.Adelic.CuspForms.Petersson).
> 
> This file: Maps between algebraic forms and scalar functions on the adelic group. Schur
> orthogonality on products of U(n); highest coefficient as product of principal minors.

## `algFormCoeff`

> For a linear functional L on vectors of weight κ, the linear map sending an algebraic form φ
> to the function g ↦ L(ḡ_∞⁻¹ φ(g_f)) on G, acting through `conjWeylRep`.

**Definition**

Given parameter of type $n \to \mathord{\text{\_}}$ $s$, parameter of type $\left(\mathord{\text{WeylIndex}}\left(n, \kappa\right) \to \mathbb{C}\right) \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathbb{C}$ $L$, define $\mathord{\text{algFormCoeff}}\left(s, L\right)$ as $\mathord{\text{.pi}}\left(g \mapsto L \circ \mathord{\text{ₗ}}\left(\mathord{\text{conjWeylRep}}, \kappa, e, \mathord{\text{g.1}}^{-1}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{.domRestrict}}, \mathord{\text{.proj}}\left(\mathord{\text{g.2}}\right), \mathord{\text{\_}}\right)\right)$ with values of type $\mathord{\text{AlgForm}}\left(\left(E := E\right), n, \kappa, e\right) \mathbin{\text{→ₗ}_{\mathbb{C}}} G\left(E, s\right) \to \mathbb{C}$.

$$
\mathord{\text{algFormCoeff}}\left(s, L\right) = \mathord{\text{.pi}}\left(g \mapsto L \circ \mathord{\text{ₗ}}\left(\mathord{\text{conjWeylRep}}, \kappa, e, \mathord{\text{g.1}}^{-1}\right) \circ \mathord{\text{ₗ}}\left(\mathord{\text{.domRestrict}}, \mathord{\text{.proj}}\left(\mathord{\text{g.2}}\right), \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 22)**

```lean
@[simps! -isSimp apply] noncomputable def algFormCoeff (s : n → _) (L :
  (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ) : AlgForm (E :=
  E) n κ e →ₗ[ℂ] G E s → ℂ := .pi fun g ↦ L ∘ₗ conjWeylRep κ e g.1⁻¹ ∘ₗ .domRestrict (.proj g.2) _
```

## `ofAlgForm`

> The linear map φ ↦ F_φ from algebraic forms of weight (κ, e) to functions on G, F_φ(g) =
> ⟨v⁺, ρ(g_∞⁻¹) φ(g_f)⟩, with v⁺ = `highestVector` for l.

**Abbreviation**

Given parameter $s$, define $\mathord{\text{ofAlgForm}}\left(s\right)$ as $\mathord{\text{algFormCoeff}}\left(\left(E := E\right), \left(e := e\right), s, \mathord{\text{gramForm}}\left(\left(n := n\right), \mathord{\text{highestVector}}\left(\kappa, l\right)\right)\right)$.

$$
\mathord{\text{ofAlgForm}}\left(s\right) = \mathord{\text{algFormCoeff}}\left(\left(E := E\right), \left(e := e\right), s, \mathord{\text{gramForm}}\left(\left(n := n\right), \mathord{\text{highestVector}}\left(\kappa, l\right)\right)\right)
$$

**Lean declaration (line 28)**

```lean
noncomputable abbrev ofAlgForm s :=
  algFormCoeff (E := E) (e := e) s (gramForm (n := n) (highestVector κ l))
```

## `Space.IsStd.eq_stdSpace`

**Lemma**

For any parameter $V$, assuming an instance of $\mathord{\text{IsStd}}\left(V\right)$ is available, $V$ equals $\mathord{\text{stdSpace}}\left(E, n\right)$.

$$
\begin{gathered}
\forall\, V,\; \left[\mathord{\text{IsStd}}\left(V\right)\right], \\
V = \mathord{\text{stdSpace}}\left(E, n\right)
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
lemma Space.IsStd.eq_stdSpace V [IsStd V] : V = stdSpace E n
```

## `Space.IsStd.std_induction`

**Lemma**

For any parameter of type $\forall\, \mathord{\text{\_}}, V,\quad \mathord{\text{V.IsStd}} \Longrightarrow \mathord{\text{Prop}}$ $p$, parameter of type $p\left(1, \mathord{\text{stdSpace}}\left(E, n\right), \left\langle \mathord{\text{rfl}}, \mathord{\text{rfl}} \right\rangle\right)$ $h$, parameter $s$, $V$, parameter $i$, $p\left(s, V, i\right)$ holds.

$$
\begin{gathered}
\forall\, p : \forall\, \mathord{\text{\_}}, V,\quad \mathord{\text{V.IsStd}} \Longrightarrow \mathord{\text{Prop}},\; h : p\left(1, \mathord{\text{stdSpace}}\left(E, n\right), \left\langle \mathord{\text{rfl}}, \mathord{\text{rfl}} \right\rangle\right),\; s, V,\; i, \\
p\left(s, V, i\right)
\end{gathered}
$$

**Lean declaration (line 33)**

```lean
@[elab_as_elim, induction_eliminator] lemma Space.IsStd.std_induction {p : ∀ _ V, V.IsStd →
    Prop} (h : p 1 (stdSpace E n) ⟨rfl, rfl⟩) {s V} i : p s V i
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{Nonempty}}\left(\mathord{\text{WeylIndex}}\left(n, \kappa\right)\right)$.

$$
\mathord{\text{Nonempty}}\left(\mathord{\text{WeylIndex}}\left(n, \kappa\right)\right)
$$

**Lean declaration (line 39)**

```lean
instance : Nonempty (WeylIndex n
  κ)
```

## `star_highestVector`

> The vector v⁺ = `highestVector` κ l equals its complex conjugate.

**Lemma**

$\mathord{\text{star}}\left(\mathord{\text{highestVector}}\left(\kappa, l\right)\right)$ equals $\mathord{\text{highestVector}}\left(\kappa, l\right)$.

$$
\mathord{\text{star}}\left(\mathord{\text{highestVector}}\left(\kappa, l\right)\right) = \mathord{\text{highestVector}}\left(\kappa, l\right)
$$

**Lean declaration (line 43)**

```lean
lemma star_highestVector : star (highestVector κ l) = highestVector κ l
```

## `conj_gramForm`

**Lemma**

For any parameter of type $\mathord{\text{WeylIndex}}\left(n, \kappa\right) \to \mathbb{C}$ $\xi$, $\eta$, $\mathord{\text{conj}}\left(\mathord{\text{gramForm}}\left(\xi, \eta\right)\right)$ equals $\mathord{\text{gramForm}}\left(\eta, \xi\right)$.

$$
\begin{gathered}
\forall\, \xi, \eta : \mathord{\text{WeylIndex}}\left(n, \kappa\right) \to \mathbb{C}, \\
\mathord{\text{conj}}\left(\mathord{\text{gramForm}}\left(\xi, \eta\right)\right) = \mathord{\text{gramForm}}\left(\eta, \xi\right)
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma conj_gramForm (ξ η : WeylIndex n κ → ℂ) : conj (gramForm ξ η) = gramForm η ξ
```

## `exists_equiv_decrPosition`

**Lemma**

For any parameter $l$, parameter of type $\mathord{\text{l.Injective}}$ $h$, There exists parameter of type $n \simeq \mathord{\text{Fin}}\left(\mathord{\text{card}}\left(n\right)\right)$ $e$ such that For any parameter $a$, $\mathord{\text{decrPosition}}\left(l, a\right)$ equals $e\left(a\right)$ and $\mathord{\text{decrPosition}}\left(-l, a\right)$ equals $e\left(a\right).\mathord{\text{rev}}$.

$$
\begin{gathered}
\forall\, l,\; h : \mathord{\text{l.Injective}}, \\
\exists\, e : n \simeq \mathord{\text{Fin}}\left(\mathord{\text{card}}\left(n\right)\right),\quad \forall\, a,\quad \mathord{\text{decrPosition}}\left(l, a\right) = e\left(a\right) \land \mathord{\text{decrPosition}}\left(-l, a\right) = e\left(a\right).\mathord{\text{rev}}
\end{gathered}
$$

**Lean declaration (line 52)**

```lean
lemma exists_equiv_decrPosition {l} (h : l.Injective) : ∃ e : n ≃ Fin (card n), ∀ a,
  decrPosition l a = e a ∧ decrPosition (-l) a = (e a).rev
```

## `continuous_conjWeylRep`

**Lemma**

For any parameter $\xi$, $\mathord{\text{Continuous}}\left(\left(\mathord{\text{conjWeylRep}}\left(\left(s := s\right), \kappa, e, \mathord{\cdot}, \xi\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \xi, \\
\mathord{\text{Continuous}}\left(\left(\mathord{\text{conjWeylRep}}\left(\left(s := s\right), \kappa, e, \mathord{\cdot}, \xi\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 57)**

```lean
@[fun_prop] lemma continuous_conjWeylRep ξ :
  Continuous (conjWeylRep (s := s) κ e · ξ)
```

## `exists_intertwining_mean`

> For matrix representations S, R of a compact group with Haar measure ν and M with g ↦
> S(g)MR(g⁻¹) continuous, some B has BR(y) = S(y)B for all y and ∫ L(S(g)MR(g⁻¹)) dν = L(B)
> for every complex linear functional L.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 63)**

```lean
lemma exists_intertwining_mean {G} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] ν [Measure.IsHaarMeasure ν] (S : G →* Matrix Φ
  Φ ℂ) (R : G →* Matrix n n ℂ) (M : Matrix Φ n ℂ) (h : Continuous fun g ↦ S g * M * R g⁻¹ := by
  fun_prop) : ∃ B, (∀ y, B * R y = S y * B) ∧ ∀ L : _ →ₗ[ℂ] ℂ, ∫ g, L (S g * M * R g⁻¹) ∂ν = L B :=
  ⟨_, (iff_and_self.2 fun H y ↦ sub_eq_zero.1 <| (Module.forall_dual_apply_eq_zero_iff ℂ _).1
  fun L ↦ (map_sub L ..).trans <| sub_eq_zero.2 <|
  ((integral_mul_left_eq_self _ y).trans (H (L ∘ₗ mulRightLinearMap ..))).symm.trans (by
    simpa [Matrix.mul_assoc, ← R.map_mul y⁻¹] using! H (_ ∘ₗ mulLinearMap ℂ _))).1
    (·.toContinuousLinearMap.integral_comp_comm integrable_of_compactSpace)⟩
```

## `weylRep_coeff_eq_prod_weightMinors`

> Let v be the evaluation vector of weight κ at the permutation matrices of orderings p_τ. For
> g in ∏_τ GL(n_τ, ℂ), the coefficient ⟨v, ρ(g)v⟩ of weight (κ, e) is ∏_τ m(g_τ), m = `weightMinors`
> for the weight e_τ + λ(τ, p_τ(i)).

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 78)**

```lean
lemma weylRep_coeff_eq_prod_weightMinors {n} [∀ τ, Fintype (n τ)] (p : ∀ τ, n τ ≃ Fin (rankAt n τ))
  g : let v := weylEval n κ (permArray p); v ⬝ᵥ weylGramOver *ᵥ weylRep κ e g *ᵥ v = ∏ τ,
    weightMinors (e τ + diagramWeight (rankAt n) κ ⟨τ, p τ ·⟩) (g τ) := by
  simp [-mulVec_smul, weylKernel, eval_rowSubst, minor, highestPoly, tableauPoly, diagramWeight,
    RingHom.map_det,
    Units.smul_def, ← prod_mul_distrib, Finsupp.single_apply, ite_and, sum_range (n := rankAt ..)]
  congr!; induction @univ (Fin _) _ using cons_induction <;> simp [*,
    mul_left_comm (_ ^ e _), add_comm (ite ..), ← add_assoc]
  rename_i h _ _ _
  rw [weightMinors_add_ite, mul_comm, ← det_reindex_self (.trans (castLEquiv h.is_le')
    ((p _).subtypeEquiv fun _ ↦ .rfl).symm), ← det_transpose] <;>
    rcongr <;> simp_intro .. [permArray]; gcongr; lia
```

## `schur_orthogonality`

> Schur orthogonality for the representation ρ = `conjWeylRep` of weight (κ, e) of the compact
> group ∏ U(n): for a linear functional f and vectors a, b, c, ∫ f(ρ(x)c) ⟨a, ρ(x⁻¹)b⟩ dx =
> (dim ρ)⁻¹ ⟨a, c⟩ f(b).

This declaration is shown in the original Lean. Unsupported term ∫.

**Lean declaration (line 94)**

```lean
lemma schur_orthogonality e (f : _ →ₗ[ℂ] ℂ) a b c : ∫ x, f (conjWeylRep κ e x c) * gramForm (n :=
  n) a (conjWeylRep κ e (s := 1) x⁻¹ b) = (card (WeylIndex n κ) : ℂ)⁻¹ * gramForm a c * f b := by
  have ⟨B, hB, hL⟩ := exists_intertwining_mean volume (conjWeylMatrix (s := 1) κ e) (conjWeylMatrix
    κ e) ((gramForm a).smulRight c).toMatrix' (by simp [-Pi.inv_apply]; fun_prop)
  obtain ⟨_, _, z, ⟨⟩⟩ := hL (traceLinearMap ..), hL (f ∘ₗ toLin'.1.flip b), scalar_of_commute_schur
    fun g h ↦ by simpa [smul_left_cancel_iff] using! hB fun τ ↦ U.of (by simp) (.map _ conj) (by
    simpa using! congr($(h τ)ᵀᴴ))
  simp_all [trace_mul_cycle (weylRep κ e _), ← map_mul, ← trace_toLin'_eq,
    ↓trace_diagonal, -weylRep, mul_comm]
```

## `gramForm_highestVector_self`

> If each l_w is injective, the vector v⁺ = `highestVector` κ l is a unit vector for the Gram form
> of weight κ: ⟨v⁺, v⁺⟩ = 1.

**Lemma**

For any parameter of type $\forall\, w,\quad l\left(w\right).\mathord{\text{Injective}}$ $h$, $\mathord{\text{gramForm}}\left(\mathord{\text{highestVector}}\left(\kappa, l\right), \mathord{\text{highestVector}}\left(\kappa, l\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, h : \forall\, w,\quad l\left(w\right).\mathord{\text{Injective}}, \\
\mathord{\text{gramForm}}\left(\mathord{\text{highestVector}}\left(\kappa, l\right), \mathord{\text{highestVector}}\left(\kappa, l\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 106)**

```lean
lemma gramForm_highestVector_self (h : ∀ w, (l w).Injective) : gramForm (highestVector κ l)
  (highestVector κ l) = 1
```

## Lean context

```lean
variable {E n} [Field E] [CMType E] [Fintype n] (l) {κ e}

open MeasureTheory Matrix ComplexConjugate Finset Fintype Fin Norms.Operator PolyRep

variable {Φ n : Type} [Fintype Φ] [Fintype n] {κ : Φ → _} {e : _} {l : _ → n → _} {s : n → _}

attribute [local simp] gramForm_apply Function.comp_def filter_lt_eq_Ioi conjWeylRep weylRep
  val_eq_val

attribute [-simp] Fintype.card_pi
```
