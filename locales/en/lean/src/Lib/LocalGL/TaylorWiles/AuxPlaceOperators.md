# Mathematical notes on `AuxPlaceOperators.lean`

Source file `src/Lib/LocalGL/TaylorWiles/AuxPlaceOperators.lean`

Declarations identified: 9.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Known result: Taylor–Wiles freeness at auxiliary primes, up to the orders of the stabilisers.
> This file treats integral forms of principal level on a definite unitary group, for any finite
> subgroup of the product of the finite general linear groups at the auxiliary places. Freeness is
> obtained only up to a fixed integer and is expressed as one Higman operator. Source: Taylor–Wiles,
> Ann. Math. 141 (1995); Clozel–Harris–Taylor, Publ. IHES 108 (2008).
> 
> This file: Finite groups at auxiliary places act on forms; Higman operator up to stabiliser
> orders.

## `reindexAux`

> The isomorphism ∏_j GL_N(k_{w_j}) ≅ ∏_j GL_n(k_{w_j}), N = |n|, that relabels rows and
> columns along a chosen ordering of the index set n.

**Abbreviation**

Given type $E$, $E$ is a field, an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available, an instance of $\mathord{\text{NumberField.IsCMField}}\left(E\right)$ is available, type $n$, $n$ is a finite type, type $J$, natural number $\nu$, an instance of $\mathord{\text{Algebra}}\left(E, \Omega\right)$ is available, parameter of type $\mathord{\text{TaylorWilesPlaces}}\left(E, J, \mathord{\text{ℓ}}^{\nu}\right)$ $Q$, define $\mathord{\text{reindexAux}}\left(E, n, J, \nu, Q\right)$ as $\mathord{\text{MulEquiv.piCongrRight}}\left(j \mapsto \mathord{\text{reindexGL}}\left(\left(R := \mathord{\text{ResField}}\left(\mathord{\text{Q.w}}\left(j\right)\right)\right), \mathord{\text{equivFin}}\left(n\right)\right).\mathord{\text{symm}}\right)$.

$$
\mathord{\text{reindexAux}}\left(E, n, J, \nu, Q\right) = \mathord{\text{MulEquiv.piCongrRight}}\left(j \mapsto \mathord{\text{reindexGL}}\left(\left(R := \mathord{\text{ResField}}\left(\mathord{\text{Q.w}}\left(j\right)\right)\right), \mathord{\text{equivFin}}\left(n\right)\right).\mathord{\text{symm}}\right)
$$

**Lean declaration (line 26)**

```lean
abbrev reindexAux {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] {n : Type}
    [Fintype n] {J : Type} {ν : ℕ} [Algebra E Ω] (Q : TaylorWilesPlaces E J (ℓ ^ ν)) :=
  MulEquiv.piCongrRight fun j ↦
  (reindexGL (R := ResField (Q.w j)) (equivFin n)).symm
```

## `localOps`

> The lattice-preserving operators on forms of principal level that are restrictions of
> O-combinations of translations by elements of G_f supported at w_j and its conjugate.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 33)**

```lean
def localOps : Subalgebra EllAdicIntegers (D.integralEnd Q.w) := ⟨⟨⟨⟨{a | ∃ b : localGroupAlgebra
  (Q.w j), ∀ y, (a.1 y).1 = b.1 y}, fun ⟨a, _⟩ ⟨b, _⟩ ↦ ⟨a * b, by simp [*]⟩⟩, 1, by simp⟩,
  fun ⟨a, _⟩ ⟨b, _⟩ ↦ ⟨a + b, by simp [*]⟩, 0, by simp⟩, (⟨· • 1, by simp⟩)⟩
```

## `residueRep`

> The action of ∏_j GL_n(k_{w_j}) on forms of principal level at the auxiliary places by
> translation through lifts; it preserves the integral forms.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 39)**

```lean
def residueRep : (∀ j, GL (Fin (card n)) (ResField (Q.w j))) →* D.integralEnd Q.w := by
  let R := levelRep (H := ⊥) D.repOff 1 (reindexAux Q).toMonoidHom (by simp)
  use! fun g ↦ ⟨(D.repOff _).restrict fun y h ↦ ⟨D.map_mem_Y _ (fun _ ↦ .map (Gf.ext (by aesop)) _)
    h.1, (R g ⟨y, h.2⟩).2⟩, fun y h _ m ↦
    h _ (mul_mem m (Kf_le_localLevel (componentOn_mem_Kf (by simp))))⟩ <;> intros <;> ext y : 3
  exacts [congr($R.map_one ⟨_, y.2.2⟩), congr($(map_mul R ..) ⟨_, y.2.2⟩)]
```

## `mem_baseLevel_iff_residueRep_fixed`

> A form of principal level at the auxiliary places has level K exactly when it is fixed by
> the group ∏_j GL_n(k_{w_j}).

This declaration is shown in the original Lean. Unsupported symbol !.

**Lean declaration (line 50)**

```lean
lemma mem_baseLevel_iff_residueRep_fixed {y} : ↑y ∈ D.formsOfLevel ![] ↔ ∀ g,
  (D.residueRep Q g).1 y = y := ⟨fun h g ↦ Subtype.ext ((h.2
  ⟨_, _, funext nofun, rfl⟩).trans (by simp)), (⟨y.2.1, fun ⟨_, k, _, rfl⟩ ↦ apply_liftResidue_eq
  (χ := 1) ⟨_, y.2.2⟩ k ((reindexAux Q).right_inv _).symm ▸ congr($(· _).1).trans (by simp)⟩)⟩
```

## `localOps.commute_heckeAction`

**Lemma**

For any parameter $a$, parameter $t$, assuming $a$ belongs to $\mathord{\text{D.localOps}}\left(Q, j\right)$ (denoted by $\mathord{\text{ha}}$), $\mathord{\text{Commute}}\left(\mathord{\text{BaseLevel.heckeAction}}\left(t\right), a\right)$ holds.

$$
\begin{gathered}
\forall\, a,\; \mathord{\text{ha}} : a \in \mathord{\text{D.localOps}}\left(Q, j\right),\; t, \\
\mathord{\text{Commute}}\left(\mathord{\text{BaseLevel.heckeAction}}\left(t\right), a\right)
\end{gathered}
$$

**Lean declaration (line 55)**

```lean
lemma localOps.commute_heckeAction {a} (ha : a ∈ D.localOps Q j) t :
  Commute (BaseLevel.heckeAction t) a
```

## `residueRep_mulSingle`

**Lemma**

For any parameter of type $\mathord{\text{Kw}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}\right)$ $k$, parameter $y$, $\mathord{\text{D.residueRep}}\left(Q, \mathord{\text{mulSingle}}\left(j, \mathord{\text{reduceGL}}\left(k\right)\right)\right).1\left(y\right).1$ equals $\mathord{\text{localFormRep}}\left(V, \kappa, \mathord{\text{Q.apart.2}}\left(j, j\right), k, y\right)$.

$$
\begin{gathered}
\forall\, k : \mathord{\text{Kw}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}\right),\; y, \\
\mathord{\text{D.residueRep}}\left(Q, \mathord{\text{mulSingle}}\left(j, \mathord{\text{reduceGL}}\left(k\right)\right)\right).1\left(y\right).1 = \mathord{\text{localFormRep}}\left(V, \kappa, \mathord{\text{Q.apart.2}}\left(j, j\right), k, y\right)
\end{gathered}
$$

**Lean declaration (line 61)**

```lean
lemma residueRep_mulSingle (k : Kw _ _) y : ((D.residueRep Q (mulSingle j (reduceGL k))).1 y).1 =
  localFormRep V κ (Q.apart.2 j j) k y
```

## `residueRep_mem_localOps`

**Lemma**

For any parameter $g$, $\mathord{\text{D.residueRep}}\left(Q, \mathord{\text{mulSingle}}\left(j, g\right)\right)$ belongs to $\mathord{\text{D.localOps}}\left(Q, j\right)$.

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{D.residueRep}}\left(Q, \mathord{\text{mulSingle}}\left(j, g\right)\right) \in \mathord{\text{D.localOps}}\left(Q, j\right)
\end{gathered}
$$

**Lean declaration (line 67)**

```lean
lemma residueRep_mem_localOps : ∀ g, D.residueRep Q (mulSingle j g) ∈ D.localOps Q j
```

## `exists_localOps_aeval_hecke`

> A polynomial in the Hecke operator of IgI, I the pro-Iwahori, after an operator in
> `BaseLevel.localOps` with values in pro-Iwahori-fixed forms, is again in `BaseLevel.localOps`.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 73)**

```lean
lemma exists_localOps_aeval_hecke {a} (ha : a ∈ D.localOps Q j) g (G : EllAdicIntegers[X]) :
  let ρ := localFormRep V κ (Q.apart.2 j j); (∀ y, (a.1 y).1 ∈ levelSpace ρ.ρ proIwahori) →
    ∃ b ∈ D.localOps Q j, ∀ y, (b.1 y).1 = aeval (heckeCoset ρ.ρ proIwahori g) G (a.1 y).1 := by
  intro ρ h; obtain ⟨⟨p, q, l, _⟩, c, t⟩ := hQ j, adjoin_singleton_le (S := _ ⊓ endPreserving
    (.restrictScalars EllAdicIntegers (levelSpace ρ.ρ proIwahori))) ⟨heckeFun_mem_localGroupAlgebra
    _ _, fun _ ↦ (isBiInvariant_doubleCoset isOpen_proIwahori g).heckeFun_mem⟩
    (G.aeval_mem_adjoin_singleton EllAdicIntegers (heckeCoset ..))
  generalize aeval (heckeCoset ρ.ρ proIwahori g) G = T at *
  use ⟨(T ∘ₗ _ ∘ₗ a.1).codRestrict _ fun y ↦
    ⟨D.map_mem_Y _ (fun _ ↦ commute_of_mem_localGroupAlgebra c (by simp [*])) (a.1
    y).2.1, fun k ↦ ?_⟩, (localGroupAlgebra_le_endPreserving l c _ <| a.2 · ·)⟩,
    ha.imp' (⟨T, c⟩ * ·) fun _ e y ↦ congr(T $(e y)), fun _ ↦ rfl
  -- `k` is an element of the Iwahori subgroup at `w j` times an element off `w j`
  have e := commute_of_mem_localGroupAlgebra c (y :=
    componentOn n (.conjClosure D.S)ᶜ k * atSplit (Q.apart.2 j j) (k.1⁻¹.atPlace _)) (by simp [*])
  simpa [by simpa [ρ, -Representation.inv_apply_eq_iff] using And.intro (a.1 y).2.2 (forall_and.2
    ⟨h y, t _ (h y)⟩ ⟨reindexGL (equivFin n) (k.1.atPlace _),
    (mem_Kf_iff.1 (levelOf_le_Kf k.2) _).elim (⟨reindexGL _ ·, ·.rec rfl⟩), by
    have := fun a b ↦ reduceAt_eq_zero.1 ((map_eq_one n).1 (congrFun (mem_levelOf.1 k.2).2 j) a b)
    clear * - this
    simp [reindex_equiv (equivFin n), Gf.atPlace, apply_ite, ite_apply] at *
    grind⟩⁻¹)] using congr($e (a.1 y).1)
```

## `exists_higman_operator`

> Higman's criterion up to c: for a finite group Δ embedded by φ in ∏_j GL_n(k_{w_j}), some
> lattice-preserving operator Ψ on forms of principal level has ∑_{g∈Δ} g⁻¹Ψg = c, a common multiple
> of the stabiliser orders.
> 
> Known result: Taylor–Wiles freeness at auxiliary primes, up to the orders of the stabilisers.

**Lemma**

For any parameter $\Delta$, parameter of type $\Delta \mathbin{\text{→*}} \mathord{\text{\_}}$ $\varphi$, parameter of type $\Uparrow \varphi.\mathord{\text{Injective}}$ $\mathord{\text{hφ}}$, assuming $\Delta$ is a group and $\Delta$ is a finite type, There exists parameter $\Psi$ such that $\sum_{g} \mathord{\text{D.residueRep}}\left(Q, \varphi\left(g^{-1}\right)\right) \cdot \Psi \cdot \mathord{\text{D.residueRep}}\left(Q, \varphi\left(g\right)\right)$ equals $c$.

$$
\begin{gathered}
\forall\, \Delta,\; \left[\mathord{\text{Group}}\left(\Delta\right)\right],\; \left[\mathord{\text{Fintype}}\left(\Delta\right)\right],\; \varphi : \Delta \mathbin{\text{→*}} \mathord{\text{\_}},\; \mathord{\text{hφ}} : \Uparrow \varphi.\mathord{\text{Injective}}, \\
\exists\, \Psi,\quad \sum_{g} \mathord{\text{D.residueRep}}\left(Q, \varphi\left(g^{-1}\right)\right) \cdot \Psi \cdot \mathord{\text{D.residueRep}}\left(Q, \varphi\left(g\right)\right) = c
\end{gathered}
$$

**Lean declaration (line 101)**

```lean
lemma exists_higman_operator {Δ} [Group Δ] [Fintype Δ] (φ : Δ →* _) (hφ : (⇑φ).Injective) :
    ∃ Ψ, ∑ g, D.residueRep Q (φ g⁻¹) * Ψ * D.residueRep Q (φ g) = c
```

## Lean context

```lean
noncomputable section

attribute [-simp] mul_apply one_apply

namespace BaseLevel

open Pi Fintype Polynomial Algebra Gf Kf MonoidHom Subgroup MulAction Module

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E] [CMType E]
  {n : Type} [Fintype n] {V : Space E n 1} {κ : Weight E}
  {J : Type} [Fintype J] {ν : ℕ} {c : ℕ} (D : BaseLevel V κ c) [Algebra E Ω]
  (Q : TaylorWilesPlaces E J (ℓ ^ ν)) (j : J)

variable {D Q j} (hQ : ∀ j, D.IsOffLevel ![] (Q.w j))

include hQ

omit [Fintype J] in
```
