# Mathematical notes on `HeckeStableSubspaces.lean`

Source file `src/New/Selmer/HeckeStableSubspaces.lean`

Declarations identified: 7.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> This file: the auxiliary pairs have apt labels; representations attached to eigenforms are
> conjugate self-dual, and local conditions pass to the conjugate place; a Hecke-stable space of forms
> has a Hecke-stable complement and is spanned by its isotypic vectors.
> 
> Also holds known results stated on this proof's data: Potentially crystalline representations,
> Hodge–Tate weights, Weil–Deligne Frobenius (known result; see
> Lib.PadicHodge.Crystalline.RegularityFrobenius).
> 
> Also holds known results stated on this proof's data: Galois representations attached to forms on
> definite unitary groups (known result; see Lib.GaloisRep.Main.AvatarCompatibility).

## `isApt_auxPair`

> For 1 ≤ j ≤ m every good family of labels is apt (`IsApt`) for the j-th auxiliary pair of a
> twist.

**Lemma**

For any parameter of type $\mathord{\text{D'.LiftIndex}}$ $j$, parameter $c$, assuming $c$ belongs to $\mathord{\text{D'.goodTupleFamilies}}$ (denoted by $h$), $\mathord{\text{IsApt}}\left(\mathord{\text{D'.auxPair}}\left(\mathord{\text{ϑ'}}, j\right), c, \mathord{\text{ϑ'}}\right)$ holds.

$$
\begin{gathered}
\forall\, j : \mathord{\text{D'.LiftIndex}},\; c,\; h : c \in \mathord{\text{D'.goodTupleFamilies}}, \\
\mathord{\text{IsApt}}\left(\mathord{\text{D'.auxPair}}\left(\mathord{\text{ϑ'}}, j\right), c, \mathord{\text{ϑ'}}\right)
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
lemma isApt_auxPair (j : D'.LiftIndex) {c} (h : c ∈ D'.goodTupleFamilies) :
  IsApt (D'.auxPair ϑ' j) c ϑ'
```

## `isApt_rank_one`

> For a pair p = (ν, z) of rank one and a twist ϑ, the auxiliary pair of the lift of νϑ from
> U(1) to U(2z), with every label equal to X − 1, is apt for ϑ (`IsApt`).

**Lemma**

$\mathord{\text{IsApt}}\left(\mathord{\text{p.lValueData}}\left(\mathord{\text{H.1}}, \mathord{\text{ϑ}}\right).\mathord{\text{auxPair}}, \mathord{\text{\_}} \mapsto X - 1, \mathord{\text{ϑ}}\right)$ holds.

$$
\mathord{\text{IsApt}}\left(\mathord{\text{p.lValueData}}\left(\mathord{\text{H.1}}, \mathord{\text{ϑ}}\right).\mathord{\text{auxPair}}, \mathord{\text{\_}} \mapsto X - 1, \mathord{\text{ϑ}}\right)
$$

**Lean declaration (line 34)**

```lean
lemma isApt_rank_one : IsApt (p.lValueData H.1 ϑ).auxPair (fun _ ↦ X - 1) ϑ
```

## `trivialLift_mem_range_tupleProj_rank_one`

> For a pair p = (ν, z) satisfying `Data.Pair.IsRankOne` with z ≥ 2 and a twist ϑ, the lift Ξ_p
> from U(1) to U(2z) lies in the image of the idempotent with all labels X − 1.

**Lemma**

$\mathord{\text{p.lValueData}}\left(\mathord{\text{H.1}}, \mathord{\text{ϑ}}\right).\mathord{\text{trivialLift}}$ belongs to $\mathord{\text{tupleProj}}\left(\mathord{\text{\_}}, \mathord{\text{\_}} \mapsto X - 1\right).\mathord{\text{range}}$.

$$
\mathord{\text{p.lValueData}}\left(\mathord{\text{H.1}}, \mathord{\text{ϑ}}\right).\mathord{\text{trivialLift}} \in \mathord{\text{tupleProj}}\left(\mathord{\text{\_}}, \mathord{\text{\_}} \mapsto X - 1\right).\mathord{\text{range}}
$$

**Lean declaration (line 42)**

```lean
lemma trivialLift_mem_range_tupleProj_rank_one :
  (p.lValueData H.1 ϑ).trivialLift ∈ (tupleProj _ fun _ ↦ X - 1).range
```

## `isConjSelfDual_of_attached`

> If f is an eigenform in rank n for the system Q and r is attached to Q, then r is conjugate
> self-dual on traces: tr r(cgc) = cyc(g)^{1−n} tr r(g⁻¹) for all g, with c complex
> conjugation and cyc the cyclotomic character.

**Lemma**

For any parameter $M$, parameter of type $\mathord{\text{Gf}}\left(\mathord{\text{D.E}}, n\right) \to M \to \mathbb{C}$ $f$, parameter $Q$, parameter of type $\mathord{\text{GalRep}}\left(j, \mathord{\text{\_}}, n\right)$ $r$, parameter of type $\mathord{\text{IsEigenform}}\left(f, Q\right)$ $\mathord{\text{he}}$, parameter of type $\mathord{\text{Attached}}\left(Q, r\right)$ $\mathord{\text{hr}}$, assuming an instance of $\mathord{\text{ThePrime}}\left(j\right)$ is available and an instance of $\mathord{\text{PadicIso}}\left(j\right)$ is available, $\mathord{\text{IsConjSelfDual}}\left(\mathord{\text{Fintype.card}}\left(n\right), r\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{ThePrime}}\left(j\right)\right],\; \left[\mathord{\text{PadicIso}}\left(j\right)\right],\; M,\; f : \mathord{\text{Gf}}\left(\mathord{\text{D.E}}, n\right) \to M \to \mathbb{C},\; Q,\; r : \mathord{\text{GalRep}}\left(j, \mathord{\text{\_}}, n\right),\; \mathord{\text{he}} : \mathord{\text{IsEigenform}}\left(f, Q\right),\; \mathord{\text{hr}} : \mathord{\text{Attached}}\left(Q, r\right), \\
\mathord{\text{IsConjSelfDual}}\left(\mathord{\text{Fintype.card}}\left(n\right), r\right)
\end{gathered}
$$

**Lean declaration (line 59)**

```lean
lemma isConjSelfDual_of_attached [ThePrime j] [PadicIso j] {M} {f : Gf D.E n → M → ℂ} {Q} {r :
  GalRep j _ n} (he : IsEigenform f Q) (hr : Attached Q r) : IsConjSelfDual (Fintype.card n) r
```

## `local_clauses_of_conjPlace`

> Let R satisfy `IsConjSelfDual` for j and `IsFiniteTypeAt` at the conjugate of A. Then it
> satisfies `IsFiniteTypeAt` at A, the jumps of weight κ and rank j pass to A, and a polynomial
> killing inertial s at the conjugate kills (s⁻¹)^c at A.

**Lemma**

For any natural number $\mathord{\text{ℓ}}$, parameter of type $\mathord{\text{GalRep}}\left(\mathord{\text{ℓ}}, \mathord{\text{D.E}}, r\right)$ $R$, parameter of type $\mathord{\text{ClosurePlace}}$ $A$, parameter of type $\mathord{\text{IsConjSelfDual}}\left(j, R\right)$ $\mathord{\text{hd}}$, parameter of type $\mathord{\text{IsFiniteTypeAt}}\left(R, \mathord{\text{conjPlace}}\left(A\right)\right)$ $\mathord{\text{hf}}$, assuming an instance of $\mathord{\text{ThePrime}}\left(\mathord{\text{ℓ}}\right)$ is available and an instance of $\mathord{\text{PadicIso}}\left(\mathord{\text{ℓ}}\right)$ is available, $\mathord{\text{IsFiniteTypeAt}}\left(R, A\right)$ holds and ((For any parameter $\kappa$, if $\mathord{\text{HasJumpsAt}}\left(R, \mathord{\text{conjPlace}}\left(A\right), \mathord{\text{jumps}}\left(\kappa, j\right)\right)$ holds, then $\mathord{\text{HasJumpsAt}}\left(R, A, \mathord{\text{jumps}}\left(\kappa, j\right)\right)$ holds) and (For any parameter $s$, if $s$ belongs to $\mathord{\text{inertiaGroup}}\left(\mathord{\text{\_}}, \mathord{\text{conjPlace}}\left(A\right)\right)$, then For any parameter $Q$, if $\mathord{\text{PolyKillsAt}}\left(R, \mathord{\text{conjPlace}}\left(A\right), s, Q\right)$ holds, then $\mathord{\text{PolyKillsAt}}\left(R, A, \mathord{\text{conjGal}}\left(s^{-1}\right), Q\right)$ holds)).

$$
\begin{gathered}
\forall\, \mathord{\text{ℓ}}\in \mathbb{N},\; \left[\mathord{\text{ThePrime}}\left(\mathord{\text{ℓ}}\right)\right],\; \left[\mathord{\text{PadicIso}}\left(\mathord{\text{ℓ}}\right)\right],\; R : \mathord{\text{GalRep}}\left(\mathord{\text{ℓ}}, \mathord{\text{D.E}}, r\right),\; A : \mathord{\text{ClosurePlace}},\; \mathord{\text{hd}} : \mathord{\text{IsConjSelfDual}}\left(j, R\right),\; \mathord{\text{hf}} : \mathord{\text{IsFiniteTypeAt}}\left(R, \mathord{\text{conjPlace}}\left(A\right)\right), \\
\mathord{\text{IsFiniteTypeAt}}\left(R, A\right) \land \left(\forall\, \kappa,\quad \mathord{\text{HasJumpsAt}}\left(R, \mathord{\text{conjPlace}}\left(A\right), \mathord{\text{jumps}}\left(\kappa, j\right)\right) \Longrightarrow \mathord{\text{HasJumpsAt}}\left(R, A, \mathord{\text{jumps}}\left(\kappa, j\right)\right)\right) \land \left(\forall\, s,\quad s \in \mathord{\text{inertiaGroup}}\left(\mathord{\text{\_}}, \mathord{\text{conjPlace}}\left(A\right)\right) \Longrightarrow \left(\forall\, Q,\quad \mathord{\text{PolyKillsAt}}\left(R, \mathord{\text{conjPlace}}\left(A\right), s, Q\right) \Longrightarrow \mathord{\text{PolyKillsAt}}\left(R, A, \mathord{\text{conjGal}}\left(s^{-1}\right), Q\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 83)**

```lean
lemma local_clauses_of_conjPlace {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {R : GalRep ℓ D.E r} {A :
  ClosurePlace} (hd : IsConjSelfDual j R) (hf : IsFiniteTypeAt R (conjPlace A)) : IsFiniteTypeAt R A
  ∧ (∀ κ, HasJumpsAt R (conjPlace A) (jumps κ j) → HasJumpsAt R A (jumps κ j)) ∧ ∀ s ∈ inertiaGroup
  _ (conjPlace A), ∀ Q, PolyKillsAt R (conjPlace A) s Q → PolyKillsAt R A (conjGal s⁻¹) Q
```

## `orthogonal_mem_invtSubmodule_hecke`

**Lemma**

For any parameter $w$, $\mathord{\text{hw}}$, $\mathord{\text{hS}}$, $X$, assuming For any parameter $w$, $\mathord{\text{hw}}$, $\mathord{\text{hS}}$, $X$, $Z$ belongs to $\mathord{\text{O.heckePolyOnForms}}\left(\left(w := w\right), \mathord{\text{hw}}, \mathord{\text{hS}}, X\right).\mathord{\text{invtSubmodule}}$ (denoted by $\mathord{\text{hT}}$), $\mathord{\text{Zᗮ}}$ belongs to $\mathord{\text{O.heckePolyOnForms}}\left(\left(w := w\right), \mathord{\text{hw}}, \mathord{\text{hS}}, X\right).\mathord{\text{invtSubmodule}}$.

$$
\begin{gathered}
\forall\, \mathord{\text{hT}} : \forall\, w, \mathord{\text{hw}}, \mathord{\text{hS}}, X,\quad Z \in \mathord{\text{O.heckePolyOnForms}}\left(\left(w := w\right), \mathord{\text{hw}}, \mathord{\text{hS}}, X\right).\mathord{\text{invtSubmodule}},\; w, \mathord{\text{hw}}, \mathord{\text{hS}}, X, \\
\mathord{\text{Zᗮ}} \in \mathord{\text{O.heckePolyOnForms}}\left(\left(w := w\right), \mathord{\text{hw}}, \mathord{\text{hS}}, X\right).\mathord{\text{invtSubmodule}}
\end{gathered}
$$

**Lean declaration (line 112)**

```lean
lemma orthogonal_mem_invtSubmodule_hecke (hT : ∀ w hw hS X,
  Z ∈ (O.heckePolyOnForms (w := w) hw hS X).invtSubmodule) w hw hS X :
  Zᗮ ∈ (O.heckePolyOnForms (w := w) hw hS X).invtSubmodule
```

## `le_of_isotypic_mem`

> A space Z of forms stable under all Hecke polynomials off the level lies in N if its nonzero
> isotypic vectors do.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 119)**

```lean
lemma le_of_isotypic_mem {N : Submodule ℂ O.FormV} (hT : ∀ w hw hS X,
  Z ∈ (O.heckePolyOnForms (w := w) hw hS X).invtSubmodule) (h : ∀ᵉ (x : Isotypic ..) (v ∈ Z),
  v.toSmoothForm ∈ x.1 ∧ v.toSmoothForm ≠ 0 → v ∈ N) : Z ≤ N := (gciMapComap (f := toSmoothForm)
  Subtype.val_injective).l_le_l_iff.1 (.trans (le_span_isSphericalOff _ (S := .image O.placeAt ⊤)
  (by simp [LE.le]; intros; use algFormRep_eq_self_of_mem _ (inf_trivialOn_le_levelOf (by aesop)))
  fun w h _ _ i _ ⟨y, m, e⟩ ↦ e ▸ heckeSplit_mem_of_heckePolyOp ((Submodule.map ..).comap
  (.applyₗ _)) (⟨_, hT w h (by aesop) · m, rfl⟩) i) (span_le.2 fun _ ⟨⟨v, _⟩, _, k⟩ ↦
  ⟨v, (exists_isotypic_of_isSphericalOff k).rec (by aesop)⟩))
```

## Lean context

```lean
open Finset Fint Fintype Matrix NumberField Polynomial Submodule LevelPlaces.LevelForm

variable {P} (D' : Data P) (ϑ' : D'.Twist) {D : Data P} (ϑ : D.Twist) {p : D.Pair} {j} (H :
  p.IsRankOne j) {r n} [Fintype r] [Fintype n] {O : AuxPair D.E r n} {Z : Submodule ℂ O.FormV}

attribute [local simp] Units.ext_iff Units.smul_def cycInv in
```
