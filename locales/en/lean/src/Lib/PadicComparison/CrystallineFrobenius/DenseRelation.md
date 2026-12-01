# Mathematical notes on `DenseRelation.lean`

Source file `src/Lib/PadicComparison/CrystallineFrobenius/DenseRelation.lean`

Declarations identified: 2.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Congruence relation for the crystalline Frobenius (known result; see
> Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology).
> 
> Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
> result; see Lib.Cohomology.Etale.ContinuityAtlas).
> 
> This file: Transfer: rational cohomology of the base is the invariants of a Galois cover. Relation
> among field points of special fibre holds locally modulo z on tests.

## `ellAdicCohom.transfer`

> Transfer: for W, Y proper over R, Ω the algebraic closure of ℚ as an R-algebra and c: W → Y
> a covering with finite group Δ (`IsGaloisCovering`), c^*: V^n(Y) → V^n(W) is injective and
> its image contains every Δ-invariant class.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 19)**

```lean
lemma ellAdicCohom.transfer {R} [Algebra R.1 Ω] {W Y c Δ a} [IsProper W.hom] [IsProper Y.hom]
    (h : @IsGaloisCovering R Y W c Δ a) ℓ [ThePrime ℓ] n : let V := ellAdicCohom R Ω n
  (⇑(V.map c.op)).Injective ∧
    ∀ y, (∀ g, V.map (a g).asHom.op y = y) → y ∈ range (V.map c.op) := by
  obtain ⟨_, m, l, ν, e, _, _, k⟩ :=
    exists_transfer_map (h.1 · ▸ ((geomPoints _ Ω ⋙ onTests).4 ..).symm)
  dsimp [ellAdicCohom] at *
  let N := (card Δ : ℚ)⁻¹ • ellAdicPull n ν
  refine (k _ (((isProperOver_pointsToBase _).baseChange _).hasCohomDenseImage_of_surjective
    ((isProperOver_pointsToBase _).baseChange _) fun k _ _ y ↦ (exists_point_over _ (h.2.1 _)).rec
    fun x hx ↦ ⟨⟨(_, _), .trans congr(⟨Spec.preimage $(hx ▸ by simp)⟩) y.2⟩, congr(⟨(⟨$hx⟩, _),
    _⟩)⟩) (((isProperOver_pointsToBase _).baseChange _).isCohomDense_of_coincidences (fun g ↦
    cech.proj ((geomPoints ..).2 c) 1 g.1 ≫ (geomPoints ..).2 (a g.2).asHom) fun z B x H ↦
    (@h.3 _ _ (z.1
    0).1.2.1.1.toAlgebra.charZero_of_charZero _ _ congr($(z.2 ..).1.1.1)).exists.imp' .mulRight fun
    d h i ↦ (@H (0, _) (1, i) congr(⟨(⟨$(a.map_mul .. ▸ h =≫ _)⟩, $(z.2 ..).1.2),
    _⟩)).symm)).bijective_ellAdicPull.imp (.of_comp (f := N) ∘ (funext ?_).subst) fun C y _ ↦
    (C (N y)).imp fun _ _ ↦ (e ▸ ellAdicPull.comp
    ..).symm.trans ?_ <;> simp [N, ellAdicPull.comp, ← Nat.cast_smul_eq_nsmul ℚ, *]
```

## `exists_cancels_frobPow_locally`

> Let R be noetherian, W, Y proper, p ∈ 𝔴, ∑ n_i[Frob^{a_i}u_i(x)] = 0 at field points killing 𝔴.
> For some M: if z in O_C has p ∣ z^j and z^{M+1} dividing 𝔴O_C, the relation modulo (p, z) holds
> locally everywhere on p-adic points of W.

**Lemma**

For any parameter $p$, parameter $R$, parameter of type $\mathord{\text{Over}}\left(\mathord{\text{Spec}}\left(\left\langle R \right\rangle\right)\right)$ $W$, $Y$, parameter $I$, parameter $n$, $a$, parameter of type $I \to \left(W \longrightarrow Y\right)$ $u$, parameter of type $\mathord{\text{Ideal}}\left(R\right)$ $\mathord{\text{𝔴}}$, parameter of type $\mathord{\text{CongruenceRelation}}\left(n, \mathord{\text{𝔴}}, p, a, u\right)$ $h$, assuming an instance of $\mathord{\text{ThePrime}}\left(p\right)$ is available and $R$ is a commutative ring and an instance of $\mathord{\text{Algebra}}\left(R, \mathord{\text{OC}}\right)$ is available and $I$ is a finite type and an instance of $\mathord{\text{IsNoetherianRing}}\left(R\right)$ is available and an instance of $\mathord{\text{IsProper}}\left(\mathord{\text{Y.hom}}\right)$ is available and an instance of $\mathord{\text{IsProper}}\left(\mathord{\text{W.hom}}\right)$ is available and $\uparrow p$ belongs to $\mathord{\text{𝔴}}$ (denoted by $\mathord{\text{hp}}$), There exists parameter $M$ such that For any parameter $z$, $j$, if $\left(p : \mathord{\text{OC}}\right)$ divides $z^{j}$ and (For any parameter $c$, if $c$ belongs to $\mathord{\text{𝔴}}$, then $z^{M + 1}$ divides $\mathord{\text{algebraMap}}\left(R, \mathord{\text{\_}}, c\right)$), then For any parameter $c$, parameter of type $\mathord{\text{testPoints.obj}}\left(W\right).\mathord{\text{obj}}\left(c\right)$ $x$, parameter $m$, if $\mathord{\text{IsMaximal}}\left(m\right)$ holds, then There exists parameter $b$ such that $b$ does not belong to $m$ and (For any parameter $D$, parameter $e$, $\rho$, assuming $D$ is a commutative ring, if $\mathord{\text{IsUnit}}\left(\rho\left(b\right)\right)$ holds and $\rho\left(\mathord{\text{c.structureMap}}\left(z\right)\right)$ equals $0$, then $\mathord{\text{Cancels}}\left(n, i \mapsto \mathord{\text{map}}\left(\mathord{\text{ofHom}}\left(\mathord{@}\mathord{\text{frobPow}}\left(p, D, \mathord{\text{\_}}, \mathord{\text{\_}}, e, a\left(i\right)\right).\mathord{\text{comp}}\left(\rho\right)\right)\right) \gg \mathord{\text{x.1.left}} \gg u\left(i\right).\mathord{\text{left}}\right)$ holds).

$$
\begin{gathered}
\forall\, p,\; \left[\mathord{\text{ThePrime}}\left(p\right)\right],\; R,\; \left[\mathord{\text{CommRing}}\left(R\right)\right],\; \left[\mathord{\text{Algebra}}\left(R, \mathord{\text{OC}}\right)\right],\; W, Y : \mathord{\text{Over}}\left(\mathord{\text{Spec}}\left(\left\langle R \right\rangle\right)\right),\; I,\; \left[\mathord{\text{Fintype}}\left(I\right)\right],\; n, a,\; u : I \to \left(W \longrightarrow Y\right),\; \left[\mathord{\text{IsNoetherianRing}}\left(R\right)\right],\; \left[\mathord{\text{IsProper}}\left(\mathord{\text{Y.hom}}\right)\right],\; \left[\mathord{\text{IsProper}}\left(\mathord{\text{W.hom}}\right)\right],\; \mathord{\text{𝔴}} : \mathord{\text{Ideal}}\left(R\right),\; \mathord{\text{hp}} : \uparrow p \in \mathord{\text{𝔴}},\; h : \mathord{\text{CongruenceRelation}}\left(n, \mathord{\text{𝔴}}, p, a, u\right), \\
\exists\, M,\quad \forall\, z, j,\quad \left(p : \mathord{\text{OC}}\right) \mid z^{j} \Longrightarrow \left(\forall\, c,\quad c \in \mathord{\text{𝔴}} \Longrightarrow z^{M + 1} \mid \mathord{\text{algebraMap}}\left(R, \mathord{\text{\_}}, c\right)\right) \Longrightarrow \left(\forall\, c,\;x : \mathord{\text{testPoints.obj}}\left(W\right).\mathord{\text{obj}}\left(c\right),\;m,\quad \mathord{\text{IsMaximal}}\left(m\right) \Longrightarrow \left(\exists\, b,\quad b \notin m \land \left(\forall\, D,\;\left[\mathord{\text{CommRing}}\left(D\right)\right],\;e, \rho,\quad \mathord{\text{IsUnit}}\left(\rho\left(b\right)\right) \Longrightarrow \rho\left(\mathord{\text{c.structureMap}}\left(z\right)\right) = 0 \Longrightarrow \mathord{\text{Cancels}}\left(n, i \mapsto \mathord{\text{map}}\left(\mathord{\text{ofHom}}\left(\mathord{@}\mathord{\text{frobPow}}\left(p, D, \mathord{\text{\_}}, \mathord{\text{\_}}, e, a\left(i\right)\right).\mathord{\text{comp}}\left(\rho\right)\right)\right) \gg \mathord{\text{x.1.left}} \gg u\left(i\right).\mathord{\text{left}}\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
lemma exists_cancels_frobPow_locally {p} [ThePrime p] {R} [CommRing R] [Algebra R OC] {W Y : Over
  (Spec ⟨R⟩)} {I} [Fintype I] n a (u : I → (W ⟶ Y)) [IsNoetherianRing R] [IsProper Y.hom] [IsProper
  W.hom] (𝔴 : Ideal R) (hp : ↑p ∈ 𝔴) (h : CongruenceRelation n 𝔴 p a u) : ∃ M, ∀ z j,
  (p : OC) ∣ z ^ j → (∀ c ∈ 𝔴, z ^ (M + 1) ∣ algebraMap R _ c) →
  ∀ c (x : (testPoints.obj W).obj c) m, IsMaximal m → ∃ b ∉ m, ∀ D [CommRing D] e ρ, IsUnit (ρ b) →
  ρ (c.structureMap z) = 0 → Cancels n fun i ↦ map (ofHom ((@frobPow p D _ _ e
  (a i)).comp ρ)) ≫ x.1.left ≫ (u i).left
```

## Lean context

```lean
open CategoryTheory AlgebraicGeometry Fintype Set Fint

open Ideal CommRingCat Finset Quotient Spec ULift Fact Pi
```
