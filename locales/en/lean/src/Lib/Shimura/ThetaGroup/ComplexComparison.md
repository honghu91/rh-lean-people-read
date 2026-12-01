# Mathematical notes on `ComplexComparison.lean`

Source file `src/Lib/Shimura/ThetaGroup/ComplexComparison.lean`

Declarations identified: 5.

See the Lean context at the end for file-level parameters and notation.

> Part of: Theta group of an ample line bundle: span of sections, K(L), symmetric theta structures
> (known result; see Lib.Shimura.ThetaGroup.RigidFibres).
> 
> Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number (known
> result; see Lib.Shimura.Uniformisation.AppellHumbert).
> 
> This file: Sections over a valuation ring as theta functions; lifted translations, commutators,
> orbit lattices.

## `isSeparatingFamily_atGeneric`

> Let A be a smooth proper scheme over a valuation ring O with fraction field ℂ, and s a family
> exhausting its sections. Then A is reduced and the complex points of the s(z) are dense in A.

**Lemma**

For any parameter $Z$, $s$, parameter of type $\mathord{@}\mathord{\text{Surjective}}\left(Z, \mathord{\text{\_}} \longrightarrow A, s\right)$ $h$, assuming an instance of $\mathord{\text{Smooth}}\left(\mathord{\text{A.hom}}\right)$ is available and an instance of $\mathord{\text{IsProper}}\left(\mathord{\text{A.hom}}\right)$ is available, $\mathord{\text{IsSeparatingFamily}}\left(\mathord{\text{atGeneric}}\left(s\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Smooth}}\left(\mathord{\text{A.hom}}\right)\right],\; \left[\mathord{\text{IsProper}}\left(\mathord{\text{A.hom}}\right)\right],\; Z, s,\; h : \mathord{@}\mathord{\text{Surjective}}\left(Z, \mathord{\text{\_}} \longrightarrow A, s\right), \\
\mathord{\text{IsSeparatingFamily}}\left(\mathord{\text{atGeneric}}\left(s\right)\right)
\end{gathered}
$$

**Lean declaration (line 18)**

```lean
lemma isSeparatingFamily_atGeneric [Smooth A.hom] [IsProper A.hom] {Z s} (h : @Surjective Z (_ ⟶ A)
  s) : IsSeparatingFamily (atGeneric s)
```

## `HasThetaCoords.holomorphicAt`

**Lemma**

For any parameter $\Lambda$, $s$, $L$, $B$, $\chi$, $\theta$, parameter of type $\mathord{@}\mathord{\text{HasThetaCoords}}\left(\mathord{\text{\_}}, \kappa, V, \mathord{\text{\_}}, \Lambda, \mathord{\text{atGeneric}}\left(s\right), L, B, \chi, \theta\right)$ $h$, parameter of type $\mathord{\text{L.IsProjEmbedding}}\left(\mathord{\text{A.hom}}\right)$ $\mathord{\text{hL}}$, parameter $z$, assuming an instance of $\mathord{\text{Finite}}\left(\kappa\right)$ is available, $\mathord{\text{HolomorphicAt}}\left(\mathord{\text{atGeneric}}\left(s\right), z\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Finite}}\left(\kappa\right)\right],\; \Lambda, s, L, B, \chi, \theta,\; h : \mathord{@}\mathord{\text{HasThetaCoords}}\left(\mathord{\text{\_}}, \kappa, V, \mathord{\text{\_}}, \Lambda, \mathord{\text{atGeneric}}\left(s\right), L, B, \chi, \theta\right),\; \mathord{\text{hL}} : \mathord{\text{L.IsProjEmbedding}}\left(\mathord{\text{A.hom}}\right),\; z, \\
\mathord{\text{HolomorphicAt}}\left(\mathord{\text{atGeneric}}\left(s\right), z\right)
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma HasThetaCoords.holomorphicAt [Finite κ] {Λ s L B χ θ} (h :
  @HasThetaCoords _ κ V _ Λ (atGeneric s) L B χ θ)
  (hL : L.IsProjEmbedding A.hom) z : HolomorphicAt (atGeneric s) z
```

## `exists_theta_evaluation`

> For an abelian scheme A over O, a valuation ring with fraction field ℂ, uniformised by u with
> theta coordinates θ_i for L,
> r ↦ θ_i·r_i embeds H⁰(L) O-linearly into functions on V, sending coordinates to the θ_i and lifts of
> translation by u.expMap a to multiples of `RealComplexForm.thetaShift` a.

**Lemma**

For any parameter $\Lambda$, $s$, $B$, parameter of type $\mathord{\text{HasThetaCoords}}\left(\Lambda, \mathord{\text{atGeneric}}\left(s\right), L, B, \chi, \theta\right)$ $h$, There exists parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{O}} \mathord{\text{\_}}$ $T$ such that (For any parameter $r$, $g$, $T\left(r\right)$ equals $g$ if and only if (For any parameter $i$, $z$, if $\theta\left(z, i\right)$ does not equal $0$, then $\mathord{\text{r.1}}\left(i, \mathord{\text{\_}}, \mathord{\text{atGeneric}}\left(s, z\right)\right)$ equals $\frac{g\left(z\right)}{\theta\left(z, i\right)}$)) and ($\left(\forall\, i,\quad T\left(\mathord{\text{coordSection}}\left(\mathord{\text{h.1}}, i\right)\right) = \left(\theta\left(\mathord{\cdot}, i\right)\right)\right)$ holds and (For any parameter of type $\mathord{\text{Uniformisation}}\left(A, V\right)$ $u$, if $\Lambda$ equals $\mathord{\text{u.L}}$ and $s$ equals $\mathord{\text{u.expMap}}$, then $\mathord{\text{Injective}}\left(T\right)$ holds and (For any parameter $a$, $\Phi$, if $\mathord{\text{IsTranslationLift}}\left(L, s\left(a\right), \Phi\right)$ holds, then There exists complex number $c$ such that For any parameter $r$, $T\left(\Phi\left(r\right)\right)$ equals $c \cdot \mathord{\text{B.thetaShift}}\left(a, T\left(r\right)\right)$))).

$$
\begin{gathered}
\forall\, \Lambda, s, B,\; h : \mathord{\text{HasThetaCoords}}\left(\Lambda, \mathord{\text{atGeneric}}\left(s\right), L, B, \chi, \theta\right), \\
\exists\, T : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{O}} \mathord{\text{\_}},\quad \left(\forall\, r, g,\quad T\left(r\right) = g \iff \left(\forall\, i, z,\quad \theta\left(z, i\right) \ne 0 \Longrightarrow \mathord{\text{r.1}}\left(i, \mathord{\text{\_}}, \mathord{\text{atGeneric}}\left(s, z\right)\right) = \frac{g\left(z\right)}{\theta\left(z, i\right)}\right)\right) \land \left(\forall\, i,\quad T\left(\mathord{\text{coordSection}}\left(\mathord{\text{h.1}}, i\right)\right) = \left(\theta\left(\mathord{\cdot}, i\right)\right)\right) \land \left(\forall\, u : \mathord{\text{Uniformisation}}\left(A, V\right),\quad \Lambda = \mathord{\text{u.L}} \Longrightarrow s = \mathord{\text{u.expMap}} \Longrightarrow \mathord{\text{Injective}}\left(T\right) \land \left(\forall\, a, \Phi,\quad \mathord{\text{IsTranslationLift}}\left(L, s\left(a\right), \Phi\right) \Longrightarrow \left(\exists\, c\in \mathbb{C},\quad \forall\, r,\quad T\left(\Phi\left(r\right)\right) = c \cdot \mathord{\text{B.thetaShift}}\left(a, T\left(r\right)\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma exists_theta_evaluation {Λ s B} (h : HasThetaCoords Λ (atGeneric s) L B χ θ) : ∃ T :
  _ →ₗ[O] _, (∀ r g, T r = g ↔ ∀ i z, θ z i ≠ 0 → r.1 i _ (atGeneric s z) = g z / θ z i) ∧ (∀ i, T
  (coordSection h.1 i) = (θ · i)) ∧ ∀ u : Uniformisation A V, Λ = u.L → s = u.expMap → Injective T ∧
  ∀ a Φ, IsTranslationLift L (s a) Φ → ∃ c : ℂ, ∀ r, T (Φ r) = c • B.thetaShift a (T r)
```

## `lift_commutator_iff_weil_pairing`

> Weil pairing: let L have theta coordinates for B, and let Φ, Ψ lift to L^m the translations
> by the images of a, b. Then ΦΨ = c·ΨΦ on all coordinates if and only if c = exp(2πi m
> E(a,b)), E the Riemann form of B.

**Lemma**

For any parameter $m$, $a$, $b$, $c$, $\Phi$, $\Psi$, parameter of type $\mathord{\text{IsTranslationLift}}\left(\mathord{\text{L.pow}}\left(m\right), \mathord{\text{u.expMap}}\left(a\right), \Phi\right)$ $p$, parameter of type $\mathord{\text{IsTranslationLift}}\left(\mathord{\text{\_}}, \mathord{\text{u.expMap}}\left(b\right), \Psi\right)$ $q$, (For any parameter $l$, $i$, $\Phi\left(\Psi\left(\mathord{\text{coordSection}}\left(l, i\right)\right)\right)$ equals $c \cdot \Psi\left(\Phi\left(\mathord{\text{coordSection}}\left(l, i\right)\right)\right)$) if and only if $\mathord{\text{algebraMap}}\left(O, \mathbb{C}, c\right)$ equals $\left(m \cdot B\right).\mathord{\text{riemannPhase}}\left(a, b\right)$.

$$
\begin{gathered}
\forall\, m, a, b, c, \Phi, \Psi,\; p : \mathord{\text{IsTranslationLift}}\left(\mathord{\text{L.pow}}\left(m\right), \mathord{\text{u.expMap}}\left(a\right), \Phi\right),\; q : \mathord{\text{IsTranslationLift}}\left(\mathord{\text{\_}}, \mathord{\text{u.expMap}}\left(b\right), \Psi\right), \\
\left(\forall\, l, i,\quad \Phi\left(\Psi\left(\mathord{\text{coordSection}}\left(l, i\right)\right)\right) = c \cdot \Psi\left(\Phi\left(\mathord{\text{coordSection}}\left(l, i\right)\right)\right)\right) \iff \mathord{\text{algebraMap}}\left(O, \mathbb{C}, c\right) = \left(m \cdot B\right).\mathord{\text{riemannPhase}}\left(a, b\right)
\end{gathered}
$$

**Lean declaration (line 55)**

```lean
lemma lift_commutator_iff_weil_pairing {m a b c Φ Ψ} (p : IsTranslationLift (L.pow m) (u.expMap a)
  Φ) (q : IsTranslationLift _ (u.expMap b) Ψ) : (∀ l i, Φ (Ψ (coordSection
  l i)) = c • Ψ (Φ (coordSection l i))) ↔ algebraMap O ℂ c = (m • B).riemannPhase a b
```

## `exists_sections_of_translation_stable`

> Let N, an O-module of sections containing the coordinates, be stable under lifts of
> translations by Λ^∨; nΛ^∨ ⊂ Λ, n a unit, B positive. Finitely many theta functions f_j, not
> all zero, have multiples γf_j in N, γ ≠ 0, not all vanishing on any Λ^∨-orbit of a
> field-valued point.

**Lemma**

For any natural number $n$, parameter of type $\mathord{\text{IsUnit}}\left(\left(n : O\right)\right)$ $\mathord{\text{hn}}$, parameter of type $\mathord{\text{Submodule}}\left(O, \mathord{\text{\_}}\right)$ $N$, parameter of type $\iota \to \mathord{\text{\_}}$ $f$, parameter $i$, assuming an instance of $\mathord{\text{Finite}}\left(\kappa\right)$ is available and an instance of $\mathord{\text{IsPosRiemann}}\left(B\right)$ is available and For any parameter $a$, if $a$ belongs to $\mathord{\text{B.dualLattice}}$, then $n \cdot a$ belongs to $\mathord{\text{u.L}}$ and (There exists parameter $\Phi$ such that $\mathord{\text{IsTranslationLift}}\left(L, \mathord{\text{u.expMap}}\left(a\right), \Phi\right)$ holds and $N$ is less than or equal to $\mathord{\text{N.comap}}\left(\Phi\right)$) (denoted by $H$) and For any parameter $k$, $\mathord{\text{coordSection}}\left(\mathord{\text{h.1}}, k\right)$ belongs to $N$ (denoted by $\mathord{\text{hN}}$) and an instance of $\mathord{\text{Finite}}\left(\iota\right)$ is available and For any parameter $j$, $f\left(j\right)$ belongs to $\mathord{\text{B.thetaSpace}}\left(\chi\right)$ (denoted by $\mathord{\text{hf}}$) and $f\left(i\right)$ does not equal $0$ (denoted by $\mathord{\text{f0}}$), There exists parameter $\gamma$ such that $\gamma$ does not equal $0$ and (There exists parameter of type $\iota \to N$ $r$ such that (For any parameter $j$, $i$, $z$, if $\theta\left(z, i\right)$ does not equal $0$, then $r\left(j\right).1.1\left(i, \mathord{\text{\_}}, \mathord{\text{atGeneric}}\left(\mathord{\text{u.expMap}}, z\right)\right)$ equals $\frac{\gamma \cdot f\left(j, z\right)}{\theta\left(z, i\right)}$) and (For any parameter $K$, parameter $t$, assuming $K$ is a field, it is not the case that (For any parameter $a$, if $a$ belongs to $\mathord{\text{B.dualLattice}}$, then For any parameter $j$, $i$, $r\left(j\right).1.1\left(i, \left\langle K \right\rangle, t \gg \mathord{\text{translation}}\left(\mathord{\text{u.expMap}}\left(a\right)\right).\mathord{\text{left}}\right)$ equals $0$))).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Finite}}\left(\kappa\right)\right],\; \left[\mathord{\text{IsPosRiemann}}\left(B\right)\right],\; n\in \mathbb{N},\; \mathord{\text{hn}} : \mathord{\text{IsUnit}}\left(\left(n : O\right)\right),\; N : \mathord{\text{Submodule}}\left(O, \mathord{\text{\_}}\right),\; H : \forall\, a,\quad a \in \mathord{\text{B.dualLattice}} \Longrightarrow n \cdot a \in \mathord{\text{u.L}} \land \left(\exists\, \Phi,\quad \mathord{\text{IsTranslationLift}}\left(L, \mathord{\text{u.expMap}}\left(a\right), \Phi\right) \land N \le \mathord{\text{N.comap}}\left(\Phi\right)\right),\; \mathord{\text{hN}} : \forall\, k,\quad \mathord{\text{coordSection}}\left(\mathord{\text{h.1}}, k\right) \in N,\; f : \iota \to \mathord{\text{\_}},\; \left[\mathord{\text{Finite}}\left(\iota\right)\right],\; \mathord{\text{hf}} : \forall\, j,\quad f\left(j\right) \in \mathord{\text{B.thetaSpace}}\left(\chi\right),\; i,\; \mathord{\text{f0}} : f\left(i\right) \ne 0, \\
\exists\, \gamma,\quad \gamma \ne 0 \land \left(\exists\, r : \iota \to N,\quad \left(\forall\, j, i, z,\quad \theta\left(z, i\right) \ne 0 \Longrightarrow r\left(j\right).1.1\left(i, \mathord{\text{\_}}, \mathord{\text{atGeneric}}\left(\mathord{\text{u.expMap}}, z\right)\right) = \frac{\gamma \cdot f\left(j, z\right)}{\theta\left(z, i\right)}\right) \land \left(\forall\, K,\;\left[\mathord{\text{Field}}\left(K\right)\right],\;t,\quad \neg \left(\forall\, a,\quad a \in \mathord{\text{B.dualLattice}} \Longrightarrow \left(\forall\, j, i,\quad r\left(j\right).1.1\left(i, \left\langle K \right\rangle, t \gg \mathord{\text{translation}}\left(\mathord{\text{u.expMap}}\left(a\right)\right).\mathord{\text{left}}\right) = 0\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 69)**

```lean
lemma exists_sections_of_translation_stable [Finite κ] [IsPosRiemann B] {n : ℕ} (hn :
  IsUnit (n : O)) {N : Submodule O _} (H : ∀ a ∈ B.dualLattice, n • a ∈ u.L ∧ ∃ Φ,
  IsTranslationLift L (u.expMap a) Φ ∧ N ≤ N.comap Φ) (hN : ∀ k, coordSection h.1 k ∈ N)
  {f : ι → _} [Finite ι] (hf : ∀ j, f j ∈ B.thetaSpace χ) i (f0 : f i ≠ 0) : ∃ γ ≠ 0, ∃ r : ι → N,
  (∀ j i z, θ z i ≠ 0 → (r j).1.1 i _ (atGeneric u.expMap z) = γ * f j z / θ z i) ∧ ∀ K [Field K] t,
  ¬∀ a ∈ B.dualLattice, ∀ j i, (r j).1.1 i ⟨K⟩ (t ≫ (translation (u.expMap a)).left) = 0
```

## Lean context

```lean
open CategoryTheory AlgebraicGeometry Over ValuativeArc Function IsSchemeTheoreticallyDominant

variable {V ι κ : Type} [FinComplexSpace V] {O} [CommRing O] [ValuativeArc O] {A : Over (Spec ⟨O⟩)}

variable [IsAbelianScheme A] {L : LineBundle _ κ} (u : Uniformisation A V) {B χ θ} (h :
  HasThetaCoords u.L (atGeneric u.expMap) L B χ θ)

include h
```
