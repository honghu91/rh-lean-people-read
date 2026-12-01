# Mathematical notes on `ThetaStructure.lean`

Source file `src/Lib/Shimura/ThetaGroup/ThetaStructure.lean`

Declarations identified: 7.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Theta group of an ample line bundle: span of sections, K(L), symmetric theta structures
> (known result; see Lib.Shimura.ThetaGroup.RigidFibres).
> 
> This file: Symmetric theta coordinates are unique; K(L) is killed by the order of the index set.

## `IsTranslationLift.mul`

**Lemma**

For any parameter $w$, $\Psi$, parameter of type $\mathord{\text{IsTranslationLift}}\left(L, z, \Phi\right)$ $h$, parameter of type $\mathord{\text{IsTranslationLift}}\left(L, w, \Psi\right)$ $h'$, $\mathord{\text{IsTranslationLift}}\left(L, z + w, \Phi \cdot \Psi\right)$ holds.

$$
\begin{gathered}
\forall\, w, \Psi,\; h : \mathord{\text{IsTranslationLift}}\left(L, z, \Phi\right),\; h' : \mathord{\text{IsTranslationLift}}\left(L, w, \Psi\right), \\
\mathord{\text{IsTranslationLift}}\left(L, z + w, \Phi \cdot \Psi\right)
\end{gathered}
$$

**Lean declaration (line 16)**

```lean
lemma IsTranslationLift.mul {w Ψ} (h : IsTranslationLift L z Φ) (h' : IsTranslationLift L w Ψ) :
  IsTranslationLift L (z + w) (Φ * Ψ)
```

## `IsTranslationLift.pow`

**Lemma**

For any parameter of type $\mathord{\text{IsTranslationLift}}\left(L, z, \Phi\right)$ $h$, parameter $k$, $\mathord{\text{IsTranslationLift}}\left(L, k \cdot z, \Phi^{k}\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsTranslationLift}}\left(L, z, \Phi\right),\; k, \\
\mathord{\text{IsTranslationLift}}\left(L, k \cdot z, \Phi^{k}\right)
\end{gathered}
$$

**Lean declaration (line 19)**

```lean
lemma IsTranslationLift.pow (h : IsTranslationLift L z Φ) k : IsTranslationLift L (k • z) (Φ ^ k)
```

## `exists_isTranslationLift_iff`

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 22)**

```lean
lemma exists_isTranslationLift_iff [IsLocalRing R] :
    (∃ Φ, IsTranslationLift L z Φ) ↔ L.picClass.pairing
  (SemiCartesianMonoidalCategory.toUnit A ≫ z) (𝟙 A) = 0 := .trans ⟨(·.choose_spec.picClass_eq),
  exists_isSectionLift _⟩ (by simpa [Pic.pairing, add_comm] using! comm)
```

## `IsThetaStructure`

> A theta structure on N: coordinates X_t (t ∈ H, |H| invertible), each x ↦ ±x + η(s) lifting
> to X_t ↦ c(s,t)X_{±(s+t)}, with c(s,−t) = c(t,s); X_s = X_0 on Lg, ∑_{l∈Lg} c(s,l)² = 0 off
> Lg.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 30)**

```lean
structure IsThetaStructure (Lg : AddSubgroup H) (η : H →+ (_ ⟶ A)) {N} hN (c : H →
  AddChar H R) where
  neg_eq_swap s t : c s (-t) = c t s
  theta_law (m : ℤˣ) s : ∃ Φ : Module.End R _, IsSectionLift N N ((m.1 • 𝟙 A) ≫ translation
    (η s)).left Φ ∧ ∀ t, Φ (coordSection hN t) = c s t • coordSection hN (m.1 • (s + t))
  coordSection_eq_of_mem : ∀ s ∈ Lg, coordSection hN s = coordSection hN 0
  isUnit_card : IsUnit (Nat.card H : R)
  sum_sq_eq_zero [Fintype Lg] : ∀ s ∉ Lg, ∑ l : Lg, c s l ^ 2 = 0
```

## `IsThetaStructure.pull_eq_of_intertwines`

**Lemma**

For any parameter $f$, $T$, parameter of type $H \to \mathord{\text{Module.End}}\left(R, \mathord{\text{\_}}\right)$ $U$, parameter of type $\mathord{\text{IsSectionLift}}\left(N, \mathord{\text{\_}}, f, T\right)$ $\mathord{\text{hT}}$, assuming For any parameter $s$, $t$, $U\left(s, \mathord{\text{coordSection}}\left(\mathord{\text{hN}}, t\right)\right)$ equals $c\left(s, t\right) \cdot \mathord{\text{coordSection}}\left(\mathord{\text{hN}}, s + t\right)$ (denoted by $e$) and For any parameter $s$, $T\left(\mathord{\text{coordSection}}\left(\mathord{\text{hN'}}, s\right)\right)$ equals $U\left(s, T\left(\mathord{\text{coordSection}}\left(\mathord{\text{hN'}}, 0\right)\right)\right)$ (denoted by $\mathord{\text{hy}}$), $\mathord{\text{N'.pull}}\left(f\right)$ equals $N$.

$$
\begin{gathered}
\forall\, f, T,\; U : H \to \mathord{\text{Module.End}}\left(R, \mathord{\text{\_}}\right),\; e : \forall\, s, t,\quad U\left(s, \mathord{\text{coordSection}}\left(\mathord{\text{hN}}, t\right)\right) = c\left(s, t\right) \cdot \mathord{\text{coordSection}}\left(\mathord{\text{hN}}, s + t\right),\; \mathord{\text{hT}} : \mathord{\text{IsSectionLift}}\left(N, \mathord{\text{\_}}, f, T\right),\; \mathord{\text{hy}} : \forall\, s,\quad T\left(\mathord{\text{coordSection}}\left(\mathord{\text{hN'}}, s\right)\right) = U\left(s, T\left(\mathord{\text{coordSection}}\left(\mathord{\text{hN'}}, 0\right)\right)\right), \\
\mathord{\text{N'.pull}}\left(f\right) = N
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma IsThetaStructure.pull_eq_of_intertwines {f T} {U : H → Module.End R _} (e : ∀ s t,
  U s (coordSection hN t) = c s t • coordSection hN (s + t)) (hT : IsSectionLift N _ f T) (hy : ∀ s,
  T (coordSection hN' s) = U s (T (coordSection hN' 0))) : N'.pull f = N
```

## `IsThetaStructure.pull_eq_of_picClass_eq`

> Rigidity: let N, N' be theta structures on A, A' for the same Lg, |H| odd, functions on A
> constant, H⁰(N) spanned by coordinates. A homomorphism f carrying η to η' with [N] = f^*[N'] has
> f^*N' = N.
> 
> Known result: Theta group of an ample line bundle: span of sections, K(L), symmetric theta
> structures.

**Lemma**

For any parameter of type $\mathord{\text{Odd}}\left(\mathord{\text{Nat.card}}\left(H\right)\right)$ $\mathord{\text{ho}}$, parameter $f$, assuming an instance of $\mathord{\text{IsAdditive}}\left(f\right)$ is available and For any parameter $s$, $\eta\left(s\right) \gg f$ equals $\mathord{\text{η'}}\left(s\right)$ (denoted by $\mathord{\text{hη}}$) and $\mathord{\text{N.picClass}}$ equals $\mathord{\text{N'.picClass.pull}}\left(\mathord{\text{f.left}}\right)$ (denoted by $e$), $\mathord{\text{N'.pull}}\left(\mathord{\text{f.left}}\right)$ equals $N$.

$$
\begin{gathered}
\forall\, \mathord{\text{ho}} : \mathord{\text{Odd}}\left(\mathord{\text{Nat.card}}\left(H\right)\right),\; f,\; \left[\mathord{\text{IsAdditive}}\left(f\right)\right],\; \mathord{\text{hη}} : \forall\, s,\quad \eta\left(s\right) \gg f = \mathord{\text{η'}}\left(s\right),\; e : \mathord{\text{N.picClass}} = \mathord{\text{N'.picClass.pull}}\left(\mathord{\text{f.left}}\right), \\
\mathord{\text{N'.pull}}\left(\mathord{\text{f.left}}\right) = N
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
lemma IsThetaStructure.pull_eq_of_picClass_eq (ho : Odd (Nat.card H)) f [IsAdditive f] (hη : ∀ s,
  η s ≫ f = η' s) (e : N.picClass = N'.picClass.pull f.left) : N'.pull f.left = N
```

## `IsThetaStructure.card_nsmul_eq_zero_of_lift`

> Over a ring R, let global functions on A be constant and (N, c) a theta structure indexed by
> finite H, with N a projective embedding whose coordinates span H⁰(N). Then |H| kills every section y
> whose translation lifts to N (via Ψ); over a local ring R these are exactly the sections y in the
> kernel K([N]).

**Lemma**

For any parameter of type $\mathord{\text{N.IsProjEmbedding}}\left(\mathord{\text{A.hom}}\right)$ $\mathord{\text{hE}}$, parameter $y$, $\Psi$, parameter of type $\mathord{\text{IsTranslationLift}}\left(N, y, \Psi\right)$ $P$, $\mathord{\text{Nat.card}}\left(H\right) \cdot y$ equals $0$.

$$
\begin{gathered}
\forall\, \mathord{\text{hE}} : \mathord{\text{N.IsProjEmbedding}}\left(\mathord{\text{A.hom}}\right),\; y, \Psi,\; P : \mathord{\text{IsTranslationLift}}\left(N, y, \Psi\right), \\
\mathord{\text{Nat.card}}\left(H\right) \cdot y = 0
\end{gathered}
$$

**Lean declaration (line 82)**

```lean
lemma IsThetaStructure.card_nsmul_eq_zero_of_lift (hE : N.IsProjEmbedding A.hom) {y Ψ} (P :
  IsTranslationLift N y Ψ) : Nat.card H • y = 0
```

## Lean context

```lean
open AddChar AlgebraicGeometry CategoryTheory Fint Set Submodule Over

attribute [local simp] IsTranslationLift smul_smul

variable {R} [CommRing R] {A : Over (Spec ⟨R⟩)} {ι} {L :
  LineBundle A.1 ι} [AddObj A] {z Φ} {H : Type} [AddCommGroup H]

variable {Lg η} {N : LineBundle A.left H} {hN : N.IsLinearSystem} {c} (h :
  IsThetaStructure Lg η hN c) [Finite H] (r : HasConstFunctions A.hom ∧
  span R (range (coordSection hN)) = ⊤) {A'} [AddObj A'] {η'} {N' : LineBundle A'.left H}
  {hN' : N'.IsLinearSystem} {c' : H → AddChar H R} (h' : IsThetaStructure Lg η' hN' c')

include h r h'

omit h'
```
