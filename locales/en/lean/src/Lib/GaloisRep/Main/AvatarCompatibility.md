# Mathematical notes on `AvatarCompatibility.lean`

Source file `src/Lib/GaloisRep/Main/AvatarCompatibility.lean`

Declarations identified: 3.

See the Lean context at the end for file-level parameters and notation.

> Known result: Galois representations attached to forms on definite unitary groups. For the
> standard definite form and a CM field with enough roots of unity, Hecke polynomials are l-adically
> close to characteristic polynomials at most Frobenius elements and kill Frobenius at spherical split
> places. The proof uses l-adic limits, one quadratic descent and theta lifts for even rank, with no
> eigenvariety or patching. Source: Chenevier, Harris, Construction of automorphic Galois
> representations II, Camb. J. Math. 1 (2013), Thm 3.2.3; with Labesse, Changement de base CM et
> séries discrètes (2011), Cor. 5.3, and Barnet-Lamb, Gee, Geraghty, Taylor, Potential automorphy and
> change of weight (2014), Thm 2.1.1.
> 
> Known result: ℓ-adic avatar of an algebraic Hecke character and its local behaviour. Existence is
> given over totally complex fields. For the CM fields used here, the behaviour at places above ℓ is
> read from the rank-one case of the Galois representations built in this file
> (`sphericalCompat_of_odd`) rather than from Lubin–Tate theory. Source: J.-P. Serre, Abelian ℓ-adic
> representations and elliptic curves, 1968, II–III (locally algebraic = Hodge–Tate, Tate's theorem);
> B. Conrad, Lifting global representations with local properties, App. B (crystalline case).
> 
> This file: Galois representations for all eigenforms of odd rank, by l-adic limits of seeds. Descent
> of the Galois representation along quadratic steps, replacing the patching lemma. Local-global
> compatibility of l-adic avatars of algebraic Hecke characters at all finite places.

## `sphericalCompat_of_split`

> The statement `SphericalCompat` on Galois representations attached to eigenforms holds at u
> in odd rank a, for stably unramified CM fields E ⊃ ℚ(√−D), D ≡ 3 mod 4, if u and all places
> above ℓ lie over split primes of ℚ(√−D) (`IsSplitPrimeToDisc`).

**Lemma**

For any parameter $\mathord{\text{ℓ}}$, $E$, $a$, $D$, parameter of type $\mathord{\text{Odd}}\left(a\right)$ $\mathord{\text{ha}}$, parameter $u$, parameter of type $\forall\, v,\quad \uparrow \mathord{\text{ℓ}} \in \mathord{\text{v.1}} \lor v = u \Longrightarrow \mathord{\text{IsSplitPrimeToDisc}}\left(\mathord{\text{v.below}}\left(\mathord{\text{QuadField}}\left(D\right)\right)\right)$ $\mathord{\text{sp}}$, assuming an instance of $\mathord{\text{ThePrime}}\left(\mathord{\text{ℓ}}\right)$ is available and an instance of $\mathord{\text{PadicIso}}\left(\mathord{\text{ℓ}}\right)$ is available and $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available and an instance of $\mathord{\text{EmbeddedNumberField}}\left(E\right)$ is available and an instance of $\mathord{\text{StablyUnram}}\left(E\right)$ is available and an instance of $\mathord{\text{HasQuadSubfield}}\left(D, E\right)$ is available, $\mathord{\text{SphericalCompat}}\left(E, \mathord{\text{Fin}}\left(a\right), a, u\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{ℓ}}, E, a, D,\; \left[\mathord{\text{ThePrime}}\left(\mathord{\text{ℓ}}\right)\right],\; \left[\mathord{\text{PadicIso}}\left(\mathord{\text{ℓ}}\right)\right],\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; \left[\mathord{\text{EmbeddedNumberField}}\left(E\right)\right],\; \left[\mathord{\text{StablyUnram}}\left(E\right)\right],\; \mathord{\text{ha}} : \mathord{\text{Odd}}\left(a\right),\; \left[\mathord{\text{HasQuadSubfield}}\left(D, E\right)\right],\; u,\; \mathord{\text{sp}} : \forall\, v,\quad \uparrow \mathord{\text{ℓ}} \in \mathord{\text{v.1}} \lor v = u \Longrightarrow \mathord{\text{IsSplitPrimeToDisc}}\left(\mathord{\text{v.below}}\left(\mathord{\text{QuadField}}\left(D\right)\right)\right), \\
\mathord{\text{SphericalCompat}}\left(E, \mathord{\text{Fin}}\left(a\right), a, u\right)
\end{gathered}
$$

**Lean declaration (line 32)**

```lean
lemma sphericalCompat_of_split {ℓ E a D} [ThePrime ℓ] [PadicIso ℓ] [Field E] [CMType E]
  [EmbeddedNumberField E] [StablyUnram E] (ha : Odd a) [HasQuadSubfield D E] {u} (sp : ∀ v,
  ↑ℓ ∈ v.1 ∨ v = u → IsSplitPrimeToDisc (v.below (QuadField D))) :
  SphericalCompat E (Fin a) a u
```

## `sphericalCompat_of_odd`

> Odd rank, by descent along one quadratic step (no patching). The representation
> of step `0` is conjugate to that of each later step where both are defined; it is extended by `1`
> on the elements `K` that all later steps kill, and inertia groups lie in `K`.
> 
> Known result: Galois representations attached to forms on definite unitary groups.

**Lemma**

For any parameter $\mathord{\text{ℓ}}$, parameter $E$, parameter $a$, parameter of type $\mathord{\text{Odd}}\left(a\right)$ $\mathord{\text{ha}}$, parameter $w$, assuming an instance of $\mathord{\text{ThePrime}}\left(\mathord{\text{ℓ}}\right)$ is available and an instance of $\mathord{\text{PadicIso}}\left(\mathord{\text{ℓ}}\right)$ is available and $E$ is a field and an instance of $\mathord{\text{EmbeddedNumberField}}\left(E\right)$ is available and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available and an instance of $\mathord{\text{StablyUnram}}\left(E\right)$ is available, $\mathord{\text{SphericalCompat}}\left(E, \mathord{\text{Fin}}\left(a\right), a, w\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{ℓ}},\; \left[\mathord{\text{ThePrime}}\left(\mathord{\text{ℓ}}\right)\right],\; \left[\mathord{\text{PadicIso}}\left(\mathord{\text{ℓ}}\right)\right],\; E,\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{EmbeddedNumberField}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; \left[\mathord{\text{StablyUnram}}\left(E\right)\right],\; a,\; \mathord{\text{ha}} : \mathord{\text{Odd}}\left(a\right),\; w, \\
\mathord{\text{SphericalCompat}}\left(E, \mathord{\text{Fin}}\left(a\right), a, w\right)
\end{gathered}
$$

**Lean declaration (line 109)**

```lean
lemma sphericalCompat_of_odd {ℓ} [ThePrime ℓ] [PadicIso ℓ] {E} [Field E] [EmbeddedNumberField E]
  [CMType E]
  [StablyUnram E] {a} (ha : Odd a) w : SphericalCompat E (Fin a) a w
```

## `avatarCompatAt_of_stablyUnram`

> For a stably unramified CM field E, the ℓ-adic avatar μ of an algebraic character θ of type
> n satisfies the local clauses `AvatarCompatAt` (finite type, jumps, killing polynomials in
> degrees 0 and 1) at every place A above every finite place w.
> 
> Known result: ℓ-adic avatar of an algebraic Hecke character and its local behaviour.

**Lemma**

For any parameter $\mathord{\text{ℓ}}$, parameter $E$, parameter of type $\mathord{\text{FinPlace}}\left(E\right)$ $w$, parameter $\theta$, assuming an instance of $\mathord{\text{ThePrime}}\left(\mathord{\text{ℓ}}\right)$ is available and an instance of $\mathord{\text{PadicIso}}\left(\mathord{\text{ℓ}}\right)$ is available and $E$ is a field and an instance of $\mathord{\text{EmbeddedNumberField}}\left(E\right)$ is available and an instance of $\mathord{\text{NumberField.IsCMField}}\left(E\right)$ is available and an instance of $\mathord{\text{StablyUnram}}\left(E\right)$ is available, $\mathord{\text{AvatarCompatAt}}\left(w, \theta\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{ℓ}},\; \left[\mathord{\text{ThePrime}}\left(\mathord{\text{ℓ}}\right)\right],\; \left[\mathord{\text{PadicIso}}\left(\mathord{\text{ℓ}}\right)\right],\; E,\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{EmbeddedNumberField}}\left(E\right)\right],\; w : \mathord{\text{FinPlace}}\left(E\right),\; \left[\mathord{\text{NumberField.IsCMField}}\left(E\right)\right],\; \left[\mathord{\text{StablyUnram}}\left(E\right)\right],\; \theta, \\
\mathord{\text{AvatarCompatAt}}\left(w, \theta\right)
\end{gathered}
$$

**Lean declaration (line 162)**

```lean
lemma avatarCompatAt_of_stablyUnram {ℓ} [ThePrime ℓ] [PadicIso ℓ] {E} [Field E]
  [EmbeddedNumberField E] {w : FinPlace E}
  [NumberField.IsCMField E] [StablyUnram E] θ : AvatarCompatAt w θ
```

## Lean context

```lean
open Matrix Polynomial Filter Finset Metric Nat Gf NumberField Ideal Subgroup Module.End

attribute [local simp] offPartComap
```
