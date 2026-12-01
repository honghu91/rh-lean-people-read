# Mathematical notes on `SphericalAllRanks.lean`

Source file `src/Lib/GaloisRep/Main/SphericalAllRanks.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Galois representations attached to forms on definite unitary groups (known result; see
> Lib.GaloisRep.Main.AvatarCompatibility).
> 
> This file: Galois representations for eigenforms of any rank, compatible at spherical places.

## `sphericalCompat_std`

> For E with Weil data, every eigenform f on the definite U(n) has an attached ℓ-adic
> representation. If K_w fixes f, each attached one is unramified or crystalline at w, with
> the jumps of f's weight, and any Hecke polynomial there kills geometric Frobenius.
> 
> Known result: Galois representations attached to forms on definite unitary groups.

**Lemma**

For any parameter $\mathord{\text{ℓ}}$, $E$, $n$, parameter $w$, assuming an instance of $\mathord{\text{ThePrime}}\left(\mathord{\text{ℓ}}\right)$ is available and an instance of $\mathord{\text{PadicIso}}\left(\mathord{\text{ℓ}}\right)$ is available and $E$ is a field and an instance of $\mathord{\text{EmbeddedNumberField}}\left(E\right)$ is available and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available and $n$ is a finite type and an instance of $\mathord{\text{Nonempty}}\left(n\right)$ is available and an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available, $\mathord{\text{SphericalCompat}}\left(E, n, \mathord{\text{card}}\left(n\right), w\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{ℓ}}, E, n,\; \left[\mathord{\text{ThePrime}}\left(\mathord{\text{ℓ}}\right)\right],\; \left[\mathord{\text{PadicIso}}\left(\mathord{\text{ℓ}}\right)\right],\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{EmbeddedNumberField}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; \left[\mathord{\text{Nonempty}}\left(n\right)\right],\; \left[\mathord{\text{WeilData}}\left(E\right)\right],\; w, \\
\mathord{\text{SphericalCompat}}\left(E, n, \mathord{\text{card}}\left(n\right), w\right)
\end{gathered}
$$

**Lean declaration (line 16)**

```lean
lemma sphericalCompat_std {ℓ E n} [ThePrime ℓ] [PadicIso ℓ] [Field E] [EmbeddedNumberField E]
  [CMType E]
  [Fintype n] [Nonempty n] [WeilData E] w : SphericalCompat E n (card n) w
```

## Lean context

```lean
open NumberField Matrix Polynomial Filter Fintype Finset AlgHeckeChar AutChar Metric Classical Units
```
