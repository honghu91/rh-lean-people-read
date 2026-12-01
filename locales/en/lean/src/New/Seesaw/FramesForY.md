# Mathematical notes on `FramesForY.lean`

Source file `src/New/Seesaw/FramesForY.lean`

Declarations identified: 2.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: records of the data and parameters of this proof, names for its objects.
> 
> This file: Glued lattice is unimodular and real frames exist for the spaces Y_j.

## `isUnimodular_gradedLatticeBasis_gram`

**Lemma**

For any parameter $S$, $O$, parameter of type $S \mathbin{\text{→+*}} R$ $f$, parameter of type $\mathord{\text{Rˣ}}$ $a$, $\pi$, parameter $u$, assuming $S$ is a commutative ring and an instance of $\mathord{\text{StarRing}}\left(R\right)$ is available and $f\left(N\right)$ equals $\pi \cdot \mathord{\text{star}}\left(\uparrow \pi\right)$ (denoted by $\mathord{\text{hN}}$), $\mathord{\text{IsUnimodular}}\left(O, \mathord{\text{gradedLatticeBasis}}\left(e, a, \pi, u, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{gradedGram}}\left(e, \uparrow N\right).\mathord{\text{map}}\left(f\right) \cdot \mathord{\text{gradedLatticeBasis}}\left(e, a, \pi, u\right)\right)$ holds.

$$
\begin{gathered}
\forall\, S, O,\; \left[\mathord{\text{CommRing}}\left(S\right)\right],\; \left[\mathord{\text{StarRing}}\left(R\right)\right],\; f : S \mathbin{\text{→+*}} R,\; a, \pi : \mathord{\text{Rˣ}},\; u,\; \mathord{\text{hN}} : f\left(N\right) = \pi \cdot \mathord{\text{star}}\left(\uparrow \pi\right), \\
\mathord{\text{IsUnimodular}}\left(O, \mathord{\text{gradedLatticeBasis}}\left(e, a, \pi, u, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{gradedGram}}\left(e, \uparrow N\right).\mathord{\text{map}}\left(f\right) \cdot \mathord{\text{gradedLatticeBasis}}\left(e, a, \pi, u\right)\right)
\end{gathered}
$$

**Lean declaration (line 15)**

```lean
lemma isUnimodular_gradedLatticeBasis_gram {S O} [CommRing S] [StarRing R] {f : S →+* R} {a π :
  Rˣ} {u} (hN : f N = π * star ↑π) : IsUnimodular O
  ((gradedLatticeBasis e a π u)ᴴ * (gradedGram e ↑N).map f * gradedLatticeBasis e a π u)
```

## `exists_frame_gradedGram`

> Let N > 0 be an integer, φ: R → ℂ a ring homomorphism, ε signs with exactly ⌊(s+1)/2⌋ minus
> signs. Some complex matrix y has yᴴφ(J)y = diag(ε), J the Gram matrix `gradedGram` of X ⊕ point
> plus string, and yᴴy = 1 if N = 1.

**Lemma**

For any parameter of type $R \mathbin{\text{→+*}} \mathbb{C}$ $\varphi$, parameter $\varepsilon$, assuming $0$ is less than $N$ (denoted by $\mathord{\text{hN}}$) and $\mathord{\text{negCount}}\left(\varepsilon\right)$ equals $\frac{s + 1}{2}$ (denoted by $h$), There exists parameter $y$ such that $\mathord{\text{yᴴ}} \cdot \mathord{\text{gradedGram}}\left(e, \uparrow N\right).\mathord{\text{map}}\left(\varphi\right) \cdot y$ equals $\mathord{\text{signMatrix}}\left(\varepsilon\right)$ and (if $N$ equals $1$, then $\mathord{\text{yᴴ}} \cdot y$ equals $1$).

$$
\begin{gathered}
\forall\, \varphi : R \mathbin{\text{→+*}} \mathbb{C},\; \mathord{\text{hN}} : 0 < N,\; \varepsilon,\; h : \mathord{\text{negCount}}\left(\varepsilon\right) = \frac{s + 1}{2}, \\
\exists\, y,\quad \mathord{\text{yᴴ}} \cdot \mathord{\text{gradedGram}}\left(e, \uparrow N\right).\mathord{\text{map}}\left(\varphi\right) \cdot y = \mathord{\text{signMatrix}}\left(\varepsilon\right) \land \left(N = 1 \Longrightarrow \mathord{\text{yᴴ}} \cdot y = 1\right)
\end{gathered}
$$

**Lean declaration (line 29)**

```lean
lemma exists_frame_gradedGram (φ : R →+* ℂ) (hN : 0 < N) {ε} (h : negCount ε = (s + 1) / 2) :
    ∃ y, yᴴ * (gradedGram e ↑N).map φ * y = signMatrix ε ∧ (N = 1 → yᴴ * y = 1)
```

## Lean context

```lean
open Matrix Fintype

variable {R X ι} [Fintype X] [Fintype ι] {s N : ℕ} [CommRing R] (e : (X ⊕ Unit) ⊕ Fin s ≃ ι)

attribute [local simp] gradedGram Matrix.mul_apply diagonal gradedLatticeBasis signMatrix
  single_apply negCount

attribute [local simp ←] ext_iff submatrix_map
```
