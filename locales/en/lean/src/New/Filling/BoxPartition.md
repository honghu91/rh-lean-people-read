# Mathematical notes on `BoxPartition.lean`

Source file `src/New/Filling/BoxPartition.lean`

Declarations identified: 54.
Declarations shown in the original Lean: 9.

See the Lean context at the end for file-level parameters and notation.

> Agreeing characters force shared vectors up the flag. For a rational element under which the
> Poincaré series' unipotent character agrees with its conjugate, a vector shared by the standard
> frame and its image forces a normal form, and primes over g modulo which the frames meet divide a
> two-by-two determinant of pairings, which sorts the terms of the unfolded second moment. Sorting
> relevant double cosets by compatibility of unipotent characters is standard, also for Bessel
> subgroups. Related work: Friedberg, Poincaré series for GL(n), 1987; Y. Liu, Relative trace formulae
> toward Bessel and Fourier–Jacobi periods, 2014; Furusawa–Shalika, Central critical values of degree
> four L-functions for GSp(4), Mem. AMS 782, 2003.
> 
> Set-up for this proof: Incoherent and degenerate pairs are negligible. The second moment of the
> Poincaré series expands over pairs of rational elements congruent mod g. Discriminant gains, lattice
> counts and a weighted Schur test show that degenerate terms and pairs with different Levi parts are
> negligible, and that the rest shrink where frames meet mod g; this isolates the main term. Related
> work: Michel–Ramakrishnan–Yang, Bessel periods on U(2,1)×U(1,1), 2023; Kowalski–Saha–Tsimerman,
> Local spectral equidistribution for Siegel modular forms, 2012; Blomer, Density theorems for GL(n),
> 2023.
> 
> Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).
> 
> This file: Positive form on links, lifts to the lattice, dimension and isotropy of links. Primes
> where agreeing frames meet divide a determinant; integral Eichler lifts. Integral Eichler
> transformations give elements of the level-g unipotent group of a class. Covering lemmas for
> weighted sums; counting bounded integral vectors; index of a scaled lattice. Definitions of indices,
> discriminants, gauges and class representatives for the crude bounds. Boxed cutoffs for the
> arithmetic unipotent group and packing count of boxed frames.

## `liouville_gram`

> Liouville inequality for Gram determinants: let Q be totally positive definite, det(aᴴQb) ≠
> 0, v, v' invertible finite adelic. If x ≥ 0 and x ≤ [det(vᴴaᴴQbv')], then x² ≤ [det v]²·|N
> det(aᴴQa)|·|N det(bᴴQb)|·[det v']², N the norm to ℚ, [·] = `genIndex`.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 45)**

```lean
lemma liouville_gram [Fintype σ] [Fintype τ] [StablyUnram E] {Q : Matrix τ τ E} (hQ : ∀ w,
    (Q.map (Φ w)).PosDef) (a b : Matrix τ σ E) (v v' : GL σ (𝔸f E)) (h : (aᴴ * Q * b).det ≠ 0) {x}
    (hx : 0 ≤ x) (i : let δ := (vᴴ * (finAdeleMat (aᴴ * Q * b) * v'.1)).det; IsUnit δ → x ≤
    genIndex δ) : x ^ 2 ≤ genIndex v.1.det ^ 2 * (|↑(Algebra.norm ℚ (aᴴ * Q * a).det)| *
  |↑(Algebra.norm ℚ (bᴴ * Q * b).det)| * genIndex v'.1.det ^ 2) := by
  grw [i] <;> simp [*, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    abs_norm_eq_prod_norm_sq, mul_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  gcongr
  simpa [map_conjTranspose, RingHom.map_det, ← mul_pow, sq_le_sq] using
    norm_det_sq_le_of_posSemidef ((fromBlocks_toBlocks
    _).substr ((hQ _).posSemidef.conjTranspose_mul_mul_same ((a.fromCols b).map _)))
```

## `linkMetric`

> The matrix ½·diag(T,T) + N⁻¹·L*L on two copies of X₀⊕Ez, where L is `Filling.zFormPair` T and *
> is the conjugate transpose.

**Definition**

define $\mathord{\text{linkMetric}}$ as $\left(2^{-1} : E\right) \cdot \mathord{\text{S.ratMiddle}}\left(E\right).\mathord{\text{fromBlocks}}\left(0, 0, \mathord{\text{S.ratMiddle}}\left(E\right)\right) + \left(\mathord{\text{S.N}} : E\right)^{-1} \cdot \left(\mathord{\text{zFormPair}}\left(\mathord{\text{S.ratMiddle}}\left(E\right), \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{zFormPair}}\left(\mathord{\text{S.ratMiddle}}\left(E\right)\right)\right)$.

$$
\mathord{\text{linkMetric}} = \left(2^{-1} : E\right) \cdot \mathord{\text{S.ratMiddle}}\left(E\right).\mathord{\text{fromBlocks}}\left(0, 0, \mathord{\text{S.ratMiddle}}\left(E\right)\right) + \left(\mathord{\text{S.N}} : E\right)^{-1} \cdot \left(\mathord{\text{zFormPair}}\left(\mathord{\text{S.ratMiddle}}\left(E\right), \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{zFormPair}}\left(\mathord{\text{S.ratMiddle}}\left(E\right)\right)\right)
$$

**Lean declaration (line 59)**

```lean
def linkMetric := (2⁻¹ : E) • (S.ratMiddle E).fromBlocks 0 0 (S.ratMiddle E) + (S.N :
  E)⁻¹ • ((zFormPair (S.ratMiddle E))ᴴ * zFormPair (S.ratMiddle E))
```

## `linkDiscSq`

> The number |N det(v*Q₁v)|·[det e]², N the norm to ℚ and Q₁ = `Filling.linkMetric`: the squared
> discriminant of the lattice with adelic basis v e.

**Definition**

Given parameter of type $\mathord{\text{GL}}\left(\mathord{\text{τ'}}, \mathord{\text{𝔸f}}\left(E\right)\right)$ $e$, define $\mathord{\text{linkDiscSq}}\left(e\right)$ as $\left\lvert \uparrow \mathord{\text{Algebra.norm}}\left(\mathbb{Q}, \left(\mathord{\text{vᴴ}} \cdot \mathord{\text{S.linkMetric}} \cdot v\right).\mathord{\text{det}}\right) \right\rvert \cdot \mathord{\text{genIndex}}\left(\mathord{\text{e.1.det}}\right)^{2}$.

$$
\mathord{\text{linkDiscSq}}\left(e\right) = \left\lvert \uparrow \mathord{\text{Algebra.norm}}\left(\mathbb{Q}, \left(\mathord{\text{vᴴ}} \cdot \mathord{\text{S.linkMetric}} \cdot v\right).\mathord{\text{det}}\right) \right\rvert \cdot \mathord{\text{genIndex}}\left(\mathord{\text{e.1.det}}\right)^{2}
$$

**Lean declaration (line 64)**

```lean
def linkDiscSq (e : GL τ' (𝔸f E)) :=
  |↑(Algebra.norm ℚ (vᴴ * S.linkMetric * v).det)| * genIndex e.1.det ^ 2
```

## `framePair_last_eq_zFormPair_mul`

**Lemma**

For any parameter of type $\mathord{\text{T.G}}$ $k$, $\mathord{\text{framePair}}\left(k\right).\mathord{\text{submatrix}}\left(\mathord{\text{id}}, \mathord{\text{.map}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{𝔰.top}}, \mathord{\text{\_}} \mapsto \mathord{\text{𝔰.top}}\right), \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{T.splitGram}}$ equals $\mathord{\text{zFormPair}}\left(T\right) \cdot \mathord{\text{linkMatrix}}\left(k\right)$.

$$
\begin{gathered}
\forall\, k : \mathord{\text{T.G}}, \\
\mathord{\text{framePair}}\left(k\right).\mathord{\text{submatrix}}\left(\mathord{\text{id}}, \mathord{\text{.map}}\left(\mathord{\text{\_}} \mapsto \mathord{\text{𝔰.top}}, \mathord{\text{\_}} \mapsto \mathord{\text{𝔰.top}}\right), \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{T.splitGram}} = \mathord{\text{zFormPair}}\left(T\right) \cdot \mathord{\text{linkMatrix}}\left(k\right)
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma framePair_last_eq_zFormPair_mul (k : T.G) :
  ((framePair k).submatrix id (.map (fun _ ↦ 𝔰.top) fun _ ↦ 𝔰.top))ᴴ * T.splitGram = zFormPair T *
  linkMatrix k
```

## `classCoord_eq_fromBlocks`

**Lemma**

For any parameter of type $\mathord{\text{Filling}}\left(E, \mathord{\text{𝔰}}\right)$ $S$, parameter $c$, $\mathord{\text{S.classCoord}}\left(c\right)$ equals $\mathord{\text{fromBlocks}}\left(1, 0, 0, \mathord{\text{S.classCoordX₀}}\left(c\right).\mathord{\text{fromCols}}\left(\mathord{\text{fromRows}}\left(0, 1\right)\right).\mathord{\text{fromBlocks}}\left(0, 0, 1\right)\right)$.

$$
\begin{gathered}
\forall\, S : \mathord{\text{Filling}}\left(E, \mathord{\text{𝔰}}\right),\; c, \\
\mathord{\text{S.classCoord}}\left(c\right) = \mathord{\text{fromBlocks}}\left(1, 0, 0, \mathord{\text{S.classCoordX₀}}\left(c\right).\mathord{\text{fromCols}}\left(\mathord{\text{fromRows}}\left(0, 1\right)\right).\mathord{\text{fromBlocks}}\left(0, 0, 1\right)\right)
\end{gathered}
$$

**Lean declaration (line 76)**

```lean
lemma classCoord_eq_fromBlocks {S : Filling E 𝔰} c : S.classCoord c = fromBlocks 1 0 0
    (((S.classCoordX₀ c).fromCols (fromRows 0 1)).fromBlocks 0 0 1)
```

## `HasIntegralLifts`

> The columns of m are the images under `linkMatrix` γ of vectors of the lattice h_cΛ₀ that
> are adelic combinations of rational vectors orthogonal to X and γX.

**Definition of the proposition**

For any parameter of type $\mathord{\text{S.G}}\left(E\right)$ $\gamma$, parameter $m$, There exists parameter $\rho$ such that There exists parameter of type $\mathord{\text{Fintype}}\left(\rho\right)$ $\mathord{\text{\_}}$, parameter of type $\mathord{\text{Matrix}}\left(\mathord{\text{𝔰.BesselIndex}}, \rho, E\right)$ $t$, parameter of type $\mathord{\text{Matrix}}\left(\rho, \tau, \mathord{\text{𝔸f}}\left(E\right)\right)$ $w$ such that $\mathord{\text{isotropicFramePair}}\left(\gamma, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{S.ratGram}} \cdot t$ equals $0$ and ($\mathord{\text{IsIntMatrix}}\left(\mathord{\text{Ô}}\left(E\right), \mathord{\text{S.classCoord}}\left(c\right) \cdot \mathord{\text{finAdeleMat}}\left(t\right) \cdot w\right)$ holds and $\mathord{\text{finAdeleMat}}\left(\mathord{\text{linkMatrix}}\left(\gamma\right) \cdot t\right) \cdot w$ equals $m$).

$$
\begin{gathered}
\forall\, \gamma : \mathord{\text{S.G}}\left(E\right),\; m, \\
\exists\, \rho,\quad \exists\, \mathord{\text{\_}} : \mathord{\text{Fintype}}\left(\rho\right),\;t : \mathord{\text{Matrix}}\left(\mathord{\text{𝔰.BesselIndex}}, \rho, E\right),\;w : \mathord{\text{Matrix}}\left(\rho, \tau, \mathord{\text{𝔸f}}\left(E\right)\right),\quad \mathord{\text{isotropicFramePair}}\left(\gamma, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{S.ratGram}} \cdot t = 0 \land \mathord{\text{IsIntMatrix}}\left(\mathord{\text{Ô}}\left(E\right), \mathord{\text{S.classCoord}}\left(c\right) \cdot \mathord{\text{finAdeleMat}}\left(t\right) \cdot w\right) \land \mathord{\text{finAdeleMat}}\left(\mathord{\text{linkMatrix}}\left(\gamma\right) \cdot t\right) \cdot w = m
\end{gathered}
$$

**Lean declaration (line 86)**

```lean
def HasIntegralLifts (γ : S.G E) m := ∃ ρ, ∃ (_ : Fintype ρ) (t : Matrix 𝔰.BesselIndex ρ E) (w :
  Matrix ρ τ (𝔸f E)), (isotropicFramePair γ)ᴴ * S.ratGram * t = 0 ∧
  IsIntMatrix (Ô E) (S.classCoord c * finAdeleMat t * w) ∧ finAdeleMat (linkMatrix γ * t) * w = m
```

## `finrank_link`

**Lemma**

For any parameter of type $\mathord{\text{S.G}}\left(E\right)$ $\gamma$, $\mathord{\text{finrank}}\left(E, \mathord{\text{link}}\left(\gamma\right)\right)$ equals $\mathord{\text{𝔰.k}} + 1$.

$$
\begin{gathered}
\forall\, \gamma : \mathord{\text{S.G}}\left(E\right), \\
\mathord{\text{finrank}}\left(E, \mathord{\text{link}}\left(\gamma\right)\right) = \mathord{\text{𝔰.k}} + 1
\end{gathered}
$$

**Lean declaration (line 90)**

```lean
lemma finrank_link (γ : S.G E) : finrank E (link γ) = 𝔰.k + 1
```

## `gram_classCoordX₀`

**Lemma**

$\mathord{\text{S.classCoordX₀}}\left(c, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{S.latMiddle}}\left(\mathord{\text{𝔸f}}\left(E\right)\right) \cdot \mathord{\text{S.classCoordX₀}}\left(c\right)$ equals $1$.

$$
\mathord{\text{S.classCoordX₀}}\left(c, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{S.latMiddle}}\left(\mathord{\text{𝔸f}}\left(E\right)\right) \cdot \mathord{\text{S.classCoordX₀}}\left(c\right) = 1
$$

**Lean declaration (line 98)**

```lean
lemma gram_classCoordX₀ : (S.classCoordX₀ c)ᴴ * S.latMiddle (𝔸f E) * S.classCoordX₀ c = 1
```

## `classCoord_gram`

**Lemma**

$\left(\mathord{\text{S.classCoord}}\left(c\right) \cdot \mathord{\text{finAdeleMat}}\left(t\right)\right)\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{S.latMiddle}}\left(\mathord{\text{𝔸f}}\left(E\right)\right).\mathord{\text{splitGram}} \cdot \left(\mathord{\text{S.classCoord}}\left(c\right) \cdot \mathord{\text{finAdeleMat}}\left(t'\right)\right)$ equals $\mathord{\text{finAdeleMat}}\left(\mathord{\text{tᴴ}} \cdot \mathord{\text{S.ratGram}} \cdot t'\right)$.

$$
\left(\mathord{\text{S.classCoord}}\left(c\right) \cdot \mathord{\text{finAdeleMat}}\left(t\right)\right)\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{S.latMiddle}}\left(\mathord{\text{𝔸f}}\left(E\right)\right).\mathord{\text{splitGram}} \cdot \left(\mathord{\text{S.classCoord}}\left(c\right) \cdot \mathord{\text{finAdeleMat}}\left(t'\right)\right) = \mathord{\text{finAdeleMat}}\left(\mathord{\text{tᴴ}} \cdot \mathord{\text{S.ratGram}} \cdot t'\right)
$$

**Lean declaration (line 102)**

```lean
lemma classCoord_gram : (S.classCoord c * finAdeleMat t)ᴴ * (S.latMiddle (𝔸f E)).splitGram *
  (S.classCoord c * finAdeleMat t') = finAdeleMat (tᴴ * S.ratGram * t')
```

## `linkMetric_posDef`

**Lemma**

For any parameter $w$, $\mathord{\text{S.linkMetric.map}}\left(\Phi\left(w\right)\right).\mathord{\text{PosDef}}$ holds.

$$
\begin{gathered}
\forall\, w, \\
\mathord{\text{S.linkMetric.map}}\left(\Phi\left(w\right)\right).\mathord{\text{PosDef}}
\end{gathered}
$$

**Lean declaration (line 106)**

```lean
lemma linkMetric_posDef w : (S.linkMetric.map (Φ w)).PosDef
```

## `gram_linkForm_eq_zero_of_le_link`

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(\mathord{\text{\_}}, \sigma, E\right)$ $u$, assuming $\sigma$ is a finite type and $\tau$ is a finite type and $\mathord{\text{colSpan}}\left(v\right)$ is less than or equal to $\mathord{\text{link}}\left(\gamma\right)$ (denoted by $h$) and $\mathord{\text{colSpan}}\left(u\right)$ is less than or equal to $\mathord{\text{link}}\left(\gamma\right)$ (denoted by $h'$), $\mathord{\text{vᴴ}} \cdot \mathord{\text{S.linkForm}} \cdot u$ equals $0$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Fintype}}\left(\sigma\right)\right],\; \left[\mathord{\text{Fintype}}\left(\tau\right)\right],\; u : \mathord{\text{Matrix}}\left(\mathord{\text{\_}}, \sigma, E\right),\; h : \mathord{\text{colSpan}}\left(v\right) \le \mathord{\text{link}}\left(\gamma\right),\; h' : \mathord{\text{colSpan}}\left(u\right) \le \mathord{\text{link}}\left(\gamma\right), \\
\mathord{\text{vᴴ}} \cdot \mathord{\text{S.linkForm}} \cdot u = 0
\end{gathered}
$$

**Lean declaration (line 110)**

```lean
lemma gram_linkForm_eq_zero_of_le_link [Fintype σ] [Fintype τ]
    {u : Matrix _ σ E} (h : colSpan v ≤ link γ) (h' : colSpan u ≤
  link γ) : vᴴ * S.linkForm * u = 0
```

## `det_gram_linkMetric_ne_zero`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 115)**

```lean
lemma det_gram_linkMetric_ne_zero [Fintype τ] : HasLeftInv v → (vᴴ * S.linkMetric * v).det ≠ 0
  | ⟨_, h⟩ => by apply_fun Φ ofNonempty; simpa [RingHom.map_det, map_conjTranspose] using
    ((linkMetric_posDef _).conjTranspose_mul_mul_same
    (HasLeftInv.mulVec_injective ⟨_, by simpa using congr(Matrix.map $h (Φ _))⟩)).det_pos.ne'
```

## `card_eq_finrank_colSpan`

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(\sigma, \tau, E\right)$ $v$, parameter of type $\mathord{\text{HasLeftInv}}\left(v\right)$ $h$, assuming $\sigma$ is a finite type and $\tau$ is a finite type, $\mathord{\text{card}}\left(\tau\right)$ equals $\mathord{\text{finrank}}\left(E, \mathord{\text{colSpan}}\left(v\right)\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Fintype}}\left(\sigma\right)\right],\; \left[\mathord{\text{Fintype}}\left(\tau\right)\right],\; v : \mathord{\text{Matrix}}\left(\sigma, \tau, E\right),\; h : \mathord{\text{HasLeftInv}}\left(v\right), \\
\mathord{\text{card}}\left(\tau\right) = \mathord{\text{finrank}}\left(E, \mathord{\text{colSpan}}\left(v\right)\right)
\end{gathered}
$$

**Lean declaration (line 121)**

```lean
lemma card_eq_finrank_colSpan [Fintype σ] [Fintype τ]
    {v : Matrix σ τ E} (h : HasLeftInv v) : card τ =
  finrank E (colSpan v)
```

## `gram_linkMatrix_mul`

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(\mathord{\text{𝔰.BesselIndex}}, \sigma, E\right)$ $t$, parameter of type $\mathord{\text{Matrix}}\left(\mathord{\text{𝔰.BesselIndex}}, \tau, E\right)$ $t'$, parameter of type $E$ $a$, $c$, assuming $\mathord{\text{isotropicFramePair}}\left(\gamma, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{S.ratGram}} \cdot t$ equals $0$ (denoted by $h$) and $\mathord{\text{isotropicFramePair}}\left(\mathord{\text{γ'}}, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{S.ratGram}} \cdot t'$ equals $0$ (denoted by $h'$), $\left(\mathord{\text{linkMatrix}}\left(\gamma\right) \cdot t\right)\left(\mathord{\text{ᴴ}}\right) \cdot \left(a \cdot \mathord{\text{S.ratMiddle}}\left(E\right)\right).\mathord{\text{fromBlocks}}\left(0, 0, -c \cdot \mathord{\text{S.ratMiddle}}\left(E\right)\right) \cdot \left(\mathord{\text{linkMatrix}}\left(\mathord{\text{γ'}}\right) \cdot t'\right)$ equals $a \cdot \left(\mathord{\text{tᴴ}} \cdot \mathord{\text{S.ratGram}} \cdot t'\right) - c \cdot \left(\mathord{\text{tᴴ}} \cdot \mathord{\text{S.ratGram}} \cdot \left(\left(\gamma \cdot \mathord{\text{γ'}}^{-1}\right).1.1 \cdot t'\right)\right)$.

$$
\begin{gathered}
\forall\, t : \mathord{\text{Matrix}}\left(\mathord{\text{𝔰.BesselIndex}}, \sigma, E\right),\; t' : \mathord{\text{Matrix}}\left(\mathord{\text{𝔰.BesselIndex}}, \tau, E\right),\; h : \mathord{\text{isotropicFramePair}}\left(\gamma, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{S.ratGram}} \cdot t = 0,\; h' : \mathord{\text{isotropicFramePair}}\left(\mathord{\text{γ'}}, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{S.ratGram}} \cdot t' = 0,\; a, c : E, \\
\left(\mathord{\text{linkMatrix}}\left(\gamma\right) \cdot t\right)\left(\mathord{\text{ᴴ}}\right) \cdot \left(a \cdot \mathord{\text{S.ratMiddle}}\left(E\right)\right).\mathord{\text{fromBlocks}}\left(0, 0, -c \cdot \mathord{\text{S.ratMiddle}}\left(E\right)\right) \cdot \left(\mathord{\text{linkMatrix}}\left(\mathord{\text{γ'}}\right) \cdot t'\right) = a \cdot \left(\mathord{\text{tᴴ}} \cdot \mathord{\text{S.ratGram}} \cdot t'\right) - c \cdot \left(\mathord{\text{tᴴ}} \cdot \mathord{\text{S.ratGram}} \cdot \left(\left(\gamma \cdot \mathord{\text{γ'}}^{-1}\right).1.1 \cdot t'\right)\right)
\end{gathered}
$$

**Lean declaration (line 125)**

```lean
lemma gram_linkMatrix_mul {t : Matrix 𝔰.BesselIndex σ E} {t' : Matrix 𝔰.BesselIndex τ E} (h :
  (isotropicFramePair γ)ᴴ * S.ratGram * t = 0) (h' : (isotropicFramePair γ')ᴴ * S.ratGram * t' = 0)
  (a c : E) : (linkMatrix γ * t)ᴴ * (a • S.ratMiddle E).fromBlocks 0 0 (-c • S.ratMiddle E) *
  (linkMatrix γ' * t') =
  a • (tᴴ * S.ratGram * t') - c • (tᴴ * S.ratGram * ((γ * γ'⁻¹).1.1 * t'))
```

## `classCoord_mul_framePair`

**Lemma**

For any parameter $c$, $\mathord{\text{S.classCoord}}\left(c\right) \cdot \mathord{\text{finAdeleMat}}\left(\mathord{\text{framePair}}\left(\gamma\right)\right)$ equals $\mathord{\text{framePair}}\left(\mathord{\text{S.termPosition}}\left(c, c', \gamma\right)\right)$.

$$
\begin{gathered}
\forall\, c, \\
\mathord{\text{S.classCoord}}\left(c\right) \cdot \mathord{\text{finAdeleMat}}\left(\mathord{\text{framePair}}\left(\gamma\right)\right) = \mathord{\text{framePair}}\left(\mathord{\text{S.termPosition}}\left(c, c', \gamma\right)\right)
\end{gathered}
$$

**Lean declaration (line 136)**

```lean
lemma classCoord_mul_framePair {c} : S.classCoord c * finAdeleMat (framePair γ) =
  framePair (S.termPosition c c' γ)
```

## `classCoord_mul_isotropicFramePair`

**Lemma**

$\mathord{\text{S.classCoord}}\left(c\right) \cdot \mathord{\text{finAdeleMat}}\left(\mathord{\text{isotropicFramePair}}\left(\gamma\right)\right)$ equals $\mathord{\text{isotropicFramePair}}\left(\mathord{\text{S.termPosition}}\left(c, c', \gamma\right)\right)$.

$$
\mathord{\text{S.classCoord}}\left(c\right) \cdot \mathord{\text{finAdeleMat}}\left(\mathord{\text{isotropicFramePair}}\left(\gamma\right)\right) = \mathord{\text{isotropicFramePair}}\left(\mathord{\text{S.termPosition}}\left(c, c', \gamma\right)\right)
$$

**Lean declaration (line 142)**

```lean
lemma classCoord_mul_isotropicFramePair : S.classCoord c * finAdeleMat (isotropicFramePair γ) =
  isotropicFramePair (S.termPosition c c' γ)
```

## `isIntMatrix_framePair`

**Lemma**

For any parameter of type $\mathord{\text{T.G}}$ $k$, parameter $O$, if $\mathord{\text{IsIntMatrix}}\left(O, \mathord{\text{k.1.1}}\right)$ holds, then $\mathord{\text{IsIntMatrix}}\left(O, \mathord{\text{framePair}}\left(k\right)\right)$ holds.

$$
\begin{gathered}
\forall\, k : \mathord{\text{T.G}},\; O, \\
\mathord{\text{IsIntMatrix}}\left(O, \mathord{\text{k.1.1}}\right)\;\Longrightarrow \\
\mathord{\text{IsIntMatrix}}\left(O, \mathord{\text{framePair}}\left(k\right)\right)
\end{gathered}
$$

**Lean declaration (line 145)**

```lean
lemma isIntMatrix_framePair {k : T.G} {O} : IsIntMatrix O k.1.1 → IsIntMatrix O (framePair k)
```

## `le_genIndex_det_of_fixesNormAtLeast`

> Let k ∈ K have an agreeing reduction s with `Filling.FixesNormAtLeast` s x (x is a number), and
> let two
> integral forms vanish on X and kX. If the determinant δ of their pairings with z and kz is an idele,
> then x ≤ [δ] = `genIndex` δ.
> 
> Here X is spanned by e₁, …, e_ϱ.
> 
> Agreeing characters force shared vectors up the flag.

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 158)**

```lean
lemma le_genIndex_det_of_fixesNormAtLeast [StablyUnram E] {k x} (s :
  S'.Agrees (S'.reduction k)) {t : Matrix 𝔰.BesselIndex τ' _} {P} (ht : IsIntMatrix (Ô E) t)
  (i : (framePair k.1)ᴴ * t = P) (z : P.submatrix (.map castSucc castSucc) id = 0) (ρ :
  τ' ≃ Unit ⊕ Unit) : let g := .map (fun _ ↦ 𝔰.top) (fun _ ↦ 𝔰.top) ∘ ρ
  IsUnit (P.submatrix g id).det → S'.FixesNormAtLeast (S'.reduction k) x → x ≤
    genIndex (P.submatrix g id).det := by
  intro g u ⟨A, F, G⟩; choose l H using S'.exists_reduceAboveG_eq
  let Q := @of _ _ (Ô E) (⟨_, ht.isInt_conjTranspose · ·⟩) * (frameImage 1).fromCols
    (frameImage (intGL.map (.id _) ⟨_, k.2⟩).1)
  obtain rfl : (Q.map (↑))ᴴ = P := by aesop (add simp [mul_apply, star_mul])
  have p := genIndex_pos u.unit; simp [← ext_iff, ← conjTranspose_submatrix] at z u p ⊢
  erw [submatrix_map, ← (Ô E).subtype.map_det,
    genIndex_eq_card isOpen_Ô isCompact_Ô (by simp) u] at *
  refine mod_cast ((F.trans_eq (by simp [Nat.card_pi, card_resField_eq_levelPrime,
    ← A.prod_attach])).trans (Nat.card_congr ((RingHom.pi fun w : A ↦ S'.reduceAboveG
    w.1).quotientKerEquivOfSurjective fun t ↦ ⟨l fun w ↦ dite _ (t ⟨w, ·⟩) fun _ ↦ 0, by
    ext; simp [H]⟩).1).ge).trans (@index_antitone _ _ _ _ ((Ideal.span_singleton_le_iff_mem _).2
    (funext fun ⟨⟨p, b⟩, h⟩ ↦ ((S'.reduceAboveG _).map_det _).trans (by_contra fun n ↦ (G _ h).elim
    fun x h ↦ x.2 (funext ((wellFounded_gt.fix fun a ih x y h ↦ ?_ : ∀ a x y, frameImage 1 *ᵥ x =
    frameImage (intGL.map (S'.reduceAboveG _) ⟨_, k.2⟩).1 *ᵥ y → x a = 0) · _ x (by simpa [←
    intGL_map_reduceAboveG, mul_inclMatrix, Units.smul_def] using! h.symm)))))) ⟨mod_cast p.ne'⟩)
  replace n := by simpa [g, funext_iff, reindex_equiv ρ.symm] using eq_zero_of_mulVec_eq_zero (v :=
    (x ⊕ᵥ -y) ∘ g) n (by simpa [funext_iff, mulVec_eq_sum, sum_univ_castSucc, reindex_equiv ρ.symm,
    g, z] using (by simp [Q, ← mulVec_mulVec, ← submatrix_map, mulVec_neg, add_neg_eq_zero, h]; rfl
    : Q.map (S'.reduceAboveG _) *ᵥ (x ⊕ᵥ -y) = 0))
  cases' a using lastCases with a; simp [n]
  let o t := l (Pi.single (p, b) t) - l 0
  have G q t : S'.reduceAboveG (q, b) (star (o t)) = 0 := by cases b <;> simp_all [o, reduceAboveG]
  refine (exists_mulVec_eq_of_annihilator _ _ (.Iio a.succ) (.Iio 𝔰.top) (cons 0 (init x))
    (cons 0 (init y)) fun m c c' ↦ ?_
    ).elim fun x ⟨_, h, e, _⟩ ↦ (e a.succ (by simp) ▸ ih _ (by simp) _ _ h :)
  let A M x := o ∘ (m ᵥ* frameImage M) ⬝ᵥ cons 0 (init (o ∘ x))
  have' := (S'.inv_gIdele_smul_mem_iff (A 1 x - A _ y)).1
    ((S'.forall_selfDualChar_mul_eq_one_iff _).1 fun r ↦ _) (p, b)
  simpa [A, dotProduct, sum_univ_succ, init, o, H] using this
  -- the Eichler map over Ô of a multiple of a vector of the flag and a form
  have V a x M (hx : ∀ b ≥ a, x b = 0) (c : ∀ b < a, (m ᵥ* frameImage M) b = 0) : ∃ u :
    S'.latStabilizer, u.1 ∈ besselU ∧ simpleRootSum u.1 = r * A M x ∧
    ∀ q, let f := S'.reduceAboveG (q, b); (intGL.map f ⟨u, u.2⟩).1 =
      1 + f r • vecMulVec (frameImage 1 *ᵥ f ∘ o ∘ x) (f ∘ o ∘ (m ᵥ* M)) := by
    obtain ⟨⟨v, Z⟩, _, _, τ, i, _, _, e⟩ :=
      exists_star_vecMul_eq (S'.latMiddle _).splitGram (o ∘ (m ᵥ* M)), exists_skew_unit (A := 𝔸f E)
    have : TraceOne (Ô E) := ⟨⟨τ, i⟩, Subtype.ext e⟩
    have ⟨u, n, w, e⟩ :=
      exists_mem_besselU_eq_eichlerMap a (o ∘ x) r Z (by simp [o, hx · ·]) (by simp_all [o, vecMul])
    use ⟨U.map _ (by simp) (map_splitGram_latMiddle _) u, _, rfl⟩, n.map_mem_unitriangularOn
      _, by simpa [simpleRootSum] using! congr($w.1), fun _ ↦ congr(Matrix.map $e _).trans
      (by simp [eichlerMap, *, vecMulVec_apply, apply_ite, entrywise, vecMul])
  obtain ⟨⟨u, hu, w, e⟩, u', hu', _⟩ := V _ x 1 (ih · · x y h) c, V _ y _ (by simp [n]) c'
  have := s _ _ hu hu' ?_; simpa [unipotentChar, *, Units.smul_def, mul_sub, mul_left_comm r.1,
    AddChar.map_sub_eq_div, (S'.selfDualChar.val_isUnit _).div_eq_one_iff_eq]
  funext j v; apply (S'.idOrInvAdjoint b).injective; obtain rfl | _ := eq_or_ne ⟨j,
    v⟩ p <;> simp [add_mul, o, *, ← intGL_map_reduceAboveG, Units.ext_iff, comp_def, mul_add,
    vecMulVec_mul, mul_vecMulVec, ← Pi.zero_def]
  erw [mul_inclMatrix]
```

## `exists_mem_classUnip`

> Let x have columns e_{p(b)}, let u have columns in h_cΛ₀ orthogonal to all e_a with a ≤ max
> p, and s be integral skew-hermitian. Then 1 + g(x u*J − (u + x(τ u*Ju − s)) x*J) lies in
> 𝖴_c(g) for some τ ∈ E, and fixes the frame if u is orthogonal to it.

**Lemma**

For any parameter $c$, parameter $m$, parameter of type $m \to \mathord{\text{\_}}$ $p$, parameter of type $\mathord{\text{Matrix}}\left(\mathord{\text{𝔰.BesselIndex}}, m, E\right)$ $u$, parameter $s$, parameter $x$, parameter of type $\mathord{\text{IsIntMatrix}}\left(\mathord{\text{Ô}}\left(E\right), \mathord{\text{S.classCoord}}\left(c\right) \cdot \mathord{\text{finAdeleMat}}\left(u\right)\right)$ $\mathord{\text{hu}}$, parameter of type $\mathord{\text{IsIntMatrix}}\left(\mathord{\text{Ô}}\left(E\right), \mathord{\text{finAdeleMat}}\left(s\right)\right)$ $\mathord{\text{hs}}$, assuming $m$ is a finite type and For any parameter $a$, $b$, $b'$, if $a$ is less than or equal to $p\left(b'\right)$, then $u\left(\mathord{\text{eStar}}\left(a\right), b\right)$ equals $0$ (denoted by $\mathord{\text{h₀}}$) and $\mathord{\text{sᴴ}}$ equals $-s$ (denoted by $h$) and $\mathord{\text{inclMatrix}}\left(E, \left(\left(\mathord{\text{.inl}} \mathbin{<\!|} p\left(\mathord{\cdot}\right) : \mathord{\text{\_}} \to \mathord{\text{𝔰.BesselIndex}}\right)\right)\right)$ equals $x$ (denoted by $e$), There exists parameter $\gamma$ such that $\gamma$ belongs to $\mathord{\text{S.classUnip}}\left(c\right)$ and ((if (For any parameter $b$, $a$, $\left(\mathord{\text{uᴴ}} \cdot \mathord{\text{S.ratGram}}\right)\left(b, \mathord{\text{𝔰.besselFrame}}\left(a\right)\right)$ equals $0$), then $\gamma$ belongs to $\mathord{\text{S.classUnip₀}}\left(c\right)$) and (There exists parameter of type $E$ $\tau$ such that $\mathord{\text{γ.1.1}}$ equals $1 + \left(\mathord{\text{S.g}} : E\right) \cdot \left(x \cdot \left(\mathord{\text{uᴴ}} \cdot \mathord{\text{S.ratGram}}\right) - \left(u + x \cdot \left(\tau \cdot \left(\mathord{\text{uᴴ}} \cdot \mathord{\text{S.ratGram}} \cdot u\right) - s\right)\right) \cdot \left(\mathord{\text{xᴴ}} \cdot \mathord{\text{S.ratGram}}\right)\right)$)).

$$
\begin{gathered}
\forall\, c,\; m,\; \left[\mathord{\text{Fintype}}\left(m\right)\right],\; p : m \to \mathord{\text{\_}},\; u : \mathord{\text{Matrix}}\left(\mathord{\text{𝔰.BesselIndex}}, m, E\right),\; s,\; x,\; \mathord{\text{h₀}} : \forall\, a, b, b',\quad a \le p\left(b'\right) \Longrightarrow u\left(\mathord{\text{eStar}}\left(a\right), b\right) = 0,\; h : \mathord{\text{sᴴ}} = -s,\; \mathord{\text{hu}} : \mathord{\text{IsIntMatrix}}\left(\mathord{\text{Ô}}\left(E\right), \mathord{\text{S.classCoord}}\left(c\right) \cdot \mathord{\text{finAdeleMat}}\left(u\right)\right),\; \mathord{\text{hs}} : \mathord{\text{IsIntMatrix}}\left(\mathord{\text{Ô}}\left(E\right), \mathord{\text{finAdeleMat}}\left(s\right)\right),\; e : \mathord{\text{inclMatrix}}\left(E, \left(\left(\mathord{\text{.inl}} \mathbin{<\!|} p\left(\mathord{\cdot}\right) : \mathord{\text{\_}} \to \mathord{\text{𝔰.BesselIndex}}\right)\right)\right) = x, \\
\exists\, \gamma,\quad \gamma \in \mathord{\text{S.classUnip}}\left(c\right) \land \left(\left(\forall\, b, a,\quad \left(\mathord{\text{uᴴ}} \cdot \mathord{\text{S.ratGram}}\right)\left(b, \mathord{\text{𝔰.besselFrame}}\left(a\right)\right) = 0\right) \Longrightarrow \gamma \in \mathord{\text{S.classUnip₀}}\left(c\right)\right) \land \left(\exists\, \tau : E,\quad \mathord{\text{γ.1.1}} = 1 + \left(\mathord{\text{S.g}} : E\right) \cdot \left(x \cdot \left(\mathord{\text{uᴴ}} \cdot \mathord{\text{S.ratGram}}\right) - \left(u + x \cdot \left(\tau \cdot \left(\mathord{\text{uᴴ}} \cdot \mathord{\text{S.ratGram}} \cdot u\right) - s\right)\right) \cdot \left(\mathord{\text{xᴴ}} \cdot \mathord{\text{S.ratGram}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 227)**

```lean
lemma exists_mem_classUnip c {m} [Fintype m] (p : m → _) (u : Matrix 𝔰.BesselIndex m E) s {x}
    (h₀ : ∀ a b b', a ≤ p b' → u (eStar a) b = 0) (h : sᴴ = -s) (hu :
  IsIntMatrix (Ô E) (S.classCoord c * finAdeleMat u)) (hs : IsIntMatrix (Ô E) (finAdeleMat s)) (e :
  inclMatrix E (.inl <| p · : _ → 𝔰.BesselIndex) = x) : ∃ γ ∈ S.classUnip c, ((∀ b a,
  (uᴴ * S.ratGram) b (𝔰.besselFrame a) = 0) → γ ∈ S.classUnip₀ c) ∧ ∃ τ : E, γ.1.1 = 1 + (S.g :
  E) • (x * (uᴴ * S.ratGram) - (u + x * (τ • (uᴴ * S.ratGram * u) - s)) * (xᴴ * S.ratGram))
```

## `exists_eichler_classUnip`

**Lemma**

For any parameter $c$, $a$, parameter $l$, parameter of type $\mathord{\text{skewAdjoint}}\left(\mathord{\text{𝓞}}\left(E\right)\right)$ $s$, assuming For any parameter $j$, if it is not the case that $\mathord{\text{IsFreeEntry}}\left(\left(a, j\right)\right)$ holds, then $l\left(j\right)$ equals $0$ (denoted by $h$) and $\mathord{\text{algebraMap}}\,\ldots \circ l\left(\mathord{\text{ᵥ}}\right) \cdot \mathord{\text{classBasis}}\left(c\right).1$ belongs to $\mathord{\text{intVectors}}\left(\mathord{\text{Ô}}\left(E\right), \mathord{\text{\_}}\right)$ (denoted by $k$), There exists parameter of type $\mathord{\text{S.classUnip}}\left(c\right)$ $\gamma$ such that For any parameter $b$, $j$, if ($j$ does not equal $\mathord{\text{eStar}}\left(a\right)$ or $l$ equals $0$), then $\mathord{\text{γ.1.1}}\left(\mathord{\text{.inl}}\left(b\right), j\right)$ equals $\mathord{\text{ite}}\left(\mathord{\text{.inl}}\left(b\right) = j, 1, 0\right) + \mathord{\text{S.g}} \cdot \mathord{\text{ite}}\left(b = a, l\left(j\right) + \mathord{\text{ite}}\left(j = \mathord{\text{eStar}}\left(a\right), \mathord{\text{s.1.val}}, 0\right), 0\right)$.

$$
\begin{gathered}
\forall\, c, a,\; l,\; h : \forall\, j,\quad \neg \mathord{\text{IsFreeEntry}}\left(\left(a, j\right)\right) \Longrightarrow l\left(j\right) = 0,\; k : \mathord{\text{algebraMap}}\,\ldots \circ l\left(\mathord{\text{ᵥ}}\right) \cdot \mathord{\text{classBasis}}\left(c\right).1 \in \mathord{\text{intVectors}}\left(\mathord{\text{Ô}}\left(E\right), \mathord{\text{\_}}\right),\; s : \mathord{\text{skewAdjoint}}\left(\mathord{\text{𝓞}}\left(E\right)\right), \\
\exists\, \gamma : \mathord{\text{S.classUnip}}\left(c\right),\quad \forall\, b, j,\quad j \ne \mathord{\text{eStar}}\left(a\right) \lor l = 0 \Longrightarrow \mathord{\text{γ.1.1}}\left(\mathord{\text{.inl}}\left(b\right), j\right) = \mathord{\text{ite}}\left(\mathord{\text{.inl}}\left(b\right) = j, 1, 0\right) + \mathord{\text{S.g}} \cdot \mathord{\text{ite}}\left(b = a, l\left(j\right) + \mathord{\text{ite}}\left(j = \mathord{\text{eStar}}\left(a\right), \mathord{\text{s.1.val}}, 0\right), 0\right)
\end{gathered}
$$

**Lean declaration (line 252)**

```lean
lemma exists_eichler_classUnip c a {l} (h : ∀ j, ¬IsFreeEntry (a, j) → l j = 0) (k :
  algebraMap .. ∘ l ᵥ* (classBasis c).1 ∈ intVectors (Ô E) _) (s : skewAdjoint (𝓞 E)) : ∃ γ :
  S.classUnip c, ∀ b j, j ≠ eStar a ∨ l = 0 → γ.1.1 (.inl
  b) j = ite (.inl b = j) 1 0 + S.g * ite (b = a) (l j + ite (j = eStar a) s.1.val 0) 0
```

## `tsum_le_of_encard_range_le`

> Colour A with at most N colours so that elements of one colour are R-related. If every
> nonempty subset of A of pairwise R-related elements has total weight at most x, then A has
> total weight at most Nx.

This declaration is shown in the original Lean. Unsupported symbol ∞.

**Lean declaration (line 270)**

```lean
lemma tsum_le_of_encard_range_le {β} {A : Set α} {R : α → α → Prop} {N x : ℝ≥0∞} {w : α → ℝ≥0∞} (φ :
  A → β) (h : encard (range φ) ≤ N) (r : ∀ a b, φ a = φ b → R a b) (H : ∀ᵉ (B ⊆ A) (_ ∈ B),
  (∀ a ∈ B, ∀ b ∈ B, R a b) → ∑' a : B, w a ≤ x) : ∑' a : A, w a ≤ N * x := by
  grw [← tsum_fiberwise _ (rangeFactorization φ), ← h, ← tsum_set_const, ENNReal.tsum_le_tsum]
  rintro ⟨_, b, ⟨⟩⟩; grw [← tsum_image, H _ _ b] <;> grind [rangeFactorization, InjOn]
```

## `tsum_le_of_colouring`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 276)**

```lean
lemma tsum_le_of_colouring {β} [AddCommGroup β] (f : α → ι → β) {K K'} (k : relIndex K K' ≠ 0) (h :
  ∀ᵉ (a ∈ A) (i), f a i ∈ K') (w : α → ℝ≥0∞) x : (∀ᵉ (B ⊆ A) (_ ∈ B), (∀ᵉ (a ∈ B) (b ∈ B) (i), f a
  i - f b i ∈ K) → ∑' a : B, w a ≤ x) → ∑' a : A, w a ≤ .ofReal (K.relIndex K' ^ card ι) * x := by
  have := fintypeOfIndexNeZero k
  apply tsum_le_of_encard_range_le (QuotientAddGroup.mk' (K.addSubgroupOf _) ⟨_, h _ ·.2 ·⟩); grw
    [encard_le_card]
  repeat simp [relIndex, index, funext_iff, QuotientAddGroup.eq_iff_sub_mem, mem_addSubgroupOf]
```

## `encard_integral_le`

> If f maps A injectively to vectors in E^ι whose entries are algebraic integers of absolute
> value at most r at every infinite place, then A has at most (1 + 2r)^(2|ι|m) elements, m the
> number of infinite places.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 287)**

```lean
lemma encard_integral_le [PlaceEmbedding E'] {r} (f : α → ι → E') (o : 0 ≤ r)
    (h : ∀ᵉ (a ∈ A) (i), IsIntegral ℤ (f a i) ∧ ∀ v, ‖Φ v (f a i)‖ ≤ r) (j : InjOn f A) :
    A.encard ≤ ENNReal.ofReal ((1 + 2 * r) ^ (card ι * numInfPlaces E' * 2)) := by
  grw [encard_le_of_separated (f := fun x (i, v) ↦ Φ v (f x i)) _root_.one_pos o fun _ a _ b ↦ by
    simpa [← not_lt, pi_norm_lt_iff] using (j a b ∘ funext ∘ forall_imp fun _ ↦ eq_of_sub_eq_zero ∘
      eq_zero_of_norm_Φ (by grind [IsIntegral.sub])).mt] <;> simp_all [pi_norm_le_iff_of_nonneg]
```

## `submoduleIndex_smul_intVectors`

**Lemma**

assuming $\uparrow c$ belongs to $\mathord{\text{Ô}}\left(E'\right)$ (denoted by $\mathord{\text{hc}}$), $\mathord{\text{submoduleIndex}}\left(c \cdot \mathord{\text{intVectors}}\left(\mathord{\text{Ô}}\left(E'\right), \iota\right), \mathord{\text{intVectors}}\,\ldots\right)$ equals $\mathord{\text{genIndex}}\left(\mathord{\text{c.1}}\right)^{\mathord{\text{card}}\left(\iota\right)}$.

$$
\begin{gathered}
\forall\, \mathord{\text{hc}} : \uparrow c \in \mathord{\text{Ô}}\left(E'\right), \\
\mathord{\text{submoduleIndex}}\left(c \cdot \mathord{\text{intVectors}}\left(\mathord{\text{Ô}}\left(E'\right), \iota\right), \mathord{\text{intVectors}}\,\ldots\right) = \mathord{\text{genIndex}}\left(\mathord{\text{c.1}}\right)^{\mathord{\text{card}}\left(\iota\right)}
\end{gathered}
$$

**Lean declaration (line 296)**

```lean
lemma submoduleIndex_smul_intVectors (hc : ↑c ∈ Ô E') : submoduleIndex (c • intVectors (Ô E') ι)
  (intVectors ..) = genIndex c.1 ^ card ι
```

## `submoduleIndex_smul_ne_zero`

**Lemma**

assuming $\uparrow c$ belongs to $\mathord{\text{Ô}}\left(E'\right)$ (denoted by $\mathord{\text{hc}}$), $\mathord{\text{submoduleIndex}}\left(c \cdot \mathord{\text{intVectors}}\left(\mathord{\text{Ô}}\left(E'\right), \iota\right), \mathord{\text{intVectors}}\,\ldots\right)$ does not equal $0$.

$$
\begin{gathered}
\forall\, \mathord{\text{hc}} : \uparrow c \in \mathord{\text{Ô}}\left(E'\right), \\
\mathord{\text{submoduleIndex}}\left(c \cdot \mathord{\text{intVectors}}\left(\mathord{\text{Ô}}\left(E'\right), \iota\right), \mathord{\text{intVectors}}\,\ldots\right) \ne 0
\end{gathered}
$$

**Lean declaration (line 300)**

```lean
lemma submoduleIndex_smul_ne_zero (hc : ↑c ∈ Ô E') :
  submoduleIndex (c • intVectors (Ô E') ι) (intVectors ..) ≠ 0
```

## `IndexBelow`

> The set of indices a in {0,…,ϱ−1} with a < j.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 305)**

```lean
abbrev IndexBelow := {a : Fin 𝔰.ϱ // a.1 < j}
```

## `xRows`

> The submatrix of the first ϱ rows of Z, with all columns; for Z = Z(γ), the products of γf
> with the basis of X.

**Abbreviation**

Given parameter of type $\mathord{\text{Shape}}$ $\mathord{\text{𝔰}}$, type $R$, parameter of type $\mathord{\text{Matrix}}\left(\mathord{\text{\_}}, \mathord{\text{Fin}}\left(\mathord{\text{𝔰.ϱ}} + 1\right), R\right)$ $Z$, define $\mathord{\text{xRows}}\left(\mathord{\text{𝔰}}, R, Z\right)$ as $\mathord{\text{Z.submatrix}}\left(\mathord{@}\mathord{\text{castSucc}}\left(\mathord{\text{𝔰.ϱ}}\right), \mathord{\text{id}}\right)$.

$$
\mathord{\text{xRows}}\left(\mathord{\text{𝔰}}, R, Z\right) = \mathord{\text{Z.submatrix}}\left(\mathord{@}\mathord{\text{castSucc}}\left(\mathord{\text{𝔰.ϱ}}\right), \mathord{\text{id}}\right)
$$

**Lean declaration (line 313)**

```lean
abbrev xRows {𝔰 : Shape} {R : Type*} (Z : Matrix _ (Fin (𝔰.ϱ + 1)) R) :=
  Z.submatrix (@castSucc 𝔰.ϱ) id
```

## `paddedLeading`

> The square matrix whose rows a < j are those of Z and whose other rows are those of the
> identity matrix.

**Definition**

define $\mathord{\text{paddedLeading}}$ as $\mathord{\text{of}}\left(a, b \mapsto \mathord{\text{ite}}\left(\mathord{\text{a.1}} < \uparrow j, Z\left(a, b\right), \mathord{\text{ite}}\left(a = b, 1, 0\right)\right)\right)$.

$$
\mathord{\text{paddedLeading}} = \mathord{\text{of}}\left(a, b \mapsto \mathord{\text{ite}}\left(\mathord{\text{a.1}} < \uparrow j, Z\left(a, b\right), \mathord{\text{ite}}\left(a = b, 1, 0\right)\right)\right)
$$

**Lean declaration (line 318)**

```lean
def paddedLeading := of fun a b ↦ ite (a.1 < ↑j) (Z a b) (ite (a = b) 1 0)
```

## `det_paddedLeading`

**Lemma**

For any parameter $j$, $Z$, $\mathord{@}\mathord{\text{paddedLeading}}\left(\mathord{\text{𝔰}}, R, j, Z, \mathord{\text{\_}}\right).\mathord{\text{det}}$ equals $\mathord{\text{leadingMinor}}\left(Z, j\right)$.

$$
\begin{gathered}
\forall\, j, Z, \\
\mathord{@}\mathord{\text{paddedLeading}}\left(\mathord{\text{𝔰}}, R, j, Z, \mathord{\text{\_}}\right).\mathord{\text{det}} = \mathord{\text{leadingMinor}}\left(Z, j\right)
\end{gathered}
$$

**Lean declaration (line 320)**

```lean
@[simp] lemma det_paddedLeading {j Z} : (@paddedLeading 𝔰 R j Z _).det = leadingMinor Z j
```

## `frameMiddle`

> For a matrix γ on V, the submatrix of rows in the X₀⊕Ez block and columns at the frame
> indices: the middle coordinates of γf.

**Abbreviation**

Given parameter $\gamma$, define $\mathord{\text{frameMiddle}}\left(\gamma\right)$ as $\mathord{@}\mathord{\text{frameImage}}\left(R, \mathord{\text{𝔰}}, \gamma\right).\mathord{\text{toRows₂.toRows₁}}$.

$$
\mathord{\text{frameMiddle}}\left(\gamma\right) = \mathord{@}\mathord{\text{frameImage}}\left(R, \mathord{\text{𝔰}}, \gamma\right).\mathord{\text{toRows₂.toRows₁}}
$$

**Lean declaration (line 327)**

```lean
abbrev frameMiddle γ := (@frameImage R 𝔰 γ).toRows₂.toRows₁
```

## `latticeDisc`

> For a class c, the function sending a subspace V of X₀ to the discriminant
> `Filling.sublatticeDisc` of L_c ∩ V, L_c the part in X₀ of the lattice of c.

**Definition**

define $\mathord{\text{latticeDisc}}$ as $\mathord{\text{sublatticeDisc}}\left(\mathord{\text{S.gram\_classCoordX₀}}\left(c\right)\right)$.

$$
\mathord{\text{latticeDisc}} = \mathord{\text{sublatticeDisc}}\left(\mathord{\text{S.gram\_classCoordX₀}}\left(c\right)\right)
$$

**Lean declaration (line 331)**

```lean
def latticeDisc := sublatticeDisc (S.gram_classCoordX₀ c)
```

## `frameValueIndex`

> The index [M : M ∩ aM'] (0 if infinite): M consists of the (h(kf_l, y))_l for integral y in
> h_c⁻¹(V ⊗ 𝔸_f), V ⊂ X₀; M' is spanned by the (h(kf_l, e_i))_l.

**Definition**

Given parameter of type $\mathord{\text{𝔸f}}\left(E, \mathord{\text{ˣ}}\right)$ $a$, parameter $V$, define $\mathord{\text{frameValueIndex}}\left(a, V\right)$ as $\mathord{\text{submoduleIndex}}\left(a \cdot \mathord{\text{colLattice}}\left(\mathord{\text{\_}}, \mathord{\text{xRows}}\left(\mathord{\text{S.latMiddle}}\left(\mathord{\text{\_}}\right).\mathord{\text{frameGram}}\left(k\right)\right), \mathord{\text{ᴴ}}\right), \mathord{\text{colLattice}}\left(\mathord{\text{Ô}}\left(E\right), \mathord{\text{frameMiddle}}\left(\mathord{\text{k.1.1}}, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{S.latMiddle}}\left(\mathord{\text{𝔸f}}\left(E\right)\right) \cdot \left(\mathord{\text{S.classCoordX₀}}\left(c\right) \cdot \mathord{\text{sublatticeBasis}}\left(\mathord{\text{gram\_classCoordX₀}}\left(c\right), V\right).1\right)\right)\right)$.

$$
\mathord{\text{frameValueIndex}}\left(a, V\right) = \mathord{\text{submoduleIndex}}\left(a \cdot \mathord{\text{colLattice}}\left(\mathord{\text{\_}}, \mathord{\text{xRows}}\left(\mathord{\text{S.latMiddle}}\left(\mathord{\text{\_}}\right).\mathord{\text{frameGram}}\left(k\right)\right), \mathord{\text{ᴴ}}\right), \mathord{\text{colLattice}}\left(\mathord{\text{Ô}}\left(E\right), \mathord{\text{frameMiddle}}\left(\mathord{\text{k.1.1}}, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{S.latMiddle}}\left(\mathord{\text{𝔸f}}\left(E\right)\right) \cdot \left(\mathord{\text{S.classCoordX₀}}\left(c\right) \cdot \mathord{\text{sublatticeBasis}}\left(\mathord{\text{gram\_classCoordX₀}}\left(c\right), V\right).1\right)\right)\right)
$$

**Lean declaration (line 335)**

```lean
def frameValueIndex (a : (𝔸f E)ˣ) V := submoduleIndex (a • colLattice _
  (xRows ((S.latMiddle _).frameGram k))ᴴ) (colLattice (Ô E) ((frameMiddle k.1.1)ᴴ * S.latMiddle
  (𝔸f E) * (S.classCoordX₀ c * (sublatticeBasis (gram_classCoordX₀ c) V).1)))
```

## `xRowsIndex`

> For j and adelic k, the index of the Ô-span of the conjugated first min(j,ϱ) rows of Z(k) in the
> Ô-span of the conjugated first ϱ rows (0 if infinite).

**Definition**

define $\mathord{\text{xRowsIndex}}$ as $\mathord{\text{submoduleIndex}}\left(\left(\mathord{\text{colLattice}}\left(\mathord{\text{Ô}}\left(E\right), \left(\mathord{\text{S.latMiddle}}\left(\mathord{\text{\_}}\right).\mathord{\text{frameGram}}\left(k\right).\mathord{\text{submatrix}}\left(\left(\left(\mathord{\cdot}.1.\mathord{\text{castSucc}} : \mathord{\text{IndexBelow}}\left(j\right) \to \mathord{\text{\_}}\right)\right), \mathord{\text{id}}\right)\right), \mathord{\text{ᴴ}}\right)\right), \mathord{\text{colLattice}}\left(\mathord{\text{\_}}, \mathord{\text{xRows}}\left(\mathord{\text{S.latMiddle}}\left(\mathord{\text{\_}}\right).\mathord{\text{frameGram}}\left(k\right)\right), \mathord{\text{ᴴ}}\right)\right)$.

$$
\mathord{\text{xRowsIndex}} = \mathord{\text{submoduleIndex}}\left(\left(\mathord{\text{colLattice}}\left(\mathord{\text{Ô}}\left(E\right), \left(\mathord{\text{S.latMiddle}}\left(\mathord{\text{\_}}\right).\mathord{\text{frameGram}}\left(k\right).\mathord{\text{submatrix}}\left(\left(\left(\mathord{\cdot}.1.\mathord{\text{castSucc}} : \mathord{\text{IndexBelow}}\left(j\right) \to \mathord{\text{\_}}\right)\right), \mathord{\text{id}}\right)\right), \mathord{\text{ᴴ}}\right)\right), \mathord{\text{colLattice}}\left(\mathord{\text{\_}}, \mathord{\text{xRows}}\left(\mathord{\text{S.latMiddle}}\left(\mathord{\text{\_}}\right).\mathord{\text{frameGram}}\left(k\right)\right), \mathord{\text{ᴴ}}\right)\right)
$$

**Lean declaration (line 341)**

```lean
def xRowsIndex := submoduleIndex (colLattice (Ô E) (((S.latMiddle _).frameGram k).submatrix
  (·.1.castSucc : IndexBelow j → _) id)ᴴ) (colLattice _ (xRows ((S.latMiddle _).frameGram k))ᴴ)
```

## `saturationIndex`

> The index of the Ô-span of the e_a and ke_a in Λ₀ ∩ (X + kX), all adelic.

**Definition**

define $\mathord{\text{saturationIndex}}$ as $\mathord{\text{submoduleIndex}}\left(\mathord{\text{colLattice}}\left(\mathord{\text{Ô}}\left(E\right), \mathord{\text{isotropicFramePair}}\left(k\right)\right), \mathord{\text{intVectors}}\,\ldots \sqcap \mathord{\text{colSpan}}\left(\mathord{\text{isotropicFramePair}}\left(k\right)\right).\mathord{\text{restrictScalars}}\left(\mathord{\text{\_}}\right)\right)$.

$$
\mathord{\text{saturationIndex}} = \mathord{\text{submoduleIndex}}\left(\mathord{\text{colLattice}}\left(\mathord{\text{Ô}}\left(E\right), \mathord{\text{isotropicFramePair}}\left(k\right)\right), \mathord{\text{intVectors}}\,\ldots \sqcap \mathord{\text{colSpan}}\left(\mathord{\text{isotropicFramePair}}\left(k\right)\right).\mathord{\text{restrictScalars}}\left(\mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 348)**

```lean
def saturationIndex := submoduleIndex (colLattice (Ô E) (isotropicFramePair k))
  (intVectors .. ⊓ (colSpan (isotropicFramePair k)).restrictScalars _)
```

## `pairInvariant`

> The product disc(L_c ∩ T)·o·𝔡, where T = `commonLink` γ γ', k = h_c⁻¹γh_c', o =
> `Filling.frameValueIndex` for k, a = 1, V = T, and 𝔡 = `Filling.saturationIndex` k.

**Definition**

Given parameter $c$, $c'$, $\gamma$, $\mathord{\text{γ'}}$, define $\mathord{\text{pairInvariant}}\left(c, c', \gamma, \mathord{\text{γ'}}\right)$ as $\mathord{\text{S.latticeDisc}}\left(c, \mathord{\text{commonLink}}\left(\gamma, \mathord{\text{γ'}}\right)\right) \cdot \mathord{\text{S.frameValueIndex}}\left(c, \mathord{\text{S.termPosition}}\left(c, c', \gamma\right), 1, \mathord{\text{commonLink}}\left(\gamma, \mathord{\text{γ'}}\right)\right) \cdot \mathord{\text{S.saturationIndex}}\left(\mathord{\text{S.termPosition}}\left(c, c', \gamma\right)\right)$.

$$
\mathord{\text{pairInvariant}}\left(c, c', \gamma, \mathord{\text{γ'}}\right) = \mathord{\text{S.latticeDisc}}\left(c, \mathord{\text{commonLink}}\left(\gamma, \mathord{\text{γ'}}\right)\right) \cdot \mathord{\text{S.frameValueIndex}}\left(c, \mathord{\text{S.termPosition}}\left(c, c', \gamma\right), 1, \mathord{\text{commonLink}}\left(\gamma, \mathord{\text{γ'}}\right)\right) \cdot \mathord{\text{S.saturationIndex}}\left(\mathord{\text{S.termPosition}}\left(c, c', \gamma\right)\right)
$$

**Lean declaration (line 353)**

```lean
def pairInvariant c c' γ γ' := S.latticeDisc c (commonLink γ γ') * S.frameValueIndex c
  (S.termPosition c c' γ) 1 (commonLink γ γ') * S.saturationIndex (S.termPosition c c' γ)
```

## `termElem`

> For a class c and a pair p = (c',γ), the finite adelic element h_c⁻¹γh_{c'}.

**Abbreviation**

Given parameter of type $\mathord{\text{S.Classes}} \times \mathord{\text{S.G}}\left(E\right)$ $p$, define $\mathord{\text{termElem}}\left(p\right)$ as $\mathord{\text{S.termPosition}}\left(c, \mathord{\text{p.1}}, \mathord{\text{p.2}}\right)$.

$$
\mathord{\text{termElem}}\left(p\right) = \mathord{\text{S.termPosition}}\left(c, \mathord{\text{p.1}}, \mathord{\text{p.2}}\right)
$$

**Lean declaration (line 357)**

```lean
abbrev termElem (p : S.Classes × S.G E) := S.termPosition c p.1 p.2
```

## `minorNorm`

> For j ≤ ϱ+1 and γ, the absolute norm to ℚ of the leading minor D_j of Z(γ), divided by
> N^{2f} when j = ϱ+1.

**Definition**

define $\mathord{\text{minorNorm}}$ as $\frac{\left\lvert \left(\mathord{\text{Algebra.norm}}\left(\mathbb{Q}, \mathord{\text{leadingMinor}}\left(\mathord{\text{S.frameProducts}}\left(\mathord{\text{γ₁}}\right), j\right)\right) : \mathbb{R}\right) \right\rvert}{\mathord{\text{S.N}}^{2 \cdot \left(j - \mathord{\text{𝔰.ϱ}}\right) \cdot \mathord{\text{numInfPlaces}}\left(E\right)}}$.

$$
\mathord{\text{minorNorm}} = \frac{\left\lvert \left(\mathord{\text{Algebra.norm}}\left(\mathbb{Q}, \mathord{\text{leadingMinor}}\left(\mathord{\text{S.frameProducts}}\left(\mathord{\text{γ₁}}\right), j\right)\right) : \mathbb{R}\right) \right\rvert}{\mathord{\text{S.N}}^{2 \cdot \left(j - \mathord{\text{𝔰.ϱ}}\right) \cdot \mathord{\text{numInfPlaces}}\left(E\right)}}
$$

**Lean declaration (line 361)**

```lean
def minorNorm := |(Algebra.norm ℚ (leadingMinor (S.frameProducts γ₁) j) : ℝ)| / S.N ^
  (2 * (j - 𝔰.ϱ) * numInfPlaces E)
```

## `classGauge`

> The gauge 𝗀* = max(∏_v|𝗀(γ)|_v, N^f·`Filling.minorNorm` j γ)/(i(k)·i(k⁻¹)), where k = h_c⁻¹γh_c'
> and i = `Filling.xRowsIndex` j.

**Definition**

define $\mathord{\text{classGauge}}$ as $\frac{\mathord{\text{S.termDiscNorm}}\left(\gamma\right) \sqcup \mathord{\text{S.N}}^{\mathord{\text{numInfPlaces}}\left(E\right)} \cdot \mathord{\text{S.minorNorm}}\left(j, \gamma\right)}{\mathord{\text{S.xRowsIndex}}\left(j, \mathord{\text{S.termPosition}}\left(c, c', \gamma\right)\right) \cdot \mathord{\text{S.xRowsIndex}}\left(j, \mathord{\text{S.termPosition}}\left(c, c', \gamma\right)^{-1}\right)}$.

$$
\mathord{\text{classGauge}} = \frac{\mathord{\text{S.termDiscNorm}}\left(\gamma\right) \sqcup \mathord{\text{S.N}}^{\mathord{\text{numInfPlaces}}\left(E\right)} \cdot \mathord{\text{S.minorNorm}}\left(j, \gamma\right)}{\mathord{\text{S.xRowsIndex}}\left(j, \mathord{\text{S.termPosition}}\left(c, c', \gamma\right)\right) \cdot \mathord{\text{S.xRowsIndex}}\left(j, \mathord{\text{S.termPosition}}\left(c, c', \gamma\right)^{-1}\right)}
$$

**Lean declaration (line 366)**

```lean
def classGauge := (S.termDiscNorm γ ⊔ S.N ^ numInfPlaces E * S.minorNorm j γ) /
  (S.xRowsIndex j (S.termPosition c c' γ) * S.xRowsIndex j (S.termPosition c c' γ)⁻¹)
```

## `IsNearRep`

> γ is near (`Filling.IsNear`) and is the chosen representative of its double coset 𝖴⁰_c(g) γ
> 𝖴⁰_c'(g).

**Definition of the proposition**

$\mathord{\text{S.IsNear}}\left(\gamma\right)$ holds and $\mathord{\text{DoubleCoset.mk}}\left(\mathord{\text{S.classUnip₀}}\left(c\right), \mathord{\text{S.classUnip₀}}\left(c'\right), \gamma\right).\mathord{\text{out}}$ equals $\gamma$.

$$
\mathord{\text{S.IsNear}}\left(\gamma\right) \land \mathord{\text{DoubleCoset.mk}}\left(\mathord{\text{S.classUnip₀}}\left(c\right), \mathord{\text{S.classUnip₀}}\left(c'\right), \gamma\right).\mathord{\text{out}} = \gamma
$$

**Lean declaration (line 371)**

```lean
def IsNearRep := S.IsNear γ ∧ (DoubleCoset.mk (S.classUnip₀ c) (S.classUnip₀ c') γ).out = γ
```

## `invPowWeight`

> For p = (c', γ) and a function n with natural values, the weight n(h_c⁻¹γh_c')^(−k), k =
> |κ|, in [0, ∞], with the inverse of 0 read as 0.

**Definition**

Given parameter of type $\mathord{\text{\_}} \to \mathbb{N}$ $n$, parameter $p$, define $\mathord{\text{invPowWeight}}\left(n, p\right)$ as $\mathord{\text{ENNReal.ofReal}}\left(\left(n\left(\mathord{\text{S.termElem}}\left(c, p\right)\right)^{\mathord{\text{𝔰.k}}}\right)^{-1}\right)$.

$$
\mathord{\text{invPowWeight}}\left(n, p\right) = \mathord{\text{ENNReal.ofReal}}\left(\left(n\left(\mathord{\text{S.termElem}}\left(c, p\right)\right)^{\mathord{\text{𝔰.k}}}\right)^{-1}\right)
$$

**Lean declaration (line 375)**

```lean
def invPowWeight (n : _ → ℕ) p := ENNReal.ofReal (n (S.termElem c p) ^ 𝔰.k)⁻¹
```

## `termWeight`

> The weight M_i⁻¹·disc(L_c ∩ V)^(−k−1)·([Ô : gÔ]^min(j,ϱ)·o)^(−k)·𝔡^(−k), with M_i =
> `Filling.countWeight` i, o = `Filling.frameValueIndex` (a = 1) at the term p, 𝔡 =
> `Filling.saturationIndex` at the term p'.

**Definition**

Given parameter $i$, $c$, parameter of type $\mathord{\text{S.Classes}} \times \mathord{\text{S.G}}\left(E\right)$ $p$, $p'$, parameter $V$, define $\mathord{\text{termWeight}}\left(i, c, p, p', V\right)$ as $\mathord{\text{.ofReal}}\left(\mathord{\text{S.countWeight}}\left(i\right)^{-1}\right) \cdot \left(\mathord{\text{.ofReal}}\left(\left(\mathord{\text{S.latticeDisc}}\left(c, V\right)^{\mathord{\text{𝔰.k}} + 1}\right)^{-1}\right) \cdot \left(\mathord{\text{S.invPowWeight}}\left(c, \left(\mathord{\text{submoduleIndex}}\left(\mathord{\text{S.gIdele}} \cdot \mathord{\text{intVectors}}\left(\mathord{\text{Ô}}\left(E\right), \mathord{\text{IndexBelow}}\left(j\right)\right), \mathord{\text{intVectors}}\,\ldots\right) \cdot \mathord{\text{S.frameValueIndex}}\left(c, \mathord{\cdot}, 1, V\right)\right), p\right) \cdot \mathord{\text{S.invPowWeight}}\left(c, \mathord{\text{S.saturationIndex}}, p'\right)\right)\right)$.

$$
\mathord{\text{termWeight}}\left(i, c, p, p', V\right) = \mathord{\text{.ofReal}}\left(\mathord{\text{S.countWeight}}\left(i\right)^{-1}\right) \cdot \left(\mathord{\text{.ofReal}}\left(\left(\mathord{\text{S.latticeDisc}}\left(c, V\right)^{\mathord{\text{𝔰.k}} + 1}\right)^{-1}\right) \cdot \left(\mathord{\text{S.invPowWeight}}\left(c, \left(\mathord{\text{submoduleIndex}}\left(\mathord{\text{S.gIdele}} \cdot \mathord{\text{intVectors}}\left(\mathord{\text{Ô}}\left(E\right), \mathord{\text{IndexBelow}}\left(j\right)\right), \mathord{\text{intVectors}}\,\ldots\right) \cdot \mathord{\text{S.frameValueIndex}}\left(c, \mathord{\cdot}, 1, V\right)\right), p\right) \cdot \mathord{\text{S.invPowWeight}}\left(c, \mathord{\text{S.saturationIndex}}, p'\right)\right)\right)
$$

**Lean declaration (line 380)**

```lean
def termWeight i c (p p' : S.Classes × S.G E) V :=
  .ofReal (S.countWeight i)⁻¹ * (.ofReal (S.latticeDisc c V ^ (𝔰.k + 1))⁻¹ *
  (S.invPowWeight c (submoduleIndex (S.gIdele • intVectors (Ô E) (IndexBelow j)) (intVectors ..) *
  S.frameValueIndex c · 1 V) p * S.invPowWeight c S.saturationIndex p'))
```

## `pairWeight`

> For congruent kept terms γ, γ' (`Filling.IsNearRep`) of level j, the weight `Filling.termWeight`
> of (γ, γ') for the space T° = `commonLink` γ γ' and its codimension; otherwise 0.

**Definition**

Given parameter $c$, $c'$, $\gamma$, $\mathord{\text{γ'}}$, define $\mathord{\text{pairWeight}}\left(c, c', \gamma, \mathord{\text{γ'}}\right)$ as $\mathord{\text{ite}}\left(\mathord{\text{S.CongruentTerms}}\left(c, c', \gamma, \mathord{\text{γ'}}\right) \land \left(\mathord{\text{S.IsNearRep}}\left(c, c', \gamma\right) \land \mathord{\text{S.HasLevel}}\left(j, \gamma\right)\right) \land \mathord{\text{S.IsNearRep}}\left(c, c', \mathord{\text{γ'}}\right) \land \mathord{\text{S.HasLevel}}\left(j, \mathord{\text{γ'}}\right), \mathord{\text{S.termWeight}}\left(j, \mathord{\text{𝔰.k}} - \mathord{\text{finrank}}\left(E, \mathord{\text{commonLink}}\left(\gamma, \mathord{\text{γ'}}\right)\right), c, \left(c', \gamma\right), \left(c', \mathord{\text{γ'}}\right), \mathord{\text{commonLink}}\left(\gamma, \mathord{\text{γ'}}\right)\right), 0\right)$.

$$
\mathord{\text{pairWeight}}\left(c, c', \gamma, \mathord{\text{γ'}}\right) = \mathord{\text{ite}}\left(\mathord{\text{S.CongruentTerms}}\left(c, c', \gamma, \mathord{\text{γ'}}\right) \land \left(\mathord{\text{S.IsNearRep}}\left(c, c', \gamma\right) \land \mathord{\text{S.HasLevel}}\left(j, \gamma\right)\right) \land \mathord{\text{S.IsNearRep}}\left(c, c', \mathord{\text{γ'}}\right) \land \mathord{\text{S.HasLevel}}\left(j, \mathord{\text{γ'}}\right), \mathord{\text{S.termWeight}}\left(j, \mathord{\text{𝔰.k}} - \mathord{\text{finrank}}\left(E, \mathord{\text{commonLink}}\left(\gamma, \mathord{\text{γ'}}\right)\right), c, \left(c', \gamma\right), \left(c', \mathord{\text{γ'}}\right), \mathord{\text{commonLink}}\left(\gamma, \mathord{\text{γ'}}\right)\right), 0\right)
$$

**Lean declaration (line 387)**

```lean
def pairWeight c c' γ γ' := ite (S.CongruentTerms c c' γ γ' ∧
  (S.IsNearRep c c' γ ∧ S.HasLevel j γ) ∧ S.IsNearRep c c' γ' ∧ S.HasLevel
  j γ') (S.termWeight j (𝔰.k - finrank E (commonLink γ γ')) c (c', γ) (c', γ') (commonLink γ γ')) 0
```

## `IsLabelledTerm`

> For p = (c', γ): `Filling.IsNearRep` holds, γ has level j, and γ lies over (c, s, c') for some s
> with S̄-component t in a fixed decomposition 𝖦 ≃ 𝖦/S̄ × S̄.

**Definition of the proposition**

For any parameter of type $\mathord{\text{S.reducedImage}}\left(\mathord{\text{besselS}}\right)$ $t$, parameter of type $\mathord{\text{S.Classes}} \times \mathord{\text{S.G}}\left(E\right)$ $p$, ($\mathord{\text{S.IsNearRep}}\left(c, \mathord{\text{p.1}}, \mathord{\text{p.2}}\right)$ holds and $\mathord{\text{S.HasLevel}}\left(j, \mathord{\text{p.2}}\right)$ holds) and (There exists parameter $s$ such that $\mathord{\text{p.2}}$ belongs to $\mathord{\text{S.termsOver}}\left(c, s, \mathord{\text{p.1}}\right)$ and $\mathord{\text{Subgroup.groupEquivQuotientProdSubgroup}}\left(s\right).2$ equals $t$).

$$
\begin{gathered}
\forall\, t : \mathord{\text{S.reducedImage}}\left(\mathord{\text{besselS}}\right),\; p : \mathord{\text{S.Classes}} \times \mathord{\text{S.G}}\left(E\right), \\
\left(\mathord{\text{S.IsNearRep}}\left(c, \mathord{\text{p.1}}, \mathord{\text{p.2}}\right) \land \mathord{\text{S.HasLevel}}\left(j, \mathord{\text{p.2}}\right)\right) \land \left(\exists\, s,\quad \mathord{\text{p.2}} \in \mathord{\text{S.termsOver}}\left(c, s, \mathord{\text{p.1}}\right) \land \mathord{\text{Subgroup.groupEquivQuotientProdSubgroup}}\left(s\right).2 = t\right)
\end{gathered}
$$

**Lean declaration (line 393)**

```lean
def IsLabelledTerm (t : S.reducedImage besselS) (p : S.Classes × S.G E) :=
  (S.IsNearRep c p.1 p.2 ∧ S.HasLevel j p.2) ∧ ∃ s, p.2 ∈ S.termsOver c
  s p.1 ∧ (Subgroup.groupEquivQuotientProdSubgroup s).2 = t
```

## `HasLevel.minorNorm_pos`

**Lemma**

For any parameter of type $\mathord{\text{S₁.HasLevel}}\left(j', \mathord{\text{γ₂}}\right)$ $h$, $0$ is less than $\mathord{\text{S₁.minorNorm}}\left(j', \mathord{\text{γ₂}}\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{S₁.HasLevel}}\left(j', \mathord{\text{γ₂}}\right), \\
0 < \mathord{\text{S₁.minorNorm}}\left(j', \mathord{\text{γ₂}}\right)
\end{gathered}
$$

**Lean declaration (line 401)**

```lean
lemma HasLevel.minorNorm_pos (h : S₁.HasLevel j' γ₂) : 0 < S₁.minorNorm j' γ₂
```

## `HasLevel.inv`

**Lemma**

For any parameter of type $\mathord{\text{Filling}}\left(E, \mathord{\text{𝔰}}\right)$ $S$, parameter of type $\mathord{\text{Fin}}\left(\mathord{\text{𝔰.ϱ}} + 2\right)$ $j$, parameter $\gamma$, parameter of type $\mathord{\text{S.HasLevel}}\left(j, \gamma\right)$ $h$, $\mathord{\text{S.HasLevel}}\left(j, \gamma^{-1}\right)$ holds.

$$
\begin{gathered}
\forall\, S : \mathord{\text{Filling}}\left(E, \mathord{\text{𝔰}}\right),\; j : \mathord{\text{Fin}}\left(\mathord{\text{𝔰.ϱ}} + 2\right),\; \gamma,\; h : \mathord{\text{S.HasLevel}}\left(j, \gamma\right), \\
\mathord{\text{S.HasLevel}}\left(j, \gamma^{-1}\right)
\end{gathered}
$$

**Lean declaration (line 404)**

```lean
lemma HasLevel.inv {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ} (h : S.HasLevel j γ) : S.HasLevel j
  γ⁻¹
```

## `HasLevel.paddedLeading_mul_inv`

**Lemma**

For any parameter of type $\mathord{\text{S₁.HasLevel}}\left(j', \mathord{\text{γ₂}}\right)$ $h$, $\mathord{\text{paddedLeading}}\left(j', \mathord{\text{S₁.frameProducts}}\left(\mathord{\text{γ₂}}\right)\right) \cdot \mathord{\text{paddedLeading}}\left(j', \mathord{\text{S₁.frameProducts}}\left(\mathord{\text{γ₂}}\right)\right)^{-1}$ equals $1$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{S₁.HasLevel}}\left(j', \mathord{\text{γ₂}}\right), \\
\mathord{\text{paddedLeading}}\left(j', \mathord{\text{S₁.frameProducts}}\left(\mathord{\text{γ₂}}\right)\right) \cdot \mathord{\text{paddedLeading}}\left(j', \mathord{\text{S₁.frameProducts}}\left(\mathord{\text{γ₂}}\right)\right)^{-1} = 1
\end{gathered}
$$

**Lean declaration (line 407)**

```lean
lemma HasLevel.paddedLeading_mul_inv (h : S₁.HasLevel j' γ₂) : paddedLeading j'
  (S₁.frameProducts γ₂) * (paddedLeading j' (S₁.frameProducts γ₂))⁻¹ = 1
```

## `HasLevel.exists_shared_frame_vector`

> Shared vectors: if γ has level j and b ≥ j (indices from 0), the combination of the frame γf
> given by column b of the inverse of `Filling.paddedLeading` j Z(γ) lies in the span of the frame
> f.

**Lemma**

For any parameter of type $\mathord{\text{S₁.HasLevel}}\left(j', \mathord{\text{γ₂}}\right)$ $h$, parameter $b$, assuming $\uparrow j'$ is less than or equal to $\mathord{\text{b.1}}$ (denoted by $\mathord{\text{h₀}}$), There exists parameter $w$ such that $\mathord{\text{frameImage}}\left(1\right) \cdot \mathord{\text{ᵥ}}\left(w\right)$ equals $\mathord{\text{frameImage}}\left(\mathord{\text{γ₂.1.1}}\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{col}}, \mathord{\text{paddedLeading}}\left(j', \mathord{\text{S₁.frameProducts}}\left(\mathord{\text{γ₂}}\right)\right)^{-1}, b\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{S₁.HasLevel}}\left(j', \mathord{\text{γ₂}}\right),\; b,\; \mathord{\text{h₀}} : \uparrow j' \le \mathord{\text{b.1}}, \\
\exists\, w,\quad \mathord{\text{frameImage}}\left(1\right) \cdot \mathord{\text{ᵥ}}\left(w\right) = \mathord{\text{frameImage}}\left(\mathord{\text{γ₂.1.1}}\right) \cdot \mathord{\text{ᵥ}}\left(\mathord{\text{col}}, \mathord{\text{paddedLeading}}\left(j', \mathord{\text{S₁.frameProducts}}\left(\mathord{\text{γ₂}}\right)\right)^{-1}, b\right)
\end{gathered}
$$

**Lean declaration (line 413)**

```lean
lemma HasLevel.exists_shared_frame_vector (h : S₁.HasLevel j' γ₂) {b} (h₀ : ↑j' ≤ b.1) : ∃ w,
  frameImage 1 *ᵥ w = frameImage γ₂.1.1 *ᵥ col (paddedLeading j' (S₁.frameProducts γ₂))⁻¹ b
```

## `xRows_conjTranspose_mul_eq`

> Let the columns of n be orthogonal to both frames f and kf. Then the adjoint of the first ϱ
> rows of Z(k), times minus the e_a-coordinates of n, equals the matrix of T-products of the
> middle parts of kf and of n.

**Lemma**

For any parameter $R$, $\sigma$, parameter of type $\mathord{\text{Shape}}$ $\mathord{\text{𝔰}}$, parameter of type $\mathord{\text{𝔰.Form}}\left(R\right)$ $T$, parameter of type $\mathord{\text{T.G}}$ $k$, parameter of type $\mathord{\text{Matrix}}\left(\mathord{\text{𝔰.BesselIndex}}, \sigma, R\right)$ $n$, assuming $R$ is a commutative ring and an instance of $\mathord{\text{StarRing}}\left(R\right)$ is available, if $\mathord{\text{isotropicFramePair}}\left(k, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{T.splitGram}} \cdot n$ equals $0$ and $\mathord{\text{zFormPair}}\left(T\right) \cdot \mathord{\text{linkMatrix}}\left(k\right) \cdot n$ equals $0$, then $\mathord{\text{xRows}}\left(\mathord{\text{T.frameGram}}\left(k\right), \mathord{\text{ᴴ}}\right) \cdot -\mathord{\text{n.toRows₁}}$ equals $\mathord{\text{frameMiddle}}\left(\mathord{\text{k.1.1}}, \mathord{\text{ᴴ}}\right) \cdot T \cdot \mathord{\text{n.toRows₂.toRows₁}}$.

$$
\begin{gathered}
\forall\, R, \sigma,\; \left[\mathord{\text{CommRing}}\left(R\right)\right],\; \left[\mathord{\text{StarRing}}\left(R\right)\right],\; \mathord{\text{𝔰}} : \mathord{\text{Shape}},\; T : \mathord{\text{𝔰.Form}}\left(R\right),\; k : \mathord{\text{T.G}},\; n : \mathord{\text{Matrix}}\left(\mathord{\text{𝔰.BesselIndex}}, \sigma, R\right), \\
\mathord{\text{isotropicFramePair}}\left(k, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{T.splitGram}} \cdot n = 0\;\Longrightarrow \\
\mathord{\text{zFormPair}}\left(T\right) \cdot \mathord{\text{linkMatrix}}\left(k\right) \cdot n = 0\;\Longrightarrow \\
\mathord{\text{xRows}}\left(\mathord{\text{T.frameGram}}\left(k\right), \mathord{\text{ᴴ}}\right) \cdot -\mathord{\text{n.toRows₁}} = \mathord{\text{frameMiddle}}\left(\mathord{\text{k.1.1}}, \mathord{\text{ᴴ}}\right) \cdot T \cdot \mathord{\text{n.toRows₂.toRows₁}}
\end{gathered}
$$

**Lean declaration (line 425)**

```lean
lemma xRows_conjTranspose_mul_eq {R σ} [CommRing R] [StarRing R] {𝔰 : Shape} {T : 𝔰.Form R} {k :
  T.G} {n : Matrix 𝔰.BesselIndex σ R} : (isotropicFramePair k)ᴴ * T.splitGram * n = 0 →
  zFormPair T * linkMatrix k * n = 0 → (xRows (T.frameGram k))ᴴ * -n.toRows₁ = (frameMiddle
  k.1.1)ᴴ * T * n.toRows₂.toRows₁
```

## `frameVector_sub_eq_sum`

**Lemma**

For any parameter $y$, $v$, $b$, assuming $\mathord{\text{frameImage}}\left(\mathord{\text{γ.1.1}}\right).\mathord{\text{toRows₂}}$ equals $\mathord{\text{toRows₂}}\left(\mathord{\text{frameImage}}\left(\mathord{\text{γ'}}\right)\right)$ (denoted by $h$), $\mathord{\text{frameVector}}\left(\mathord{\text{S.ratToInf}}\left(\gamma, v\right)^{-1} \cdot y, b\right) - \mathord{\text{frameVector}}\left(\mathord{\text{S.ratToInf}}\left(\mathord{\text{γ'}}, v\right)^{-1} \cdot y, b\right)$ equals $\sum_{a} \left(\Phi\left(v, \left(\mathord{\text{γ.1.1}} - \mathord{\text{γ'}}\right)\left(\mathord{\text{.inl}}\left(a\right), \mathord{\text{𝔰.besselFrame}}\left(b\right)\right)\right) \cdot \frac{\mathord{\text{S.basisScale}}\left(v, \mathord{\text{𝔰.besselFrame}}\left(b\right)\right)}{\mathord{\text{S.basisScale}}\left(v, \mathord{\text{𝔰.besselFrame}}\left(\mathord{\text{a.castSucc}}\right)\right)}\right) \cdot \mathord{\text{frameVector}}\left(y, \mathord{\text{a.castSucc}}\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{frameImage}}\left(\mathord{\text{γ.1.1}}\right).\mathord{\text{toRows₂}} = \mathord{\text{toRows₂}}\left(\mathord{\text{frameImage}}\left(\mathord{\text{γ'}}\right)\right),\; y, v, b, \\
\mathord{\text{frameVector}}\left(\mathord{\text{S.ratToInf}}\left(\gamma, v\right)^{-1} \cdot y, b\right) - \mathord{\text{frameVector}}\left(\mathord{\text{S.ratToInf}}\left(\mathord{\text{γ'}}, v\right)^{-1} \cdot y, b\right) = \sum_{a} \left(\Phi\left(v, \left(\mathord{\text{γ.1.1}} - \mathord{\text{γ'}}\right)\left(\mathord{\text{.inl}}\left(a\right), \mathord{\text{𝔰.besselFrame}}\left(b\right)\right)\right) \cdot \frac{\mathord{\text{S.basisScale}}\left(v, \mathord{\text{𝔰.besselFrame}}\left(b\right)\right)}{\mathord{\text{S.basisScale}}\left(v, \mathord{\text{𝔰.besselFrame}}\left(\mathord{\text{a.castSucc}}\right)\right)}\right) \cdot \mathord{\text{frameVector}}\left(y, \mathord{\text{a.castSucc}}\right)
\end{gathered}
$$

**Lean declaration (line 443)**

```lean
lemma frameVector_sub_eq_sum (h : (frameImage γ.1.1).toRows₂ = toRows₂ (frameImage γ')) y v b :
  frameVector ((S.ratToInf γ v)⁻¹ * y) b - frameVector ((S.ratToInf γ' v)⁻¹ * y) b = ∑ a, (Φ v
  ((γ.1.1 - γ') (.inl a) (𝔰.besselFrame b)) * (S.basisScale v (𝔰.besselFrame b) / S.basisScale v
  (𝔰.besselFrame a.castSucc))) • frameVector y
  a.castSucc
```

## `isBoxPartition_epsilon`

> Under the standing hypotheses, a weight in the sense of `Filling.IsBoxPartition` exists for the
> class c: the function chosen by Hilbert's ε has all the properties required there.

**Lemma**

$\mathord{\text{S.IsBoxPartition}}\left(c, \mathord{\text{epsilon}}\left(\mathord{\text{S.IsBoxPartition}}\left(c\right)\right)\right)$ holds.

$$
\mathord{\text{S.IsBoxPartition}}\left(c, \mathord{\text{epsilon}}\left(\mathord{\text{S.IsBoxPartition}}\left(c\right)\right)\right)
$$

**Lean declaration (line 453)**

```lean
lemma isBoxPartition_epsilon :
  S.IsBoxPartition c (epsilon (S.IsBoxPartition c))
```

## `tsum_classCutoff_eq_one`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 507)**

```lean
lemma tsum_classCutoff_eq_one : ∑' u : S.classUnip c, S.classCutoff c (S.ratToInf u * y) = 1 := by
  simp [classCutoff, (isBoxPartition_epsilon c).2, (S.exists_cutoff_classUnip _).choose_spec.2.1]
```

## `tsum_classCutoff_box_le`

> Frame count: let w_p ≤ β_{k_p}(δ_p⁻¹y')·x, with p ↦ (k_p, δ_p) injective. If, where w_p ≠ 0,
> γ_p ∈ δ_p𝖴_{k_p}(g) lies over (c,s,k_p), γ_p⁻¹y ∈ `Filling.boxedPoints`, and the frames y⁻¹γ_pf
> differ in a real subspace V, then ∑w_p ≤ b^(6(ϱ+1)² dim V)·x.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 513)**

```lean
lemma tsum_classCutoff_box_le {c s α y y' x} {k γ δ w : α → _} (hi : ∀ {p q}, k p = k q → δ p = δ
  q → p = q) (H : ∀ p ∈ w.support, γ p ∈ S.termsOver c s (k p) ∧ (δ p)⁻¹ * γ p ∈ S.classUnip (k p) ∧
  (S.ratToInf (γ p))⁻¹ * y ∈ S.boxedPoints ∧ w p ≤ S.classCutoff (k p) ((S.ratToInf (δ p))⁻¹ * y') *
  x) {V : Submodule ℝ _} (hV : let F p v := frameVector ((S.ratToInf (γ p) v)⁻¹ * y v); ∀ᵉ
    (p ∈ w.support) (q ∈ w.support), F p - F q ∈ V) :
  ∑' p, w p ≤ .ofReal (S.b ^ (6 * 𝔰.n ^ 2 * finrank ℝ V)) * x := S.of_size_bounds fun _ _ _ o ↦ by
  intros; rw [← tsum_subtype_support]
  have ⟨r, ε⟩ : 0 < S.boxSize ∧ 0 < S.N * S.boxSize := by simp [boxSize, *]
  generalize w.support = A at *; choose K hδ hB h using Subtype.forall'.1 H
  refine (exists_image_eq_injOn_of_subset_range le_rfl).elim fun u ⟨e, i⟩ ↦
    tsum_le_of_encard_range_le _ (e ▸ i.encard_image ▸ .trans' ?_ (encard_le_of_separated (f :=
    fun p ↦ (⟨_, hV _ (choice ⟨p⟩).2 _ p.2⟩ : V)) (inv_pos.2 ε) (add_pos r r).le (fun p a q b ↦
    Not.imp_symm fun n ↦ i a b (frameImage_inv_mul_eq_iff.1 ?_)) (by simp_all [norm_sub_le_of_le,
    frameBox]))) (K · |> termsOver.eq_and_mem_classUnip₀ <| K ·)
    (R := fun p q ↦ k p = k q ∧ (γ p)⁻¹ * γ q ∈ S.classUnip₀ (k p)) fun B H p a o ↦ by
    grw [← one_mul x, ← tsum_classCutoff_eq_one (k p) (S.ratToInf (γ p)⁻¹ * y'),
      ← tsum_comp_le_tsum_of_injective
      (f := fun q ↦ ⟨_, (o q q.2 p a).1 ▸ mul_mem (hδ ⟨_, H q.2⟩) (o q q.2 p a).2.1⟩)
      fun q r this ↦ Subtype.ext (hi (o _ q.2 _ r.2).1 (by simpa)), ← ENNReal.tsum_mul_right]
    gcongr with q; simpa [o q _ p a] using h ⟨_, H q.2⟩
  grw [pow_mul, N_le, boxSize, ← two_mul, o, o]; simp [← pow_add, ← pow_succ', field]
  grw [one_le_pow₀ ‹_›, ← two_mul, o, ← pow_succ']; gcongr; nlinarith [S.ϱ_le]
  set g := _ * γ q; let F u v := frameVector ((S.ratToInf u v)⁻¹ * ((S.ratToInf (γ p))⁻¹ * y) v)
  have J {f : _ → E} (z : ∀ {s c γ}, γ ∈ S.termsOver _ s c → IsIntegral ℤ (f γ)) a (h : ∀ v, _ ≤ _
    * ‖F g v a - F 1 v a‖) := sub_eq_zero.1 (eq_zero_of_norm_Φ ((@z _ _ g (.mul (.inv (K p))
    (K q))).sub (z (S.classUnip _).one_mem.2)) fun v ↦ (h v).trans_lt
    ((lt_div_iff₀' ε).1 (by simp_all [g, F, pi_norm_lt_iff])))
  suffices _ from Matrix.ext (Sum.rec (WellFoundedGT.fix fun a I b ↦ J (f := (·.1 _ _))
    (by have := termsOver.isIntMatrix_termPosition · (.inl a) (𝔰.besselFrame b); cases b <;>
    simpa [coe_termPosition]) b fun v ↦ by
    choose w hw r using exists_norm_le_of_besselSize_le (hB p v).2
    grw [frameVector_sub_eq_sum (Matrix.ext this),
      ← (div_le_iff₀' _).2 (norm_sum_le_mul_norm_sum_frameVector _ _ (.inl a)),
      r, sum_eq_single a (by clear * - I hw; simp_all [mem_besselU, FI.level]; grind)] <;>
      simp [mem_besselU.1 hw, ↓basisScale_besselFrame, field, ↓Units.norm_pos]
    grw [abs_kappa_le, ← one_le_abs_kappa, ← pow_mul, boxSize, ← S.N_prime.one_le, Nat.sub_le]
    simp [← pow_add]; gcongr; nlinarith [S.ϱ_le]) this)
  have h a b := J (isIntegral_frameProducts · b a) a fun v ↦ by
    grw [mul_assoc, ← (hB p v).1 b, ← norm_inner_J₁_le, map_sub, map_sub, inner_sub_right]
    simp [F, ↓← realFrameGram_eq_inner, ↓realFrameGram_ratToInf, ← mul_sub, ← pow_add,
      field]; bound [S.one_le_abs_kappa]
  rcases congr(diag $(g.2)), (S.eq_zero_of_ratMiddle_form_eq_zero <|
    (g.1.1 - 1).col · ∘ .inr ∘ .inl)
  simp_all [frameGram, splitGram, middleGram, forall_fin_succ']
```

## `exists_classUnip_mul_mem_boxedPoints`

**Lemma**

For any parameter $y$, parameter of type $\forall\, v,\quad \mathord{\text{InCut}}\left(y\left(v\right), \mathord{\text{S.b}}\right)$ $h$, There exists parameter $u$ such that $u$ belongs to $\mathord{\text{S.classUnip}}\left(c\right)$ and $\mathord{\text{S.ratToInf}}\left(u\right) \cdot y$ belongs to $\mathord{\text{S.boxedPoints}}$.

$$
\begin{gathered}
\forall\, y,\; h : \forall\, v,\quad \mathord{\text{InCut}}\left(y\left(v\right), \mathord{\text{S.b}}\right), \\
\exists\, u,\quad u \in \mathord{\text{S.classUnip}}\left(c\right) \land \mathord{\text{S.ratToInf}}\left(u\right) \cdot y \in \mathord{\text{S.boxedPoints}}
\end{gathered}
$$

**Lean declaration (line 558)**

```lean
lemma exists_classUnip_mul_mem_boxedPoints {y} (h : ∀ v, InCut (y v) S.b) : ∃ u ∈ S.classUnip c,
  S.ratToInf u * y ∈ S.boxedPoints
```

## `measurable_classCutoff`

**Lemma**

$\mathord{\text{Measurable}}\left(\mathord{\text{S.classCutoff}}\left(c\right)\right)$ holds.

$$
\mathord{\text{Measurable}}\left(\mathord{\text{S.classCutoff}}\left(c\right)\right)
$$

**Lean declaration (line 563)**

```lean
@[fun_prop] lemma measurable_classCutoff : Measurable (S.classCutoff c)
```

## Lean context

```lean
noncomputable section

open Fin Module Set AddSubgroup Classical ComplexOrder ENNReal Fintype Function IsAdelic Matrix
  NumberField Pointwise QuotientGroup

namespace Filling

variable {E : Type} [Field E] [CMType E] {σ τ : Type} {𝔰 : Shape} {τ' : Type} [Fintype τ']
  (S : Filling E 𝔰) (v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ' E) {R : Type _} [CommRing R]
  [StarRing R] {T : 𝔰.Form R} {S' : Filling E 𝔰}

section

attribute [local simp] finAdeleMat_conjTranspose besselLatticeBasis Matrix.mul_apply
  Matrix.mul_assoc linkMatrix toBesselH

variable {σ τ : Type} {S : Filling E 𝔰} (c : S.Classes)
  (t : Matrix 𝔰.BesselIndex σ E) (t' : Matrix 𝔰.BesselIndex τ E) {γ γ' : S.G E}
  {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E} {c' : S.Classes}

omit [CMType E] in

variable {c} {γ : S.G E}

end

variable {S : Filling E 𝔰} [StablyUnram E] {α ι E' : Type _} [Fintype ι] {A : Set α} [Field E']
  [NumberField E']

section

open MatMul

attribute [local simp] classCoord finAdeleMat_conjTranspose map_splitGram_ratMiddle
  IsHermUnit.conjTranspose_eq Matrix.mul_apply funext_iff inclMatrix

end

variable [IsCMField E'] [StablyUnram E'] {c : (𝔸f E')ˣ} (j : Fin (𝔰.ϱ + 2))

variable {E : Type} [Field E] [CMType E] [StablyUnram E] {𝔰 : Shape} (S : Filling E 𝔰)
  (c : S.Classes) {R : Type*} (j : Fin (𝔰.ϱ + 2)) (Z : Matrix _ (Fin (𝔰.ϱ + 1)) R) [CommRing R]
  (c' γ γ') (k : S.GFin)

variable (c : S.Classes) (c' : S.Classes) (γ : ↥(S.G E)) (γ₁ : ↥(S.G E)) {S₁ : Filling E 𝔰}
  {j' : Fin (𝔰.ϱ + 2)} {γ₂ : ↥(S₁.G E)}

section

omit [StablyUnram E]

end

attribute [-simp] AddSubgroupClass.coe_norm Set.indicator_of_mem Set.indicator_of_notMem

attribute [local cases_eliminator] lastCases

attribute [local simp] boxedPoints classBasis besselLatticeBasis single_apply entrywise funext_iff
  toBesselH mul_assoc pi_norm_le_iff_of_nonempty

variable {E : Type} [Field E] [CMType E] [StablyUnram E] {𝔰 : Shape} {S : Filling E 𝔰}
  [S.IsAdmissible] {γ γ' : S.G E} (c : S.Classes) (y : NumberField.InfinitePlace E → ↥𝔰.G₁)

omit [StablyUnram E] [S.IsAdmissible] in

open Norms.L2Operator
```
