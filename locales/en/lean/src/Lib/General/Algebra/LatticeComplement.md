# Mathematical notes on `LatticeComplement.lean`

Source file `src/Lib/General/Algebra/LatticeComplement.lean`

Declarations identified: 10.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of commutative and general algebra (textbook or folklore).
> 
> Set-up used by: Adeles of a number field: base change, discreteness and compact quotient, modulus.
> 
> This file: Integral finite adeles of a CM field with 5040th roots of unity: adelic-ring axioms.
> Adelic index of a field element equals its absolute norm (product formula). Saturation, indices,
> discriminant of an orthogonal complement in a unimodular adelic lattice.

## `isAdelic_Ô`

**Typeclass instance**

Given parameter $E$, $E$ is a field, an instance of $\mathord{\text{NumberField}}\left(E\right)$ is available, an instance of $\mathord{\text{NumberField.IsCMField}}\left(E\right)$ is available, an instance of $\mathord{\text{StablyUnram}}\left(E\right)$ is available, provide an instance of $\mathord{\text{IsAdelic}}\left(\mathord{\text{Ô}}\left(E\right)\right)$.

$$
\mathord{\text{IsAdelic}}\left(\mathord{\text{Ô}}\left(E\right)\right)
$$

**Lean declaration (line 13)**

```lean
instance isAdelic_Ô {E} [Field E] [NumberField E] [NumberField.IsCMField E] [StablyUnram E] :
    IsAdelic (Ô E)
```

## `genIndex_algebraMap`

**Lemma**

For any parameter of type $E$ $x$, $\mathord{\text{genIndex}}\left(\left(x : \mathord{\text{𝔸f}}\left(E\right)\right)\right)$ equals $\left\lvert \uparrow \mathord{\text{Algebra.norm}}\left(\mathbb{Q}, x\right) \right\rvert$.

$$
\begin{gathered}
\forall\, x : E, \\
\mathord{\text{genIndex}}\left(\left(x : \mathord{\text{𝔸f}}\left(E\right)\right)\right) = \left\lvert \uparrow \mathord{\text{Algebra.norm}}\left(\mathbb{Q}, x\right) \right\rvert
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
@[simp] lemma genIndex_algebraMap (x : E) : genIndex (x : 𝔸f E) = |↑(Algebra.norm ℚ x)|
```

## `genIndex_natCast`

**Lemma**

For any natural number $k$, assuming an instance of $\mathord{\text{NumberField.IsCMField}}\left(E\right)$ is available, $\mathord{\text{genIndex}}\left(\left(k : \mathord{\text{𝔸f}}\left(E\right)\right)\right)$ equals $\left(k^{\mathord{\text{numInfPlaces}}\left(E\right)}\right)^{2}$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{NumberField.IsCMField}}\left(E\right)\right],\; k\in \mathbb{N}, \\
\mathord{\text{genIndex}}\left(\left(k : \mathord{\text{𝔸f}}\left(E\right)\right)\right) = \left(k^{\mathord{\text{numInfPlaces}}\left(E\right)}\right)^{2}
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
lemma genIndex_natCast [NumberField.IsCMField E]
    (k : ℕ) : genIndex (k : 𝔸f E) = (k ^ numInfPlaces E) ^ 2
```

## `Filling.submoduleIndex_dvd_of_le`

**Lemma**

assuming $D$ is less than or equal to $\mathord{\text{K.comap}}\left(P\right)$ (denoted by $h$) and $K'$ is less than or equal to $\mathord{\text{M.map}}\left(P\right) \sqcup K$ (denoted by $h'$), $\mathord{\text{submoduleIndex}}\left(K, K'\right)$ divides $\mathord{\text{submoduleIndex}}\left(D, M\right)$.

$$
\begin{gathered}
\forall\, h : D \le \mathord{\text{K.comap}}\left(P\right),\; h' : K' \le \mathord{\text{M.map}}\left(P\right) \sqcup K, \\
\mathord{\text{submoduleIndex}}\left(K, K'\right) \mid \mathord{\text{submoduleIndex}}\left(D, M\right)
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
lemma Filling.submoduleIndex_dvd_of_le (h : D ≤ K.comap P) (h' : K' ≤ M.map P ⊔ K) :
  submoduleIndex K K' ∣ submoduleIndex D M
```

## `ne_zero_and_le_of_dvd`

**Lemma**

For any parameter $a$, $b$, if $b$ does not equal $0$ and $a$ divides $b$, then $a$ does not equal $0$ and $a$ is less than or equal to $b$.

$$
\begin{gathered}
\forall\, a, b, \\
b \ne 0\;\Longrightarrow \\
a \mid b\;\Longrightarrow \\
a \ne 0 \land a \le b
\end{gathered}
$$

**Lean declaration (line 38)**

```lean
lemma ne_zero_and_le_of_dvd {a b} : b ≠ 0 → a ∣ b → a ≠ 0 ∧ a ≤ b
```

## `genIndex_det_conj`

**Lemma**

assuming an instance of $\mathord{\text{IsTopologicalRing}}\left(A\right)$ is available and an instance of $\mathord{\text{LocallyCompactSpace}}\left(A\right)$ is available and an instance of $\mathord{\text{PolishSpace}}\left(A\right)$ is available, $\mathord{\text{genIndex}}\left(\left(\mathord{\text{Jᴴ}} \cdot H \cdot J\right).\mathord{\text{det}}\right)$ equals $\mathord{\text{genIndex}}\left(\mathord{\text{H.det}}\right) \cdot \mathord{\text{genIndex}}\left(\mathord{\text{J.det}}\right)^{2}$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsTopologicalRing}}\left(A\right)\right],\; \left[\mathord{\text{LocallyCompactSpace}}\left(A\right)\right],\; \left[\mathord{\text{PolishSpace}}\left(A\right)\right], \\
\mathord{\text{genIndex}}\left(\left(\mathord{\text{Jᴴ}} \cdot H \cdot J\right).\mathord{\text{det}}\right) = \mathord{\text{genIndex}}\left(\mathord{\text{H.det}}\right) \cdot \mathord{\text{genIndex}}\left(\mathord{\text{J.det}}\right)^{2}
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma genIndex_det_conj [IsTopologicalRing A] [LocallyCompactSpace A] [PolishSpace A] :
    genIndex (Jᴴ * H * J).det =
  genIndex H.det * genIndex J.det ^ 2
```

## `genIndex_det_conj_of_isIntMatrix`

**Lemma**

For any parameter of type $\mathord{\text{IsIntMatrix}}\left(R, n\right)$ $\mathord{\text{hx}}$, parameter of type $\mathord{\text{IsIntMatrix}}\left(R, l\right)$ $\mathord{\text{hy}}$, assuming an instance of $\mathord{\text{IsTopologicalRing}}\left(A\right)$ is available and an instance of $\mathord{\text{LocallyCompactSpace}}\left(A\right)$ is available and an instance of $\mathord{\text{PolishSpace}}\left(A\right)$ is available and $l \cdot n$ equals $1$ (denoted by $i$) and $n \cdot l$ equals $1$ (denoted by $h$), $\mathord{\text{genIndex}}\left(\mathord{\text{H.det}}\right)$ equals $\mathord{\text{genIndex}}\left(\left(\mathord{\text{nᴴ}} \cdot H \cdot n\right).\mathord{\text{det}}\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsTopologicalRing}}\left(A\right)\right],\; \left[\mathord{\text{LocallyCompactSpace}}\left(A\right)\right],\; \left[\mathord{\text{PolishSpace}}\left(A\right)\right],\; \mathord{\text{hx}} : \mathord{\text{IsIntMatrix}}\left(R, n\right),\; \mathord{\text{hy}} : \mathord{\text{IsIntMatrix}}\left(R, l\right),\; i : l \cdot n = 1,\; h : n \cdot l = 1, \\
\mathord{\text{genIndex}}\left(\mathord{\text{H.det}}\right) = \mathord{\text{genIndex}}\left(\left(\mathord{\text{nᴴ}} \cdot H \cdot n\right).\mathord{\text{det}}\right)
\end{gathered}
$$

**Lean declaration (line 53)**

```lean
lemma genIndex_det_conj_of_isIntMatrix [IsTopologicalRing A] [LocallyCompactSpace A] [PolishSpace A]
    (hx : IsIntMatrix R n) (hy : IsIntMatrix R l) (i :
  l * n = 1) (h : n * l = 1) :
  genIndex H.det = genIndex (nᴴ * H * n).det
```

## `exists_isPrimitiveMatrix_mul_fromBlocks`

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 60)**

```lean
lemma exists_isPrimitiveMatrix_mul_fromBlocks (m : Matrix π (σ ⊕ τ) A) : HasLeftInv m → ∃ᵉ
  (a : GL σ A) (e : GL τ A) (z), IsPrimitiveMatrix R (m * fromBlocks a.1 z 0 e.1) :=
  (have ⟨b, _, h⟩ := ad.isValuationPair.exists_isPrimitiveMatrix_mul · (0 ⊕ᵥ 1)
  have e := (by aesop : toBlocks₂₁ _ = 0) ▸ b.1.fromBlocks_toBlocks
  (isUnit_fromBlocks_zero₂₁'.1 ⟨b, e.symm⟩).elim (⟨·.unit, ·.unit, _, e ▸ h⟩))
```

## `exists_preimageLattice_eq_colLattice`

> For an adelic pair R ⊂ A and a left invertible matrix m over A, there is an invertible a
> whose columns span {y | my integral} over R, with ma primitive over R.

**Lemma**

For any parameter of type $\mathord{\text{HasLeftInv}}\left(m\right)$ $h$, There exists parameter of type $\mathord{\text{GL}}\left(\sigma, A\right)$ $a$ such that $\mathord{\text{preimageLattice}}\left(R, m\right)$ equals $\mathord{\text{colLattice}}\left(R, \mathord{\text{a.1}}\right)$ and $\mathord{\text{IsPrimitiveMatrix}}\left(R, m \cdot \mathord{\text{a.1}}\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{HasLeftInv}}\left(m\right), \\
\exists\, a : \mathord{\text{GL}}\left(\sigma, A\right),\quad \mathord{\text{preimageLattice}}\left(R, m\right) = \mathord{\text{colLattice}}\left(R, \mathord{\text{a.1}}\right) \land \mathord{\text{IsPrimitiveMatrix}}\left(R, m \cdot \mathord{\text{a.1}}\right)
\end{gathered}
$$

**Lean declaration (line 68)**

```lean
lemma exists_preimageLattice_eq_colLattice (h : HasLeftInv m) : ∃ a : GL σ A, preimageLattice R m =
  colLattice R a.1 ∧ IsPrimitiveMatrix R (m * a.1)
```

## `Filling.jacobi_perp_discriminant`

> Let J be unimodular, F integral, n primitive, FᴴJn = 0 with complementary sizes, N =
> Gram(F|p) plus c on the p-block, and F left invertible or [det N] ≠ 0. Then n^⊥ ⊆ span F and
> [det nᴴ(J + c⁻¹JppᴴJ)n]·i²·[c]^|ρ| = [det N], i = [{y | Fy integral} : R^σ].

**Lemma**

For any parameter $N$, parameter of type $\mathord{\text{IsUnimodular}}\left(R, J\right)$ $\mathord{\text{hJ}}$, parameter of type $\mathord{\text{IsIntMatrix}}\left(R, F\right)$ $\mathord{\text{hF}}$, parameter of type $\mathord{\text{IsPrimitiveMatrix}}\left(R, n\right)$ $\mathord{\text{hn}}$, parameter of type $\mathord{\text{Matrix}}\left(\pi, \rho, A\right)$ $p$, parameter of type $\mathord{\text{Aˣ}}$ $c$, assuming an instance of $\mathord{\text{IsTopologicalRing}}\left(A\right)$ is available and an instance of $\mathord{\text{LocallyCompactSpace}}\left(A\right)$ is available and an instance of $\mathord{\text{PolishSpace}}\left(A\right)$ is available and $\mathord{\text{Fᴴ}} \cdot J \cdot n$ equals $0$ (denoted by $\mathord{\text{hFn}}$) and $\mathord{\text{card}}\left(\pi\right)$ equals $\mathord{\text{card}}\left(\sigma\right) + \mathord{\text{card}}\left(\tau\right)$ (denoted by $\mathord{\text{hπ}}$) and $N$ equals $\mathord{\text{fromCols}}\left(F, p, \mathord{\text{ᴴ}}\right) \cdot J \cdot \mathord{\text{fromCols}}\left(F, p\right) + \mathord{\text{fromBlocks}}\left(0, 0, 0, c \cdot 1\right)$ (denoted by $\mathord{\text{hN}}$) and $\mathord{\text{HasLeftInv}}\left(F\right)$ holds or $\mathord{\text{genIndex}}\left(\mathord{\text{N.det}}\right)$ does not equal $0$ (denoted by $q$), (For any parameter $u$, if $\mathord{\text{nᴴ}} \cdot \mathord{\text{ᵥ}}\left(J\right) \cdot \mathord{\text{ᵥ}}\left(u\right)$ equals $0$, then There exists parameter $v$ such that $F \cdot \mathord{\text{ᵥ}}\left(v\right)$ equals $u$) and $\mathord{\text{genIndex}}\left(\left(\mathord{\text{nᴴ}} \cdot \left(J + c^{-1} \cdot \left(J \cdot p \cdot \mathord{\text{pᴴ}} \cdot J\right)\right) \cdot n\right).\mathord{\text{det}}\right) \cdot \mathord{\text{submoduleIndex}}\left(\mathord{\text{intVectors}}\,\ldots, \mathord{\text{preimageLattice}}\left(R, F\right)\right)^{2} \cdot \mathord{\text{genIndex}}\left(\mathord{\text{c.1}}\right)^{\mathord{\text{card}}\left(\rho\right)}$ equals $\mathord{\text{genIndex}}\left(\mathord{\text{N.det}}\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsTopologicalRing}}\left(A\right)\right],\; \left[\mathord{\text{LocallyCompactSpace}}\left(A\right)\right],\; \left[\mathord{\text{PolishSpace}}\left(A\right)\right],\; N,\; \mathord{\text{hJ}} : \mathord{\text{IsUnimodular}}\left(R, J\right),\; \mathord{\text{hF}} : \mathord{\text{IsIntMatrix}}\left(R, F\right),\; \mathord{\text{hn}} : \mathord{\text{IsPrimitiveMatrix}}\left(R, n\right),\; \mathord{\text{hFn}} : \mathord{\text{Fᴴ}} \cdot J \cdot n = 0,\; \mathord{\text{hπ}} : \mathord{\text{card}}\left(\pi\right) = \mathord{\text{card}}\left(\sigma\right) + \mathord{\text{card}}\left(\tau\right),\; p : \mathord{\text{Matrix}}\left(\pi, \rho, A\right),\; c : \mathord{\text{Aˣ}},\; \mathord{\text{hN}} : N = \mathord{\text{fromCols}}\left(F, p, \mathord{\text{ᴴ}}\right) \cdot J \cdot \mathord{\text{fromCols}}\left(F, p\right) + \mathord{\text{fromBlocks}}\left(0, 0, 0, c \cdot 1\right),\; q : \mathord{\text{HasLeftInv}}\left(F\right) \lor \mathord{\text{genIndex}}\left(\mathord{\text{N.det}}\right) \ne 0, \\
\left(\forall\, u,\quad \mathord{\text{nᴴ}} \cdot \mathord{\text{ᵥ}}\left(J\right) \cdot \mathord{\text{ᵥ}}\left(u\right) = 0 \Longrightarrow \left(\exists\, v,\quad F \cdot \mathord{\text{ᵥ}}\left(v\right) = u\right)\right) \land \mathord{\text{genIndex}}\left(\left(\mathord{\text{nᴴ}} \cdot \left(J + c^{-1} \cdot \left(J \cdot p \cdot \mathord{\text{pᴴ}} \cdot J\right)\right) \cdot n\right).\mathord{\text{det}}\right) \cdot \mathord{\text{submoduleIndex}}\left(\mathord{\text{intVectors}}\,\ldots, \mathord{\text{preimageLattice}}\left(R, F\right)\right)^{2} \cdot \mathord{\text{genIndex}}\left(\mathord{\text{c.1}}\right)^{\mathord{\text{card}}\left(\rho\right)} = \mathord{\text{genIndex}}\left(\mathord{\text{N.det}}\right)
\end{gathered}
$$

**Lean declaration (line 76)**

```lean
lemma Filling.jacobi_perp_discriminant [IsTopologicalRing A] [LocallyCompactSpace A] [PolishSpace A]
    {N} (hJ : IsUnimodular R J) (hF : IsIntMatrix R F) (hn :
  IsPrimitiveMatrix R n) (hFn : Fᴴ * J * n = 0) (hπ : card π = card σ + card τ) (p : Matrix π ρ A)
  (c : Aˣ) (hN : N = (fromCols F p)ᴴ * J * fromCols F p + fromBlocks 0 0 0 (c • 1)) (q :
  HasLeftInv F ∨ genIndex N.det ≠ 0) : (∀ u, nᴴ *ᵥ J *ᵥ u = 0 → ∃ v, F *ᵥ v = u) ∧
  genIndex (nᴴ * (J + c⁻¹ • (J * p * pᴴ * J)) * n).det * submoduleIndex
  (intVectors ..) (preimageLattice R F) ^ 2 * genIndex c.1 ^ card ρ = genIndex N.det
```

## Lean context

```lean
open AddSubgroup Fintype MatMul Matrix Submodule

variable {E} [Field E] [NumberField E] {A} [CommRing A] {R : Subring A}
  {π σ τ ρ : Type} [Fintype π] [Fintype ρ] {M D K K'} {H J : Matrix π π A}
  {m F : Matrix π σ A} {n : Matrix π τ A} (P : (τ → A) →ₗ[R] σ → A)

attribute [local grind _=_] conjTranspose_mul Matrix.mul_assoc

attribute [local simp] IsIntMatrix fromBlocks_add neg_mulVec sub_eq_add_neg

variable [Fintype σ] [Fintype τ] [StarRing A] [TopologicalSpace A]
  [ad : IsAdelic R] {l : Matrix τ π A}

include R in
```
