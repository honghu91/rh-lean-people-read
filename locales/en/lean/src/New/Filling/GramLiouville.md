# Mathematical notes on `GramLiouville.lean`

Source file `src/New/Filling/GramLiouville.lean`

Declarations identified: 9.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic number theory (textbook or folklore).
> 
> This file: Discriminant of lattice points in a subspace; Liouville inequality for Gram
> determinants.

## `finAdeleMat`

> For a matrix over E, the matrix over the finite adeles of E obtained by embedding each
> entry.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 18)**

```lean
noncomputable abbrev finAdeleMat := M.map ((↑) : E → 𝔸f E)
```

## `finAdeleMat_conjTranspose`

**Lemma**

$\mathord{\text{finAdeleMat}}\left(\mathord{\text{Mᴴ}}\right)$ equals $\mathord{\text{finAdeleMat}}\left(M, \mathord{\text{ᴴ}}\right)$.

$$
\mathord{\text{finAdeleMat}}\left(\mathord{\text{Mᴴ}}\right) = \mathord{\text{finAdeleMat}}\left(M, \mathord{\text{ᴴ}}\right)
$$

**Lean declaration (line 20)**

```lean
lemma finAdeleMat_conjTranspose : finAdeleMat Mᴴ = (finAdeleMat M)ᴴ
```

## `map_conjTranspose`

**Lemma**

For any parameter of type $E \mathbin{\text{→+*}} \mathbb{C}$ $\varphi$, $\mathord{\text{Mᴴ.map}}\left(\varphi\right)$ equals $\mathord{\text{M.map}}\left(\varphi, \mathord{\text{ᴴ}}\right)$.

$$
\begin{gathered}
\forall\, \varphi : E \mathbin{\text{→+*}} \mathbb{C}, \\
\mathord{\text{Mᴴ.map}}\left(\varphi\right) = \mathord{\text{M.map}}\left(\varphi, \mathord{\text{ᴴ}}\right)
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
lemma map_conjTranspose (φ : E →+* ℂ) : Mᴴ.map φ = (M.map φ)ᴴ
```

## `finAdeleMat_smul`

**Lemma**

For any parameter of type $E$ $a$, $\mathord{\text{finAdeleMat}}\left(a \cdot M\right)$ equals $\left(a : \mathord{\text{𝔸f}}\left(E\right)\right) \cdot \mathord{\text{finAdeleMat}}\left(M\right)$.

$$
\begin{gathered}
\forall\, a : E, \\
\mathord{\text{finAdeleMat}}\left(a \cdot M\right) = \left(a : \mathord{\text{𝔸f}}\left(E\right)\right) \cdot \mathord{\text{finAdeleMat}}\left(M\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
@[simp] lemma finAdeleMat_smul (a : E) : finAdeleMat (a • M) = (a :
  𝔸f E) • finAdeleMat M
```

## `mul_eq_zero_of_range_le_ker`

**Lemma**

assuming $\tau$ is a finite type, if $\mathord{\text{colSpan}}\left(y\right)$ is less than or equal to $\mathord{\text{A.mulVecLin.ker}}$, then $A \cdot y$ equals $0$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Fintype}}\left(\tau\right)\right], \\
\mathord{\text{colSpan}}\left(y\right) \le \mathord{\text{A.mulVecLin.ker}}\;\Longrightarrow \\
A \cdot y = 0
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
lemma mul_eq_zero_of_range_le_ker [Fintype τ] : colSpan y ≤ A.mulVecLin.ker →
  A * y = 0
```

## `exists_basis_extend_ker`

> If A x is invertible and a subspace L contains the columns of x, there is a matrix y with
> columns in L and A y = 0 such that the columns of x and y together form a basis of L.

**Lemma**

For any parameter $x$, parameter $L$, assuming $\sigma$ is a finite type and $\left(A \cdot x\right).\mathord{\text{det}}$ does not equal $0$ (denoted by $h$) and $\mathord{\text{colSpan}}\left(x\right)$ is less than or equal to $L$ (denoted by $\mathord{\text{hL}}$), There exists parameter $s$, $y$ such that $\mathord{\text{finrank}}\left(k, \mathord{\text{SubmoduleElem}}\left(L \sqcap \mathord{\text{A.mulVecLin.ker}}\right)\right)$ equals $s$ and ($\mathord{\text{HasLeftInv}}\left(\mathord{\text{x.fromCols}}\left(y\right)\right)$ holds and ($\mathord{\text{colSpan}}\left(\mathord{\text{x.fromCols}}\left(y\right)\right)$ equals $L$ and ($\mathord{\text{colSpan}}\left(y\right)$ is less than or equal to $L$ and ($A \cdot y$ equals $0$ and (For any parameter of type $\mathord{\text{Fin}}\left(s\right) \to k$ $t$, if $y \cdot \mathord{\text{ᵥ}}\left(t\right)$ belongs to $\mathord{\text{colSpan}}\left(x\right)$, then $t$ equals $0$))))).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Fintype}}\left(\sigma\right)\right],\; x,\; h : \left(A \cdot x\right).\mathord{\text{det}} \ne 0,\; L,\; \mathord{\text{hL}} : \mathord{\text{colSpan}}\left(x\right) \le L, \\
\exists\, s, y,\quad \mathord{\text{finrank}}\left(k, \mathord{\text{SubmoduleElem}}\left(L \sqcap \mathord{\text{A.mulVecLin.ker}}\right)\right) = s \land \mathord{\text{HasLeftInv}}\left(\mathord{\text{x.fromCols}}\left(y\right)\right) \land \mathord{\text{colSpan}}\left(\mathord{\text{x.fromCols}}\left(y\right)\right) = L \land \mathord{\text{colSpan}}\left(y\right) \le L \land A \cdot y = 0 \land \left(\forall\, t : \mathord{\text{Fin}}\left(s\right) \to k,\quad y \cdot \mathord{\text{ᵥ}}\left(t\right) \in \mathord{\text{colSpan}}\left(x\right) \Longrightarrow t = 0\right)
\end{gathered}
$$

**Lean declaration (line 33)**

```lean
lemma exists_basis_extend_ker [Fintype σ] {x} (h : (A * x).det ≠ 0) {L} (hL : colSpan x ≤ L) :
    ∃ s y, finrank k (SubmoduleElem (L ⊓ A.mulVecLin.ker)) = s ∧ HasLeftInv (x.fromCols y) ∧ colSpan
  (x.fromCols y) = L ∧ colSpan y ≤ L ∧ A * y = 0 ∧ ∀ t : Fin s → k, y *ᵥ t ∈ colSpan x → t = 0
```

## `sublatticeBasis`

> For left invertible H, a chosen matrix m = ya, with y a basis of V over E, a ∈ GL_s(𝔸_f) and
> Hm primitive over Ô.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 49)**

```lean
@[irreducible] noncomputable def sublatticeBasis (hs : finrank E V = s := by rfl) :
    {m // IsPrimitiveMatrix (Ô E) (H * m) ∧ ∃ᵉ (y : Matrix _ (Fin s) E) (a : GL (Fin s) (𝔸f E)),
  HasLeftInv y ∧ colSpan y = V ∧ m = finAdeleMat y * a.1} :=
  Nonempty.some ((hs ▸ exists_basis_matrix V).elim fun y ⟨i@⟨l, _⟩, e⟩ ↦
  (exists_preimageLattice_eq_colLattice ⟨finAdeleMat l * L, by simp [← L.mul_assoc, *,
  ← Matrix.map_mul]⟩).elim fun a ⟨_, h⟩ ↦ ⟨_, H.mul_assoc _ a.1 ▸ h, y, a, i, e, rfl⟩)
```

## `sublatticeDisc`

> The discriminant √[det mᴴm] of the lattice of adelic points of V that H makes integral, for
> its basis m = `Filling.sublatticeBasis`, with [·] the generalised index `genIndex`.

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 58)**

```lean
noncomputable def sublatticeDisc := √(genIndex
  ((sublatticeBasis u V (s := finrank E V)).1ᴴ * (sublatticeBasis u V).1).det)
```

## `sublatticeDisc_mul_index_sq_le`

> Let n have dim V columns, adelic combinations of vectors of V, with Hn integral, D = [det
> nᴴn] ≠ 0 and the columns of YHn in K. Let i be the index of K in the Ô-span of the columns of YHm,
> m = `Filling.sublatticeBasis`, d = `Filling.sublatticeDisc`. Then (d·i)² ≤ D, d > 0 and i ≥ 1.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 64)**

```lean
lemma sublatticeDisc_mul_index_sq_le (c : s = finrank E V) (e : colSpan x ≤
  V) (w : GL (Fin s) (𝔸f E)) (d : genIndex (finAdeleMat (xᴴ * x)).det * genIndex w.1.det ^ 2 =
  D) (h : D ≠ 0) : let n := H * (finAdeleMat x * w.1); IsIntMatrix (Ô E) n → (∀ j, (Y * n).col j ∈
    K) → let i := submoduleIndex K (colLattice (Ô E) (Y * (H * (sublatticeBasis u V).1)))
    (sublatticeDisc u V * i) ^ 2 ≤ D ∧ 0 < sublatticeDisc u V ∧ 1 ≤ i := by
  subst c d; rw [sublatticeDisc]; obtain ⟨b, ⟨-, l, j, o⟩, y, a, -, t, g⟩ := sublatticeBasis u V
  obtain ⟨B, rfl⟩ := exists_mul_eq_of_col_mem_range (t.ge <| e ⟨_, x.mulVec_single_one ·⟩)
  obtain ⟨A, f⟩ : ∃ A, finAdeleMat (y * B) * w.1 = b * A := ⟨a⁻¹ * finAdeleMat B * w, by simp [*]⟩
  rw [← genIndex_det_conj, show w.1ᴴ * _ * _ = Aᴴ * (bᴴ * b) *
    A by simpa [finAdeleMat_conjTranspose] using congr($fᴴ * $f), genIndex_det_conj, f] at *
  simp [← Matrix.mul_assoc]; intro i k
  obtain ⟨p, A, rfl⟩ := by simpa [genIndex.apply_eq_zero_iff, ← A.isUnit_iff_isUnit_det] using h
  rw [← submoduleIndex_colLattice_intVectors (by simpa [← Matrix.mul_assoc, o] using j.mul i)] at *
  obtain ⟨⟨z, w⟩⟩ := ne_zero_and_le_of_dvd (h <| by simp [·]) (submoduleIndex_dvd_of_le _ (K' :=
    colLattice ..) (colLattice_le k) le_sup_left), genIndex_pos p.unit
  use by grw [mul_pow, w, Real.sq_sqrt]; bound, by simpa, z.pos
```

## Lean context

```lean
open Module MatMul Matrix

namespace Filling

variable {E P σ τ m n k : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Fintype P]
  [Field k] {y : Matrix P τ k} {A : Matrix σ P k} (M : Matrix m n E)

omit [NumberField.IsCMField E] in

variable [Fintype σ]

variable [StablyUnram E] {L : Matrix σ P (𝔸f E)} {H : Matrix P σ (𝔸f E)} (u : L * H = 1)
  (V : Submodule E (σ → E)) {s D K} {x : Matrix σ (Fin s) E} (Y : Matrix τ P (𝔸f E))
```
