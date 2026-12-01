# Mathematical notes on `MahlerForms.lean`

Source file `src/Lib/Adelic/Reduction/MahlerForms.lean`

Declarations identified: 5.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Reduction theory: Mahler-Godement compactness, finite covolume, adelic Minkowski
> theorems (known result; see Lib.Adelic.Reduction.Defs).
> 
> This file: Field elements with bounded denominators and very small conjugates vanish. Compactness in
> adelic GL_n from determinant bound; reduced bases in a compact set. Mahler-Godement criterion core:
> dual reduced bases have finitely many Gram matrices, form varying.

## `exists_eq_zero_of_zpow_mul_mem`

> For a compact set B of adeles there is an integer c such that, for every integer e < c, an
> element a of E that lies in B after multiplication by 2^{−e} at the infinite places is zero.

**Lemma**

For any parameter $B$, parameter of type $\mathord{\text{IsCompact}}\left(B\right)$ $\mathord{\text{hB}}$, There exists integer $c$ such that For any parameter $e$, if $e$ is less than $c$, then For any parameter of type $E$ $a$, if $\left(\mathord{\text{twoAtInfinity}}\left(E\right)^{-e}\right).1 \cdot a$ belongs to $B$, then $a$ equals $0$.

$$
\begin{gathered}
\forall\, B,\; \mathord{\text{hB}} : \mathord{\text{IsCompact}}\left(B\right), \\
\exists\, c\in \mathbb{Z},\quad \forall\, e,\quad e < c \Longrightarrow \left(\forall\, a : E,\quad \left(\mathord{\text{twoAtInfinity}}\left(E\right)^{-e}\right).1 \cdot a \in B \Longrightarrow a = 0\right)
\end{gathered}
$$

**Lean declaration (line 16)**

```lean
lemma exists_eq_zero_of_zpow_mul_mem {B} (hB : IsCompact B) : ∃ c : ℤ, ∀ e < c,
    ∀ {a : E}, (twoAtInfinity E ^ (-e)).1 * a ∈ B → a = 0
```

## `isCompact_setOf_le_ideleAbs_det`

> For a CM field E, a compact set M of n × n matrices over the adeles of E and a real c > 0,
> the set of A in GL_n(𝔸) with matrix in M and idele module |det A| ≥ c is compact.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 28)**

```lean
lemma isCompact_setOf_le_ideleAbs_det {M} (hM : IsCompact M) {c} (hc : 0 < c) :
    IsCompact {A : GL n (𝔸 E) | A.1 ∈ M ∧ c ≤ ideleAbs A.det} := by refine ((pow_unbounded_of_one_lt
      (_ / c) ?_).elim fun N hN ↦ (isClosedEmbedding_embedProduct.isCompact_preimage ((hM.prod
      (isCompact_closedBall_prod_integral.mul ((isCovolOneLattice_ratAdeles.finite_preimage
  ((hM.image_auto (det · * twoAtInfinity E ^ N)).mul isCompact_closedBall_prod_integral)).image
  (toAdele ·⁻¹)).isCompact)).image_auto fun (A, b) ↦ (A, .op ((twoAtInfinity E ^ N * b) •
  A.adjugate)))).of_isClosed_subset (.and hM.isClosed.preimage_of_continuous
  (.preimage_of_continuous isClosed_Ici)) fun (A : GL n _) ⟨a, d⟩ ↦ (exists_ne_zero_inv_mulVec_mem
  (.scalar (Fin 1) A.det * dyadicDiag N) (by simp [ideleAbs_det_dyadicDiag]; grw [← d,
  ← div_lt_iff₀' hc, hN])).elim fun ξ h ↦ have z := (h.1 0).imp_left (·.out.le); ⟨(_, _), ⟨a,
    mul_mem_mul z ⟨ξ 0, ⟨_, ⟨_, a, rfl⟩, _, z, ?_⟩, rfl⟩⟩, ?_⟩) <;> simp_all [dyadicDiag,
  funext_iff, inv_def, mul_assoc, ← map_mul, one_lt_pow₀, Ring.mul_inverse_cancel_left]
```

## `exists_compact_gram_entry`

**Lemma**

For any parameter $M$, $K$, parameter of type $\mathord{\text{IsCompact}}\left(M\right)$ $\mathord{\text{hM}}$, parameter of type $\mathord{\text{IsCompact}}\left(K\right)$ $\mathord{\text{hK}}$, There exists parameter $B$ such that $\mathord{\text{IsCompact}}\left(B\right)$ holds and (For any parameter of type $\mathord{\text{Matrix}}\left(n, n, E\right)$ $J$, parameter $y$, $x$, $Y$, if $\mathord{\text{y.1}}\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{J.map}}\left(\mathord{\text{toAdele}}\right) \cdot \mathord{\text{y.1}}$ belongs to $K$ and $Y$ belongs to $\mathord{\text{profileBases}}\left(M, x, y\right)$, then For any parameter $i$, $j$, $\left(\mathord{\text{twoAtInfinity}}\left(E\right)^{-\left(x\left(i\right) + x\left(j\right)\right)}\right).1 \cdot \left(\mathord{\text{Y.1}}\left(\mathord{\text{ᴴ}}\right) \cdot J \cdot Y\right)\left(i, j\right)$ belongs to $B$).

$$
\begin{gathered}
\forall\, M, K,\; \mathord{\text{hM}} : \mathord{\text{IsCompact}}\left(M\right),\; \mathord{\text{hK}} : \mathord{\text{IsCompact}}\left(K\right), \\
\exists\, B,\quad \mathord{\text{IsCompact}}\left(B\right) \land \left(\forall\, J : \mathord{\text{Matrix}}\left(n, n, E\right),\;y, x, Y,\quad \mathord{\text{y.1}}\left(\mathord{\text{ᴴ}}\right) \cdot \mathord{\text{J.map}}\left(\mathord{\text{toAdele}}\right) \cdot \mathord{\text{y.1}} \in K \Longrightarrow Y \in \mathord{\text{profileBases}}\left(M, x, y\right) \Longrightarrow \left(\forall\, i, j,\quad \left(\mathord{\text{twoAtInfinity}}\left(E\right)^{-\left(x\left(i\right) + x\left(j\right)\right)}\right).1 \cdot \left(\mathord{\text{Y.1}}\left(\mathord{\text{ᴴ}}\right) \cdot J \cdot Y\right)\left(i, j\right) \in B\right)\right)
\end{gathered}
$$

**Lean declaration (line 43)**

```lean
lemma exists_compact_gram_entry {M K} (hM : IsCompact M) (hK : IsCompact K) : ∃ B, IsCompact B ∧
  ∀ {J : Matrix n n E} {y x Y}, y.1ᴴ * J.map toAdele * y.1 ∈ K → Y ∈ profileBases M x y → ∀ i j,
  (twoAtInfinity E ^ (-(x i + x j))).1 * (Y.1ᴴ * J * Y) i j ∈ B
```

## `exists_isCompact_profileBases`

> There are a compact M ⊂ GL_n(𝔸) and c such that each y in GL_n(𝔸) has integers x_j, with
> ∑x_j ≤ c if |det y| ≥ 1, and Y ∈ GL_n(E) with y⁻¹Y·diag(t^{−x_j}) ∈ M; t is 2 at infinity, 1
> elsewhere.

**Lemma**

There exists parameter $M$, $c$ such that $\mathord{\text{IsCompact}}\left(M\right)$ holds and (For any parameter of type $\mathord{\text{GL}}\left(n, \mathord{\text{𝔸}}\left(E\right)\right)$ $y$, There exists parameter $x$ such that There exists parameter $Y$ such that $Y$ belongs to $\mathord{\text{profileBases}}\left(M, x, y\right)$ and (if $1$ is less than or equal to $\mathord{\text{ideleAbs}}\left(\mathord{\text{y.det}}\right)$, then $\sum_{i} x\left(i\right)$ is less than or equal to $c$)).

$$
\exists\, M, c,\quad \mathord{\text{IsCompact}}\left(M\right) \land \left(\forall\, y : \mathord{\text{GL}}\left(n, \mathord{\text{𝔸}}\left(E\right)\right),\quad \exists\, x,\quad \exists\, Y,\quad Y \in \mathord{\text{profileBases}}\left(M, x, y\right) \land \left(1 \le \mathord{\text{ideleAbs}}\left(\mathord{\text{y.det}}\right) \Longrightarrow \sum_{i} x\left(i\right) \le c\right)\right)
$$

**Lean declaration (line 54)**

```lean
lemma exists_isCompact_profileBases : ∃ M c, IsCompact M ∧ ∀ y : GL n (𝔸 E), ∃ x, ∃ Y ∈ profileBases
  M x y, 1 ≤ ideleAbs y.det → ∑ i, x i ≤ c
```

## `exists_finite_gram`

> For compact K ⊂ GL_n(𝔸) there are finite F, compact C: if y*Jy ∈ K, some Y ∈ GL_n(E), d ∈
> E^n have (Y*JY)_{ij} = 0 when d_i, d_j ≠ 1, ((W⁻¹y)_f, y⁻¹Z) ∈ C, (d, Z*JZ) ∈ F, for W =
> (Y*J)⁻¹, Z = W·diag d.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 66)**

```lean
lemma exists_finite_gram {K} (hK : IsCompact K) : ∃ F C, Set.Finite F ∧ IsCompact C ∧ ∀ J y,
  star y * J.map toAdele * y ∈ K → ∃ (Y : GL n E) (d : n → E), let W := (star Y * J)⁻¹
  let Z := W.1 * diagonal d
  (∀ i j : {i // d i ≠ 1}, (Y.1ᴴ * J * Y.1) i j = 0) ∧ ((W⁻¹.map toAdele * y).map (.snd ..),
  y⁻¹.1 * Z.map toAdele) ∈ C ∧ (d, Zᴴ * J * Z) ∈ F := by
  choose M _ hM x Y hY _ using exists_isCompact_profileBases E n
  choose _ hB t using exists_compact_gram_entry hM (hK.image_auto val)
  choose d hd using exists_eq_zero_of_zpow_mul_mem hB
  have : Continuous (.snd .. : 𝔸 E →+* _) := continuous_snd
  have hC := (((hM.image_auto star).mul hK).prod (isCompact_closedBall_prod_integral (E := E)
    (2⁻¹ ^ (d / 2))).matrix).image_auto fun (A, Δ) ↦ (A.map (.snd ..), A⁻¹.1 * Δ)
  refine ⟨_, _, .prod (finite_range (mulIndicator · 0)) (instLatMatrix𝔸RatM.finite_preimage
    ((hC.prod hK).image_auto fun ((_, A), S) ↦ Aᴴ * S * A)), hC, fun J y f ↦ ⟨_, (x y ⁻¹' Iio
    (d / 2)).mulIndicator 0, (hd _ (by grind [mulIndicator]) <| t ⟨_, f, rfl⟩ (hY y) · ·),
    (fun z ↦ ⟨z, ?_, (_, _), ⟨z, f⟩, ?_⟩) ⟨(_, _), ⟨mul_mem_mul ⟨_, hY y, rfl⟩ f, ?_⟩,
    Prod.ext ?_ (inv_mul_cancel_left ..)⟩⟩⟩ <;> simp [dyadicDiag, twoAtInfinity, mul_assoc,
    ← val_inj, mulIndicator, star_eq_conjTranspose, diagonal_mem_matrix_iff,
    ite_mem, zpow_nonneg, ← map_zpow, ← map_inv, field, ← Matrix.map_mul, conjTranspose_nonsing_inv]
```

## Lean context

```lean
open Matrix Set Units

variable {E : Type*} [Field E] [CMType E] {n} [Fintype n]

attribute [local simp ←] Matrix.map_mul map_inv map_zpow

variable (E n) in
```
