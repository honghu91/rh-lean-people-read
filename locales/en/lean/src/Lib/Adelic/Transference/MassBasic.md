# Mathematical notes on `MassBasic.lean`

Source file `src/Lib/Adelic/Transference/MassBasic.lean`

Declarations identified: 16.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Transference theorem: covering radius of a lattice against the first minimum of its
> dual (known result; see Lib.Adelic.QuotientMeasure.Unimodular).
> 
> Part of: Mass formula for unimodular hermitian lattices: ratio of consecutive masses (known result;
> see Lib.SiegelWeil.Mass.MassRatio).
> 
> Part of: Reduction theory: Mahler-Godement compactness, finite covolume, adelic Minkowski theorems
> (known result; see Lib.Adelic.Reduction.Defs).
> 
> This file: Trace dual of a unimodular hermitian lattice; short bases by transference. Effective
> bounded fundamental domain for a CM field in its adeles. Mahler-Godement compactness criterion for
> unitary groups; finite class number for definite spaces. Mass is positive; weighted count of
> norm-one vectors equals mass of rank one less.

## `exists_norm_sub_archCoords_le`

> Covering radius bound: for nonzero d in the different of E, every u in ℂ^{fn} is within
> (2fn)²/λ of a point of 2d⁻¹L. Here L is the lattice of V, embedded by `Space.archCoords`, λ =
> `Space.firstMinimum`, and f counts infinite places.

**Lemma**

For any parameter $d$, parameter $u$, assuming $d$ does not equal $0$ (denoted by $\mathord{\text{hd}}$) and $d$ belongs to $\mathord{\text{differentIdeal}}\left(\mathbb{Z}, \mathord{\text{𝓞}}\left(E\right)\right)$ (denoted by $h$), There exists parameter $a$ such that $a$ belongs to $\mathord{\text{V.baseLattice}}$ and $\left\lVert u - \mathord{\text{V.archCoords}}\left(\frac{2}{\mathord{\text{d.val}}} \cdot a\right) \right\rVert$ is less than or equal to $\frac{\left(2 \cdot \left(\mathord{\text{numInfPlaces}}\left(E\right) \cdot \mathord{\text{card}}\left(n\right)\right)\right)^{2}}{\mathord{\text{V.firstMinimum}}}$.

$$
\begin{gathered}
\forall\, d,\; \mathord{\text{hd}} : d \ne 0,\; h : d \in \mathord{\text{differentIdeal}}\left(\mathbb{Z}, \mathord{\text{𝓞}}\left(E\right)\right),\; u, \\
\exists\, a,\quad a \in \mathord{\text{V.baseLattice}} \land \left\lVert u - \mathord{\text{V.archCoords}}\left(\frac{2}{\mathord{\text{d.val}}} \cdot a\right) \right\rVert \le \frac{\left(2 \cdot \left(\mathord{\text{numInfPlaces}}\left(E\right) \cdot \mathord{\text{card}}\left(n\right)\right)\right)^{2}}{\mathord{\text{V.firstMinimum}}}
\end{gathered}
$$

**Lean declaration (line 33)**

```lean
lemma exists_norm_sub_archCoords_le {d} (hd : d ≠ 0) (h : d ∈ differentIdeal ℤ (𝓞 E)) u :
    ∃ a ∈ V.baseLattice, ‖u - V.archCoords ((2 / d.val) • a)‖ ≤
  (2 * (numInfPlaces E * card n)) ^ 2 / V.firstMinimum
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{differentIdeal}}\left(\mathbb{Z}, \mathord{\text{𝓞}}\left(E\right)\right).\mathord{\text{absNorm}}\ne 0$.

$$
\mathord{\text{differentIdeal}}\left(\mathbb{Z}, \mathord{\text{𝓞}}\left(E\right)\right).\mathord{\text{absNorm}}\ne 0
$$

**Lean declaration (line 67)**

```lean
instance : NeZero (differentIdeal ℤ (𝓞 E)).absNorm
```

## `shortBasisConst`

> The natural number 6N(fn)², f the number of infinite places of E and n the rank: the
> constant in the bound for short bases.

**Abbreviation**

Given parameter $N$, define $\mathord{\text{shortBasisConst}}\left(N\right)$ as $6 \cdot N \cdot \left(\mathord{\text{numInfPlaces}}\left(E\right) \cdot \mathord{\text{card}}\left(n\right)\right)^{2}$.

$$
\mathord{\text{shortBasisConst}}\left(N\right) = 6 \cdot N \cdot \left(\mathord{\text{numInfPlaces}}\left(E\right) \cdot \mathord{\text{card}}\left(n\right)\right)^{2}
$$

**Lean declaration (line 73)**

```lean
noncomputable abbrev shortBasisConst N := 6 * N * (numInfPlaces E * card n) ^ 2
```

## `exists_short_basis`

> For a natural number N ≠ 0 in the different of E, the lattice of V contains a basis of E^n of
> vectors of length at most 6N(fn)²/λ; f counts the infinite places, λ = min(1, first minimum of the
> lattice of V).
> 
> Known result: Transference theorem: covering radius of a lattice against the first minimum of its
> dual.

**Lemma**

For any parameter $N$, assuming $N$ is nonzero and $\uparrow N$ belongs to $\mathord{\text{differentIdeal}}\left(\mathbb{Z}, \mathord{\text{𝓞}}\left(E\right)\right)$ (denoted by $h$), There exists parameter of type $\mathord{\text{GL}}\left(n, E\right)$ $Y$ such that For any parameter $j$, $\mathord{\text{Y.1.col}}\left(j\right)$ belongs to $\mathord{\text{V.latticeBall}}\left(\frac{\mathord{\text{shortBasisConst}}\left(E, n, N\right)}{\mathord{\text{V.firstMinimum}}}\right)$.

$$
\begin{gathered}
\forall\, N,\; \left[N\ne 0\right],\; h : \uparrow N \in \mathord{\text{differentIdeal}}\left(\mathbb{Z}, \mathord{\text{𝓞}}\left(E\right)\right), \\
\exists\, Y : \mathord{\text{GL}}\left(n, E\right),\quad \forall\, j,\quad \mathord{\text{Y.1.col}}\left(j\right) \in \mathord{\text{V.latticeBall}}\left(\frac{\mathord{\text{shortBasisConst}}\left(E, n, N\right)}{\mathord{\text{V.firstMinimum}}}\right)
\end{gathered}
$$

**Lean declaration (line 83)**

```lean
lemma exists_short_basis {N} [NeZero N] (h : ↑N ∈ differentIdeal ℤ (𝓞 E)) : ∃ Y : GL n E, ∀ j,
    Y.1.col j ∈ V.latticeBall (shortBasisConst E n N / V.firstMinimum)
```

## `exists_short_basis_stdSpace`

> Let N ≠ 0 be a natural number in the different of E, g in G_f. Some Y in GL_n(E) has columns in
> the lattice L_g of I_n (g⁻¹Y is integral) and entries of absolute value ≤ 6N(fn)² at every complex
> embedding, f the number of infinite places.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 101)**

```lean
lemma exists_short_basis_stdSpace {N : ℕ} [NeZero N] (h : ↑N ∈ differentIdeal ℤ (𝓞 E)) (g :
  Gf E n) : ∃ Y : GL n E, IsIntMatrix (Ô E) (↑↑g⁻¹ * Y.1.map (↑)) ∧
  ∀ (φ : _ →+* ℂ) i j, ‖φ (Y i j)‖ ≤ shortBasisConst E n N := by
  choose Y a H using ((stdSpace ..).move (1, g)).exists_short_basis h
  use Y, ?_, fun φ i ↦ ?_ <;> try grw [← one_le_firstMinimum, ← norm_apply_le _ (.mk φ, i)] at H
  all_goals simp_all [IsIntMatrix, baseLattice, archCoords, ↓move_vecAtPoint, entrywise,
    ← InfinitePlace.apply]
```

## `exists_rat_near_of_mem_differentIdeal`

> Let d ≠ 0 lie in the different of the CM field E with f infinite places. For z ∈ ℂ^f and a
> finite adele y there is a ∈ E with y − a integral and |z_w − a_w| ≤ (2f)²|d_w| at every
> infinite place w.

**Lemma**

For any parameter $E$, parameter $d$, parameter of type $\mathord{\text{\_}} \to \mathbb{C}$ $z$, parameter $y$, assuming an instance of $\mathord{\text{Field}}.\{\text{0}\}\left(E\right)$ is available and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available and $d$ does not equal $0$ (denoted by $\mathord{\text{hd}}$) and $d$ belongs to $\mathord{\text{differentIdeal}}\left(\mathbb{Z}, \mathord{\text{𝓞}}\left(E\right)\right)$ (denoted by $\mathord{\text{hN'}}$), There exists parameter $a$ such that $y - \mathord{\text{algebraMap}}\left(E, \mathord{\text{\_}}, a\right)$ belongs to $\mathord{\text{Ô}}\left(E\right)$ and (For any parameter $w$, $\left\lVert z\left(w\right) - \Phi\left(w, a\right) \right\rVert$ is less than or equal to $\left(2 \cdot \mathord{\text{numInfPlaces}}\left(E\right)\right)^{2} \cdot \left\lVert \Phi\left(w, d\right) \right\rVert$).

$$
\begin{gathered}
\forall\, E,\; \left[\mathord{\text{Field}}.\{\text{0}\}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; d,\; \mathord{\text{hd}} : d \ne 0,\; \mathord{\text{hN'}} : d \in \mathord{\text{differentIdeal}}\left(\mathbb{Z}, \mathord{\text{𝓞}}\left(E\right)\right),\; z : \mathord{\text{\_}} \to \mathbb{C},\; y, \\
\exists\, a,\quad y - \mathord{\text{algebraMap}}\left(E, \mathord{\text{\_}}, a\right) \in \mathord{\text{Ô}}\left(E\right) \land \left(\forall\, w,\quad \left\lVert z\left(w\right) - \Phi\left(w, a\right) \right\rVert \le \left(2 \cdot \mathord{\text{numInfPlaces}}\left(E\right)\right)^{2} \cdot \left\lVert \Phi\left(w, d\right) \right\rVert\right)
\end{gathered}
$$

**Lean declaration (line 116)**

```lean
lemma exists_rat_near_of_mem_differentIdeal {E} [Field.{0} E] [CMType E] {d} (hd : d ≠ 0)
    (hN' : d ∈ differentIdeal ℤ (𝓞 E)) (z : _ → ℂ) y : ∃ a, y - algebraMap E _ a ∈ Ô E ∧ ∀ w, ‖z w
    - Φ w a‖ ≤ (2 * numInfPlaces E) ^ 2 * ‖Φ w d‖
```

## `Space.exists_short_basis_matrix`

**Lemma**

There exists natural number $c$ such that For any parameter $g$, There exists parameter of type $\mathord{\text{GL}}\left(n, E\right)$ $Y$ such that For any parameter $j$, $\mathord{\text{Y.1.col}}\left(j\right)$ belongs to $\mathord{\text{V.move}}\left(g\right).\mathord{\text{latticeBall}}\left(c \cdot \mathord{\text{V.height}}\left(g\right)\right)$.

$$
\exists\, c\in \mathbb{N},\quad \forall\, g,\quad \exists\, Y : \mathord{\text{GL}}\left(n, E\right),\quad \forall\, j,\quad \mathord{\text{Y.1.col}}\left(j\right) \in \mathord{\text{V.move}}\left(g\right).\mathord{\text{latticeBall}}\left(c \cdot \mathord{\text{V.height}}\left(g\right)\right)
$$

**Lean declaration (line 126)**

```lean
lemma Space.exists_short_basis_matrix : ∃ c : ℕ, ∀ g, ∃ Y : GL n E, ∀ j, Y.1.col j ∈
  (V.move g).latticeBall (c * V.height g)
```

## `Space.exists_isCompact_of_bounded_frame`

> For a compact set C of adelic matrices and a subgroup H of GL_n(E) there is a compact K ⊂ G
> such that every g with x g⁻¹ x⁻¹ r ∈ C for some r in H has x⁻¹γx·g ∈ K for some γ in U(J)(E)
> ∩ H.

**Lemma**

For any parameter $C$, parameter of type $\mathord{\text{IsCompact}}\left(C\right)$ $c$, parameter of type $\mathord{\text{Subgroup}}\left(\mathord{\text{\_}}\right)$ $H$, There exists parameter $K$ such that $\mathord{\text{IsCompact}}\left(K\right)$ holds and (For any parameter $g$, parameter of type $H$ $r$, if $\mathord{\text{V.toRatCoords}}\left(g^{-1}\right).1.1 \cdot \mathord{\text{r.1.1.map}}\left(\mathord{\text{toAdele}}\right)$ belongs to $C$, then There exists parameter $\gamma$ such that $\mathord{\text{V.ratEmbed}}\left(\gamma\right) \cdot g$ belongs to $K$ and $\mathord{\text{γ.1}}$ belongs to $H$).

$$
\begin{gathered}
\forall\, C,\; c : \mathord{\text{IsCompact}}\left(C\right),\; H : \mathord{\text{Subgroup}}\left(\mathord{\text{\_}}\right), \\
\exists\, K,\quad \mathord{\text{IsCompact}}\left(K\right) \land \left(\forall\, g,\;r : H,\quad \mathord{\text{V.toRatCoords}}\left(g^{-1}\right).1.1 \cdot \mathord{\text{r.1.1.map}}\left(\mathord{\text{toAdele}}\right) \in C \Longrightarrow \left(\exists\, \gamma,\quad \mathord{\text{V.ratEmbed}}\left(\gamma\right) \cdot g \in K \land \mathord{\text{γ.1}} \in H\right)\right)
\end{gathered}
$$

**Lean declaration (line 132)**

```lean
lemma Space.exists_isCompact_of_bounded_frame {C} (c : IsCompact C) (H : Subgroup _) :
    ∃ K, IsCompact K ∧ ∀ g (r : H), (V.toRatCoords g⁻¹).1.1 * r.1.1.map toAdele ∈ C → ∃ γ,
  V.ratEmbed γ * g ∈ K ∧ γ.1 ∈ H
```

## `Space.mahler_criterion`

> Mahler's criterion: for every real R there is a compact C ⊂ G such that each g in G of
> height ht(g) ≤ R has a translate γg in C with γ ∈ Γ.
> 
> Known result: Reduction theory: Mahler-Godement compactness, finite covolume, adelic Minkowski
> theorems.

**Lemma**

For any parameter $R$, There exists parameter $C$ such that $\mathord{\text{IsCompact}}\left(C\right)$ holds and (For any parameter $g$, if $\mathord{\text{V.height}}\left(g\right)$ is less than or equal to $R$, then There exists parameter $\gamma$ such that $\gamma$ belongs to $\mathord{\text{V.Γ}}$ and $\gamma \cdot g$ belongs to $C$).

$$
\begin{gathered}
\forall\, R, \\
\exists\, C,\quad \mathord{\text{IsCompact}}\left(C\right) \land \left(\forall\, g,\quad \mathord{\text{V.height}}\left(g\right) \le R \Longrightarrow \left(\exists\, \gamma,\quad \gamma \in \mathord{\text{V.Γ}} \land \gamma \cdot g \in C\right)\right)
\end{gathered}
$$

**Lean declaration (line 147)**

```lean
lemma Space.mahler_criterion R : ∃ C, IsCompact C ∧ ∀ g, V.height g ≤ R → ∃ γ ∈ V.Γ, γ * g ∈
    C
```

## `Space.exists_isCompact_of_definite`

> If all signs of V are equal, G is compact modulo Γ: there is a compact C ⊂ G such that every
> g has γg in C for some γ in Γ.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 156)**

```lean
lemma Space.exists_isCompact_of_definite (h : ∀ i j, s i = s j := by simp) : V.Γ.Cocpt := by
  peel V.mahler_criterion 1; grind [height, inv_le_one₀, one_le_firstMinimum]
```

## `Space.exists_isCompact_finitePart`

**Lemma**

For any parameter of type $\mathord{\text{Space}}\left(E, n, 1\right)$ $V$, $\mathord{\text{V.Γf.Cocpt}}$ holds.

$$
\begin{gathered}
\forall\, V : \mathord{\text{Space}}\left(E, n, 1\right), \\
\mathord{\text{V.Γf.Cocpt}}
\end{gathered}
$$

**Lean declaration (line 159)**

```lean
lemma Space.exists_isCompact_finitePart (V : Space E n 1) : V.Γf.Cocpt
```

## `Space.hasFiniteType_of_isLevel`

**Typeclass instance**

Given parameter $K$, an instance of $\mathord{\text{IsLevel}}\left(K\right)$ is available, provide an instance of $\mathord{\text{HasFiniteType}}\left(\mathord{\text{V.Γf}}, K\right)$.

$$
\mathord{\text{HasFiniteType}}\left(\mathord{\text{V.Γf}}, K\right)
$$

**Lean declaration (line 169)**

```lean
instance Space.hasFiniteType_of_isLevel {K} [l : IsLevel K] : HasFiniteType V.Γf K
```

## `mem_stdRatPoints_iff`

**Lemma**

For any parameter $g$, $g$ belongs to $\mathord{\text{stdSpace}}\left(E', n\right).\mathord{\text{Γf}}$ if and only if (For any parameter $i$, $j$, $\mathord{\text{g.1}}\left(i, j\right)$ belongs to $\mathord{\text{algebraMap}}\left(E', \mathord{\text{\_}}\right).\mathord{\text{range}}$).

$$
\begin{gathered}
\forall\, g, \\
g \in \mathord{\text{stdSpace}}\left(E', n\right).\mathord{\text{Γf}} \iff \left(\forall\, i, j,\quad \mathord{\text{g.1}}\left(i, j\right) \in \mathord{\text{algebraMap}}\left(E', \mathord{\text{\_}}\right).\mathord{\text{range}}\right)
\end{gathered}
$$

**Lean declaration (line 177)**

```lean
lemma mem_stdRatPoints_iff {g} : g ∈ (stdSpace E' n).Γf ↔ ∀ i j,
  g.1 i j ∈ (algebraMap E' _).range
```

## `classSum_stdRatPoints_eq_mass`

**Lemma**

For any parameter $\kappa$, assuming $\kappa$ is a finite type, $\mathord{\text{classSum}}\left(\mathord{\text{stdRatPoints}}, \mathord{\text{Kf}}\left(\mathord{\text{E₁}}, \kappa\right), 1\right)$ equals $\mathord{\text{mass}}\left(\mathord{\text{E₁}}, \mathord{\text{card}}\left(\kappa\right)\right)$.

$$
\begin{gathered}
\forall\, \kappa,\; \left[\mathord{\text{Fintype}}\left(\kappa\right)\right], \\
\mathord{\text{classSum}}\left(\mathord{\text{stdRatPoints}}, \mathord{\text{Kf}}\left(\mathord{\text{E₁}}, \kappa\right), 1\right) = \mathord{\text{mass}}\left(\mathord{\text{E₁}}, \mathord{\text{card}}\left(\kappa\right)\right)
\end{gathered}
$$

**Lean declaration (line 182)**

```lean
lemma classSum_stdRatPoints_eq_mass κ [Fintype κ] : classSum stdRatPoints (Kf E₁ κ) 1 =
  mass E₁ (card κ)
```

## `mass_pos`

> The mass of the genus of the standard lattice of rank l is positive, for every l.

**Lemma**

For any parameter $E$, parameter $l$, assuming $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available, $0$ is less than $\mathord{\text{mass}}\left(E, l\right)$.

$$
\begin{gathered}
\forall\, E,\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; l, \\
0 < \mathord{\text{mass}}\left(E, l\right)
\end{gathered}
$$

**Lean declaration (line 188)**

```lean
lemma mass_pos E [Field E] [CMType E] l : 0 < mass E l
```

## `classSum_card_norm_one_eq_mass`

> For stably unramified E, the class sum for I_{j+1} at level K_0 of the number of vectors y
> in E^{j+1} with y*y = 1 and g⁻¹y integral equals mass_j.

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 192)**

```lean
lemma classSum_card_norm_one_eq_mass [StablyUnram E₁] j :
  classSum stdRatPoints (Kf E₁ (Fin j ⊕ Unit)) (fun g ↦
  ↑{y : _ → E₁ | star y ⬝ᵥ y = 1 ∧ ∀ i, (g⁻¹.1.1 *ᵥ (y ·)) i ∈ Ô E₁}.ncard) = mass E₁ j := by
  have C {R} [CommRing R] [StarRing R] (u : U 1) := (congrArg (@toBlocks₂₂ (Fin j) Unit _ _ R)
    (u.2.trans fromBlocks_one'.symm)).trans (toBlocks_fromBlocks₂₂ ..)
  refine classSum_card_orbit (Gf ..) (Gf ..) _ (blockSumOne.comp (.inl ..)) _ (by simp [U.sum,
    Injective, Gf, Units.ext_iff]) (SetLike.ext fun g ↦ .trans (show (g * 1).1.1ᵀ (.inr ()) = _ ↔ _
    by simp [funext_iff, ← ext_iff]; tauto) ((mem_range_sum (by simp)).1 isUnit_one).symm) ?_
    ?_ (mod_cast fun g ↦ (algebraMap E₁ _).injective.comp_left.injOn.ncard_image) fun g y ↦ ⟨?_, ?_⟩
  iterate 2 simp [↓mem_stdRatPoints_iff, mem_Kf, U.sum, SetLike.ext_iff]
  rintro ⟨y, ⟨_, h'⟩, e⟩
  have ⟨γ, hγ⟩ := witt exists_isUnit_sub_star (by simp) isUnit_one ⟨_,
    C 1⟩ (.of_ne_zero (x := y) (by aesop)) ((C 1).trans (by aesop))
  cases congr($((mul_one _).trans (stdSpace_embFin (γ * 1 :))).1ᵀ _).trans (congr(_ ∘ $hγᵀ ()).trans
    e)
  have ⟨k, s, t⟩ := witt_Ohat_of_orthonormal (C 1) (C (_ * (_ * 1))) (by simp [IsIntMatrix])
    (fun _ ↦ (congr(_ *ᵥ $e) ▸ h') ·)
  use ⟨⟨_, _, rfl⟩, rfl⟩, ⟨k, s⟩, congr($tᵀ _)
  rintro ⟨⟨⟨_, γ, ⟨⟩⟩, H⟩, k, hk⟩
  cases H.symm.trans congr($((mul_one _).trans (stdSpace_embFin γ)).1ᵀ _)
  exact ⟨_, ⟨by simpa using! congr($(C γ) 0 0), (congr($hk ·).subst ((k * 1).2.isIntMatrix _ _))⟩,
    rfl⟩
```

## Lean context

```lean
open Fintype Function Matrix NumberField PiLp QuotientGroup RealInnerProductSpace Space Submodule U

section

variable {E n : Type*} [Field E] [CMType E] [Fintype n] {s : n → ℤˣ}
  (V : Space E n s)

namespace Space

attribute [local simp] Prod.fst_sum Prod.snd_sum vecAtPoint dotProduct stdForm

section

variable {E n : Type*} [Field E] [NumberField E] [Fintype n]

variable (E n) in

end

end Space

variable (V : Space E n s) (E₁ : Type _) [Field E₁] [CMType E₁]

end

variable {E n : Type*} [Field E] [CMType E] [Fintype n] {s : n → ℤˣ} (V : Space E n s) (E₁ : Type _)
  [Field E₁] [CMType E₁] {n : Type*} [Fintype n] (V : Space E n 1) {E' : Type _} [Field E']
  [CMType E']
```
