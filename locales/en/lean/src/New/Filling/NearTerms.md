# Mathematical notes on `NearTerms.lean`

Source file `src/New/Filling/NearTerms.lean`

Declarations identified: 37.
Declarations shown in the original Lean: 7.

See the Lean context at the end for file-level parameters and notation.

> Lemmas on lattices, strong approximation, freeness and frame data used for near terms.
> 
> Known result: Siegel's lemma over number fields (Bombieri–Vaaler). Here it is stated for lattices in
> the genus of the standard hermitian lattice over a CM field containing the 5040th roots of unity. A
> subspace is cut out by lattice vectors whose norms have product bounded by its discriminant, with a
> crude constant in the degree, the codimension and the root discriminant. Source: E. Bombieri, J.
> Vaaler, On Siegel's lemma, Invent. Math. 73 (1983).
> 
> This file: Siegel's lemma for hermitian lattices; convergence of height zeta function of subspaces.
> Unipotent strong approximation, and its use with freeness on the filling data. Norm identity for
> frames, integrality and size of minors of near terms, numerics.

## `Filling.siegel_lemma`

> Siegel's lemma: a subspace T of E^κ of codimension s is the orthogonal of s nonzero vectors
> X_i of E^κ ∩ uÔ^κ with (∏‖X_i‖)^(2f) ≤ (8fs·rd_E)^(fs)·d, ‖·‖ Euclidean over all f infinite
> places, d the discriminant `Filling.sublatticeDisc` of T ∩ uÔ^κ.
> 
> Known result: Siegel's lemma over number fields (Bombieri–Vaaler).

**Lemma**

For any parameter $E$, parameter $\kappa$, parameter $u$, parameter of type $\mathord{\text{Submodule}}\left(E, \mathord{\text{\_}}\right)$ $T$, parameter $s$, assuming $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available and an instance of $\mathord{\text{StablyUnram}}\left(E\right)$ is available and $\kappa$ is a finite type and $\mathord{\text{finrank}}\left(E, T\right) + s$ equals $\mathord{\text{card}}\left(\kappa\right)$ (denoted by $\mathord{\text{hs}}$), There exists parameter of type $\mathord{\text{Matrix}}\left(\mathord{\text{Fin}}\left(s\right), \kappa, E\right)$ $X$ such that $\mathord{\text{Xᵀᴴ.mulVecLin.ker}}$ equals $T$ and ((For any parameter $i$, $X\left(i\right)$ belongs to $\mathord{\text{stdSpace}}\,\ldots.\mathord{\text{move}}\left(\left(1, u\right)\right).\mathord{\text{baseLattice}}$ and $X\left(i\right)$ does not equal $0$) and $\left(\prod_{i} \left\lVert \mathord{\text{stdSpace}}\,\ldots.\mathord{\text{move}}\left(\left(1, u\right)\right).\mathord{\text{archCoords}}\left(X\left(i\right)\right) \right\rVert\right)^{2 \cdot \mathord{\text{numInfPlaces}}\left(E\right)}$ is less than or equal to $\left(8 \cdot \left(\mathord{\text{numInfPlaces}}\left(E\right) \cdot s\right) \cdot \mathord{\text{rootDiscr}}\left(E\right)\right)^{\mathord{\text{numInfPlaces}}\left(E\right) \cdot s} \cdot \mathord{\text{sublatticeDisc}}\left(\mathord{\text{u.1.3}}, T\right)$).

$$
\begin{gathered}
\forall\, E,\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; \left[\mathord{\text{StablyUnram}}\left(E\right)\right],\; \kappa,\; \left[\mathord{\text{Fintype}}\left(\kappa\right)\right],\; u,\; T : \mathord{\text{Submodule}}\left(E, \mathord{\text{\_}}\right),\; s,\; \mathord{\text{hs}} : \mathord{\text{finrank}}\left(E, T\right) + s = \mathord{\text{card}}\left(\kappa\right), \\
\exists\, X : \mathord{\text{Matrix}}\left(\mathord{\text{Fin}}\left(s\right), \kappa, E\right),\quad \mathord{\text{Xᵀᴴ.mulVecLin.ker}} = T \land \left(\forall\, i,\quad X\left(i\right) \in \mathord{\text{stdSpace}}\,\ldots.\mathord{\text{move}}\left(\left(1, u\right)\right).\mathord{\text{baseLattice}} \land X\left(i\right) \ne 0\right) \land \left(\prod_{i} \left\lVert \mathord{\text{stdSpace}}\,\ldots.\mathord{\text{move}}\left(\left(1, u\right)\right).\mathord{\text{archCoords}}\left(X\left(i\right)\right) \right\rVert\right)^{2 \cdot \mathord{\text{numInfPlaces}}\left(E\right)} \le \left(8 \cdot \left(\mathord{\text{numInfPlaces}}\left(E\right) \cdot s\right) \cdot \mathord{\text{rootDiscr}}\left(E\right)\right)^{\mathord{\text{numInfPlaces}}\left(E\right) \cdot s} \cdot \mathord{\text{sublatticeDisc}}\left(\mathord{\text{u.1.3}}, T\right)
\end{gathered}
$$

**Lean declaration (line 27)**

```lean
lemma Filling.siegel_lemma {E} [Field E] [CMType E] [StablyUnram E] {κ} [Fintype κ] u {T : Submodule
  E _} {s} (hs : finrank E T + s = card κ) : ∃ X : Matrix (Fin s) κ E, Xᵀᴴ.mulVecLin.ker = T ∧
  (∀ i, X i ∈ ((stdSpace ..).move (1, u)).baseLattice ∧ X i ≠ 0) ∧
  (∏ i, ‖((stdSpace ..).move (1, u)).archCoords (X i)‖) ^ (2 * numInfPlaces E) ≤
  (8 * (numInfPlaces E * s) * rootDiscr E) ^ (numInfPlaces E * s) * sublatticeDisc u.1.3 T
```

## `Filling.tsum_sublatticeDisc_inv_le`

> For finite adelic unitary u let d(T) be the discriminant `Filling.sublatticeDisc` of T ∩ uÔ^κ.
> Over all subspaces T of E^κ of codimension s, ∑d(T)^(−(k+1)) ≤ (200fk·rd_E)^(f(k+1)s), where k =
> |κ| and f is the number of infinite places.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 65)**

```lean
lemma Filling.tsum_sublatticeDisc_inv_le {E} [Field E] [CMType E] [StablyUnram E] {κ} [Fintype κ]
  (u : Gf E κ) s : ∑' T : Submodule E _, ite (finrank E T + s =
  card κ) (ENNReal.ofReal (sublatticeDisc u.1.3 T ^ (card κ + 1))⁻¹) 0 ≤ .ofReal
  ((200 * (numInfPlaces E * card κ) * rootDiscr E) ^ (numInfPlaces E * (card κ + 1) * s)) := by
  have O (x : {x ∈ ((stdSpace ..).move (1, u)).baseLattice | x ≠ 0}) :=
    (one_le_firstMinimum).trans (x.2.rec firstMinimum_le)
  choose a b using tsum_inv_pow_le_of_separated one_pos (fun x y _ ↦ by
    simpa using O ⟨x - y, by aesop⟩) O
  grw [(by ring : 200 = (5 / 1 : ℝ) ^ 2 * 8), rootDiscr, mul_assoc, mul_assoc, pow_mul, mul_pow,
    ← pow_mul, ofReal_pow, ← b, ← tsum_mul_right, ofReal_tsum_of_nonneg _ ((a _).mul_right _), ←
    Fin.prod_const, ← tsum_prod_le_prod_tsum, ← tsum_fiberwise _ fun X ↦
    (Subtype.val ∘ X)ᵀᴴ.mulVecLin.ker]
  gcongr; split_ifs with hs
  choose X e h H using siegel_lemma u hs; have := Finset.univ.one_le_prod₀ fun i _ ↦ O ⟨_, h i⟩
  grw [← ENNReal.le_tsum ⟨(⟨_, h ·⟩), e⟩, ← ofReal_prod_of_nonneg, ← one_div,
    sublatticeDisc, div_le_of_le_mul₀] <;> try positivity
  simp [field, Finset.prod_pow, sublatticeDisc, rootDiscr] at *
  grw [← mul_assoc, pow_mul, H, s.le_add_left, hs]
  ring_nf; all_goals simp [mul_add, NeZero.one_le] <;> bound
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{TraceOne}}\left(\mathord{\text{𝔸f}}\left(E\right)\right)$.

$$
\mathord{\text{TraceOne}}\left(\mathord{\text{𝔸f}}\left(E\right)\right)
$$

**Lean declaration (line 89)**

```lean
noncomputable instance : TraceOne (𝔸f E)
```

## `besselU_dense`

> Strong approximation for the unipotent group 𝖴 of the form H^ϱ ⊥ T, with T invertible
> hermitian over E: every open set of matrices containing a finite adelic point of 𝖴 contains
> a rational point of 𝖴.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 94)**

```lean
lemma besselU_dense {T : 𝔰.Form E} [IsHermUnit T] {T' : 𝔰.Form (𝔸f E)} (e : T.splitGram.map (↑) =
  T'.splitGram) : besselU ≤ (T.besselU.map (U.map _ (h :=
  e))).topologicalClosure := have : IsHermUnit T'.splitGram := e ▸ ⟨Matrix.IsHermitian.map
    IsHermUnit.conjTranspose_eq _ fun _ ↦ by simp, IsHermUnit.isUnit.map (RingHom.mapMatrix _)⟩
  (unipotentBelow_eq_besselU .refl).ge.trans (unipotentBelow_induction (C := fun _ x ↦
    x ∈ _) (by simp) (fun l x c _ i ↦ by
    obtain h | h := le_or_gt 𝔰.ϱ l; simpa [eq_one_of_mem_floorGroup_inf c (.inr h)]
    obtain ⟨p, rfl⟩ := exists_eq_heisenbergElem_of_mem (a := ⟨l, h⟩) c
    exact mul_mem (map_mem_closure ((U.isClosedEmbedding_mat IsHermUnit.isUnit).continuous_iff.2 (by
      simp [Function.comp_def, TraceOne.heisenbergElem, eichlerMap]; fun_prop))
      ((DenseRange.piMap fun _ ↦ denseRange_algebraMap_finAdele).prodMap ((show Function.Surjective
      skewPart from (⟨TraceOne.τ * ·.1, by simp [skewPart, ← add_mul]⟩)).denseRange.comp
      denseRange_algebraMap_finAdele (by fun_prop)) _) fun _ ⟨q, k⟩ ↦
      k ▸ ⟨_, unipotentBelow_le_besselU (heisenbergElem_mem_floorUnipotent _ (q.1, skewPart q.2)).2,
      by ext; simp [inclMatrix, U.map, TraceOne.heisenbergElem, eichlerMap, ← e, Matrix.vecMulVec,
      Matrix.vecMul, entrywise, apply_ite (algebraMap ..), apply_ite star,
      TraceOne.τ, -Fintype.sum_sum_type, -splitGram_eq_ite_oppositeIndex]⟩) i) _)
```

## `Filling.unipotentChar_one`

**Lemma**

$\mathord{\text{S.unipotentChar}}\left(1\right)$ equals $1$.

$$
\mathord{\text{S.unipotentChar}}\left(1\right) = 1
$$

**Lean declaration (line 120)**

```lean
@[simp] lemma Filling.unipotentChar_one : S.unipotentChar 1 = 1
```

## `Filling.exists_besselU_approx`

> Strong approximation for 𝖴: for x ∈ 𝖴(𝔸_f) and any y in the finite adelic unitary group,
> some rational u ∈ 𝖴 has y⁻¹ x⁻¹ u y ∈ K(g).

**Lemma**

For any parameter $x$, parameter $y$, assuming $x$ belongs to $\mathord{\text{besselU}}$ (denoted by $\mathord{\text{hx}}$), There exists parameter $u$ such that $u$ belongs to $\mathord{\text{besselU}}$ and $y^{-1} \cdot \left(x^{-1} \cdot \mathord{\text{S.ratToFin}}\left(u\right)\right) \cdot y$ belongs to $\mathord{\text{S.principalLevel}}$.

$$
\begin{gathered}
\forall\, x,\; \mathord{\text{hx}} : x \in \mathord{\text{besselU}},\; y, \\
\exists\, u,\quad u \in \mathord{\text{besselU}} \land y^{-1} \cdot \left(x^{-1} \cdot \mathord{\text{S.ratToFin}}\left(u\right)\right) \cdot y \in \mathord{\text{S.principalLevel}}
\end{gathered}
$$

**Lean declaration (line 125)**

```lean
lemma Filling.exists_besselU_approx {x} (hx : x ∈ besselU) y : ∃ u ∈ besselU,
  y⁻¹ * (x⁻¹ * S.ratToFin u) * y ∈
  S.principalLevel
```

## `Filling.unipotentChar_eq_of_mem_principalLevel`

> If u, v ∈ 𝖴 and h ∈ H are finite adelic points with u⁻¹ h⁻¹ v h ∈ K(g), then the character
> `Filling.unipotentChar` takes the same value at u and v.

**Lemma**

For any parameter $u$, $v$, parameter $g$, assuming $u$ belongs to $\mathord{\text{besselU}}$ (denoted by $\mathord{\text{hu}}$) and $v$ belongs to $\mathord{\text{besselU}}$ (denoted by $\mathord{\text{hv}}$) and $u^{-1} \cdot \left(\mathord{\text{S.inclHFin}}\left(g\right)^{-1} \cdot v \cdot \mathord{\text{S.inclHFin}}\left(g\right)\right)$ belongs to $\mathord{\text{S.principalLevel}}$ (denoted by $\mathord{\text{hk}}$), $\mathord{\text{S.unipotentChar}}\left(v\right)$ equals $\mathord{\text{S.unipotentChar}}\left(u\right)$.

$$
\begin{gathered}
\forall\, u, v,\; \mathord{\text{hu}} : u \in \mathord{\text{besselU}},\; \mathord{\text{hv}} : v \in \mathord{\text{besselU}},\; g,\; \mathord{\text{hk}} : u^{-1} \cdot \left(\mathord{\text{S.inclHFin}}\left(g\right)^{-1} \cdot v \cdot \mathord{\text{S.inclHFin}}\left(g\right)\right) \in \mathord{\text{S.principalLevel}}, \\
\mathord{\text{S.unipotentChar}}\left(v\right) = \mathord{\text{S.unipotentChar}}\left(u\right)
\end{gathered}
$$

**Lean declaration (line 135)**

```lean
lemma Filling.unipotentChar_eq_of_mem_principalLevel {u v} (hu : u ∈ besselU) (hv : v ∈ besselU) g
    (hk : u⁻¹ * ((S.inclHFin g)⁻¹ * v * S.inclHFin g) ∈ S.principalLevel) : S.unipotentChar v =
  S.unipotentChar u
```

## `Filling.eq_and_mem_classUnip_of_besselS`

> Under the standing hypotheses, a rational element γ of the Bessel subgroup S that is a term
> over (c, 1, c') forces c = c' and lies in 𝖴_c(g).

**Lemma**

For any parameter $c$, $d$, $\gamma$, assuming an instance of $\mathord{\text{S.IsAdmissible}}$ is available and $\gamma$ belongs to $\mathord{\text{besselS}}$ (denoted by $h$) and $\mathord{\text{S.termPosition}}\left(c, d, \gamma\right)$ belongs to $\mathord{\text{S.principalLevel}}$ (denoted by $o$), $c$ equals $d$ and $\gamma$ belongs to $\mathord{\text{S.classUnip}}\left(c\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{ok}} : \mathord{\text{S.IsAdmissible}}\right],\; c, d, \gamma,\; h : \gamma \in \mathord{\text{besselS}},\; o : \mathord{\text{S.termPosition}}\left(c, d, \gamma\right) \in \mathord{\text{S.principalLevel}}, \\
c = d \land \gamma \in \mathord{\text{S.classUnip}}\left(c\right)
\end{gathered}
$$

**Lean declaration (line 145)**

```lean
lemma Filling.eq_and_mem_classUnip_of_besselS [ok : S.IsAdmissible] {c d γ} (h : γ ∈ besselS) (o :
  S.termPosition c d γ ∈ S.principalLevel) : c = d ∧ γ ∈ S.classUnip c
```

## `Filling.exists_rat_approx_unipotentChar_eq`

**Lemma**

For any parameter $c$, parameter $u$, assuming $u$ belongs to $\mathord{\text{besselU}}$ (denoted by $\mathord{\text{hu}}$), There exists parameter $\mathord{\text{u₀}}$ such that $\mathord{\text{u₀}}$ belongs to $\mathord{\text{besselU}}$ and ($u^{-1} \cdot \mathord{\text{S.termPosition}}\left(c, c, \mathord{\text{u₀}}\right)$ belongs to $\mathord{\text{S.principalLevel}}$ and $\mathord{\text{S.unipotentChar}}\left(\mathord{\text{S.ratToFin}}\left(\mathord{\text{u₀}}\right)\right)$ equals $\mathord{\text{S.unipotentChar}}\left(u\right)$).

$$
\begin{gathered}
\forall\, c,\; u,\; \mathord{\text{hu}} : u \in \mathord{\text{besselU}}, \\
\exists\, \mathord{\text{u₀}},\quad \mathord{\text{u₀}} \in \mathord{\text{besselU}} \land u^{-1} \cdot \mathord{\text{S.termPosition}}\left(c, c, \mathord{\text{u₀}}\right) \in \mathord{\text{S.principalLevel}} \land \mathord{\text{S.unipotentChar}}\left(\mathord{\text{S.ratToFin}}\left(\mathord{\text{u₀}}\right)\right) = \mathord{\text{S.unipotentChar}}\left(u\right)
\end{gathered}
$$

**Lean declaration (line 152)**

```lean
lemma Filling.exists_rat_approx_unipotentChar_eq c {u} (hu : u ∈ besselU) :
    ∃ u₀ ∈ besselU, u⁻¹ * S.termPosition c c u₀ ∈ S.principalLevel ∧
  S.unipotentChar (S.ratToFin u₀) = S.unipotentChar u
```

## `Filling.exists_besselS_mem_termsOver`

**Lemma**

For any parameter $c$, parameter $\sigma$, assuming an instance of $\mathord{\text{S.IsAdmissible}}$ is available, if $\sigma$ belongs to $\mathord{\text{S.reducedImage}}\left(\mathord{\text{besselS}}\right)$, then There exists parameter $d$ such that There exists parameter $\gamma$ such that $\gamma$ belongs to $\mathord{\text{besselS}}$ and $\gamma$ belongs to $\mathord{\text{S.termsOver}}\left(c, \sigma, d\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{ok}} : \mathord{\text{S.IsAdmissible}}\right],\; c,\; \sigma, \\
\sigma \in \mathord{\text{S.reducedImage}}\left(\mathord{\text{besselS}}\right)\;\Longrightarrow \\
\exists\, d,\quad \exists\, \gamma,\quad \gamma \in \mathord{\text{besselS}} \land \gamma \in \mathord{\text{S.termsOver}}\left(c, \sigma, d\right)
\end{gathered}
$$

**Lean declaration (line 158)**

```lean
lemma Filling.exists_besselS_mem_termsOver [ok : S.IsAdmissible] c {σ} :
    σ ∈ S.reducedImage besselS → ∃ d, ∃ γ ∈ besselS, γ ∈ S.termsOver c σ d
```

## `Filling.eq_one_of_reduceAt_eq_one`

> Freeness: for rank n ≤ |κ|, a rational element γ of the
> standard unitary group U(n) is 1 if, for some finite adelic g, g⁻¹γg is integral and
> congruent to 1 modulo every chosen place above the prime q_i.

**Lemma**

For any parameter $n$, parameter $i$, parameter $\gamma$, $g$, parameter $\mathord{\text{hk}}$, assuming an instance of $\mathord{\text{StablyUnram}}\left(E\right)$ is available and an instance of $\mathord{\text{Fintype}}.\{\text{0}\}\left(n\right)$ is available and $\mathord{\text{Fintype.card}}\left(n\right)$ is less than or equal to $\mathord{\text{𝔰.k}}$ (denoted by $\mathord{\text{hn}}$) and For any parameter of type $\mathord{\text{S.chosenPlaces}}\left(i\right)$ $w$, $\mathord{\text{Kf.reduceAt}}\left(w, \left\langle g^{-1} \cdot \mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{embFin}}\left(\gamma\right) \cdot g, \mathord{\text{hk}} \right\rangle\right)$ equals $1$ (denoted by $h$), $\gamma$ equals $1$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{StablyUnram}}\left(E\right)\right],\; n,\; \left[\mathord{\text{Fintype}}.\{\text{0}\}\left(n\right)\right],\; \mathord{\text{hn}} : \mathord{\text{Fintype.card}}\left(n\right) \le \mathord{\text{𝔰.k}},\; i,\; \gamma, g,\; \mathord{\text{hk}},\; h : \forall\, w : \mathord{\text{S.chosenPlaces}}\left(i\right),\quad \mathord{\text{Kf.reduceAt}}\left(w, \left\langle g^{-1} \cdot \mathord{\text{stdSpace}}\left(E, n\right).\mathord{\text{embFin}}\left(\gamma\right) \cdot g, \mathord{\text{hk}} \right\rangle\right) = 1, \\
\gamma = 1
\end{gathered}
$$

**Lean declaration (line 170)**

```lean
lemma Filling.eq_one_of_reduceAt_eq_one [StablyUnram E] {n} [Fintype.{0} n] (hn : Fintype.card n ≤
  𝔰.k) i {γ g} hk (h : ∀ w : S.chosenPlaces i,
  Kf.reduceAt w ⟨g⁻¹ * (stdSpace E n).embFin γ * g, hk⟩ = 1) : γ = 1
```

## `frameImage_mul`

**Lemma**

$\mathord{\text{frameImage}}\left(s \cdot s'\right)$ equals $\mathord{\text{s.1.1}} \cdot \mathord{\text{frameImage}}\left(\mathord{\text{s'.1.1}}\right)$.

$$
\mathord{\text{frameImage}}\left(s \cdot s'\right) = \mathord{\text{s.1.1}} \cdot \mathord{\text{frameImage}}\left(\mathord{\text{s'.1.1}}\right)
$$

**Lean declaration (line 187)**

```lean
lemma frameImage_mul : frameImage (s * s') = s.1.1 * frameImage s'.1.1
```

## `frameImage_mul_of_mem_besselU0`

**Lemma**

if $u$ belongs to $\mathord{\text{besselU0}}$, then $\mathord{\text{frameImage}}\left(\left(\gamma \cdot u\right).1.1\right)$ equals $\mathord{\text{frameImage}}\left(\gamma\right)$.

$$
\begin{gathered}
u \in \mathord{\text{besselU0}}\;\Longrightarrow \\
\mathord{\text{frameImage}}\left(\left(\gamma \cdot u\right).1.1\right) = \mathord{\text{frameImage}}\left(\gamma\right)
\end{gathered}
$$

**Lean declaration (line 189)**

```lean
lemma frameImage_mul_of_mem_besselU0 : u ∈ besselU0 → frameImage (γ * u).1.1 =
  frameImage γ
```

## `frameImage_inv_mul_eq_iff`

**Lemma**

$\mathord{\text{frameImage}}\left(\left(s^{-1} \cdot s'\right).1.1\right)$ equals $\mathord{\text{frameImage}}\left(1\right)$ if and only if $\mathord{\text{frameImage}}\left(\mathord{\text{s.1.1}}\right)$ equals $\mathord{\text{frameImage}}\left(s'\right)$.

$$
\mathord{\text{frameImage}}\left(\left(s^{-1} \cdot s'\right).1.1\right) = \mathord{\text{frameImage}}\left(1\right) \iff \mathord{\text{frameImage}}\left(\mathord{\text{s.1.1}}\right) = \mathord{\text{frameImage}}\left(s'\right)
$$

**Lean declaration (line 192)**

```lean
lemma frameImage_inv_mul_eq_iff : frameImage (s⁻¹ * s').1.1 = frameImage 1 ↔ frameImage s.1.1 =
  frameImage s'
```

## `star_mul_last_eq_of_frameImage_eq`

**Lemma**

assuming $\mathord{\text{frameImage}}\left(1\right) \cdot \mathord{\text{ᵥ}}\left(x\right)$ equals $\mathord{\text{frameImage}}\left(\mathord{\text{γ.1.1}}\right) \cdot \mathord{\text{ᵥ}}\left(y\right)$ (denoted by $e$), $\mathord{\text{star}}\left(x\left(\mathord{\text{𝔰.top}}\right)\right) \cdot x\left(\mathord{\text{𝔰.top}}\right)$ equals $\mathord{\text{star}}\left(y\left(\mathord{\text{𝔰.top}}\right)\right) \cdot y\left(\mathord{\text{𝔰.top}}\right)$.

$$
\begin{gathered}
\forall\, e : \mathord{\text{frameImage}}\left(1\right) \cdot \mathord{\text{ᵥ}}\left(x\right) = \mathord{\text{frameImage}}\left(\mathord{\text{γ.1.1}}\right) \cdot \mathord{\text{ᵥ}}\left(y\right), \\
\mathord{\text{star}}\left(x\left(\mathord{\text{𝔰.top}}\right)\right) \cdot x\left(\mathord{\text{𝔰.top}}\right) = \mathord{\text{star}}\left(y\left(\mathord{\text{𝔰.top}}\right)\right) \cdot y\left(\mathord{\text{𝔰.top}}\right)
\end{gathered}
$$

**Lean declaration (line 201)**

```lean
lemma star_mul_last_eq_of_frameImage_eq (e : frameImage 1 *ᵥ x = frameImage γ.1.1 *ᵥ y) :
  star (x 𝔰.top) * x 𝔰.top = star (y 𝔰.top) * y 𝔰.top
```

## `frameProducts_mulVec_of_frameImage_eq`

**Lemma**

assuming $\mathord{\text{frameImage}}\left(1\right) \cdot \mathord{\text{ᵥ}}\left(x\right)$ equals $\mathord{\text{frameImage}}\left(\mathord{\text{γ.1.1}}\right) \cdot \mathord{\text{ᵥ}}\left(y\right)$ (denoted by $e$), $\mathord{\text{S.frameProducts}}\left(\gamma\right) \cdot \mathord{\text{ᵥ}}\left(y\right)$ equals $\mathord{\text{Pi.single}}\left(\mathord{\text{𝔰.top}}, -\mathord{\text{S.N}} \cdot x\left(\mathord{\text{𝔰.top}}\right)\right)$.

$$
\begin{gathered}
\forall\, e : \mathord{\text{frameImage}}\left(1\right) \cdot \mathord{\text{ᵥ}}\left(x\right) = \mathord{\text{frameImage}}\left(\mathord{\text{γ.1.1}}\right) \cdot \mathord{\text{ᵥ}}\left(y\right), \\
\mathord{\text{S.frameProducts}}\left(\gamma\right) \cdot \mathord{\text{ᵥ}}\left(y\right) = \mathord{\text{Pi.single}}\left(\mathord{\text{𝔰.top}}, -\mathord{\text{S.N}} \cdot x\left(\mathord{\text{𝔰.top}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 205)**

```lean
lemma frameProducts_mulVec_of_frameImage_eq (e : frameImage 1 *ᵥ x = frameImage γ.1.1 *ᵥ y) :
  S.frameProducts γ *ᵥ y = Pi.single 𝔰.top (-S.N * x 𝔰.top)
```

## `eq_zero_of_ratMiddle_form_eq_zero`

This declaration is shown in the original Lean. Unsupported symbol ⬝.

**Lean declaration (line 209)**

```lean
lemma eq_zero_of_ratMiddle_form_eq_zero (hv : v (.inr ()) = 0) (h : star v ⬝ᵥ S.ratMiddle E *ᵥ
  v = 0) : v = 0 := by simpa [middleGram, *, conj_mul'] using congr(Φ ofNonempty $h)
```

## `norm_sq_middle_part_eq`

> Let t = γf·y be orthogonal to e₁, …, e_ϱ, with h(z, t) = D. Then t has no e*-part,
> z-coordinate −D/N, and X₀-part t₀ with N|t₀|_v² = |D|_v² − N²|y_z|_v² at each infinite v; if
> this is ≤ 0 somewhere, t lies in the span of f.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 215)**

```lean
lemma norm_sq_middle_part_eq {D t} (h : S.frameProducts γ *ᵥ y = Pi.single 𝔰.top D) (e :
  frameImage γ.1.1 *ᵥ y = t) : ((∀ a, t (eStar a) = 0) ∧ -(S.N * t 𝔰.z) = D) ∧
  ∀ v, let s := S.N * ∑ i, ‖Φ v (t (𝔰.indexX₀ i))‖ ^ 2
  s = ‖Φ v D‖ ^ 2 - (S.N * ‖Φ v (y 𝔰.top)‖) ^ 2 ∧ (s ≤ 0 → ∃ x, frameImage 1 *ᵥ x = t) := by
  have := (congr(Φ · $(frameImage_mulVec γ y ▸ U.form_mulVec_mulVec ..)))
  simp_all [↓e, ↓frameImage_one_mulVec, frameGram_eq_frameImage, middleGram, @eq_comm _ _ D,
    ← ofReal_inj]
  use fun _ ↦ ⟨by grind [conj_mul'], (⟨t ∘ 𝔰.besselFrame, by
    simpa [init, @eq_comm E] using ·.antisymm (by positivity)⟩)⟩
```

## `map_termDisc_eq_norm`

**Lemma**

$\Phi\left(v, \mathord{\text{S.termDisc}}\left(\gamma\right)\right)$ equals $\left\lVert \Phi\left(v, \mathord{\text{S.termDisc}}\left(\gamma\right)\right) \right\rVert$.

$$
\Phi\left(v, \mathord{\text{S.termDisc}}\left(\gamma\right)\right) = \left\lVert \Phi\left(v, \mathord{\text{S.termDisc}}\left(\gamma\right)\right) \right\rVert
$$

**Lean declaration (line 225)**

```lean
lemma map_termDisc_eq_norm : Φ v (S.termDisc γ) = ‖Φ v (S.termDisc γ)‖
```

## `hasLevel_last`

**Lemma**

assuming $\mathord{\text{S.termDisc}}\left(\gamma\right)$ does not equal $0$ (denoted by $h$), $\mathord{\text{S.HasLevel}}\left(\mathord{\text{last}}\left(\mathord{\text{\_}}\right), \gamma\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{S.termDisc}}\left(\gamma\right) \ne 0, \\
\mathord{\text{S.HasLevel}}\left(\mathord{\text{last}}\left(\mathord{\text{\_}}\right), \gamma\right)
\end{gathered}
$$

**Lean declaration (line 230)**

```lean
lemma hasLevel_last (h : S.termDisc γ ≠ 0) : S.HasLevel (last _) γ
```

## `gramDiscReal_realFrameGram_ratToInf`

**Lemma**

$\mathord{\text{gramDiscReal}}\left(\mathord{\text{realFrameGram}}\left(\mathord{\text{S.ratToInf}}\left(\gamma, v\right)\right)\right)$ equals $\left(\prod_{a : \mathord{\text{Fin}}\left(\mathord{\text{𝔰.n}}\right)} \mathord{\text{S.frameScaleSq}}\left(v, a\right)\right)^{2} \cdot \left\lVert \Phi\left(v, \mathord{\text{S.termDisc}}\left(\gamma\right)\right) \right\rVert$.

$$
\mathord{\text{gramDiscReal}}\left(\mathord{\text{realFrameGram}}\left(\mathord{\text{S.ratToInf}}\left(\gamma, v\right)\right)\right) = \left(\prod_{a : \mathord{\text{Fin}}\left(\mathord{\text{𝔰.n}}\right)} \mathord{\text{S.frameScaleSq}}\left(v, a\right)\right)^{2} \cdot \left\lVert \Phi\left(v, \mathord{\text{S.termDisc}}\left(\gamma\right)\right) \right\rVert
$$

**Lean declaration (line 233)**

```lean
lemma gramDiscReal_realFrameGram_ratToInf : gramDiscReal (realFrameGram (S.ratToInf γ v)) = (∏ a :
  Fin 𝔰.n, S.frameScaleSq v a) ^ 2 * ‖Φ v (S.termDisc γ)‖
```

## `ratToInf_mem_besselU0`

**Lemma**

For any parameter $v$, assuming $u$ belongs to $\mathord{\text{besselU0}}$ (denoted by $h$), $\mathord{\text{S.ratToInf}}\left(u, v\right)$ belongs to $\mathord{\text{besselU0}}$.

$$
\begin{gathered}
\forall\, h : u \in \mathord{\text{besselU0}},\; v, \\
\mathord{\text{S.ratToInf}}\left(u, v\right) \in \mathord{\text{besselU0}}
\end{gathered}
$$

**Lean declaration (line 238)**

```lean
lemma ratToInf_mem_besselU0 (h : u ∈ besselU0) v : S.ratToInf u v ∈ besselU0
```

## `mul_mem_boxedPoints_iff`

**Lemma**

For any parameter $u$, assuming For any parameter $v$, $u\left(v\right)$ belongs to $\mathord{\text{besselU0}}$ (denoted by $\mathord{\text{hu}}$), $u \cdot y$ belongs to $\mathord{\text{S.boxedPoints}}$ if and only if $y$ belongs to $\mathord{\text{S.boxedPoints}}$.

$$
\begin{gathered}
\forall\, u,\; \mathord{\text{hu}} : \forall\, v,\quad u\left(v\right) \in \mathord{\text{besselU0}}, \\
u \cdot y \in \mathord{\text{S.boxedPoints}} \iff y \in \mathord{\text{S.boxedPoints}}
\end{gathered}
$$

**Lean declaration (line 241)**

```lean
lemma mul_mem_boxedPoints_iff {u} (hu : ∀ v, u v ∈ besselU0) : u * y ∈ S.boxedPoints ↔
  y ∈ S.boxedPoints
```

## `_root_.IsNormalForm.ratToInf`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 245)**

```lean
lemma _root_.IsNormalForm.ratToInf {j} : IsNormalForm j γ → IsNormalForm j (S.ratToInf γ v)
  | ⟨_, hc, h⟩ => ⟨_, by simpa using congr(Φ v $hc), fun a ↦ (by
  choose x y e h using h a ·; let d := (S.basisScale v (𝔰.besselFrame a) / S.basisScale v ·)
  refine ⟨d ∘ 𝔰.besselFrame * Φ v ∘ x,
    d ∘ 𝔰.besselFrame * Φ v ∘ y, ?_, ?_⟩; convert congr(d * Φ v ∘ $e)
  all_goals simp [mulVec_eq_sum, mul_sum]; grind [basisScale_ne_zero])⟩
```

## `termsOver.isIntMatrix_termPosition`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 252)**

```lean
lemma termsOver.isIntMatrix_termPosition : γ ∈ S.termsOver c r c' →
  IsIntMatrix (Ô E) (S.termPosition c c' γ).1.1 | ⟨k, _, e⟩ => e ▸ k.2.isIntMatrix
```

## `classCoord_conj_splitGram`

**Lemma**

For any parameter $c$, $\mathord{\text{S.classCoord}}\left(c, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{S.latMiddle}}\left(\mathord{\text{\_}}\right).\mathord{\text{splitGram}} \cdot \mathord{\text{S.classCoord}}\left(c\right)$ equals $\mathord{\text{S.ratMiddle}}\left(\mathord{\text{\_}}\right).\mathord{\text{splitGram}}$.

$$
\begin{gathered}
\forall\, c, \\
\mathord{\text{S.classCoord}}\left(c, \mathord{\text{ᴴ}}\right) \cdot \mathord{\text{S.latMiddle}}\left(\mathord{\text{\_}}\right).\mathord{\text{splitGram}} \cdot \mathord{\text{S.classCoord}}\left(c\right) = \mathord{\text{S.ratMiddle}}\left(\mathord{\text{\_}}\right).\mathord{\text{splitGram}}
\end{gathered}
$$

**Lean declaration (line 255)**

```lean
lemma classCoord_conj_splitGram c : (S.classCoord c)ᴴ * (S.latMiddle _).splitGram * S.classCoord c =
  (S.ratMiddle _).splitGram
```

## `frameImage_termPosition`

**Lemma**

$\mathord{\text{frameImage}}\left(\mathord{\text{S.termPosition}}\left(c, c', \gamma\right)\right)$ equals $\mathord{\text{S.classCoord}}\left(c\right) \cdot \mathord{\text{finAdeleMat}}\left(\mathord{\text{frameImage}}\left(\mathord{\text{γ.1.1}}\right)\right)$.

$$
\mathord{\text{frameImage}}\left(\mathord{\text{S.termPosition}}\left(c, c', \gamma\right)\right) = \mathord{\text{S.classCoord}}\left(c\right) \cdot \mathord{\text{finAdeleMat}}\left(\mathord{\text{frameImage}}\left(\mathord{\text{γ.1.1}}\right)\right)
$$

**Lean declaration (line 259)**

```lean
lemma frameImage_termPosition : frameImage (S.termPosition c c' γ) = S.classCoord c * finAdeleMat
  (frameImage γ.1.1)
```

## `frameGram_termPosition`

**Lemma**

$\mathord{\text{S.latMiddle}}\left(\mathord{\text{\_}}\right).\mathord{\text{frameGram}}\left(\mathord{\text{S.termPosition}}\left(c, c', \gamma\right)\right)$ equals $\mathord{\text{finAdeleMat}}\left(\mathord{\text{S.frameProducts}}\left(\gamma\right)\right)$.

$$
\mathord{\text{S.latMiddle}}\left(\mathord{\text{\_}}\right).\mathord{\text{frameGram}}\left(\mathord{\text{S.termPosition}}\left(c, c', \gamma\right)\right) = \mathord{\text{finAdeleMat}}\left(\mathord{\text{S.frameProducts}}\left(\gamma\right)\right)
$$

**Lean declaration (line 262)**

```lean
lemma frameGram_termPosition : (S.latMiddle _).frameGram (S.termPosition c c' γ) =
  finAdeleMat (S.frameProducts γ)
```

## `IsNear.mul_of_mem_besselU0`

**Lemma**

For any parameter $u'$, parameter of type $\mathord{\text{S.IsNear}}\left(\gamma\right)$ $h$, assuming $u$ belongs to $\mathord{\text{besselU0}}$ (denoted by $\mathord{\text{hu}}$) and $u'$ belongs to $\mathord{\text{besselU0}}$ (denoted by $\mathord{\text{hu'}}$), $\mathord{\text{S.IsNear}}\left(u \cdot \gamma \cdot u'\right)$ holds.

$$
\begin{gathered}
\forall\, u',\; h : \mathord{\text{S.IsNear}}\left(\gamma\right),\; \mathord{\text{hu}} : u \in \mathord{\text{besselU0}},\; \mathord{\text{hu'}} : u' \in \mathord{\text{besselU0}}, \\
\mathord{\text{S.IsNear}}\left(u \cdot \gamma \cdot u'\right)
\end{gathered}
$$

**Lean declaration (line 268)**

```lean
lemma IsNear.mul_of_mem_besselU0 {u'} (h : S.IsNear γ) (hu : u ∈ besselU0) (hu' : u' ∈ besselU0) :
  S.IsNear (u * γ * u')
```

## `mem_besselS_iff_frameImage`

> An isometry s lies in the Bessel subgroup S if and only if, for every vector f_a of the
> frame (e₁, …, e_ϱ, z), the difference s f_a − f_a lies in the span of the earlier frame
> vectors.

**Lemma**

$s$ belongs to $\mathord{\text{besselS}}$ if and only if (For any parameter $i$, $a$, if $\mathord{\text{a.1}}$ is less than or equal to $\mathord{\text{FI.level}}\left(i\right)$, then $\mathord{\text{frameImage}}\left(\mathord{\text{s.1.1}}, i, a\right)$ equals $\mathord{\text{frameImage}}\left(1, i, a\right)$).

$$
s \in \mathord{\text{besselS}} \iff \left(\forall\, i, a,\quad \mathord{\text{a.1}} \le \mathord{\text{FI.level}}\left(i\right) \Longrightarrow \mathord{\text{frameImage}}\left(\mathord{\text{s.1.1}}, i, a\right) = \mathord{\text{frameImage}}\left(1, i, a\right)\right)
$$

**Lean declaration (line 278)**

```lean
lemma mem_besselS_iff_frameImage : s ∈ besselS ↔ ∀ i a, a.1 ≤ FI.level i → frameImage s.1.1 i a =
  frameImage 1 i a
```

## `pow_le_tailScale`

**Lemma**

For any parameter $e$, assuming $e$ is less than or equal to $10^{5} \cdot \mathord{\text{𝔰.n}}^{9} \cdot \mathord{\text{numInfPlaces}}\left(E\right)$ (denoted by $h$), $\mathord{\text{S.b}}^{e}$ is less than or equal to $\mathord{\text{S.tailScale}}$.

$$
\begin{gathered}
\forall\, e,\; h : e \le 10^{5} \cdot \mathord{\text{𝔰.n}}^{9} \cdot \mathord{\text{numInfPlaces}}\left(E\right), \\
\mathord{\text{S.b}}^{e} \le \mathord{\text{S.tailScale}}
\end{gathered}
$$

**Lean declaration (line 281)**

```lean
lemma pow_le_tailScale {e} (h : e ≤ 10 ^ 5 * 𝔰.n ^ 9 * numInfPlaces E) : S.b ^ e ≤ S.tailScale
```

## `tailScale_pow_four`

**Lemma**

$\mathord{\text{S.tailScale}}^{4}$ equals $\mathord{\text{S.b}}^{\mathord{\text{𝔰.k}} \cdot \mathord{\text{numInfPlaces}}\left(E\right)}$.

$$
\mathord{\text{S.tailScale}}^{4} = \mathord{\text{S.b}}^{\mathord{\text{𝔰.k}} \cdot \mathord{\text{numInfPlaces}}\left(E\right)}
$$

**Lean declaration (line 285)**

```lean
lemma tailScale_pow_four : S.tailScale ^ 4 = S.b ^ (𝔰.k * numInfPlaces E)
```

## `of_size_bounds`

**Lemma**

For any proposition $p$, parameter of type $2 \le \mathord{\text{S.g}} \to 2 \le \mathord{\text{S.tailScale}} \to 1000 \le \mathord{\text{S.b}} \to 2 \le \mathord{\text{S.b}} \to 0 \le \mathord{\text{S.besselEnergy}} \to 0 \le \mathord{\text{S.mainEnergy}} \to 0 < \mathord{\text{S.N}} \to 0 < \mathord{\text{S.unipCovolume}} \to 0 < \mathord{\text{S.b}} \to 1 \le \mathord{\text{S.b}} \to 0 < \mathord{\text{.card}}\left(\mathord{\text{S.reducedImage}}\left(\mathord{\text{besselS}}\right)\right) \to p$ $h$, $p$ holds.

$$
\begin{gathered}
\forall\, p : \mathord{\text{Prop}},\; h : 2 \le \mathord{\text{S.g}} \to 2 \le \mathord{\text{S.tailScale}} \to 1000 \le \mathord{\text{S.b}} \to 2 \le \mathord{\text{S.b}} \to 0 \le \mathord{\text{S.besselEnergy}} \to 0 \le \mathord{\text{S.mainEnergy}} \to 0 < \mathord{\text{S.N}} \to 0 < \mathord{\text{S.unipCovolume}} \to 0 < \mathord{\text{S.b}} \to 1 \le \mathord{\text{S.b}} \to 0 < \mathord{\text{.card}}\left(\mathord{\text{S.reducedImage}}\left(\mathord{\text{besselS}}\right)\right) \to p, \\
p
\end{gathered}
$$

**Lean declaration (line 288)**

```lean
lemma of_size_bounds {p : Prop} (h : 2 ≤ S.g → 2 ≤ S.tailScale → 1000 ≤ S.b → 2 ≤ S.b → 0 ≤
  S.besselEnergy → 0 ≤ S.mainEnergy → 0 < S.N →
  0 < S.unipCovolume → 0 < S.b → 1 ≤ S.b → 0 < .card (S.reducedImage besselS) → p) : p
```

## `IsNear.norm_frameProducts_le`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 295)**

```lean
lemma IsNear.norm_frameProducts_le [S.IsAdmissible] : S.IsNear γ → ‖Φ w (S.frameProducts γ a b)‖ ≤
  S.b ^ (5 * 𝔰.n ^ 2) | ⟨y, h, k⟩ => (by
  obtain ⟨t⟩ := norm_realFrameGram_le_mul (S.ratToInf γ w) (y w) a b, S.thousand_le_b
  simp [boxedPoints, boxSize, forall_and, -forall_fin_succ'] at *
  nth_grw 1 [← one_le_abs_kappa, h.1, k.1, N_le] at t <;> simp [field] at *
  grw [t]; gcongr <;> nlinarith [S.ϱ_le])
```

## `IsNear.norm_map_leadingMinor_le`

**Lemma**

For any parameter of type $\mathord{\text{S.IsNear}}\left(\gamma\right)$ $h$, assuming an instance of $\mathord{\text{S.IsAdmissible}}$ is available, $\left\lVert \Phi\left(w, \mathord{\text{leadingMinor}}\left(\mathord{\text{S.frameProducts}}\left(\gamma\right), l\right)\right) \right\rVert^{2}$ is less than or equal to $\mathord{\text{S.b}}^{11 \cdot \mathord{\text{𝔰.n}}^{3}}$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{S.IsAdmissible}}\right],\; h : \mathord{\text{S.IsNear}}\left(\gamma\right), \\
\left\lVert \Phi\left(w, \mathord{\text{leadingMinor}}\left(\mathord{\text{S.frameProducts}}\left(\gamma\right), l\right)\right) \right\rVert^{2} \le \mathord{\text{S.b}}^{11 \cdot \mathord{\text{𝔰.n}}^{3}}
\end{gathered}
$$

**Lean declaration (line 302)**

```lean
lemma IsNear.norm_map_leadingMinor_le [S.IsAdmissible] (h : S.IsNear γ) : ‖Φ w
  (leadingMinor (S.frameProducts γ) l)‖ ^ 2 ≤ S.b ^ (11 * 𝔰.n ^ 3)
```

## `termsOver.eq_and_mem_classUnip₀`

**Lemma**

For any parameter $d$, assuming an instance of $\mathord{\text{S.IsAdmissible}}$ is available and $u$ belongs to $\mathord{\text{S.termsOver}}\left(c, r, d\right)$ (denoted by $h$) and $\mathord{\text{frameImage}}\left(\gamma\right)$ equals $\mathord{\text{frameImage}}\left(\mathord{\text{u.1.1}}\right)$ (denoted by $e$), $c'$ equals $d$ and $\gamma^{-1} \cdot u$ belongs to $\mathord{\text{S.classUnip₀}}\left(c'\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{S.IsAdmissible}}\right],\; d,\; h : u \in \mathord{\text{S.termsOver}}\left(c, r, d\right),\; e : \mathord{\text{frameImage}}\left(\gamma\right) = \mathord{\text{frameImage}}\left(\mathord{\text{u.1.1}}\right), \\
c' = d \land \gamma^{-1} \cdot u \in \mathord{\text{S.classUnip₀}}\left(c'\right)
\end{gathered}
$$

**Lean declaration (line 309)**

```lean
lemma termsOver.eq_and_mem_classUnip₀ [S.IsAdmissible]
    {d} (h : u ∈ S.termsOver c r d) (e : frameImage γ =
  frameImage u.1.1) : c' = d ∧ γ⁻¹ * u ∈ S.classUnip₀ c'
```

## `isIntegral_frameProducts`

**Lemma**

$\mathord{\text{IsIntegral}}\left(\mathbb{Z}, \mathord{\text{S.frameProducts}}\left(\gamma, a, b\right)\right)$ holds.

$$
\mathord{\text{IsIntegral}}\left(\mathbb{Z}, \mathord{\text{S.frameProducts}}\left(\gamma, a, b\right)\right)
$$

**Lean declaration (line 315)**

```lean
lemma isIntegral_frameProducts : IsIntegral ℤ (S.frameProducts γ a b)
```

## Lean context

```lean
section

open Module ENNReal Fintype MatMul Matrix NumberField Prod Space

section

variable {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] {𝔰 : Shape}

attribute [local simp] Filling.ratToFin_toBesselH Filling.termPosition mul_assoc

end

attribute [local simp] Filling.ratToFin_toBesselH Filling.termPosition mul_assoc

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

end

namespace Filling

open Subgroup Real NumberField Matrix Finset ComplexOrder Complex Fin Classical Nat

variable {R : Type} [CommRing R] [StarRing R] {𝔰 : Shape} {T : 𝔰.Form R} {s s' : T.G} {E : Type}
  [Field E] [CMType E] {S : Filling E 𝔰} {γ u : S.G E} {c : S.Classes} {c' : S.Classes} {r : S.GRes}
  {x : Fin (𝔰.ϱ + 1) → E} {y} (v)

attribute [local simp] frameBox frameDisc funext_iff classBasis toBesselH forall_fin_succ'
  besselLatticeBasis Matrix.mul_apply mul_conj'
  Finset.sum_eq_zero_iff_of_nonneg frameImage_one_mulVec mulVec dotProduct Ne.pos splitGram

attribute [local simp ←] pow_add pow_mul mulVec_mulVec

variable (k : γ ∈ S.termsOver c r c') (l : Fin (𝔰.ϱ + 1 + 1))
  (w : NumberField.InfinitePlace E) (a : Fin (𝔰.ϱ + 1)) (b : Fin (𝔰.ϱ + 1))

include k
```
