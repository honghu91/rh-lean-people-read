# Mathematical notes on `FiniteMultiplier.lean`

Source file `src/Lib/Weil/Construction/FiniteMultiplier.lean`

Declarations identified: 31.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
> result; see Lib.Weil.DualPair.PairSplitting).
> 
> This file: Finite multiplier of the splitting through saturating matrices; multiplicativity, phase,
> lattice index.

## `Sat`

> For a subring S and units g, u of a ring: u and gu lie in S and lu + m·gu = 1 for some l, m
> in S. For matrices this says uΛ = Λ ∩ g⁻¹Λ.

**Definition of the proposition**

$\uparrow u$ belongs to $S$ and ($\mathord{\text{g.1}} \cdot u$ belongs to $S$ and (There exists parameter $l$ such that $l$ belongs to $S$ and (There exists parameter $m$ such that $m$ belongs to $S$ and $u^{-1}$ equals $l + m \cdot g$))).

$$
\uparrow u \in S \land \mathord{\text{g.1}} \cdot u \in S \land \left(\exists\, l,\quad l \in S \land \left(\exists\, m,\quad m \in S \land u^{-1} = l + m \cdot g\right)\right)
$$

**Lean declaration (line 20)**

```lean
def Sat := ↑u ∈ S ∧ g.1 * u ∈ S ∧ ∃ l ∈ S, ∃ m ∈ S, u⁻¹ = l + m * g
```

## `Sat.inv_mul_mem`

**Lemma**

For any parameter $x$, $p$, if $\mathord{\text{Sat}}\left(S, g, u\right)$ holds and ($x$ belongs to $S$ and ($g \cdot x$ belongs to $S$ and $p$ holds)), then $u^{-1} \cdot x$ belongs to $S$.

$$
\begin{gathered}
\forall\, x, p, \\
\mathord{\text{Sat}}\left(S, g, u\right)\;\Longrightarrow \\
x \in S \land g \cdot x \in S \land p\;\Longrightarrow \\
u^{-1} \cdot x \in S
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
lemma Sat.inv_mul_mem x p : Sat S g u → x ∈ S ∧ g * x ∈ S ∧ p → u⁻¹ * x ∈ S
```

## `Sat.map_of_le_comap`

**Lemma**

For any parameter of type $\mathord{\text{Sat}}\left(S, g, u\right)$ $h$, parameter of type $B \mathbin{\text{→+*}} B'$ $f$, parameter $S'$, if $S$ is less than or equal to $\mathord{\text{.comap}}\left(f, S'\right)$, then $\mathord{\text{Sat}}\left(S', \mathord{\text{g.map}}\left(f\right), \mathord{\text{u.map}}\left(f\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{Sat}}\left(S, g, u\right),\; f : B \mathbin{\text{→+*}} B',\; S', \\
S \le \mathord{\text{.comap}}\left(f, S'\right)\;\Longrightarrow \\
\mathord{\text{Sat}}\left(S', \mathord{\text{g.map}}\left(f\right), \mathord{\text{u.map}}\left(f\right)\right)
\end{gathered}
$$

**Lean declaration (line 27)**

```lean
lemma Sat.map_of_le_comap (h : Sat S g u) (f : B →+* B') {S'} : S ≤ .comap f S' → Sat S' (g.map f)
    (u.map f)
```

## `Sat.of_mem`

**Lemma**

if $\uparrow g$ belongs to $S$, then $\mathord{\text{Sat}}\left(S, g, 1\right)$ holds.

$$
\begin{gathered}
\uparrow g \in S\;\Longrightarrow \\
\mathord{\text{Sat}}\left(S, g, 1\right)
\end{gathered}
$$

**Lean declaration (line 30)**

```lean
lemma Sat.of_mem : ↑g ∈ S → Sat S g 1
```

## `mem_subring_matrix_iff`

**Lemma**

For any parameter $x$, $x$ belongs to $\mathord{\text{S.matrix}}$ if and only if (For any parameter of type $\iota$ $i$, $j$, $x\left(i, j\right)$ belongs to $S$).

$$
\begin{gathered}
\forall\, x, \\
x \in \mathord{\text{S.matrix}} \iff \left(\forall\, i, j : \iota,\quad x\left(i, j\right) \in S\right)
\end{gathered}
$$

**Lean declaration (line 37)**

```lean
@[local simp] lemma mem_subring_matrix_iff {x} : x ∈ S.matrix ↔ ∀ i j : ι, x i j ∈ S
```

## `ideleAbs_locFullIdele`

**Lemma**

For any parameter $x$, $\mathord{\text{ideleAbs}}\left(\mathord{\text{locFullIdele}}\left(w, x\right)\right)$ equals $\left\lVert \mathord{\text{x.1}} \right\rVert$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{ideleAbs}}\left(\mathord{\text{locFullIdele}}\left(w, x\right)\right) = \left\lVert \mathord{\text{x.1}} \right\rVert
\end{gathered}
$$

**Lean declaration (line 39)**

```lean
lemma ideleAbs_locFullIdele x : ideleAbs (locFullIdele w x) = ‖x.1‖
```

## `Sat.exists_saturating`

> Every invertible matrix g over the finite adeles has an invertible u related to it by
> `Sat` over integral matrices, the relation expressing uÔ^ι = Ô^ι ∩ g⁻¹Ô^ι.

**Lemma**

There exists parameter $u$ such that $\mathord{\text{Sat}}\left(\mathord{\text{Ô}}\left(E\right).\mathord{\text{matrix}}, g, u\right)$ holds.

$$
\exists\, u,\quad \mathord{\text{Sat}}\left(\mathord{\text{Ô}}\left(E\right).\mathord{\text{matrix}}, g, u\right)
$$

**Lean declaration (line 45)**

```lean
lemma Sat.exists_saturating : ∃ u, Sat (Ô E).matrix g u
```

## `saturatingElem`

> For g in GL_ι(𝔸_f), a chosen u in GL_ι(𝔸_f) with u and gu integral and u⁻¹ = l + mg for some
> integral matrices l, m (`Sat`).

**Definition**

define $\mathord{\text{saturatingElem}}$ as $\mathord{\text{nonempty\_subtype.2}}\left(\mathord{\text{Sat.exists\_saturating}}\left(g\right)\right).\mathord{\text{some}}$.

$$
\mathord{\text{saturatingElem}} = \mathord{\text{nonempty\_subtype.2}}\left(\mathord{\text{Sat.exists\_saturating}}\left(g\right)\right).\mathord{\text{some}}
$$

**Lean declaration (line 52)**

```lean
def saturatingElem := (nonempty_subtype.2 (Sat.exists_saturating g)).some
```

## `Sat.map_evalAt`

**Lemma**

For any parameter of type $\mathord{\text{Sat}}\left(\mathord{\text{Ô}}\left(E\right).\mathord{\text{matrix}}, b, u\right)$ $h$, parameter $w$, $\mathord{\text{Sat}}\left(\mathord{\text{LocInt}}\left(w\right).\mathord{\text{matrix}}, \mathord{\text{b.map}}\left(\mathord{\text{evalAt}}\left(w\right)\right), \mathord{\text{u.map}}\left(\mathord{\text{evalAt}}\left(w\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{Sat}}\left(\mathord{\text{Ô}}\left(E\right).\mathord{\text{matrix}}, b, u\right),\; w, \\
\mathord{\text{Sat}}\left(\mathord{\text{LocInt}}\left(w\right).\mathord{\text{matrix}}, \mathord{\text{b.map}}\left(\mathord{\text{evalAt}}\left(w\right)\right), \mathord{\text{u.map}}\left(\mathord{\text{evalAt}}\left(w\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
lemma Sat.map_evalAt (h : Sat (Ô E).matrix b u) w : Sat (LocInt w).matrix (b.map (evalAt w))
    (u.map (evalAt w))
```

## `chiAdelic`

> The homomorphism x ↦ υ(x)|x|^(−1/2) from the ideles of E to ℂ, with υ the splitting
> character and |x| the idele norm.

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 71)**

```lean
@[local simp] def chiAdelic : (𝔸 E)ˣ →* ℂ :=
  ⟨⟨fun x ↦ υ.1 x * (↑√(ideleAbs x))⁻¹, by simp⟩, by simp [field]⟩
```

## `chiFin`

> The character x ↦ υ(x)|x|^(−1/2) of the finite ideles of E, x being extended by 1 at
> infinity.

**Definition**

define $\mathord{\text{chiFin}}$ as $\mathord{\text{chiAdelic}}\left(\left(E := E\right).\mathord{\text{comp}}, \mathord{\text{finIdeleIncl}}\right)$.

$$
\mathord{\text{chiFin}} = \mathord{\text{chiAdelic}}\left(\left(E := E\right).\mathord{\text{comp}}, \mathord{\text{finIdeleIncl}}\right)
$$

**Lean declaration (line 76)**

```lean
def chiFin := chiAdelic (E := E).comp finIdeleIncl
```

## `chiFin_congr`

**Lemma**

For any parameter of type $\mathord{\text{𝔸f}}\left(E, \mathord{\text{ˣ}}\right)$ $x$, $y$, assuming For any parameter $w$, $v\left(\mathord{\text{x.1}}\left(w\right)\right)$ equals $v\left(\mathord{\text{y.1}}\left(w\right)\right)$ (denoted by $h$), $\mathord{\text{chiFin}}\left(x\right)$ equals $\mathord{\text{chiFin}}\left(y\right)$.

$$
\begin{gathered}
\forall\, x, y : \mathord{\text{𝔸f}}\left(E, \mathord{\text{ˣ}}\right),\; h : \forall\, w,\quad v\left(\mathord{\text{x.1}}\left(w\right)\right) = v\left(\mathord{\text{y.1}}\left(w\right)\right), \\
\mathord{\text{chiFin}}\left(x\right) = \mathord{\text{chiFin}}\left(y\right)
\end{gathered}
$$

**Lean declaration (line 78)**

```lean
lemma chiFin_congr {x y : (𝔸f E)ˣ} (h : ∀ w, v (x.1 w) = v (y.1 w)) : chiFin x = chiFin y
```

## `glMultiplier`

> For g in GL_n(𝔸_f), Δ_f(g) = υ(det λ)|det λ|^(−1/2), λ a chosen invertible matrix with λ, gλ
> integral and lλ + m·gλ = 1, l, m integral.

**Definition**

define $\mathord{\text{glMultiplier}}$ as $\mathord{\text{chiFin}}\left(\mathord{\text{det}}\left(\mathord{\text{saturatingElem}}\left(g\right).1\right)\right)$.

$$
\mathord{\text{glMultiplier}} = \mathord{\text{chiFin}}\left(\mathord{\text{det}}\left(\mathord{\text{saturatingElem}}\left(g\right).1\right)\right)
$$

**Lean declaration (line 83)**

```lean
def glMultiplier := chiFin (det (saturatingElem g).1)
```

## `Sat.v_det_saturatingElem`

> Let u be the matrix chosen by `Sat.exists_saturating` with uÔⁿ = Ôⁿ ∩ b⁻¹Ôⁿ. If y satisfies
> `Sat` over O_w for the component of b at w, then det u at w and det y have the same
> valuation.

**Lemma**

For any parameter $x$, $y$, parameter of type $\mathord{\text{Sat}}\left(\mathord{\text{LocInt}}\left(w\right).\mathord{\text{matrix}}, x, y\right)$ $h$, assuming $\mathord{\text{b.map}}\left(\mathord{\text{evalAt}}\left(w\right)\right)$ equals $x$ (denoted by $e$), $v\left(\mathord{\text{saturatingElem}}\left(b\right).1.1.\mathord{\text{det}}\left(w\right)\right)$ equals $v\left(\mathord{\text{y.1.det}}\right)$.

$$
\begin{gathered}
\forall\, x, y,\; e : \mathord{\text{b.map}}\left(\mathord{\text{evalAt}}\left(w\right)\right) = x,\; h : \mathord{\text{Sat}}\left(\mathord{\text{LocInt}}\left(w\right).\mathord{\text{matrix}}, x, y\right), \\
v\left(\mathord{\text{saturatingElem}}\left(b\right).1.1.\mathord{\text{det}}\left(w\right)\right) = v\left(\mathord{\text{y.1.det}}\right)
\end{gathered}
$$

**Lean declaration (line 89)**

```lean
lemma Sat.v_det_saturatingElem {x y} (e : b.map (evalAt w) = x) (h : Sat (LocInt w).matrix x y) :
    v ((saturatingElem b).1.1.det w) = v y.1.det
```

## `Sat.glMultiplier_eq`

> Let b, u be in GL_n(𝔸_f) with u and bu integral and lu + mbu = 1 for some integral matrices
> l, m. Then Δ_f(b) = χ_f(det u).

**Lemma**

For any parameter of type $\mathord{\text{Sat}}\left(\mathord{\text{Ô}}\left(E\right).\mathord{\text{matrix}}, b, u\right)$ $h$, $\mathord{\text{glMultiplier}}\left(b\right)$ equals $\mathord{\text{chiFin}}\left(\mathord{\text{u.det}}\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{Sat}}\left(\mathord{\text{Ô}}\left(E\right).\mathord{\text{matrix}}, b, u\right), \\
\mathord{\text{glMultiplier}}\left(b\right) = \mathord{\text{chiFin}}\left(\mathord{\text{u.det}}\right)
\end{gathered}
$$

**Lean declaration (line 96)**

```lean
lemma Sat.glMultiplier_eq (h : Sat (Ô E).matrix b u) : glMultiplier b = chiFin u.det
```

## `glMultiplier_inv`

> For an invertible matrix g over the finite adeles, Δ_f(g⁻¹) = υ(det g)|det g|^(−1/2) Δ_f(g).

**Lemma**

$\mathord{\text{glMultiplier}}\left(g^{-1}\right)$ equals $\mathord{\text{chiFin}}\left(\mathord{\text{g.det}}\right) \cdot \mathord{\text{glMultiplier}}\left(g\right)$.

$$
\mathord{\text{glMultiplier}}\left(g^{-1}\right) = \mathord{\text{chiFin}}\left(\mathord{\text{g.det}}\right) \cdot \mathord{\text{glMultiplier}}\left(g\right)
$$

**Lean declaration (line 100)**

```lean
lemma glMultiplier_inv : glMultiplier g⁻¹ = chiFin g.det * glMultiplier g
```

## `glMultiplier_mul_of_mem`

**Lemma**

assuming $k$ belongs to $\mathord{\text{intGL}}\left(\iota, \mathord{\text{Ô}}\left(E\right)\right)$ (denoted by $h$) and $k'$ belongs to $\mathord{\text{intGL}}\left(\iota, \mathord{\text{Ô}}\left(E\right)\right)$ (denoted by $\mathord{\text{\_}}$), $\mathord{\text{glMultiplier}}\left(k \cdot g \cdot k'\right)$ equals $\mathord{\text{glMultiplier}}\left(g\right)$.

$$
\begin{gathered}
\forall\, h : k \in \mathord{\text{intGL}}\left(\iota, \mathord{\text{Ô}}\left(E\right)\right),\; \mathord{\text{\_}} : k' \in \mathord{\text{intGL}}\left(\iota, \mathord{\text{Ô}}\left(E\right)\right), \\
\mathord{\text{glMultiplier}}\left(k \cdot g \cdot k'\right) = \mathord{\text{glMultiplier}}\left(g\right)
\end{gathered}
$$

**Lean declaration (line 104)**

```lean
lemma glMultiplier_mul_of_mem (h : k ∈ intGL ι (Ô E)) (_ : k' ∈ intGL ι (Ô E)) :
  glMultiplier (k * g * k') = glMultiplier g
```

## `Sat.glMultiplier_transpose`

**Lemma**

For any parameter of type $\mathord{\text{Sat}}\left(\mathord{\text{Ô}}\left(E\right).\mathord{\text{matrix}}, b, u\right)$ $h$, assuming $\mathord{\text{b'.1}}$ equals $\mathord{\text{bᵀ}}$ (denoted by $e$), $\mathord{\text{glMultiplier}}\left(b'\right)$ equals $\mathord{\text{chiFin}}\left(\mathord{\text{u.det}}\right)$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{Sat}}\left(\mathord{\text{Ô}}\left(E\right).\mathord{\text{matrix}}, b, u\right),\; e : \mathord{\text{b'.1}} = \mathord{\text{bᵀ}}, \\
\mathord{\text{glMultiplier}}\left(b'\right) = \mathord{\text{chiFin}}\left(\mathord{\text{u.det}}\right)
\end{gathered}
$$

**Lean declaration (line 110)**

```lean
lemma Sat.glMultiplier_transpose (h : Sat (Ô E).matrix b u) (e : b'.1 = bᵀ) : glMultiplier b' =
  chiFin u.det
```

## `glMultiplier_star`

> If b' is the conjugate transpose of the invertible finite adelic matrix b, then Δ_f(b') is
> the complex conjugate of Δ_f(b).

**Lemma**

$\mathord{\text{glMultiplier}}\left(\mathord{\text{star}}\left(b\right)\right)$ equals $\mathord{\text{conj}}\left(\mathord{\text{glMultiplier}}\left(b\right)\right)$.

$$
\mathord{\text{glMultiplier}}\left(\mathord{\text{star}}\left(b\right)\right) = \mathord{\text{conj}}\left(\mathord{\text{glMultiplier}}\left(b\right)\right)
$$

**Lean declaration (line 116)**

```lean
lemma glMultiplier_star : glMultiplier (star b) = conj (glMultiplier b)
```

## `glMultiplier_mul`

> If b, b′ in GL_n(𝔸_f) are such that at every finite place at least one of them has component
> 1, then Δ_f(bb′) = Δ_f(b)Δ_f(b′).

**Lemma**

assuming For any parameter $w$, $\mathord{\text{b.map}}\left(\mathord{\text{evalAt}}\left(w\right)\right)$ equals $1$ or $\mathord{\text{b'.map}}\left(\mathord{\text{evalAt}}\left(w\right)\right)$ equals $1$ (denoted by $h$), $\mathord{\text{glMultiplier}}\left(b \cdot b'\right)$ equals $\mathord{\text{glMultiplier}}\left(b\right) \cdot \mathord{\text{glMultiplier}}\left(b'\right)$.

$$
\begin{gathered}
\forall\, h : \forall\, w,\quad \mathord{\text{b.map}}\left(\mathord{\text{evalAt}}\left(w\right)\right) = 1 \lor \mathord{\text{b'.map}}\left(\mathord{\text{evalAt}}\left(w\right)\right) = 1, \\
\mathord{\text{glMultiplier}}\left(b \cdot b'\right) = \mathord{\text{glMultiplier}}\left(b\right) \cdot \mathord{\text{glMultiplier}}\left(b'\right)
\end{gathered}
$$

**Lean declaration (line 123)**

```lean
lemma glMultiplier_mul (h : ∀ w, b.map (evalAt w) = 1 ∨ b'.map (evalAt w) = 1) :
  glMultiplier (b * b') = glMultiplier b * glMultiplier b'
```

## `glMultiplier_fromBlocks`

> Δ_f is multiplicative on blocks: if an invertible finite adelic matrix G is, after
> reindexing by a bijection e, block diagonal with invertible blocks g and g′, then Δ_f(G) =
> Δ_f(g)Δ_f(g′).

This declaration is shown in the original Lean. Unsupported symbol ⊕.

**Lean declaration (line 131)**

```lean
lemma glMultiplier_fromBlocks g' {n} [Fintype n] (e : n ≃ ι ⊕ κ) {G} (h : G.1 =
  (fromBlocks g.1 0 0 g'.1).submatrix e e) : glMultiplier G = glMultiplier g * glMultiplier g' := by
  obtain ⟨⟨_, _, _, _, c, _⟩, _, _, _, _, d, _⟩ := (saturatingElem g).2, (saturatingElem g').2
  erw [glMultiplier_eq (u := reindexGL e.symm (blockGL (_, _))) ⟨_, _, _, _, (c.fromBlocks 0 0
    d).submatrix e e, _, eq_add_of_sub_eq rfl⟩, ← map_mul]; congr with
  repeat simp_all [reindex_equiv e.symm, inv_fromBlocks_zero₂₁_of_isUnit_iff'] <;> rfl
```

## `glMultiplier_star_inv_mul`

> For b, b′ in GL_ι(𝔸_f) with b′ the conjugate transpose of b⁻¹, one has Δ_f(b′)Δ_f(b) =
> |Δ_f(b)|² · conj χ_f(det b), where χ_f = υ|·|^(−1/2).

**Lemma**

$\mathord{\text{glMultiplier}}\left(\mathord{\text{star}}\left(b^{-1}\right)\right) \cdot \mathord{\text{glMultiplier}}\left(b\right)$ equals $\left\lVert \mathord{\text{glMultiplier}}\left(b\right) \right\rVert^{2} \cdot \mathord{\text{conj}}\left(\mathord{\text{chiFin}}\left(\mathord{\text{b.det}}\right)\right)$.

$$
\mathord{\text{glMultiplier}}\left(\mathord{\text{star}}\left(b^{-1}\right)\right) \cdot \mathord{\text{glMultiplier}}\left(b\right) = \left\lVert \mathord{\text{glMultiplier}}\left(b\right) \right\rVert^{2} \cdot \mathord{\text{conj}}\left(\mathord{\text{chiFin}}\left(\mathord{\text{b.det}}\right)\right)
$$

**Lean declaration (line 140)**

```lean
lemma glMultiplier_star_inv_mul : glMultiplier (star b⁻¹) * glMultiplier b = ‖glMultiplier
  b‖ ^ 2 * conj (chiFin b.det)
```

## `glMultiplier_eq_pow_of_local`

> Let b in GL_ι(𝔸_f) be 1 away from w, and y invertible over E_w with y, b_w y integral and ly
> + m b_w y = 1, l, m integral. Then Δ_f(b) = (υ(ϖ_w)√q_w)^{ord_w det y}, ϖ_w the chosen
> uniformiser.

This declaration is shown in the original Lean. Unsupported term √.

**Lean declaration (line 146)**

```lean
lemma glMultiplier_eq_pow_of_local {y} (h : ∀ x ≠ w, b.map (evalAt x) = 1) (s :
  Sat (LocInt w).matrix (b.map (evalAt w)) y) :
  glMultiplier b = (υ.atUnif w * √w.q) ^ (-(v y.1.det).log).toNat := by
  erw [glMultiplier, chiFin_congr, (chiAdelic.comp (locFullIdele w)).map_pow (uniformizer w)]
  repeat simp +contextual [← and_forall_ne w, h, s.v_det_saturatingElem, det_ne_zero,
    v_det_saturatingElem _ ∘ .of_mem, norm_locField_eq_q_zpow, ideleAbs_locFullIdele,
    WithZero.log_le_iff_le_exp, (v.mem_integer_iff _).1 (IsIntMatrix.det_mem s.1)] <;> rfl
```

## `latticeMeasure_inter_eq_glMultiplier`

> For g in GL_ι(𝔸_f), the set of x in Ô^ι with gx in Ô^ι has volume |Δ_f(g)|⁻², for the Haar
> measure giving Ô^ι mass one.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 156)**

```lean
lemma latticeMeasure_inter_eq_glMultiplier : (latticeMeasure E ι).real
  {x | g *ᵥ x ∈ stdLattice E ι ∧ x ∈ stdLattice E ι} = (‖glMultiplier g‖ ^ 2)⁻¹ := by
  rw [Measure.real, @Set.ext _ {x | _} ((saturatingElem g).1⁻¹.1.mulVec ⁻¹' stdLattice E ι) fun x ↦
    ⟨fun e i ↦ (saturatingElem g).2.inv_mul_mem (replicateCol ι x) True (by aesop) i i, fun e ↦ by
    simpa using! (saturatingElem g).2.symm.imp (IsIntMatrix.mulVec ·.1 e) (IsIntMatrix.mulVec · e)⟩,
    ← Measure.map_apply
    (by fun_prop) isOpen_stdLattice.measurableSet, map_mulVec_haar_finAdele, glMultiplier]
  simp [chiFin, finIdeleAbs]
```

## `finMultiplier`

> For g in the finite adelic unitary group, the number Δ_f(g) = `glMultiplier` of its underlying
> invertible matrix.

**Definition**

define $\mathord{\text{finMultiplier}}$ as $\mathord{\text{glMultiplier}}\left(\mathord{\text{g.1}}\right)$.

$$
\mathord{\text{finMultiplier}} = \mathord{\text{glMultiplier}}\left(\mathord{\text{g.1}}\right)
$$

**Lean declaration (line 169)**

```lean
def finMultiplier := glMultiplier g.1
```

## `finMultiplier_inv`

> For g in the finite adelic unitary group G_f, Δ_f(g⁻¹) is the complex conjugate of Δ_f(g).

**Lemma**

$\mathord{\text{finMultiplier}}\left(g^{-1}\right)$ equals $\mathord{\text{conj}}\left(\mathord{\text{finMultiplier}}\left(g\right)\right)$.

$$
\mathord{\text{finMultiplier}}\left(g^{-1}\right) = \mathord{\text{conj}}\left(\mathord{\text{finMultiplier}}\left(g\right)\right)
$$

**Lean declaration (line 172)**

```lean
lemma finMultiplier_inv : finMultiplier g⁻¹ = conj (finMultiplier g)
```

## `finMultiplier_eq_one_of_mem`

**Lemma**

For any parameter $k$, if $k$ belongs to $\mathord{\text{Kf}}\left(E, \iota\right)$, then $\mathord{\text{finMultiplier}}\left(k\right)$ equals $1$.

$$
\begin{gathered}
\forall\, k, \\
k \in \mathord{\text{Kf}}\left(E, \iota\right)\;\Longrightarrow \\
\mathord{\text{finMultiplier}}\left(k\right) = 1
\end{gathered}
$$

**Lean declaration (line 175)**

```lean
lemma finMultiplier_eq_one_of_mem {k} : k ∈ Kf E ι →
  finMultiplier k = 1
```

## `finMultiplier_ne_zero`

**Lemma**

$\mathord{\text{finMultiplier}}\left(g\right)$ does not equal $0$.

$$
\mathord{\text{finMultiplier}}\left(g\right) \ne 0
$$

**Lean declaration (line 178)**

```lean
lemma finMultiplier_ne_zero : finMultiplier g ≠ 0
```

## `norm_finMultiplier_sq`

> For g in the finite adelic unitary group, |Δ_f(g)|² equals the index of Ô^ι ∩ g⁻¹Ô^ι in Ô^ι.

**Lemma**

$\left\lVert \mathord{\text{finMultiplier}}\left(g\right) \right\rVert^{2}$ equals $\mathord{\text{stdLattice}}\left(E, \iota\right).\mathord{\text{comap}}\left(\mathord{\text{g.1.1.mulVecLin}}\right).\mathord{\text{relIndex}}\left(\mathord{\text{stdLattice}}\left(E, \iota\right)\right)$.

$$
\left\lVert \mathord{\text{finMultiplier}}\left(g\right) \right\rVert^{2} = \mathord{\text{stdLattice}}\left(E, \iota\right).\mathord{\text{comap}}\left(\mathord{\text{g.1.1.mulVecLin}}\right).\mathord{\text{relIndex}}\left(\mathord{\text{stdLattice}}\left(E, \iota\right)\right)
$$

**Lean declaration (line 181)**

```lean
lemma norm_finMultiplier_sq : ‖finMultiplier g‖ ^ 2 =
  ((stdLattice E ι).comap g.1.1.mulVecLin).relIndex (stdLattice E ι)
```

## `upsilon_mul_finMultiplier`

> For g in G_f, υ(det g)·Δ_f(g) is the complex conjugate of Δ_f(g), where det g is read as an
> idele with component 1 at the infinite places.

**Lemma**

$\mathord{\text{υ.1}}\left(\mathord{\text{finIdeleIncl}}\left(\mathord{\text{g.1.det}}\right)\right) \cdot \mathord{\text{finMultiplier}}\left(g\right)$ equals $\mathord{\text{conj}}\left(\mathord{\text{finMultiplier}}\left(g\right)\right)$.

$$
\mathord{\text{υ.1}}\left(\mathord{\text{finIdeleIncl}}\left(\mathord{\text{g.1.det}}\right)\right) \cdot \mathord{\text{finMultiplier}}\left(g\right) = \mathord{\text{conj}}\left(\mathord{\text{finMultiplier}}\left(g\right)\right)
$$

**Lean declaration (line 189)**

```lean
lemma upsilon_mul_finMultiplier : υ.1 (finIdeleIncl g.1.det) * finMultiplier g = conj
  (finMultiplier g)
```

## `finMultiplier_eq_of_supportedOn`

> Let S be a set of finite places disjoint from S̄, and g in G_f supported on S ∪ S̄. If a
> equals g above S and 1 elsewhere, then Δ_f(g) = |Δ_f(a)|² · conj χ_f(det a).

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 195)**

```lean
lemma finMultiplier_eq_of_supportedOn {S} (hS : S.IsConjDisjoint) {g : Gf E ι} (hg :
  g ∈ Gf.supportedOn ι S) : let a := cutGL (idem_mul_self S) g.1; finMultiplier g = ‖glMultiplier
    a‖ ^ 2 * conj (chiFin a.det) := by rw [finMultiplier, congrArg glMultiplier (GL_ext_evalAt _),
  glMultiplier_mul, glMultiplier_star_inv_mul] <;> intro w <;> by_cases w ∈ S <;> by_cases star w ∈
  S <;> simp_all [Gf.atPlace, map_evalAt_cutGL, -coe_units_inv, Units.ext_iff,
  evalAt_star_GL (star_star _), -star_inv, Set.disjoint_left]; apply g.atPlace_star
```

## Lean context

```lean
noncomputable section

section

variable {E ι κ B B' : Type*} [Ring B] [Ring B'] (S : Subring B) (g u : Bˣ)

variable {S g u}

attribute [local simp] Sat add_mul mul_assoc Circle.norm_coe RingHom.map_det IsConcreteLE.le_iff

open MeasureTheory Matrix ComplexConjugate NumberField GeneralLinearGroup WeilData stdLattice Valued
  Sat

variable [Field E] [NumberField E] [Fintype ι] [Fintype κ] {g u b b' k k' : GL ι (𝔸f E)} (w :
  FinPlace E)

variable {w} (g)

end

attribute [local simp] Sat add_mul mul_assoc Circle.norm_coe RingHom.map_det IsConcreteLE.le_iff

open MeasureTheory Matrix ComplexConjugate NumberField GeneralLinearGroup WeilData stdLattice Valued
  Sat

attribute [local simp] mem_subring_matrix_iff

variable {E ι κ B : Type*} [Ring B] {S : Subring B} [Field E] [CMType E] [Fintype ι] [Fintype κ]
  (g : GL ι (𝔸f E)) {u b b' k k' : GL ι (𝔸f E)} {w : FinPlace E} [WeilData E]

omit [WeilData E] in

variable (g : Gf E ι)
```
