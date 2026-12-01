# Mathematical notes on `LabelCharacters.lean`

Source file `src/Lib/LocalGL/Shintani/LabelCharacters.lean`

Declarations identified: 51.
Declarations shown in the original Lean: 10.

See the Lean context at the end for file-level parameters and notation.

> Part of: Shintani descent for GL_n(F_q), with the lift named (known result; see
> Lib.LocalGL.Shintani.ShintaniLifting).
> 
> Part of: Green's characters of GL_n(F_q) and the parabolic-induction ring (known result; see
> Lib.LocalGL.Green.LabelDegree).
> 
> This file: Shintani norm via `IsRootChoice`: descent keeps inner products, commutes with induction;
> extension. Frobenius reciprocity for parabolic induction from several diagonal blocks. Shintani
> lifts for GL_n: definition, stability under parabolic induction and pointwise operations.
> Torus-induced character lifts to the semidirect product; Brauer lift has a virtual lift. Green's
> characters with squarefree labels are orthonormal irreducible characters of GL_r(F_q).

## `DescendsOnCoset`

> For every s in E with π(s) = σ and every γ in G with s^{ord σ} = j(γ), h(s) = f(γ).

**Definition of the proposition**

For any parameter of type $G \to E$ $j$, parameter of type $E \to \mathbb{C}$ $h$, parameter of type $G \to \mathbb{C}$ $f$, For any parameter $s$, $\gamma$, if $\pi\left(s\right)$ equals $\sigma$ and $s^{\mathord{\text{orderOf}}\left(\sigma\right)}$ equals $j\left(\gamma\right)$, then $h\left(s\right)$ equals $f\left(\gamma\right)$.

$$
\begin{gathered}
\forall\, j : G \to E,\; h : E \to \mathbb{C},\; f : G \to \mathbb{C}, \\
\forall\, s, \gamma, \\
\pi\left(s\right) = \sigma\;\Longrightarrow \\
s^{\mathord{\text{orderOf}}\left(\sigma\right)} = j\left(\gamma\right)\;\Longrightarrow \\
h\left(s\right) = f\left(\gamma\right)
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
def DescendsOnCoset (j : G → E) (h : E → ℂ) (f : G → ℂ) := ∀ s γ, π s = σ → s ^ orderOf σ = j γ →
  h s = f γ
```

## `conjCount`

> The number of x in the kernel of π with xtx⁻¹ = s, as a complex number.

**Definition**

Given parameter $s$, $t$, define $\mathord{\text{conjCount}}\left(s, t\right)$ as $\sum_{x} \mathord{\text{ite}}\left(\pi\left(x\right) = 1 \land x \cdot t \cdot x^{-1} = s, \left(1 : \mathbb{C}\right), 0\right)$.

$$
\mathord{\text{conjCount}}\left(s, t\right) = \sum_{x} \mathord{\text{ite}}\left(\pi\left(x\right) = 1 \land x \cdot t \cdot x^{-1} = s, \left(1 : \mathbb{C}\right), 0\right)
$$

**Lean declaration (line 27)**

```lean
noncomputable def conjCount s t := ∑ x, ite (π x = 1 ∧ x * t * x⁻¹ = s) (1 : ℂ) 0
```

## `induceClassFn`

> Induction of f along ρ over Γ: at s, the index of ker(π∘ρ) times the mean over t ∈ E' of
> f(t)·#{x ∈ ker π : xρ(t)x⁻¹ = s}.

**Definition**

Given parameter of type $E' \mathbin{\text{→*}} E$ $\rho$, parameter $f$, $s$, define $\mathord{\text{induceClassFn}}\left(\rho, f, s\right)$ as $\mathord{\text{π.comp}}\left(\rho\right).\mathord{\text{ker.index}} \cdot \mathord{\text{classInner}}\left(\mathord{\text{conjCount}}\left(\pi, s\right) \circ \rho, f\right)$.

$$
\mathord{\text{induceClassFn}}\left(\rho, f, s\right) = \mathord{\text{π.comp}}\left(\rho\right).\mathord{\text{ker.index}} \cdot \mathord{\text{classInner}}\left(\mathord{\text{conjCount}}\left(\pi, s\right) \circ \rho, f\right)
$$

**Lean declaration (line 31)**

```lean
noncomputable def induceClassFn (ρ : E' →* E) f s :=
  (π.comp ρ).ker.index * classInner (conjCount π s ∘ ρ) f
```

## `IsRootChoice`

> j is injective and r(γ) is a conjugation-equivariant (ord σ)-th root of j(γ) over σ, such
> that any x ∈ ker π conjugating one r(δ) to an r(γ) lies in j(G).

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 36)**

```lean
@[local grind] structure IsRootChoice (j : G →* E) (r : G → E) where
  injective : Injective j
  pow_eq γ : π (r γ) = σ ∧ r γ ^ orderOf σ = j γ
  map_conj v γ : r (v * γ * v⁻¹) = j v * r γ * (j v)⁻¹
  mem_range_of_conj x γ δ : π x = 1 → x * r δ * x⁻¹ = r γ → x ∈ j.range
```

## `conjCount_conj`

**Lemma**

For any parameter $u$, $y$, parameter $s$, $t$, assuming $\pi\left(u\right)$ equals $\pi\left(y\right)$ (denoted by $e$), $\mathord{\text{conjCount}}\left(\pi, y \cdot s \cdot y^{-1}, u \cdot t \cdot u^{-1}\right)$ equals $\mathord{\text{conjCount}}\left(\pi, s, t\right)$.

$$
\begin{gathered}
\forall\, u, y,\; e : \pi\left(u\right) = \pi\left(y\right),\; s, t, \\
\mathord{\text{conjCount}}\left(\pi, y \cdot s \cdot y^{-1}, u \cdot t \cdot u^{-1}\right) = \mathord{\text{conjCount}}\left(\pi, s, t\right)
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma conjCount_conj {u y} (e : π u = π y) s t : conjCount π (y * s * y⁻¹) (u * t * u⁻¹) =
  conjCount π s t
```

## `induceClassFn_mem_virtualChars`

**Lemma**

For any parameter $Z$, parameter of type $\mathord{\text{Surjective}}\left(\mathord{\text{π.comp}}\left(\rho\right)\right)$ $o$, assuming an instance of $\mathord{\text{CommSemiring}}\left(Z\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(Z, \mathbb{C}\right)$ is available and $h$ belongs to $\mathord{\text{virtualChars}}\left(Z, E'\right)$ (denoted by $v$), $\mathord{\text{induceClassFn}}\left(\pi, \rho, h\right)$ belongs to $\mathord{\text{virtualChars}}\left(Z, E\right)$.

$$
\begin{gathered}
\forall\, Z,\; \left[\mathord{\text{CommSemiring}}\left(Z\right)\right],\; \left[\mathord{\text{Algebra}}\left(Z, \mathbb{C}\right)\right],\; o : \mathord{\text{Surjective}}\left(\mathord{\text{π.comp}}\left(\rho\right)\right),\; v : h \in \mathord{\text{virtualChars}}\left(Z, E'\right), \\
\mathord{\text{induceClassFn}}\left(\pi, \rho, h\right) \in \mathord{\text{virtualChars}}\left(Z, E\right)
\end{gathered}
$$

**Lean declaration (line 51)**

```lean
lemma induceClassFn_mem_virtualChars {Z} [CommSemiring Z] [Algebra Z ℂ] (o :
  Surjective (π.comp ρ)) (v : h ∈ virtualChars Z E') : induceClassFn π ρ h ∈ virtualChars Z E
```

## `exists_isRootChoice`

> Let S be an algebra over the finite field k', σ ∈ Gal(k'/k) act on S^× through a
> σ-semilinear ring endomorphism, j embed a finite G onto the σ-fixed units. Then `IsRootChoice`
> holds for some r : G → S^×⋊Gal(k'/k), r(γ) having S^×-component in every k'-subalgebra
> containing j(γ).

This declaration is shown in the original Lean. Unsupported symbol ⋊.

**Lean declaration (line 66)**

```lean
theorem exists_isRootChoice {k k' S} [Field k] [Field k'] [Algebra k k'] [Ring S] [Finite k']
  [Algebra k' S] {β : Gal(k'/k) →* MulAut Sˣ} {σ} (τ : S →+* S) (hβ : ∀ u, β σ u = τ u) (hτ :
  Semiconj (algebraMap k' S) σ τ) {j : G →* _} (i : Injective j) (f : ∀ u, u ∈ j.range ↔ β σ u =
  u) : ∃ r : _ → _ ⋊[β] _, IsRootChoice rightHom σ (inl.comp j) r ∧ ∀ (B : Subalgebra k' S) γ,
  ↑(j γ) ∈ B → (r γ).1.1 ∈ B := by
  let C := ZMod (.card G); let s := (mapAlgAut k C σ).toRingHom
  let L γ := lift k' S C ⟨⟨(j <| γ ^ ·.toAdd.val), by simp⟩, by simp [C, val_add, pow_add]⟩
  have e γ z : τ (L γ z) = L γ (s z) := by induction z using induction_linear <;>
    simp_all [L, s, Algebra.smul_def, ← hβ, (f _).1, -f]
  have ⟨z, _⟩ := ((isTameAtLevel_gal σ).of_map (θ := s) (algebraMap ..) (by simp [s])
    (by ext <;> simp [s, ← AlgEquiv.coe_pow, ← map_pow, -mapAlgAut_apply])).exists_norm (.inl
    (Module.finite_of_finite k')) ((of ..).toHomUnits (.ofAdd 1)).isUnit (by aesop) (one_dvd _)
  have W γ m : (⟨z.map (L γ), σ⟩ : _ ⋊[β] _) ^ m = ⟨.map (L γ) (∏ i ∈ range m, z.map (s ^ i).1),
    σ ^ m⟩ := by induction m <;> ext <;> simp [pow_succ', prod_range_succ', mul_comm, *]
  have P γ : _ = inl (j γ) := (W γ (orderOf σ)).trans (by
    ext <;> simp_all [L, val_one_eq_one_mod, -map_pow])
  have N {γ} δ u (h : j γ = u * j δ * u⁻¹) : z.map (L γ) = u * z.map (L δ) * u⁻¹ :=
    Units.ext (by simp [L, lift_apply, Finsupp.sum, h, u.conj_pow])
  exact ⟨_, ⟨inl_injective.comp i, (⟨rfl, P ·⟩), fun v γ ↦ by ext <;> simp [(f _).1, N γ (j v)],
    fun | ⟨u, .(1)⟩, γ, δ, rfl, h => ((f u).2
    (by simpa [N _ u (by simpa [P] using congr(($h.symm ^ orderOf σ).1))]
    using congr($h.1))).imp (by bound)⟩, fun _ _ _ ↦ sum_mem (by aesop)⟩
```

## `Instance 1`

This declaration is shown in the original Lean. Expected ), found ⋊.

**Lean declaration (line 89)**

```lean
instance : Finite (G ⋊[α] Γ) := .of_equiv _ equivProd.symm
```

## `finMean_ite`

This declaration is shown in the original Lean. Unsupported symbol ⋊.

**Lean declaration (line 91)**

```lean
@[simp] lemma finMean_ite (u w : G ⋊[α] Γ → ℂ) : finMean (fun x ↦ ite (x.2 = 1) (u x) (w x)) =
  finMean w + (finMean (u <| inl ·) - finMean (w <| inl ·)) / Nat.card Γ := by simp [↓finMean_equiv
  equivProd.symm, finMean, ite_sub, ← sub_eq_iff_eq_add', ← sum_sub_distrib, field]; rfl
```

## `IsIrrChar.extend_semidirect`

> Let Y be a Γ-invariant irreducible character of G, Φ a virtual character of G⋊Γ with
> |Γ|⟨Φ,Φ⟩ = ⟨Φ|G,Φ|G⟩+|Γ|−1 and ⟨Y,Φ|G⟩ = 1+|Γ|m, m ∈ ℤ. Then the function equal to Y on G
> and Φ off G is an irreducible character of G⋊Γ.

This declaration is shown in the original Lean. Unsupported symbol ⋊.

**Lean declaration (line 98)**

```lean
lemma IsIrrChar.extend_semidirect (hY : IsIrrChar Y) (hs : ∀ σ g, Y (α σ g) = Y g) {Φ} (v :
  Φ ∈ virtualChars ℤ _) (h1 : Nat.card Γ * classInner Φ Φ =
  classInner (Φ ∘ inl) (Φ ∘ inl) + (Nat.card Γ - 1)) (m : ℤ) (ha : classInner Y (Φ ∘
  inl) = 1 + Nat.card Γ * m) : IsIrrChar fun x : G ⋊[α] Γ ↦ ite (x.2 = 1) (Y x.1) (Φ x) := by
  have ⟨A, n, B⟩ := hY
  apply (irreducible_criteria_of_isClassFunction ℤ _).1 (fun x ↦ ite (x.2 = 1) (Y x.1) 0) _ _ _
    (A.rec (by aesop)) fun χ a z r ↦ ((a.comp inl).exists_classInner_eq A.mem_virtualChars).elim
    fun N b ↦ (a.exists_classInner_eq v).imp' (· - N * m) fun M d ↦ ?_
  iterate 4 simp +contextual [A.isClassFunction, isClassFunction_of_mem_virtualChars v,
    field] at *; grind
  have e g : χ (inl g) = χ 1 / Y 1 * Y g := by
    obtain ⟨r, q⟩ := r (inl g), finMean_equiv (.mulRight g) (congrFun rfl) ▸ congr(conj $(B _
      (a.comp inl).isClassFunction g⁻¹))
    simp [← finMean_conj, ← A.apply_inv, field] at r z q
    grind [B Y A.isClassFunction, finMean_eq, sum_eq_zero]
  simp [*, mul_assoc, field] at *; grind
```

## `IsRootChoice.apply_emb_eq_one`

**Lemma**

For any parameter $\gamma$, $\pi\left(j\left(\gamma\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, \gamma, \\
\pi\left(j\left(\gamma\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 118)**

```lean
lemma IsRootChoice.apply_emb_eq_one γ : π (j γ) = 1
```

## `IsRootChoice.classInner_eq_fibre_mean`

**Lemma**

(For any parameter $s$, if $\pi\left(s\right)$ equals $\sigma$, then There exists parameter $x$, $\gamma$ such that $\pi\left(x\right)$ equals $1$ and $x \cdot r\left(\gamma\right) \cdot x^{-1}$ equals $s$) and (For any parameter $h$, $f$, $g$, $f'$, if $\mathord{\text{DescendsOnCoset}}\left(\pi, \sigma, j, h, f\right)$ holds and $\mathord{\text{DescendsOnCoset}}\left(\pi, \sigma, j, g, f'\right)$ holds and (For any parameter $s$, $x$, if $\pi\left(x\right)$ equals $1$, then $h\left(x \cdot s \cdot x^{-1}\right)$ equals $h\left(s\right)$ and $g\left(x \cdot s \cdot x^{-1}\right)$ equals $g\left(s\right)$), then $\mathord{\text{π.ker.index}} \cdot \mathord{\text{finMean}}\left(s \mapsto \mathord{\text{ite}}\left(\pi\left(s\right) = \sigma, \mathord{\text{conj}}\left(h\left(s\right)\right) \cdot g\left(s\right), 0\right)\right)$ equals $\mathord{\text{classInner}}\left(f, f'\right)$).

$$
\left(\forall\, s,\quad \pi\left(s\right) = \sigma \Longrightarrow \left(\exists\, x, \gamma,\quad \pi\left(x\right) = 1 \land x \cdot r\left(\gamma\right) \cdot x^{-1} = s\right)\right) \land \left(\forall\, h, f, g, f',\quad \mathord{\text{DescendsOnCoset}}\left(\pi, \sigma, j, h, f\right) \Longrightarrow \mathord{\text{DescendsOnCoset}}\left(\pi, \sigma, j, g, f'\right) \Longrightarrow \left(\forall\, s, x,\quad \pi\left(x\right) = 1 \Longrightarrow h\left(x \cdot s \cdot x^{-1}\right) = h\left(s\right) \land g\left(x \cdot s \cdot x^{-1}\right) = g\left(s\right)\right) \Longrightarrow \mathord{\text{π.ker.index}} \cdot \mathord{\text{finMean}}\left(s \mapsto \mathord{\text{ite}}\left(\pi\left(s\right) = \sigma, \mathord{\text{conj}}\left(h\left(s\right)\right) \cdot g\left(s\right), 0\right)\right) = \mathord{\text{classInner}}\left(f, f'\right)\right)
$$

**Lean declaration (line 120)**

```lean
lemma IsRootChoice.classInner_eq_fibre_mean : (∀ s, π s = σ → ∃ x γ, π x = 1 ∧ x * r γ * x⁻¹ = s) ∧
  ∀ {h f g f'}, DescendsOnCoset π σ j h f → DescendsOnCoset π σ j g f' →
  (∀ s x, π x = 1 → h (x * s * x⁻¹) = h s ∧ g (x * s * x⁻¹) = g s) →
  π.ker.index * finMean (fun s ↦ ite (π s = σ) (conj (h s) * g s) 0) = classInner f f'
```

## `IsRootChoice.restrict_subgroup`

**Lemma**

For any parameter $H$, parameter $\mathord{\text{H₀}}$, assuming $\mathord{\text{comap}}\left(j, H\right)$ equals $\mathord{\text{H₀}}$ (denoted by $c$) and For any parameter $\gamma$, if $\gamma$ belongs to $\mathord{\text{H₀}}$, then $r\left(\gamma\right)$ belongs to $H$ (denoted by $m$), $\mathord{\text{IsRootChoice}}\left(\left(G := \mathord{\text{H₀}}\right), \mathord{\text{π.comp}}\left(\mathord{\text{H.subtype}}\right), \sigma, \mathord{\text{j.restrict}}\left(\mathord{\text{c.ge}}\right), \left(\left\langle \mathord{\text{\_}}, m\left(\mathord{\text{\_}}, \mathord{\cdot}.2\right) \right\rangle\right)\right)$ holds.

$$
\begin{gathered}
\forall\, H,\; \mathord{\text{H₀}},\; c : \mathord{\text{comap}}\left(j, H\right) = \mathord{\text{H₀}},\; m : \forall\, \gamma,\quad \gamma \in \mathord{\text{H₀}} \Longrightarrow r\left(\gamma\right) \in H, \\
\mathord{\text{IsRootChoice}}\left(\left(G := \mathord{\text{H₀}}\right), \mathord{\text{π.comp}}\left(\mathord{\text{H.subtype}}\right), \sigma, \mathord{\text{j.restrict}}\left(\mathord{\text{c.ge}}\right), \left(\left\langle \mathord{\text{\_}}, m\left(\mathord{\text{\_}}, \mathord{\cdot}.2\right) \right\rangle\right)\right)
\end{gathered}
$$

**Lean declaration (line 138)**

```lean
lemma IsRootChoice.restrict_subgroup H {H₀} (c : comap j H = H₀) (m : ∀ γ ∈ H₀, r γ ∈ H) :
  IsRootChoice (G := H₀) (π.comp H.subtype) σ (j.restrict c.ge) (⟨_, m _ ·.2⟩)
```

## `IsRootChoice.descendsOnCoset_comp`

**Lemma**

assuming For any parameter $s$, $x$, if $\pi\left(x\right)$ equals $1$, then $g\left(x \cdot s \cdot x^{-1}\right)$ equals $g\left(s\right)$ (denoted by $c$), $\mathord{\text{DescendsOnCoset}}\left(\pi, \sigma, j, g, g \circ r\right)$ holds.

$$
\begin{gathered}
\forall\, c : \forall\, s, x,\quad \pi\left(x\right) = 1 \Longrightarrow g\left(x \cdot s \cdot x^{-1}\right) = g\left(s\right), \\
\mathord{\text{DescendsOnCoset}}\left(\pi, \sigma, j, g, g \circ r\right)
\end{gathered}
$$

**Lean declaration (line 142)**

```lean
lemma IsRootChoice.descendsOnCoset_comp (c : ∀ s x, π x = 1 → g (x * s * x⁻¹) = g s) :
  DescendsOnCoset π σ j g (g ∘ r)
```

## `DescendsOnCoset.induce`

**Lemma**

For any parameter of type $\mathord{\text{IsClassFunction}}\left(h\right)$ $c$, parameter $\mathord{\text{ρ₀}}$, parameter of type $G' \mathbin{\text{→*}} E'$ $j'$, parameter $f$, $r'$, parameter of type $\mathord{\text{IsRootChoice}}\left(\mathord{\text{π.comp}}\left(\rho\right), \sigma, j', r'\right)$ $S$, parameter of type $\mathord{\text{DescendsOnCoset}}\left(\mathord{\text{π.comp}}\left(\rho\right), \sigma, j', h, f\right)$ $l$, parameter $F$, parameter of type $\mathord{\text{IsClassFunction}}\left(F\right)$ $C$, assuming For any parameter $\gamma$, $\rho\left(j'\left(\gamma\right)\right)$ equals $j\left(\mathord{\text{ρ₀}}\left(\gamma\right)\right)$ (denoted by $e$) and For any parameter $\chi$, if $\mathord{\text{IsClassFunction}}\left(\chi\right)$ holds, then $\mathord{\text{classInner}}\left(F, \chi\right)$ equals $\mathord{\text{classInner}}\left(f, \chi \circ \mathord{\text{ρ₀}}\right)$ (denoted by $\mathord{\text{hF}}$), $\mathord{\text{DescendsOnCoset}}\left(\pi, \sigma, j, \mathord{\text{induceClassFn}}\left(\pi, \rho, h\right), F\right)$ holds.

$$
\begin{gathered}
\forall\, c : \mathord{\text{IsClassFunction}}\left(h\right),\; \mathord{\text{ρ₀}},\; j' : G' \mathbin{\text{→*}} E',\; e : \forall\, \gamma,\quad \rho\left(j'\left(\gamma\right)\right) = j\left(\mathord{\text{ρ₀}}\left(\gamma\right)\right),\; f, r',\; S : \mathord{\text{IsRootChoice}}\left(\mathord{\text{π.comp}}\left(\rho\right), \sigma, j', r'\right),\; l : \mathord{\text{DescendsOnCoset}}\left(\mathord{\text{π.comp}}\left(\rho\right), \sigma, j', h, f\right),\; F,\; C : \mathord{\text{IsClassFunction}}\left(F\right),\; \mathord{\text{hF}} : \forall\, \chi,\quad \mathord{\text{IsClassFunction}}\left(\chi\right) \Longrightarrow \mathord{\text{classInner}}\left(F, \chi\right) = \mathord{\text{classInner}}\left(f, \chi \circ \mathord{\text{ρ₀}}\right), \\
\mathord{\text{DescendsOnCoset}}\left(\pi, \sigma, j, \mathord{\text{induceClassFn}}\left(\pi, \rho, h\right), F\right)
\end{gathered}
$$

**Lean declaration (line 149)**

```lean
lemma DescendsOnCoset.induce (c : IsClassFunction h) ρ₀ {j' : G' →* E'} (e : ∀ γ, ρ (j' γ) =
  j (ρ₀ γ)) {f r'} (S : IsRootChoice (π.comp ρ) σ j' r') (l : DescendsOnCoset (π.comp ρ) σ j' h f)
  {F} (C : IsClassFunction F) (hF : ∀ χ, IsClassFunction χ → classInner F χ =
  classInner f (χ ∘ ρ₀)) : DescendsOnCoset π σ j (induceClassFn π ρ h) F
```

## `simClassOf_submatrix`

**Lemma**

For any parameter of type $m \simeq n$ $e$, parameter of type $\mathord{\text{Matrix}}\left(n, n, k\right)$ $M$, $\mathord{\text{simClassOf}}\left(\mathord{\text{M.submatrix}}\left(e, e\right).\mathord{\text{toLin'}}\right)$ equals $\mathord{\text{simClassOf}}\left(\mathord{\text{M.toLin'}}\right)$.

$$
\begin{gathered}
\forall\, e : m \simeq n,\; M : \mathord{\text{Matrix}}\left(n, n, k\right), \\
\mathord{\text{simClassOf}}\left(\mathord{\text{M.submatrix}}\left(e, e\right).\mathord{\text{toLin'}}\right) = \mathord{\text{simClassOf}}\left(\mathord{\text{M.toLin'}}\right)
\end{gathered}
$$

**Lean declaration (line 171)**

```lean
lemma simClassOf_submatrix (e : m ≃ n) (M : Matrix n n k) : simClassOf (M.submatrix e e).toLin' =
  simClassOf M.toLin'
```

## `exists_eq_evalGL`

**Lemma**

For any parameter of type $\mathord{\text{GL}}\left(n, k\right) \to \mathbb{C}$ $Y$, parameter of type $\mathord{\text{IsClassFunction}}\left(Y\right)$ $c$, There exists parameter $X$ such that $Y$ equals $\mathord{\text{Hall.evalGL}}\left(X\right)$.

$$
\begin{gathered}
\forall\, Y : \mathord{\text{GL}}\left(n, k\right) \to \mathbb{C},\; c : \mathord{\text{IsClassFunction}}\left(Y\right), \\
\exists\, X,\quad Y = \mathord{\text{Hall.evalGL}}\left(X\right)
\end{gathered}
$$

**Lean declaration (line 174)**

```lean
lemma exists_eq_evalGL {Y : GL n k → ℂ} (c : IsClassFunction Y) : ∃ X, Y = Hall.evalGL X
```

## `classInner_evalGL_prod`

> Frobenius reciprocity: if each F_a is concentrated in the dimension of block a and Y is a
> class function on GL_n(k), the inner product of ∏F_a with Y is the mean over block upper
> triangular g of conj(∏F_a(g_a))·Y(g), g_a the diagonal blocks.

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 182)**

```lean
lemma classInner_evalGL_prod [Finite k] {s} (hs : ∀ i, b i ∈ s) Y : IsClassFunction Y →
  classInner (∏ a ∈ s, (F a).rankPart (Fintype.card {i // b i = a})).evalGL Y =
  classInner (∏ a ∈ s, (F a).evalGL ∘ blockHom b a) (Y ·.1) := (by
  rintro ⟨X, rfl⟩
  induction' s using induction_on_max with m s hm ih generalizing n X
  simp_all [← isEmpty_iff, classInner, Hall.evalGL, simClassOf_eq_of_dim_zero]
  let e := sumCompl (b · = m)
  have h (g : parabolic (R := k) b) := (Matrix.ext fun _ _ ↦ g.2 (by simp [e]; grind) :
    toBlocks₁₂ (g.1.1.submatrix e e) = 0) ▸ fromBlocks_toBlocks _
  have u g := isUnit_fromBlocks_zero₁₂'.1 ((h g).substr (by simp))
  rw [classInner_evalGL, prod_insert, ← card_congr e, card_sum, rankInner_mul_eq_rankInner_skew,
    ← classInner_evalGL, s.prod_congr rfl fun a h ↦ by rw [← card_congr
    (subtypeSubtypeEquivSubtype (· ▸ (hm a h).ne))], ih] <;> try grind [rankPart]
  simp [skew, ← classInner_evalGL, classInner, blockAverage_simClassOf, ← finMean_const_mul,
    ← finMean_prod (Prod.rec _), Hall.evalGL]
  apply finMean_equiv ⟨fun g ↦ (⟨(u g).2.unit, g.2.submatrix⟩, (u g).1.unit,
    (submatrix g.1 e e).toBlocks₂₁.toLin'), fun t ↦ ⟨(by simp : IsUnit (reindex e e (fromBlocks
    t.2.1 0 t.2.2.toMatrix' t.1.1))).unit, blockTriangular_reindex_iff.2 (by
    simp [e, BlockTriangular]; grind [t.1.2 _])⟩, by aesop_cat, by aesop_cat⟩
  simp_intro _ [mul_left_comm, ← mul_assoc, mt (hm m)]; symm; congr!
  exact (simClassOf_submatrix (subtypeSubtypeEquivSubtype (by grind)) _).symm
  rw [← simClassOf_submatrix e, ← h, simClassOf_eq_iff]
  use .sumArrowLequivProdArrow .., by simp [fromBlocks_mulVec]; tauto) ∘ exists_eq_evalGL
```

## `galActionGL`

> The action of Gal(k'/k) on GL_n(k') by group automorphisms, applying the field automorphism
> to each matrix entry.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 212)**

```lean
noncomputable def galActionGL : Gal(k'/k) →* MulAut (GL n k') := .mk' (Units.mapEquiv
    ·.mapMatrix.toMulEquiv) (by tauto)
```

## `GalSemidirect`

> The semidirect product GL_n(k') ⋊ Gal(k'/k), the Galois group acting on matrix entries.

This declaration is shown in the original Lean. Unsupported symbol ⋊.

**Lean declaration (line 216)**

```lean
abbrev GalSemidirect := _ ⋊[galActionGL k k' n] _
```

## `HasFixedField`

> The fixed field of σ ∈ Gal(k'/k) is k₀: the image of k₀ in k' is exactly the set of elements
> fixed by σ.

**Definition of the proposition**

For any parameter of type $\mathord{\text{Gal}}\left(\frac{k'}{k}\right)$ $\sigma$, $\mathord{\text{.range}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{k₀}}, \mathord{\text{\_}}\right)\right)$ equals $\mathord{\text{fixedPoints}}\left(\sigma\right)$.

$$
\begin{gathered}
\forall\, \sigma : \mathord{\text{Gal}}\left(\frac{k'}{k}\right), \\
\mathord{\text{.range}}\left(\mathord{\text{algebraMap}}\left(\mathord{\text{k₀}}, \mathord{\text{\_}}\right)\right) = \mathord{\text{fixedPoints}}\left(\sigma\right)
\end{gathered}
$$

**Lean declaration (line 223)**

```lean
abbrev HasFixedField (σ : Gal(k'/k)) := .range (algebraMap k₀ _) = fixedPoints σ
```

## `DescendsTo`

> For each σ ∈ Gal(k'/k) with fixed field k₀ and each s over σ in GL_n(k')⋊Gal(k'/k) whose
> power s^{ord σ} is γ ∈ GL_n(k₀), Φ(s) = X(γ).

**Definition**

define $\mathord{\text{DescendsTo}}$ as $\forall\, \sigma,\quad \mathord{\text{HasFixedField}}\left(\mathord{\text{k₀}}, \sigma\right) \Longrightarrow \mathord{\text{DescendsOnCoset}}\left(\mathord{\text{rightHom}}, \sigma, \left(\mathord{\text{inl}} \mathbin{<\!|} \mathord{\cdot}.\mathord{\text{map}}\left(\mathord{\text{algebraMap}}\,\ldots\right)\right), \Phi, \mathord{\text{X.evalGL}}\right)$.

$$
\mathord{\text{DescendsTo}} = \forall\, \sigma,\quad \mathord{\text{HasFixedField}}\left(\mathord{\text{k₀}}, \sigma\right) \Longrightarrow \mathord{\text{DescendsOnCoset}}\left(\mathord{\text{rightHom}}, \sigma, \left(\mathord{\text{inl}} \mathbin{<\!|} \mathord{\cdot}.\mathord{\text{map}}\left(\mathord{\text{algebraMap}}\,\ldots\right)\right), \Phi, \mathord{\text{X.evalGL}}\right)
$$

**Lean declaration (line 227)**

```lean
def DescendsTo := ∀ σ, HasFixedField k₀ σ →
  DescendsOnCoset rightHom σ (inl <| ·.map (algebraMap ..)) Φ X.evalGL
```

## `HasCommonLift`

> Some Z-combination Φ of characters of GL_n(k') ⋊ Gal(k'/k) descends, in the sense of
> `DescendsTo`, both to F over k and to F' over k'.

**Definition of the proposition**

There exists parameter $\Phi$ such that $\Phi$ belongs to $\mathord{\text{virtualChars}}\left(Z, \mathord{\text{GalSemidirect}}\left(k, k', n\right)\right)$ and ($\mathord{\text{DescendsTo}}\left(\Phi, F\right)$ holds and $\mathord{\text{DescendsTo}}\left(\Phi, F'\right)$ holds).

$$
\exists\, \Phi,\quad \Phi \in \mathord{\text{virtualChars}}\left(Z, \mathord{\text{GalSemidirect}}\left(k, k', n\right)\right) \land \mathord{\text{DescendsTo}}\left(\Phi, F\right) \land \mathord{\text{DescendsTo}}\left(\Phi, F'\right)
$$

**Lean declaration (line 234)**

```lean
def HasCommonLift := ∃ Φ ∈ virtualChars Z (GalSemidirect k k' n), DescendsTo Φ F ∧ DescendsTo Φ F'
```

## `Lift`

> F lifts to F' over Z: for every m, one Z-combination Φ of characters of GL_m(k')⋊Gal(k'/k)
> satisfies `DescendsTo` for both F (over k) and F' (over k').

**Definition**

define $\mathord{\text{Lift}}$ as $\forall\, m,\quad \mathord{\text{HasCommonLift}}\left(Z, F, F', \mathord{\text{Fin}}\left(m\right)\right)$.

$$
\mathord{\text{Lift}} = \forall\, m,\quad \mathord{\text{HasCommonLift}}\left(Z, F, F', \mathord{\text{Fin}}\left(m\right)\right)
$$

**Lean declaration (line 238)**

```lean
def Lift := ∀ m, HasCommonLift Z F F' (Fin m)
```

## `Lift.exists_descendsTo`

> If (F, F') is a lift with coefficients in Z, then for every finite index set n some
> Z-combination of characters of GL_n(k')⋊Gal(k'/k) descends (`DescendsTo`) to F over k and to F'
> over k'.

**Lemma**

For any parameter of type $\mathord{\text{Lift}}\left(Z, F, F'\right)$ $h$, parameter $n$, assuming an instance of $\mathord{\text{Finite}}\left(k'\right)$ is available and $n$ is a finite type, $\mathord{\text{HasCommonLift}}\left(Z, F, F', n\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Finite}}\left(k'\right)\right],\; h : \mathord{\text{Lift}}\left(Z, F, F'\right),\; n,\; \left[\mathord{\text{Fintype}}\left(n\right)\right], \\
\mathord{\text{HasCommonLift}}\left(Z, F, F', n\right)
\end{gathered}
$$

**Lean declaration (line 245)**

```lean
lemma Lift.exists_descendsTo [Finite k']
    (h : Lift Z F F') n [Fintype n] : HasCommonLift Z F F' n
```

## `evalGL_conj`

**Lemma**

$\mathord{\text{IsClassFunction}}\left(\mathord{\text{F.evalGL}}\left(\left(n := n\right)\right)\right)$ holds.

$$
\mathord{\text{IsClassFunction}}\left(\mathord{\text{F.evalGL}}\left(\left(n := n\right)\right)\right)
$$

**Lean declaration (line 251)**

```lean
lemma evalGL_conj : IsClassFunction (F.evalGL (n := n))
```

## `exists_isRootChoice_GL`

**Lemma**

For any parameter of type $\mathord{\text{HasFixedField}}\left(\mathord{\text{k₀}}, \sigma\right)$ $s$, assuming an instance of $\mathord{\text{Finite}}\left(k'\right)$ is available, There exists parameter of type $\mathord{\text{GL}}\left(n, \mathord{\text{k₀}}\right) \to \mathord{\text{GalSemidirect}}\,\ldots$ $r$ such that $\mathord{\text{IsRootChoice}}\left(\mathord{\text{rightHom}}, \sigma, \mathord{\text{inl.comp}}\left(\mathord{\text{GeneralLinearGroup.map}}\left(\mathord{\text{algebraMap}}\,\ldots\right)\right), r\right)$ holds and (For any parameter of type $\mathord{\text{Subalgebra}}\left(k', \mathord{\text{\_}}\right)$ $B$, parameter $\gamma$, if $\mathord{\text{γ.map}}\left(\mathord{\text{algebraMap}}\,\ldots\right).1$ belongs to $B$, then $r\left(\gamma\right).1.1$ belongs to $B$).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Finite}}\left(k'\right)\right],\; s : \mathord{\text{HasFixedField}}\left(\mathord{\text{k₀}}, \sigma\right), \\
\exists\, r : \mathord{\text{GL}}\left(n, \mathord{\text{k₀}}\right) \to \mathord{\text{GalSemidirect}}\,\ldots,\quad \mathord{\text{IsRootChoice}}\left(\mathord{\text{rightHom}}, \sigma, \mathord{\text{inl.comp}}\left(\mathord{\text{GeneralLinearGroup.map}}\left(\mathord{\text{algebraMap}}\,\ldots\right)\right), r\right) \land \left(\forall\, B : \mathord{\text{Subalgebra}}\left(k', \mathord{\text{\_}}\right),\;\gamma,\quad \mathord{\text{γ.map}}\left(\mathord{\text{algebraMap}}\,\ldots\right).1 \in B \Longrightarrow r\left(\gamma\right).1.1 \in B\right)
\end{gathered}
$$

**Lean declaration (line 254)**

```lean
lemma exists_isRootChoice_GL [Finite k']
    (s : HasFixedField k₀ σ) : ∃ r : GL n k₀ → GalSemidirect ..,
  IsRootChoice rightHom σ (inl.comp (GeneralLinearGroup.map (algebraMap ..))) r ∧
  ∀ (B : Subalgebra k' _) γ,
  (γ.map (algebraMap ..)).1 ∈ B → (r γ).1.1 ∈ B
```

## `DescendsTo.iff_comp_inl_eq_evalGL`

**Lemma**

$\mathord{\text{DescendsTo}}\left(\Phi, F'\right)$ holds if and only if $\left(\Phi \mathbin{<\!|} \mathord{\text{inl}}\left(\mathord{\cdot}\right)\right)$ equals $\mathord{\text{F'.evalGL}}$.

$$
\mathord{\text{DescendsTo}}\left(\Phi, F'\right) \iff \left(\Phi \mathbin{<\!|} \mathord{\text{inl}}\left(\mathord{\cdot}\right)\right) = \mathord{\text{F'.evalGL}}
$$

**Lean declaration (line 264)**

```lean
@[simp] lemma DescendsTo.iff_comp_inl_eq_evalGL : DescendsTo Φ F' ↔ (Φ <| inl ·) = F'.evalGL
```

## `Lift.exists_lift_of_descendsTo`

**Lemma**

assuming an instance of $\mathord{\text{Finite}}\left(k'\right)$ is available and For any parameter $m$, There exists parameter $\Phi$ such that $\Phi$ belongs to $\mathord{\text{virtualChars}}\left(Z, \mathord{\text{GalSemidirect}}\left(k, k', \mathord{\text{Fin}}\left(m\right)\right)\right)$ and $\mathord{\text{DescendsTo}}\left(\Phi, F\right)$ holds (denoted by $h$), There exists parameter of type $\mathord{\text{Hall}}\left(k'\right)$ $G$ such that $\mathord{\text{Lift}}\left(Z, F, G\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Finite}}\left(k'\right)\right],\; h : \forall\, m,\quad \exists\, \Phi,\quad \Phi \in \mathord{\text{virtualChars}}\left(Z, \mathord{\text{GalSemidirect}}\left(k, k', \mathord{\text{Fin}}\left(m\right)\right)\right) \land \mathord{\text{DescendsTo}}\left(\Phi, F\right), \\
\exists\, G : \mathord{\text{Hall}}\left(k'\right),\quad \mathord{\text{Lift}}\left(Z, F, G\right)
\end{gathered}
$$

**Lean declaration (line 267)**

```lean
lemma Lift.exists_lift_of_descendsTo [Finite k']
    (h : ∀ m, ∃ Φ ∈ virtualChars Z (GalSemidirect k k' (Fin m)),
  DescendsTo Φ F) : ∃ G : Hall k', Lift Z F G
```

## `exists_descendsTo_of_gal_trivial`

> Suppose Gal(k'/k) is trivial, F' on GL_n(k') lies in the Z-span of characters, and F' agrees
> with F on GL_n(k). Then some Φ in the Z-span of characters of GL_n(k') ⋊ Gal(k'/k) descends
> (`DescendsTo`) to F over k and to F' over k'.

**Lemma**

assuming an instance of $\mathord{\text{Finite}}\left(k'\right)$ is available and For any parameter of type $\mathord{\text{Gal}}\left(\frac{k'}{k}\right)$ $\sigma$, $\sigma$ equals $1$ (denoted by $u$) and $\mathord{\text{F'.evalGL}}$ belongs to $\mathord{\text{virtualChars}}\left(Z, \mathord{\text{GL}}\left(n, k'\right)\right)$ (denoted by $h$) and For any parameter of type $\mathord{\text{GL}}\left(n, k\right)$ $g$, $\mathord{\text{F'.evalGL}}\left(\mathord{\text{g.map}}\left(\mathord{\text{algebraMap}}\,\ldots\right)\right)$ equals $\mathord{\text{F.evalGL}}\left(g\right)$ (denoted by $e$), $\mathord{\text{HasCommonLift}}\left(Z, F, F', n\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Finite}}\left(k'\right)\right],\; u : \forall\, \sigma : \mathord{\text{Gal}}\left(\frac{k'}{k}\right),\quad \sigma = 1,\; h : \mathord{\text{F'.evalGL}} \in \mathord{\text{virtualChars}}\left(Z, \mathord{\text{GL}}\left(n, k'\right)\right),\; e : \forall\, g : \mathord{\text{GL}}\left(n, k\right),\quad \mathord{\text{F'.evalGL}}\left(\mathord{\text{g.map}}\left(\mathord{\text{algebraMap}}\,\ldots\right)\right) = \mathord{\text{F.evalGL}}\left(g\right), \\
\mathord{\text{HasCommonLift}}\left(Z, F, F', n\right)
\end{gathered}
$$

**Lean declaration (line 277)**

```lean
lemma exists_descendsTo_of_gal_trivial [Finite k']
    (u : ∀ σ : Gal(k'/k), σ = 1) (h : F'.evalGL ∈ virtualChars Z
  (GL n k')) (e : ∀ g : GL n k, F'.evalGL (g.map (algebraMap ..)) = F.evalGL g) :
  HasCommonLift Z F F' n
```

## `Lift.rankPart_of_descendsTo`

> If one Z-combination Φ of characters of GL_m(k')⋊Gal(k'/k) descends (`DescendsTo`) to F over k
> and to F' over k', then the dimension m parts of F and F' form a lift over Z in all ranks.

**Lemma**

For any parameter $m$, parameter of type $\mathord{\text{HasCommonLift}}\left(Z, F, F', \mathord{\text{Fin}}\left(m\right)\right)$ $l$, $\mathord{\text{Lift}}\left(Z, \mathord{\text{rankPart}}\left(m, F\right), \mathord{\text{rankPart}}\left(m, F'\right)\right)$ holds.

$$
\begin{gathered}
\forall\, m,\; l : \mathord{\text{HasCommonLift}}\left(Z, F, F', \mathord{\text{Fin}}\left(m\right)\right), \\
\mathord{\text{Lift}}\left(Z, \mathord{\text{rankPart}}\left(m, F\right), \mathord{\text{rankPart}}\left(m, F'\right)\right)
\end{gathered}
$$

**Lean declaration (line 284)**

```lean
lemma Lift.rankPart_of_descendsTo {m} (l : HasCommonLift Z F F' (Fin m)) : Lift Z (rankPart m F)
  (rankPart m F')
```

## `Lift.lift_constOne`

**Lemma**

$\mathord{\text{Lift}}\left(Z, \mathord{@}\mathord{\text{constOne}}\left(k, \mathord{\text{\_}}\right), \mathord{@}\mathord{\text{constOne}}\left(k', \mathord{\text{\_}}\right)\right)$ holds.

$$
\mathord{\text{Lift}}\left(Z, \mathord{@}\mathord{\text{constOne}}\left(k, \mathord{\text{\_}}\right), \mathord{@}\mathord{\text{constOne}}\left(k', \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 287)**

```lean
lemma Lift.lift_constOne : Lift Z (@constOne k _) (@constOne k' _)
```

## `Lift.one`

**Lemma**

$\mathord{\text{Lift}}\left(\left(k := k\right), \left(k' := k'\right), Z, 1, 1\right)$ holds.

$$
\mathord{\text{Lift}}\left(\left(k := k\right), \left(k' := k'\right), Z, 1, 1\right)
$$

**Lean declaration (line 289)**

```lean
@[simp] lemma Lift.one : Lift (k := k) (k' := k') Z 1 1
```

## `Lift.evalGL_mem_virtualChars`

**Lemma**

For any parameter of type $\mathord{\text{Lift}}\left(Z, F, G\right)$ $h$, assuming an instance of $\mathord{\text{Finite}}\left(k\right)$ is available, $\mathord{\text{F.evalGL}}$ belongs to $\mathord{\text{virtualChars}}\left(Z, \mathord{\text{GL}}\left(n, k\right)\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Finite}}\left(k\right)\right],\; h : \mathord{\text{Lift}}\left(Z, F, G\right), \\
\mathord{\text{F.evalGL}} \in \mathord{\text{virtualChars}}\left(Z, \mathord{\text{GL}}\left(n, k\right)\right)
\end{gathered}
$$

**Lean declaration (line 291)**

```lean
lemma Lift.evalGL_mem_virtualChars [Finite k] (h : Lift Z F G) :
  F.evalGL ∈ virtualChars Z (GL n k)
```

## `Lift.sub`

**Lemma**

For any parameter of type $\mathord{\text{Lift}}\left(R, F, F'\right)$ $h$, parameter of type $\mathord{\text{Lift}}\left(R, G, G'\right)$ $h'$, $\mathord{\text{Lift}}\left(R, F - G, F' - G'\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{Lift}}\left(R, F, F'\right),\; h' : \mathord{\text{Lift}}\left(R, G, G'\right), \\
\mathord{\text{Lift}}\left(R, F - G, F' - G'\right)
\end{gathered}
$$

**Lean declaration (line 295)**

```lean
lemma Lift.sub (h : Lift R F F') (h' : Lift R G G') : Lift R (F - G) (F' - G')
```

## `Lift.mul`

> Lifting is multiplicative: if F lifts to F' and G lifts to G' with coefficients in Z
> (`Lift`), then the parabolic-induction product F * G lifts to F' * G'.

**Lemma**

For any parameter of type $\mathord{\text{Lift}}\left(Z, F, F'\right)$ $h$, parameter of type $\mathord{\text{Lift}}\left(Z, G, G'\right)$ $h'$, assuming an instance of $\mathord{\text{Finite}}\left(k\right)$ is available, $\mathord{\text{Lift}}\left(Z, F \cdot G, F' \cdot G'\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Finite}}\left(k\right)\right],\; h : \mathord{\text{Lift}}\left(Z, F, F'\right),\; h' : \mathord{\text{Lift}}\left(Z, G, G'\right), \\
\mathord{\text{Lift}}\left(Z, F \cdot G, F' \cdot G'\right)
\end{gathered}
$$

**Lean declaration (line 302)**

```lean
lemma Lift.mul [Finite k]
    (h : Lift Z F F') (h' : Lift Z G G') : Lift Z (F * G) (F' * G')
```

## `Lift.mulMu`

**Lemma**

For any parameter of type $\mathord{\text{Lift}}\left(R, F, F'\right)$ $h$, assuming an instance of $\mathord{\text{Finite}}\left(k\right)$ is available, $\mathord{\text{Lift}}\left(R, \mathord{\text{F.mulMu}}, \mathord{\text{F'.mulMu}}\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Finite}}\left(k\right)\right],\; h : \mathord{\text{Lift}}\left(R, F, F'\right), \\
\mathord{\text{Lift}}\left(R, \mathord{\text{F.mulMu}}, \mathord{\text{F'.mulMu}}\right)
\end{gathered}
$$

**Lean declaration (line 321)**

```lean
lemma Lift.mulMu [Finite k]
    (h : Lift R F F') : Lift R F.mulMu F'.mulMu
```

## `Lift.rankPart_mulMu_mul_constOne`

**Lemma**

For any parameter $m$, parameter of type $\mathord{\text{Lift}}\left(R, F, F'\right)$ $h$, assuming an instance of $\mathord{\text{Finite}}\left(k\right)$ is available, $\mathord{\text{Lift}}\left(R, \left(-1 : \mathbb{C}\right)^{m} \cdot \mathord{\text{rankPart}}\left(m, \mathord{\text{F.mulMu}} \cdot \mathord{\text{constOne}}\right), \left(-1 : \mathbb{C}\right)^{m} \cdot \mathord{\text{rankPart}}\left(m, \mathord{\text{F'.mulMu}} \cdot \mathord{\text{constOne}}\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Finite}}\left(k\right)\right],\; m,\; h : \mathord{\text{Lift}}\left(R, F, F'\right), \\
\mathord{\text{Lift}}\left(R, \left(-1 : \mathbb{C}\right)^{m} \cdot \mathord{\text{rankPart}}\left(m, \mathord{\text{F.mulMu}} \cdot \mathord{\text{constOne}}\right), \left(-1 : \mathbb{C}\right)^{m} \cdot \mathord{\text{rankPart}}\left(m, \mathord{\text{F'.mulMu}} \cdot \mathord{\text{constOne}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 328)**

```lean
lemma Lift.rankPart_mulMu_mul_constOne [Finite k]
    {m} (h : Lift R F F') : Lift R ((-1 : ℂ) ^ m • rankPart m
  (F.mulMu * constOne)) ((-1 : ℂ) ^ m • rankPart m (F'.mulMu * constOne))
```

## `exists_norm_char_semidirect`

This declaration is shown in the original Lean. Unsupported symbol ⋊.

**Lean declaration (line 336)**

```lean
lemma exists_norm_char_semidirect {S} [Monoid S] [Finite S] α (ν : S →* ℂ) : ∃ ϑ, IsChar ϑ ∧
  (∀ s : Sˣ ⋊[α] Gal(k'/k), ϑ s
  = ∏ τ, ν (α τ s.1)) ∧ ∀ σ, HasFixedField k σ → DescendsOnCoset rightHom σ inl ϑ (ν ·.1) :=
  ⟨_, isChar_monoidHom ⟨⟨_, by simp⟩, fun a b ↦ by simp [← Equiv.prod_comp (.mulRight a.2) (ν <| α ·
  b.1)]⟩, fun _ ↦ rfl, fun σ s t _ e p ↦ .trans (by
  simp [pow_injOn_Iio_orderOf, ← IsCyclic.image_range_orderOf fun τ ↦
    (IntermediateField.fixingSubgroup_fixedField _).le fun x ↦
    (s.ge (x.2 ⟨σ, 1, rfl⟩)).rec (by bound)]; induction orderOf σ <;> cases e <;>
  simp_all [pow_add, prod_range_succ, ↓← map_pow]) (congrArg (ν ·.1) p)⟩
```

## `simClassOf_leftMulMatrix`

**Lemma**

For any natural number $m$, parameter $A$, parameter of type $\mathord{\text{Basis}}\left(\mathord{\text{Fin}}\left(m\right), k, A\right)$ $b$, parameter $t$, assuming $A$ is a ring and an instance of $\mathord{\text{Algebra}}\left(k, A\right)$ is available and an instance of $\mathord{\text{Finite}}\left(A\right)$ is available, $\mathord{\text{simClassOf}}\left(\mathord{\text{leftMulMatrix}}\left(b, t\right).\mathord{\text{toLin'}}\right)$ equals $\mathord{\text{simClassOf}}\left(\mathord{\text{mulLeft}}\left(k, t\right)\right)$.

$$
\begin{gathered}
\forall\, m\in \mathbb{N},\; A,\; \left[\mathord{\text{Ring}}\left(A\right)\right],\; \left[\mathord{\text{Algebra}}\left(k, A\right)\right],\; \left[\mathord{\text{Finite}}\left(A\right)\right],\; b : \mathord{\text{Basis}}\left(\mathord{\text{Fin}}\left(m\right), k, A\right),\; t, \\
\mathord{\text{simClassOf}}\left(\mathord{\text{leftMulMatrix}}\left(b, t\right).\mathord{\text{toLin'}}\right) = \mathord{\text{simClassOf}}\left(\mathord{\text{mulLeft}}\left(k, t\right)\right)
\end{gathered}
$$

**Lean declaration (line 352)**

```lean
lemma simClassOf_leftMulMatrix {m : ℕ} {A} [Ring A] [Algebra k A] [Finite A]
  (b : Basis (Fin m) k A) t : simClassOf (leftMulMatrix b t).toLin' = simClassOf (mulLeft k t)
```

## `exists_torus_induced_descendsTo`

> Let [L:k] = m and φ : k'⊗L → K be a k'-algebra map. Some character Φ of GL_m(k')⋊Gal(k'/k)
> descends (`DescendsTo`) to C_θ·μ over k, and to every X over k' with ⟨X, B⟩ in rank m the mean
> over units t of conj θ(φ(∏_τ τt))·B(t), for all B.

This declaration is shown in the original Lean. Unsupported symbol ⊗.

**Lean declaration (line 363)**

```lean
lemma exists_torus_induced_descendsTo (r : finrank k L = m) (φ : k' ⊗[k] L →ₐ[k'] K) : ∃ Φ :
  GalSemidirect k k' (Fin m) → ℂ, IsChar Φ ∧ DescendsTo Φ (greenCuspidal k θ).mulMu ∧ ∀ X, (∀ B,
  rankInner m X B = finMean fun t : _ˣ ↦ conj (θ (φ (∏ τ : Gal(k'/k), Algebra.TensorProduct.map
  τ.toAlgHom (.id k L) t.1))) * B (simClassOf (mulLeft k' t.1))) → DescendsTo Φ X := by
  let b := finBasisOfFinrankEq k L r; let B := TensorProduct.basis k' b; have := fintypeOfFintype B
  let g (σ : Gal(k'/k)) := congr σ (1 : Gal(L/k))
  have q σ x j : B.repr (g σ x) j = σ (B.repr x j) := by induction x <;> aesop
  let β := MonoidHom.mk' (Units.mapEquiv <| g · |>.toMulEquiv) (by aesop (add simp B.ext_elem_iff))
  let ⟨ϑ, a, u, w⟩ := exists_norm_char_semidirect β (θ.comp φ)
  refine ⟨induceClassFn _ (SemidirectProduct.map (Units.map (leftMulMatrix B).1.1) (.id _)
    fun σ ↦ by ext; simp [galActionGL, β, ← q, B, g, Units.mapEquiv]) ϑ, isChar_of_mem_virtualChars
    (induceClassFn_mem_virtualChars rightHom_surjective a.mem_virtualChars), fun σ s ↦ .induce
    (exists_isRootChoice_GL s).choose_spec.1 a.isClassFunction (Units.map (leftMulMatrix b).1.1)
    (fun _ ↦ by ext <;> simp [B]) (exists_isRootChoice (g σ) (by tauto) (by tauto)
    (Units.map_injective includeRight.injective) fun x ↦ ⟨by rintro ⟨_, rfl⟩; ext; simp [β, g],
    fun h ↦ ?_⟩).choose_spec.1 (w σ s · <| ·.map _) evalGL_conj fun _ c ↦ (exists_eq_evalGL
    c).choose_spec ▸ classInner_evalGL.trans ?_, fun X h σ s ↦ .induce (exists_isRootChoice_GL
    s).choose_spec.1 a.isClassFunction (·.map (leftMulMatrix B)) (f := ϑ ∘ inl) ?_ (r' :=
    inl) ⟨inl_injective, ?_, ?_, ?_⟩ ?_ evalGL_conj fun _ c ↦
    (exists_eq_evalGL c).choose_spec ▸ classInner_evalGL.trans (by aesop)⟩
  · choose c hc using (s.ge <| q σ x · ▸ congr(B.repr $h _))
    have : 1 ⊗ₜ ∑ i, c i • b i = x.1 := B.ext_elem (by simpa [B, Finsupp.single_apply])
    exact ⟨.mk0 _ (x.ne_zero <| by simp [← this, ·]), Units.ext this⟩
  iterate 5 simp_all [range_inl_eq_ker_rightHom, σ.ext (g := 1) (s.le ⟨·, rfl⟩)]
  simpa [← r, rankInner.eq_1, mul_right_comm, mul_assoc] using
    rankInner_greenCuspidal_mulMu θ ((AlgHom.liftEquiv ..).2 φ) _
```

## `exists_lift_brauerLift`

> Known result: The Brauer lift is a virtual character; cuspidal times Steinberg is induced from a
> torus.

**Lemma**

assuming an instance of $\mathord{\text{IsAlgClosed}}\left(K\right)$ is available, There exists parameter of type $\mathord{\text{Hall}}\left(k'\right)$ $B$ such that $\mathord{\text{Lift}}\left(\mathbb{Z}, \mathord{\text{brauerLift}}\left(k, \theta\right), B\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsAlgClosed}}\left(K\right)\right], \\
\exists\, B : \mathord{\text{Hall}}\left(k'\right),\quad \mathord{\text{Lift}}\left(\mathbb{Z}, \mathord{\text{brauerLift}}\left(k, \theta\right), B\right)
\end{gathered}
$$

**Lean declaration (line 392)**

```lean
lemma exists_lift_brauerLift [IsAlgClosed K] : ∃ B : Hall k', Lift ℤ (brauerLift k θ) B
```

## `labelChar_X_sub_C`

> For T injective and χ a multiplicative character of k, the class function attached to the
> label X − x_χ equals χ∘det in dimension 1 and zero in other dimensions.

**Lemma**

For any parameter $\chi$, $\mathord{\text{labelChar}}\left(T, \left(\mathord{\text{Polynomial.X}} - C\left(\mathord{\text{charName}}\left(T, \chi\right).1\right) : k\left[X\right]\right)\right)$ equals $\mathord{\text{detChar}}\left(\chi\right).\mathord{\text{rankPart}}\left(1\right)$.

$$
\begin{gathered}
\forall\, \chi, \\
\mathord{\text{labelChar}}\left(T, \left(\mathord{\text{Polynomial.X}} - C\left(\mathord{\text{charName}}\left(T, \chi\right).1\right) : k\left[X\right]\right)\right) = \mathord{\text{detChar}}\left(\chi\right).\mathord{\text{rankPart}}\left(1\right)
\end{gathered}
$$

**Lean declaration (line 416)**

```lean
lemma labelChar_X_sub_C χ : labelChar T (Polynomial.X - C (charName T χ).1 : k[X]) =
  (detChar χ).rankPart 1
```

## `IsLabel.exists_eq_prod_of_splits`

> For T injective, a label c of degree r that splits over k is the product of X − x_{χ_i} for
> some r multiplicative characters χ_i of k, where x_χ is the element naming χ.

**Lemma**

assuming For any parameter of type $K$ $x$, if $\mathord{\text{aeval}}\left(x, c\right)$ equals $0$, then $x^{\mathord{\text{.card}}\left(k\right)}$ equals $x$ (denoted by $h$), There exists parameter of type $\mathord{\text{Fin}}\left(r\right) \to \mathord{\text{\_}}$ $\chi$ such that $c$ equals $\prod_{i} \left(\mathord{\text{Polynomial.X}} - C\left(\mathord{\text{charName}}\left(T, \chi\left(i\right)\right).1\right)\right)$.

$$
\begin{gathered}
\forall\, h : \forall\, x : K,\quad \mathord{\text{aeval}}\left(x, c\right) = 0 \Longrightarrow x^{\mathord{\text{.card}}\left(k\right)} = x, \\
\exists\, \chi : \mathord{\text{Fin}}\left(r\right) \to \mathord{\text{\_}},\quad c = \prod_{i} \left(\mathord{\text{Polynomial.X}} - C\left(\mathord{\text{charName}}\left(T, \chi\left(i\right)\right).1\right)\right)
\end{gathered}
$$

**Lean declaration (line 429)**

```lean
lemma IsLabel.exists_eq_prod_of_splits (h : ∀ x : K, aeval x c = 0 → x ^ .card k = x) : ∃ χ :
  Fin r → _, c = ∏ i, (Polynomial.X - C (charName T (χ i)).1)
```

## `rankPart_labelChar`

**Lemma**

$\mathord{\text{labelChar}}\left(T, c\right).\mathord{\text{rankPart}}\left(r\right)$ equals $\mathord{\text{labelChar}}\left(T, c\right)$.

$$
\mathord{\text{labelChar}}\left(T, c\right).\mathord{\text{rankPart}}\left(r\right) = \mathord{\text{labelChar}}\left(T, c\right)
$$

**Lean declaration (line 435)**

```lean
lemma rankPart_labelChar : (labelChar T c).rankPart r = labelChar T c
```

## `skew_greenTau_labelChar_eq_zero`

**Lemma**

For any parameter $d$, $e$, parameter of type $\mathord{\text{Irreducible}}\left(P\right)$ $i$, if $\mathord{\text{IsLabel}}\left(e, P\right)$ holds and $e$ equals $d$ and it is not the case that $P$ divides $c$, then $\mathord{\text{skew}}\left(d, \mathord{\text{greenTau}}\left(T, P\right), \mathord{\text{labelChar}}\left(T, c\right)\right)$ equals $0$.

$$
\begin{gathered}
\forall\, d, e,\; i : \mathord{\text{Irreducible}}\left(P\right), \\
\mathord{\text{IsLabel}}\left(e, P\right)\;\Longrightarrow \\
e = d\;\Longrightarrow \\
\neg P \mid c\;\Longrightarrow \\
\mathord{\text{skew}}\left(d, \mathord{\text{greenTau}}\left(T, P\right), \mathord{\text{labelChar}}\left(T, c\right)\right) = 0
\end{gathered}
$$

**Lean declaration (line 441)**

```lean
lemma skew_greenTau_labelChar_eq_zero {d e} (i : Irreducible P) : IsLabel e P → e = d → ¬P ∣ c →
    skew d (greenTau T P) (labelChar T c) = 0
```

## `rankInner_labelChar_mul_constOne`

**Lemma**

if $\mathord{\text{c.eval}}\left(1\right)$ does not equal $0$, then For any parameter $A$, $\mathord{\text{rankInner}}\left(r, \mathord{\text{labelChar}}\left(T, c\right), A \cdot \mathord{\text{constOne}}\right)$ equals $\mathord{\text{rankInner}}\left(r, \mathord{\text{labelChar}}\left(T, c\right), A\right)$.

$$
\begin{gathered}
\mathord{\text{c.eval}}\left(1\right) \ne 0\;\Longrightarrow \\
\forall\, A, \\
\mathord{\text{rankInner}}\left(r, \mathord{\text{labelChar}}\left(T, c\right), A \cdot \mathord{\text{constOne}}\right) = \mathord{\text{rankInner}}\left(r, \mathord{\text{labelChar}}\left(T, c\right), A\right)
\end{gathered}
$$

**Lean declaration (line 445)**

```lean
lemma rankInner_labelChar_mul_constOne : c.eval 1 ≠ 0 → ∀ A, rankInner r (labelChar T c)
  (A * constOne) = rankInner r (labelChar T c) A
```

## `rankInner_labelChar`

> Orthonormality: for T injective and labels c, c' of degree r, the inner product in dimension
> r of Ξ_c and Ξ_{c'} is 1 if c = c' and 0 otherwise.
> 
> Known result: Green's characters of GL_n(F_q) and the parabolic-induction ring.

**Lemma**

For any parameter $c'$, if $\mathord{\text{IsLabel}}\left(r, c'\right)$ holds, then $\mathord{\text{rankInner}}\left(r, \mathord{\text{labelChar}}\left(T, c\right), \mathord{\text{labelChar}}\left(T, c'\right)\right)$ equals $\mathord{\text{ite}}\left(c = c', 1, 0\right)$.

$$
\begin{gathered}
\forall\, c', \\
\mathord{\text{IsLabel}}\left(r, c'\right)\;\Longrightarrow \\
\mathord{\text{rankInner}}\left(r, \mathord{\text{labelChar}}\left(T, c\right), \mathord{\text{labelChar}}\left(T, c'\right)\right) = \mathord{\text{ite}}\left(c = c', 1, 0\right)
\end{gathered}
$$

**Lean declaration (line 453)**

```lean
lemma rankInner_labelChar : ∀ c', IsLabel r c' → rankInner r (labelChar T c) (labelChar T c') =
  ite (c = c') 1 0
```

## `IsLabel.isIrrChar_labelChar`

> Green's theorem: for T an injective multiplicative character of the algebraically closed K
> and c a label of degree |n|, the class function Ξ_c is an irreducible character of GL_n(k).
> 
> Known result: Green's characters of GL_n(F_q) and the parabolic-induction ring.

**Lemma**

For any parameter of type $\mathord{\text{IsLabel}}\left(\mathord{\text{Fintype.card}}\left(n\right), c\right)$ $\mathord{\text{hc}}$, $\mathord{\text{IsIrrChar}}\left(\mathord{\text{labelChar}}\left(T, c\right).\mathord{\text{evalGL}}\left(\left(n := n\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hc}} : \mathord{\text{IsLabel}}\left(\mathord{\text{Fintype.card}}\left(n\right), c\right), \\
\mathord{\text{IsIrrChar}}\left(\mathord{\text{labelChar}}\left(T, c\right).\mathord{\text{evalGL}}\left(\left(n := n\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 466)**

```lean
lemma IsLabel.isIrrChar_labelChar (hc : IsLabel (Fintype.card n) c) :
  IsIrrChar ((labelChar T c).evalGL (n := n))
```

## `lift_labelChar_self`

> For T injective and c a label, the class function Ξ_c, the product of the τ_P over the monic
> irreducible factors P of c, is in every dimension a combination of characters with natural
> number coefficients.

**Lemma**

$\mathord{\text{Lift}}\left(\mathbb{N}, \mathord{\text{labelChar}}\left(T, c\right), \mathord{\text{labelChar}}\left(T, c\right)\right)$ holds.

$$
\mathord{\text{Lift}}\left(\mathbb{N}, \mathord{\text{labelChar}}\left(T, c\right), \mathord{\text{labelChar}}\left(T, c\right)\right)
$$

**Lean declaration (line 478)**

```lean
lemma lift_labelChar_self : Lift ℕ (labelChar T c) (labelChar T c)
```

## `skew_detChar_labelChar_eq_zero`

**Lemma**

For any parameter $\chi$, if $\mathord{\text{c.eval}}\left(\mathord{\text{charName}}\left(T, \chi\right).1\right)$ does not equal $0$, then $\mathord{\text{skew}}\left(1, \mathord{\text{detChar}}\left(\chi\right).\mathord{\text{rankPart}}\left(1\right), \mathord{\text{labelChar}}\left(T, c\right)\right)$ equals $0$.

$$
\begin{gathered}
\forall\, \chi, \\
\mathord{\text{c.eval}}\left(\mathord{\text{charName}}\left(T, \chi\right).1\right) \ne 0\;\Longrightarrow \\
\mathord{\text{skew}}\left(1, \mathord{\text{detChar}}\left(\chi\right).\mathord{\text{rankPart}}\left(1\right), \mathord{\text{labelChar}}\left(T, c\right)\right) = 0
\end{gathered}
$$

**Lean declaration (line 482)**

```lean
lemma skew_detChar_labelChar_eq_zero {χ} : c.eval (charName T χ).1 ≠ 0 →
  skew 1 ((detChar χ).rankPart 1) (labelChar T c) = 0
```

## Lean context

```lean
section

open Finset Function Subgroup ComplexConjugate Fint SemidirectProduct AddMonoidAlgebra ZMod

variable {E E' Γ G G'} [Group E] [Group E'] [Group Γ] [Group G] [Group G'] [Finite E] [Finite E']
  [Finite Γ] [Finite G] [Finite G'] (π : E →* Γ) (σ : Γ)

variable {π σ} {j : G →* E} {r ρ h g α Y} (R : IsRootChoice π σ j r)

attribute [local simp] classInner mul_sum sum_mul Fintype.sum_prod_type Semiconj mem_centralizer_iff

omit [Finite Γ] in

attribute [-simp] mk_eq_inl_mul_inr

include R

omit [Finite E] [Finite Γ] [Finite G] in

omit [Finite E] [Finite Γ] [Finite G] in

omit R

open Matrix Hall GeneralLinearGroup Fintype Equiv Submodule

variable {k m n ι} [Field k] [Fintype m] [Fintype n] [LinearOrder ι] (b : n → ι)
  (F : ι → Hall k)

variable (k k' Z : Type*) {k₀} {R : _} [Field k] [Field k'] [Field k₀] [Algebra k k']
  [Algebra k₀ k'] [Finite k₀] [CommSemiring Z] [Algebra Z ℂ] [CommRing R] [Algebra R ℂ]
  {F G : Hall k} {F' G' : Hall k'} {σ : Gal(k'/k)} (n : _) [Fintype n]

variable {k k' n} (Φ : GalSemidirect k k' n → ℂ) (X : Hall k₀)

variable (k₀) in

variable (F F' n)

variable {Φ Z F F' n}

attribute [local simp] DescendsTo DescendsOnCoset Hall.evalGL HasCommonLift

variable [Finite k']

open Module Algebra TensorProduct LinearMap FiniteField

variable (k k' : Type*) {K L} {m : _} [Field k] [Field k'] [Algebra k k'] [Finite k] [Finite k']
  [Field K] [Algebra k K] [Algebra k' K] [IsScalarTower k k' K] (θ : MulChar K ℂ)
  [Field L] [Finite L] [Algebra k L]

omit [Finite k] in

attribute [local simp] classInner simClassOf_leftMulMatrix Hall.evalGL leftMulMatrix_eq_repr_mul
  DescendsOnCoset add_eq_zero_iff_neg_eq DescendsTo

seal Finset.univ Finset.sum Finset.prod in

end

open Polynomial Hall Classical

variable {k K n r} [Field k] [Finite k] [Field K] [Algebra k K] (T) [IsFaithfulMulChar K T]
  [Fintype n] {c P : k[X]} (hc : IsLabel r c)

attribute [local simp] skew_mul skew_of_isCuspidal isCuspidal_greenTau rankInner_greenTau IsLabel
  Irreducible.ne_one Monic.def irreducible_X_sub_C

include hc

omit hc in
```
