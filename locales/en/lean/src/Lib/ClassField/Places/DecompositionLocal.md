# Mathematical notes on `DecompositionLocal.lean`

Source file `src/Lib/ClassField/Places/DecompositionLocal.lean`

Declarations identified: 24.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
> (known result; see Lib.ClassField.Places.LocalFrobenius).
> 
> This file: Places from p-adic embeddings; decomposition group is Galois group of the completion.
> Decomposition field is local; normalised valuation; index equals e·f in towers.

## `EmbeddedNumberField`

> A number field K together with a chosen embedding into the fixed algebraic closure `Ω`
> of ℚ, given as an algebra structure.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 13)**

```lean
class EmbeddedNumberField K [Field K] extends NumberField K, Algebra K Ω
```

## `Instance 1`

This declaration is shown in the original Lean. The declaration uses equation or where syntax.

**Lean declaration (line 15)**

```lean
instance {K} [Field K] [NumberField K] [Algebra K Ω] : EmbeddedNumberField K where
```

## `IsPadicAt`

> The map K_v → ℚ̄_p is continuous and pulls the valuation ring back to that of K_v; j: Ω →
> ℚ̄_p agrees with it on K and pulls the valuation ring back to A.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 23)**

```lean
structure IsPadicAt where
  continuous : Continuous a.algebraMap
  valRingBelow_eq : valRingBelow _ (intQpBar p) = LocInt v
  comap_eq : (intQpBar p).comap j = A
  map_algebraMap x : j (algebraMap K Ω x) = a.algebraMap (algebraMap K _ x)
```

## `IsCompletionEmb`

> The decomposition group of A acts on ℚ̄_p as Gal(ℚ̄_p/K_v), K_v → ℚ̄_p is continuous and
> induces 𝓞_v, and j: Ω → ℚ̄_p is an equivariant K-embedding inducing A.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 31)**

```lean
class IsCompletionEmb extends MulSemiringAction (decompGroup Γ A) (PadicAlgCl p),
  IsLocalGalois (decompGroup Γ A) (LocField v)
  (intQpBar p), IsPadicAt v p A j where equivariant (g : decompGroup Γ A) x : j (g • x) = g • j x
```

## `isPlaceOver_placeOfEmb`

**Lemma**

$\mathord{\text{IsPlaceOver}}\left(\mathord{\text{intQpBar}}\left(p\right).\mathord{\text{comap}}\left(j\right), \mathord{\text{placeOfEmb}}\left(\mathord{\text{j.comp}}\left(\mathord{\text{algebraMap}}\left(K, \Omega\right)\right)\right)\right)$ holds.

$$
\mathord{\text{IsPlaceOver}}\left(\mathord{\text{intQpBar}}\left(p\right).\mathord{\text{comap}}\left(j\right), \mathord{\text{placeOfEmb}}\left(\mathord{\text{j.comp}}\left(\mathord{\text{algebraMap}}\left(K, \Omega\right)\right)\right)\right)
$$

**Lean declaration (line 37)**

```lean
lemma isPlaceOver_placeOfEmb : IsPlaceOver ((intQpBar p).comap j)
  (placeOfEmb (j.comp (algebraMap K Ω)))
```

## `exists_comap_intQpBar_eq`

> For Ω an algebraic closure of ℚ, every valuation subring A in which p has valuation below 1
> is the preimage of the integers of ℚ̄_p under some embedding Ω → ℚ̄_p.

**Lemma**

assuming $A\left(p\right)$ is less than $1$ (denoted by $h$), There exists parameter $e$ such that $\mathord{\text{intQpBar}}\left(p\right).\mathord{\text{comap}}\left(e\right)$ equals $A$.

$$
\begin{gathered}
\forall\, h : A\left(p\right) < 1, \\
\exists\, e,\quad \mathord{\text{intQpBar}}\left(p\right).\mathord{\text{comap}}\left(e\right) = A
\end{gathered}
$$

**Lean declaration (line 42)**

```lean
lemma exists_comap_intQpBar_eq (h : A p < 1) : ∃ e, (intQpBar p).comap e = A
```

## `nonempty_isCompletionEmb_of_isPadicAt`

> Let K_v embed continuously in Q̄_p, with its integers induced, and j : Ω → Q̄_p extend this
> on K. Then the decomposition group of the place induced by j acts on Q̄_p, compatibly with
> j, as the Galois group of Q̄_p over K_v.

**Lemma**

For any parameter of type $\mathord{\text{IsPadicAt}}\left(v, p, A, j\right)$ $H$, $\mathord{\text{Nonempty}}\left(\mathord{\text{IsCompletionEmb}}\left(v, p, \Gamma, A, j\right)\right)$ holds.

$$
\begin{gathered}
\forall\, H : \mathord{\text{IsPadicAt}}\left(v, p, A, j\right), \\
\mathord{\text{Nonempty}}\left(\mathord{\text{IsCompletionEmb}}\left(v, p, \Gamma, A, j\right)\right)
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma nonempty_isCompletionEmb_of_isPadicAt (H : IsPadicAt v p A j) :
  Nonempty (IsCompletionEmb v p Γ A j)
```

## `IsPadicAt.residueCard_eq`

**Lemma**

For any parameter of type $\mathord{\text{IsPadicAt}}\left(v, p, A, j\right)$ $H$, $\mathord{\text{\_root\_.residueCard}}\left(\mathord{\text{LocField}}\left(v\right), \mathord{\text{intQpBar}}\left(p\right)\right)$ equals $\mathord{\text{v.q}}$.

$$
\begin{gathered}
\forall\, H : \mathord{\text{IsPadicAt}}\left(v, p, A, j\right), \\
\mathord{\text{\_root\_.residueCard}}\left(\mathord{\text{LocField}}\left(v\right), \mathord{\text{intQpBar}}\left(p\right)\right) = \mathord{\text{v.q}}
\end{gathered}
$$

**Lean declaration (line 63)**

```lean
lemma IsPadicAt.residueCard_eq (H : IsPadicAt v p A j) : _root_.residueCard (LocField v)
  (intQpBar p) = v.q
```

## `IsPadicAt.isUniformiser_iff`

**Lemma**

For any parameter of type $\mathord{\text{LocField}}\left(v\right)$ $\pi$, parameter of type $\mathord{\text{IsPadicAt}}\left(v, p, A, j\right)$ $H$, $\mathord{\text{IsUniformiser}}\left(\mathord{\text{intQpBar}}\left(p\right), \pi\right)$ holds if and only if $\mathord{\text{Valued.v}}\left(\pi\right)$ equals $\mathord{\text{.exp}}\left(-1\right)$.

$$
\begin{gathered}
\forall\, \pi : \mathord{\text{LocField}}\left(v\right),\; H : \mathord{\text{IsPadicAt}}\left(v, p, A, j\right), \\
\mathord{\text{IsUniformiser}}\left(\mathord{\text{intQpBar}}\left(p\right), \pi\right) \iff \mathord{\text{Valued.v}}\left(\pi\right) = \mathord{\text{.exp}}\left(-1\right)
\end{gathered}
$$

**Lean declaration (line 66)**

```lean
lemma IsPadicAt.isUniformiser_iff {π : LocField v} (H : IsPadicAt v p A j) :
  IsUniformiser (intQpBar p) π ↔ Valued.v π = .exp (-1)
```

## `IsPlaceOver.exists_isCompletionEmb`

> If the valuation subring A of an algebraic closure Ω of the number field K lies over v,
> there are a prime p, a continuous embedding K_v → ℚ̄_p and an equivariant K-embedding Ω →
> ℚ̄_p inducing A, the decomposition group acting as Gal(ℚ̄_p/K_v) (`IsCompletionEmb`).

**Lemma**

For any parameter of type $\mathord{\text{IsPlaceOver}}\left(A, v\right)$ $h$, There exists parameter $p$, $f$, $a$, $j$ such that $\mathord{\text{Nonempty}}\left(\mathord{\text{IsCompletionEmb}}\left(\left(f := f\right), \left(a := a\right), v, p, \Gamma, A, j\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsPlaceOver}}\left(A, v\right), \\
\exists\, p, f, a, j,\quad \mathord{\text{Nonempty}}\left(\mathord{\text{IsCompletionEmb}}\left(\left(f := f\right), \left(a := a\right), v, p, \Gamma, A, j\right)\right)
\end{gathered}
$$

**Lean declaration (line 73)**

```lean
lemma IsPlaceOver.exists_isCompletionEmb (h : IsPlaceOver A v) :
    ∃ p f a j, Nonempty (IsCompletionEmb (f := f) (a := a) v p Γ A j)
```

## `cocycleKer`

> For a homomorphism a : G → R, R acting on M, and x : G → M with x(gk) = x(g) + a(g)x(k): the
> subgroup where x vanishes.

This declaration is shown in the original Lean. Expected ), found '.

**Lean declaration (line 86)**

```lean
def cocycleKer [Monoid R] [DistribMulAction R M] (a : G →* R) (c : ∀ g k, x (g * k) =
  x g + a g • x k) :=
  Subgroup.ofDiv (x ⁻¹' {0}) ⟨1, by simpa using c 1 1⟩ (by grind [inv_mul_cancel_right, smul_zero])
```

## `sah`

> Sah's lemma: let x : G → M satisfy x(gk) = x(g) + a(g)x(k), with scalars a(g) in R. If x
> vanishes at (γg)⁻¹gγ, then (a(γ) − 1)x(g) = (a(g) − 1)x(γ).

**Lemma**

For any parameter $\gamma$, $g$, if $x\left(\left(\gamma \cdot g\right)^{-1} \cdot \left(g \cdot \gamma\right)\right)$ equals $0$, then $\left(a\left(\gamma\right) - 1\right) \cdot x\left(g\right)$ equals $\left(a\left(g\right) - 1\right) \cdot x\left(\gamma\right)$.

$$
\begin{gathered}
\forall\, \gamma, g, \\
x\left(\left(\gamma \cdot g\right)^{-1} \cdot \left(g \cdot \gamma\right)\right) = 0\;\Longrightarrow \\
\left(a\left(\gamma\right) - 1\right) \cdot x\left(g\right) = \left(a\left(g\right) - 1\right) \cdot x\left(\gamma\right)
\end{gathered}
$$

**Lean declaration (line 95)**

```lean
lemma sah γ g : x ((γ * g)⁻¹ * (g * γ)) = 0 → (a γ - 1) • x g = (a g - 1) • x γ
```

## `cocycle_conj_eq_smul`

> Let x : G → M satisfy x(gk) = x(g) + a(g)x(k), with scalars a(g) in R. If a(g) fixes x(γ⁻¹),
> then x(γgγ⁻¹) = a(γ)x(g).

**Lemma**

For any parameter $g$, $\gamma$, if $a\left(g\right) \cdot x\left(\gamma^{-1}\right)$ equals $x\left(\gamma^{-1}\right)$, then $x\left(\gamma \cdot g \cdot \gamma^{-1}\right)$ equals $a\left(\gamma\right) \cdot x\left(g\right)$.

$$
\begin{gathered}
\forall\, g, \gamma, \\
a\left(g\right) \cdot x\left(\gamma^{-1}\right) = x\left(\gamma^{-1}\right)\;\Longrightarrow \\
x\left(\gamma \cdot g \cdot \gamma^{-1}\right) = a\left(\gamma\right) \cdot x\left(g\right)
\end{gathered}
$$

**Lean declaration (line 100)**

```lean
lemma cocycle_conj_eq_smul {g γ} : a g • x γ⁻¹ = x γ⁻¹ → x (γ * g * γ⁻¹) = a γ • x g
```

## `decompGroup_spec`

> Let A lie over v and F be the fixed field of its decomposition group D. Then D is the
> absolute Galois group of the henselian local field F, whose residue field has N v elements,
> and uniformisers of K at v remain uniformisers in F.

**Lemma**

$\mathord{\text{IsLocalGalois}}\left(\mathord{\text{decompGroup}}\left(\Gamma, A\right), \mathord{\text{fixedFieldOf}}\left(\mathord{\text{decompGroup}}\left(\Gamma, A\right)\right), A\right)$ holds and ($\mathord{\text{residueCard}}\left(\mathord{\text{fixedFieldOf}}\left(\mathord{\text{decompGroup}}\left(\Gamma, A\right)\right), A\right)$ equals $\mathord{\text{v.q}}$ and (For any parameter of type $\mathord{\text{Kˣ}}$ $\pi$, if $\mathord{\text{IsUniformiser}}\left(A, \mathord{\text{π.1}}\right)$ holds, then $\mathord{\text{IsUniformiser}}\left(A, \mathord{\text{π.map}}\left(\mathord{\text{algebraMap}}\left(K, \mathord{\text{fixedFieldOf}}\left(\mathord{\text{decompGroup}}\left(\Gamma, A\right)\right)\right).1\right).1\right)$ holds)).

$$
\mathord{\text{IsLocalGalois}}\left(\mathord{\text{decompGroup}}\left(\Gamma, A\right), \mathord{\text{fixedFieldOf}}\left(\mathord{\text{decompGroup}}\left(\Gamma, A\right)\right), A\right) \land \mathord{\text{residueCard}}\left(\mathord{\text{fixedFieldOf}}\left(\mathord{\text{decompGroup}}\left(\Gamma, A\right)\right), A\right) = \mathord{\text{v.q}} \land \left(\forall\, \pi : \mathord{\text{Kˣ}},\quad \mathord{\text{IsUniformiser}}\left(A, \mathord{\text{π.1}}\right) \Longrightarrow \mathord{\text{IsUniformiser}}\left(A, \mathord{\text{π.map}}\left(\mathord{\text{algebraMap}}\left(K, \mathord{\text{fixedFieldOf}}\left(\mathord{\text{decompGroup}}\left(\Gamma, A\right)\right)\right).1\right).1\right)\right)
$$

**Lean declaration (line 116)**

```lean
lemma decompGroup_spec : IsLocalGalois (decompGroup Γ A) (fixedFieldOf (decompGroup Γ A)) A ∧
  residueCard (fixedFieldOf (decompGroup Γ A)) A = v.q ∧ ∀ {π : Kˣ}, IsUniformiser A π.1 →
  IsUniformiser A (π.map (algebraMap K (fixedFieldOf (decompGroup Γ A))).1).1
```

## `exists_uniformiser`

**Lemma**

There exists parameter of type $\mathord{\text{Kˣ}}$ $\pi$ such that $\mathord{\text{v.valuation}}\left(K, \pi\right)$ equals $\mathord{\text{exp}}\left(-1\right)$ and $\mathord{\text{IsUniformiser}}\left(A, \mathord{\text{π.map}}\left(\mathord{\text{algebraMap}}\left(K, \mathord{\text{fixedFieldOf}}\left(\mathord{\text{decompGroup}}\left(\Gamma, A\right)\right)\right).1\right).1\right)$ holds.

$$
\exists\, \pi : \mathord{\text{Kˣ}},\quad \mathord{\text{v.valuation}}\left(K, \pi\right) = \mathord{\text{exp}}\left(-1\right) \land \mathord{\text{IsUniformiser}}\left(A, \mathord{\text{π.map}}\left(\mathord{\text{algebraMap}}\left(K, \mathord{\text{fixedFieldOf}}\left(\mathord{\text{decompGroup}}\left(\Gamma, A\right)\right)\right).1\right).1\right)
$$

**Lean declaration (line 134)**

```lean
lemma exists_uniformiser : ∃ π : Kˣ, v.valuation K π = exp (-1) ∧ IsUniformiser A (π.map (algebraMap
  K (fixedFieldOf (decompGroup Γ A))).1).1
```

## `ordRat_fixedFieldOf_decompGroup`

**Lemma**

$\mathord{\text{ordRat}}\left(\mathord{\text{fixedFieldOf}}\left(\mathord{\text{decompGroup}}\left(\Gamma, A\right)\right), A\right)$ equals $\mathord{\text{ordRat}}\left(K, A\right)$.

$$
\mathord{\text{ordRat}}\left(\mathord{\text{fixedFieldOf}}\left(\mathord{\text{decompGroup}}\left(\Gamma, A\right)\right), A\right) = \mathord{\text{ordRat}}\left(K, A\right)
$$

**Lean declaration (line 138)**

```lean
lemma ordRat_fixedFieldOf_decompGroup : ordRat (fixedFieldOf (decompGroup Γ A)) A =
  ordRat K A
```

## `exists_isFrob`

**Lemma**

There exists parameter of type $\Gamma$ $\varphi$ such that $\mathord{\text{IsFrob}}\left(A, \mathord{\text{v.q}}, \varphi\right)$ holds.

$$
\exists\, \varphi : \Gamma,\quad \mathord{\text{IsFrob}}\left(A, \mathord{\text{v.q}}, \varphi\right)
$$

**Lean declaration (line 143)**

```lean
lemma exists_isFrob : ∃ φ : Γ, IsFrob A v.q φ
```

## `ordRat_eq_zero_iff`

**Lemma**

For any parameter $x$, $\mathord{\text{ordRat}}\left(K, A, x\right)$ equals $0$ if and only if $A\left(\mathord{\text{x.toMul}}\right)$ equals $1$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{ordRat}}\left(K, A, x\right) = 0 \iff A\left(\mathord{\text{x.toMul}}\right) = 1
\end{gathered}
$$

**Lean declaration (line 146)**

```lean
lemma ordRat_eq_zero_iff {x} : ordRat K A x = 0 ↔ A x.toMul = 1
```

## `ordRat_nonneg_iff`

**Lemma**

For any parameter $x$, $0$ is less than or equal to $\mathord{\text{ordRat}}\left(K, A, x\right)$ if and only if $\uparrow \mathord{\text{x.toMul}}$ belongs to $A$.

$$
\begin{gathered}
\forall\, x, \\
0 \le \mathord{\text{ordRat}}\left(K, A, x\right) \iff \uparrow \mathord{\text{x.toMul}} \in A
\end{gathered}
$$

**Lean declaration (line 149)**

```lean
lemma ordRat_nonneg_iff x : 0 ≤ ordRat K A x ↔ ↑x.toMul ∈ A
```

## `ordRat_ofBase`

**Lemma**

For any parameter of type $\mathord{\text{Kˣ}}$ $x$, $\mathord{\text{ordRat}}\left(K, A, \mathord{\text{ofBase}}\left(\Gamma, \Omega, \mathord{\text{.ofMul}}\left(x\right)\right)\right)$ equals $-\mathord{\text{v.valuation}}\left(K, x\right).\mathord{\text{log}}$.

$$
\begin{gathered}
\forall\, x : \mathord{\text{Kˣ}}, \\
\mathord{\text{ordRat}}\left(K, A, \mathord{\text{ofBase}}\left(\Gamma, \Omega, \mathord{\text{.ofMul}}\left(x\right)\right)\right) = -\mathord{\text{v.valuation}}\left(K, x\right).\mathord{\text{log}}
\end{gathered}
$$

**Lean declaration (line 156)**

```lean
lemma ordRat_ofBase (x : Kˣ) : ordRat K A (ofBase Γ Ω (.ofMul x)) = -(v.valuation K x).log
```

## `ordRat_smul`

> For A lying over v, g ∈ Γ and x ∈ Ω^×, the additive valuation (normalised on K) of gx at gA
> equals that of x at A.

**Lemma**

For any parameter of type $\Gamma$ $g$, parameter $x$, $\mathord{\text{ordRat}}\left(K, g \cdot A, \mathord{\text{unitsRep}}\left(g, x\right)\right)$ equals $\mathord{\text{ordRat}}\left(K, A, x\right)$.

$$
\begin{gathered}
\forall\, g : \Gamma,\; x, \\
\mathord{\text{ordRat}}\left(K, g \cdot A, \mathord{\text{unitsRep}}\left(g, x\right)\right) = \mathord{\text{ordRat}}\left(K, A, x\right)
\end{gathered}
$$

**Lean declaration (line 163)**

```lean
lemma ordRat_smul (g : Γ) x : ordRat K (g • A) (unitsRep g x) = ordRat K A x
```

## `ordRat_int_of_inertia_fixed`

**Lemma**

For any parameter $x$, assuming For any parameter $g$, if $g$ belongs to $\mathord{\text{inertiaGroup}}\left(\Gamma, A\right)$, then $\mathord{\text{unitsRep}}\left(g, x\right)$ equals $x$ (denoted by $\mathord{\text{hx}}$), There exists integer $n$ such that $\mathord{\text{ordRat}}\left(K, A, x\right)$ equals $n$.

$$
\begin{gathered}
\forall\, x,\; \mathord{\text{hx}} : \forall\, g,\quad g \in \mathord{\text{inertiaGroup}}\left(\Gamma, A\right) \Longrightarrow \mathord{\text{unitsRep}}\left(g, x\right) = x, \\
\exists\, n\in \mathbb{Z},\quad \mathord{\text{ordRat}}\left(K, A, x\right) = n
\end{gathered}
$$

**Lean declaration (line 169)**

```lean
lemma ordRat_int_of_inertia_fixed {x} (hx : ∀ g ∈ inertiaGroup Γ A, unitsRep g x = x) : ∃ n : ℤ,
  ordRat K A x = n
```

## `ramification_in_tower`

> Let U ≤ Γ be open, with field L, and A lie over v and w, of ramification index e, residue
> degree f. Then [Dec(A) : U ∩ Dec(A)] = ef; Ine(A) ≤ U gives e = 1; Dec(A) ≤ U gives q_w =
> q_v, ord_L = ord_K.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 176)**

```lean
lemma ramification_in_tower (U : Subgroup Γ) [O :
  Fact U.IsOpen] {L} [Field L] [EmbeddedNumberField L]
  [IsProGalois U L Ω] [Algebra K L] [IsScalarTower K L Ω] {w : FinPlace L} (h' : IsPlaceOver A w) :
  let e := w.1.ramificationIdx (𝓞 K); (decompGroup Γ A ≤ U → w.q = v.q ∧ ordRat L A = ordRat K A) ∧
  (inertiaGroup Γ A ≤ U → e = 1) ∧ U.relIndex (decompGroup Γ A) = e * w.1.inertiaDeg (𝓞 K) := by
  obtain ⟨⟨G, ⟨a⟩⟩, ⟨π⟩⟩ := h.decompGroup_spec Γ, h.exists_uniformiser Γ,
    LiesOver.mk congr($(h.unique h'.isPlaceOver_below).1)
  obtain ⟨_, _, ⟨⟨n, ⟨q⟩⟩⟩⟩ := (G.of_finite (id ⟨U.subgroupOf _, O.1.preimage_val⟩)).2.1
  erw [← (fixedFieldOf (U.subgroupOf _)).copy_eq (fixedFieldOf (decompGroup U A)) (by aesop), a,
    (h'.decompGroup_spec U).2.1, FinPlace.q,
    h.ordRat_fixedFieldOf_decompGroup Γ, h'.ordRat_fixedFieldOf_decompGroup U,
    ← absNorm_pow_inertiaDeg v.1, Nat.pow_right_inj v.one_lt_q] at *
  cases by simpa [*, h.ordRat_ofBase, ← v.valuation_liesOver L, ramificationIdx'_eq_ramificationIdx,
    v.3] using (congrArg _ (ext (u := (ofBase Γ Ω (.ofMul π)).1)
      (IsScalarTower.algebraMap_apply ..))).trans (h'.ordRat_ofBase (Γ := U) (π.map _))
  exact ⟨(by simp_all [U.subgroupOf_eq_top.2 ·]), q ▸ by tauto⟩
```

## `decompGroup_le`

**Lemma**

For any parameter $\varphi$, parameter of type $\mathord{\text{IsFrob}}\left(A, \mathord{\text{v.q}}, \varphi\right)$ $\mathord{\text{hφ}}$, parameter $U$, parameter of type $\mathord{\text{U.IsOpen}}$ $\mathord{\text{hU}}$, assuming $\mathord{\text{inertiaGroup}}\left(\Gamma, A\right)$ is less than or equal to $U$ (denoted by $\mathord{\text{hI}}$) and $\varphi$ belongs to $U$ (denoted by $m$), $\mathord{\text{decompGroup}}\left(\Gamma, A\right)$ is less than or equal to $U$.

$$
\begin{gathered}
\forall\, \varphi,\; \mathord{\text{hφ}} : \mathord{\text{IsFrob}}\left(A, \mathord{\text{v.q}}, \varphi\right),\; U,\; \mathord{\text{hU}} : \mathord{\text{U.IsOpen}},\; \mathord{\text{hI}} : \mathord{\text{inertiaGroup}}\left(\Gamma, A\right) \le U,\; m : \varphi \in U, \\
\mathord{\text{decompGroup}}\left(\Gamma, A\right) \le U
\end{gathered}
$$

**Lean declaration (line 193)**

```lean
lemma decompGroup_le {φ} (hφ : IsFrob A v.q φ) {U} (hU : U.IsOpen) (hI : inertiaGroup Γ A ≤ U)
    (m : φ ∈ U) : decompGroup Γ A ≤ U
```

## Lean context

```lean
open Valued Valuation MulSemiringAction Classical Fact

variable {K} [Field K] [EmbeddedNumberField K] (v : FinPlace K) (p) [f : Fact (Nat.Prime p)] (Γ)
  [Group Γ] [TopologicalSpace Γ] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω] (A : ClosurePlace)
  [a : Algebra (LocField v) (PadicAlgCl p)] (j : Ω →+* PadicAlgCl p)

variable {v p A}

variable {G R M} [Group G] [AddCommGroup M] {a : G → R} {x : G → M}

variable [Ring R] [Module R M] (c : ∀ g k, x (g * k) = x g + a g • x k)

include c

omit c

namespace IsPlaceOver

open NumberField Pointwise Rat Units DiscreteUnits Ideal WithZero IsLocalRing RingHom Valuation

variable (Γ : _) {K :
  _} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K] [MulSemiringAction Γ Ω]
  [IsProGalois Γ K Ω] {A : ClosurePlace} {v : FinPlace K} (h : IsPlaceOver A v)

include h

variable {Γ}
```
