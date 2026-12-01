# Mathematical notes on `LevelModulus.lean`

Source file `src/Lib/ClassField/HeckeCharacter/LevelModulus.lean`

Declarations identified: 22.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM
> field (known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).
> 
> Part of: Contravariant form on Weyl's lattice, Fischer product, irreducibility under U(n) (known
> result; see Lib.Adelic.CuspForms.DeltaForms).
> 
> This file: Surjective reduction of the level group; tame characters modulo a modulus. Polarisation
> of determinant powers through the Fischer pairing, from unitary to all matrices. The modulus M^c Q
> built from the chosen places and its support.

## `exists_reductionK₀_eq`

> Every g in GL_n(O_E/𝔪) is the reduction modulo 𝔪 of an element of K₀ supported on the places
> dividing 𝔪 and their conjugates.

**Lemma**

For any parameter of type $\mathord{\text{GL}}\left(n, \mathord{\text{𝔪.ResRing}}\right)$ $g$, There exists parameter $k$ such that $\uparrow k$ belongs to $\mathord{\text{Gf.supportedOn}}\left(n, \mathord{\text{𝔪.places}}\right)$ and $\mathord{\text{𝔪.reductionK₀}}\left(k\right)$ equals $g$.

$$
\begin{gathered}
\forall\, g : \mathord{\text{GL}}\left(n, \mathord{\text{𝔪.ResRing}}\right), \\
\exists\, k,\quad \uparrow k \in \mathord{\text{Gf.supportedOn}}\left(n, \mathord{\text{𝔪.places}}\right) \land \mathord{\text{𝔪.reductionK₀}}\left(k\right) = g
\end{gathered}
$$

**Lean declaration (line 24)**

```lean
lemma exists_reductionK₀_eq (g : GL n 𝔪.ResRing) : ∃ k, ↑k ∈ Gf.supportedOn n 𝔪.places ∧
  𝔪.reductionK₀ k = g
```

## `liftMod`

> A chosen lift of g ∈ GL_n(O_E/𝔪) to K₀, with component 1 outside the places dividing 𝔪 and their
> conjugates.

**Definition**

Given parameter of type $\mathord{\text{GL}}\left(n, \mathord{\text{𝔪.ResRing}}\right)$ $g$, define $\mathord{\text{liftMod}}\left(g\right)$ as $\mathord{\text{exists\_reductionK₀\_eq}}\left(g\right).\mathord{\text{choose}}$.

$$
\mathord{\text{liftMod}}\left(g\right) = \mathord{\text{exists\_reductionK₀\_eq}}\left(g\right).\mathord{\text{choose}}
$$

**Lean declaration (line 36)**

```lean
noncomputable def liftMod (g : GL n 𝔪.ResRing) := (exists_reductionK₀_eq g).choose
```

## `reductionK₀_liftMod`

**Lemma**

For any parameter of type $\mathord{\text{GL}}\left(n, \mathord{\text{𝔪.ResRing}}\right)$ $g$, $\mathord{\text{𝔪.reductionK₀}}\left(\mathord{\text{liftMod}}\left(g\right)\right)$ equals $g$.

$$
\begin{gathered}
\forall\, g : \mathord{\text{GL}}\left(n, \mathord{\text{𝔪.ResRing}}\right), \\
\mathord{\text{𝔪.reductionK₀}}\left(\mathord{\text{liftMod}}\left(g\right)\right) = g
\end{gathered}
$$

**Lean declaration (line 38)**

```lean
@[simp] lemma reductionK₀_liftMod (g : GL n 𝔪.ResRing) : 𝔪.reductionK₀ (liftMod g) =
  g
```

## `reductionK₀_surjective`

**Lemma**

$\mathord{\text{Function.Surjective}}\left(\mathord{\text{𝔪.reductionK₀}}\left(\left(n := n\right)\right)\right)$ holds.

$$
\mathord{\text{Function.Surjective}}\left(\mathord{\text{𝔪.reductionK₀}}\left(\left(n := n\right)\right)\right)
$$

**Lean declaration (line 41)**

```lean
@[simp] lemma reductionK₀_surjective : Function.Surjective (𝔪.reductionK₀ (n := n))
```

## `Modulus.levelOfSubgroup`

> The level cut out by a subgroup H of GL_n(O_E/𝔪): the elements of K_0 (`Kf`) whose
> reduction modulo 𝔪 lies in H, as a subgroup of G_f.

**Abbreviation**

Given parameter $\mathord{\text{𝔪}}$, $H$, define $\mathord{\text{Modulus.levelOfSubgroup}}\left(\mathord{\text{𝔪}}, H\right)$ as $\mathord{\text{Subgroup.comap}}\left(\mathord{\text{reductionK₀}}\left(\mathord{\text{𝔪}}\right), H\right).\mathord{\text{map}}\left(\mathord{\text{Kf}}\left(E, n\right).\mathord{\text{subtype}}\right)$.

$$
\mathord{\text{Modulus.levelOfSubgroup}}\left(\mathord{\text{𝔪}}, H\right) = \mathord{\text{Subgroup.comap}}\left(\mathord{\text{reductionK₀}}\left(\mathord{\text{𝔪}}\right), H\right).\mathord{\text{map}}\left(\mathord{\text{Kf}}\left(E, n\right).\mathord{\text{subtype}}\right)
$$

**Lean declaration (line 46)**

```lean
noncomputable abbrev Modulus.levelOfSubgroup 𝔪 H :=
  (Subgroup.comap (reductionK₀ 𝔪) H).map (Kf E n).subtype
```

## `Modulus.principalLevel_le_levelOfSubgroup`

**Lemma**

For any parameter $a$, parameter of type $\mathord{\text{Subgroup}}\left(\mathord{\text{GL}}\left(n, \mathord{\text{𝔪.ResRing}}\right)\right)$ $H$, assuming $a$ belongs to $\mathord{\text{𝔪.ideal}}$ (denoted by $h$), $\mathord{\text{principalLevel}}\left(n, a\right)$ is less than or equal to $\mathord{\text{𝔪.levelOfSubgroup}}\left(H\right)$.

$$
\begin{gathered}
\forall\, a,\; H : \mathord{\text{Subgroup}}\left(\mathord{\text{GL}}\left(n, \mathord{\text{𝔪.ResRing}}\right)\right),\; h : a \in \mathord{\text{𝔪.ideal}}, \\
\mathord{\text{principalLevel}}\left(n, a\right) \le \mathord{\text{𝔪.levelOfSubgroup}}\left(H\right)
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma Modulus.principalLevel_le_levelOfSubgroup {a} {H : Subgroup (GL n 𝔪.ResRing)} (h :
  a ∈ 𝔪.ideal) : principalLevel n a ≤ 𝔪.levelOfSubgroup H
```

## `Instance 1`

**Typeclass instance**

Given parameter of type $\mathord{\text{Subgroup}}\left(\mathord{\text{GL}}\left(n, \mathord{\text{𝔪.ResRing}}\right)\right)$ $H$, provide an instance of $\mathord{\text{IsLevel}}\left(\mathord{\text{𝔪.levelOfSubgroup}}\left(H\right)\right)$.

$$
\mathord{\text{IsLevel}}\left(\mathord{\text{𝔪.levelOfSubgroup}}\left(H\right)\right)
$$

**Lean declaration (line 53)**

```lean
instance {H : Subgroup (GL n 𝔪.ResRing)} : IsLevel (𝔪.levelOfSubgroup H)
```

## `Modulus.stdLevelIndex_levelOfSubgroup`

**Lemma**

For any parameter of type $\mathord{\text{Subgroup}}\left(\mathord{\text{GL}}\left(n, \mathord{\text{𝔪.ResRing}}\right)\right)$ $H$, $\mathord{\text{stdLevelIndex}}\left(\mathord{\text{𝔪.levelOfSubgroup}}\left(H\right)\right)$ equals $\mathord{\text{H.index}}$.

$$
\begin{gathered}
\forall\, H : \mathord{\text{Subgroup}}\left(\mathord{\text{GL}}\left(n, \mathord{\text{𝔪.ResRing}}\right)\right), \\
\mathord{\text{stdLevelIndex}}\left(\mathord{\text{𝔪.levelOfSubgroup}}\left(H\right)\right) = \mathord{\text{H.index}}
\end{gathered}
$$

**Lean declaration (line 57)**

```lean
lemma Modulus.stdLevelIndex_levelOfSubgroup {H : Subgroup (GL n 𝔪.ResRing)} :
  stdLevelIndex (𝔪.levelOfSubgroup H) = H.index
```

## `Modulus.mem_principalLevel_iff`

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 64)**

```lean
lemma Modulus.mem_principalLevel_iff (e : 𝔪.ideal = span {a}) k : k.1 ∈ principalLevel n a ↔
  𝔪.reductionK₀ k = 1 := by simpa [principalLevel, *, Kf.map_eq_one, ↓reduction_eq_zero_iff,
  mem_span_singleton, dvd_def, Subtype.ext_iff] using .rfl
```

## `Modulus.charOfTamePart`

> The multiplicative character x ↦ ∏_{w∣𝔪} ψ_w(x mod w) of O_E/𝔪, for characters ψ_w of the
> residue fields.

This declaration is shown in the original Lean. Complex summation or product index.

**Lean declaration (line 70)**

```lean
@[simps -isSimp] noncomputable def Modulus.charOfTamePart 𝔪 (ψ : ∀ w : FinPlace E, MulChar (ResField
  w) ℂ) := MulChar.mk ⟨⟨fun x ↦ ∏ᶠ w : places 𝔪, ψ _ (modulusResidue _ w.2 x), by simp⟩, by simp⟩
  (Quot.ind fun _ ↦ (fun ⟨M, _, c⟩ ↦ by simpa [prod_eq_zero_iff, apply_eq_zero_iff] using
  ⟨⟨_, .under .., NeZero.out⟩, le_comap_of_map_le (by simp), algebraMap_ResField_eq_zero.2 c⟩) ∘
  exists_max_ideal_of_mem_nonunits)
```

## `IsTameFor`

> 𝔪 ≠ (1), ν has weight e and tame part (ψ_w) nontrivial exactly at the primes w dividing 𝔪,
> and χ = ∏ψ_w on O_E/𝔪.

**Definition of the proposition**

For any type $E$, parameter of type $\mathord{\text{Modulus}}\left(E\right)$ $\mathord{\text{𝔪}}$, parameter of type $\mathord{\text{AutChar}}\left(E\right)$ $\nu$, parameter $e$, parameter of type $\mathord{\text{MulChar}}\left(\mathord{\text{𝔪.ResRing}}, \mathbb{C}\right)$ $\chi$, assuming $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available, $\mathord{\text{Nonempty}}\left(\mathord{\text{𝔪.places}}\right)$ holds and (There exists parameter $\psi$ such that $\mathord{\text{ν.HasWeight}}\left(e, \psi\right)$ holds and ((For any parameter $w$, $\psi\left(w\right)$ does not equal $1$ if and only if $w$ belongs to $\mathord{\text{𝔪.places}}$) and $\chi$ equals $\mathord{\text{𝔪.charOfTamePart}}\left(\psi\right)$)).

$$
\begin{gathered}
\forall\, E : \mathord{\text{Type}},\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; \mathord{\text{𝔪}} : \mathord{\text{Modulus}}\left(E\right),\; \nu : \mathord{\text{AutChar}}\left(E\right),\; e,\; \chi : \mathord{\text{MulChar}}\left(\mathord{\text{𝔪.ResRing}}, \mathbb{C}\right), \\
\mathord{\text{Nonempty}}\left(\mathord{\text{𝔪.places}}\right) \land \left(\exists\, \psi,\quad \mathord{\text{ν.HasWeight}}\left(e, \psi\right) \land \left(\forall\, w,\quad \psi\left(w\right) \ne 1 \iff w \in \mathord{\text{𝔪.places}}\right) \land \chi = \mathord{\text{𝔪.charOfTamePart}}\left(\psi\right)\right)
\end{gathered}
$$

**Lean declaration (line 78)**

```lean
def IsTameFor {E : Type} [Field E] [CMType E]
    (𝔪 : Modulus E) (ν : AutChar E) e (χ : MulChar 𝔪.ResRing ℂ) :=
  Nonempty 𝔪.places ∧ ∃ ψ, ν.HasWeight e ψ ∧ (∀ w, ψ w ≠ 1 ↔ w ∈ 𝔪.places) ∧ χ = 𝔪.charOfTamePart ψ
```

## `AutChar.HasWeight.apply_det_eq_charOfTamePart`

**Lemma**

For any type $E$, parameter of type $\mathord{\text{Modulus}}\left(E\right)$ $\mathord{\text{𝔪}}$, parameter of type $\mathord{\text{AutChar}}\left(E\right)$ $\nu$, parameter of type $\mathord{\text{InfinitePlace}}\left(E\right) \to \mathbb{Z}$ $e$, parameter of type $n \to \mathord{\text{\_}}$ $s$, parameter $\psi$, parameter of type $\mathord{\text{HasWeight}}\left(\nu, e, \psi\right)$ $a$, parameter $k$, assuming $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available and For any parameter $w$, if $w$ does not belong to $\mathord{\text{𝔪.places}}$, then $\psi\left(w\right)$ equals $1$ (denoted by $b$), $\mathord{\text{ν.1}}\left(\mathord{\text{detFin}}\left(s, \mathord{\text{k.1}}\right)\right)$ equals $\mathord{\text{𝔪.charOfTamePart}}\left(\psi, \mathord{\text{𝔪.reductionK₀}}\left(k\right).1.\mathord{\text{det}}\right)$.

$$
\begin{gathered}
\forall\, E : \mathord{\text{Type}},\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; \mathord{\text{𝔪}} : \mathord{\text{Modulus}}\left(E\right),\; \nu : \mathord{\text{AutChar}}\left(E\right),\; e : \mathord{\text{InfinitePlace}}\left(E\right) \to \mathbb{Z},\; s : n \to \mathord{\text{\_}},\; \psi,\; a : \mathord{\text{HasWeight}}\left(\nu, e, \psi\right),\; b : \forall\, w,\quad w \notin \mathord{\text{𝔪.places}} \Longrightarrow \psi\left(w\right) = 1,\; k, \\
\mathord{\text{ν.1}}\left(\mathord{\text{detFin}}\left(s, \mathord{\text{k.1}}\right)\right) = \mathord{\text{𝔪.charOfTamePart}}\left(\psi, \mathord{\text{𝔪.reductionK₀}}\left(k\right).1.\mathord{\text{det}}\right)
\end{gathered}
$$

**Lean declaration (line 82)**

```lean
lemma AutChar.HasWeight.apply_det_eq_charOfTamePart {E : Type} [Field E] [CMType E] {𝔪 : Modulus E}
    {ν : AutChar E} {e :
  InfinitePlace E → ℤ} {s : n → _} {ψ} (a : HasWeight ν e ψ) (b : ∀ w ∉ 𝔪.places, ψ w = 1) k :
  ν.1 (detFin s k.1) = 𝔪.charOfTamePart ψ (𝔪.reductionK₀ k).1.det
```

## `IsTameFor.inv`

**Lemma**

For any type $E$, parameter of type $\mathord{\text{Modulus}}\left(E\right)$ $\mathord{\text{𝔪}}$, parameter $\nu$, $e$, $\chi$, parameter of type $\mathord{\text{IsTameFor}}\left(\mathord{\text{𝔪}}, \nu, e, \chi\right)$ $h$, assuming $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available, $\mathord{\text{IsTameFor}}\left(\mathord{\text{𝔪}}, \nu^{-1}, -e, \chi^{-1}\right)$ holds.

$$
\begin{gathered}
\forall\, E : \mathord{\text{Type}},\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; \mathord{\text{𝔪}} : \mathord{\text{Modulus}}\left(E\right),\; \nu, e, \chi,\; h : \mathord{\text{IsTameFor}}\left(\mathord{\text{𝔪}}, \nu, e, \chi\right), \\
\mathord{\text{IsTameFor}}\left(\mathord{\text{𝔪}}, \nu^{-1}, -e, \chi^{-1}\right)
\end{gathered}
$$

**Lean declaration (line 88)**

```lean
lemma IsTameFor.inv {E : Type} [Field E] [CMType E] {𝔪 : Modulus E}
    {ν e χ} (h : IsTameFor 𝔪 ν e χ) : IsTameFor 𝔪 ν⁻¹ (-e)
  χ⁻¹
```

## `IsTameFor.mul`

**Lemma**

For any type $E$, parameter of type $\mathord{\text{Modulus}}\left(E\right)$ $\mathord{\text{𝔪}}$, parameter $\nu$, $e$, $\chi$, parameter of type $\mathord{\text{IsTameFor}}\left(\mathord{\text{𝔪}}, \nu, e, \chi\right)$ $h$, parameter $\mu$, $d$, parameter of type $\mathord{\text{μ.HasWeight}}\left(d, 1\right)$ $a$, assuming $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available, $\mathord{\text{IsTameFor}}\left(\mathord{\text{𝔪}}, \nu \cdot \mu, e + d, \chi\right)$ holds.

$$
\begin{gathered}
\forall\, E : \mathord{\text{Type}},\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; \mathord{\text{𝔪}} : \mathord{\text{Modulus}}\left(E\right),\; \nu, e, \chi,\; h : \mathord{\text{IsTameFor}}\left(\mathord{\text{𝔪}}, \nu, e, \chi\right),\; \mu, d,\; a : \mathord{\text{μ.HasWeight}}\left(d, 1\right), \\
\mathord{\text{IsTameFor}}\left(\mathord{\text{𝔪}}, \nu \cdot \mu, e + d, \chi\right)
\end{gathered}
$$

**Lean declaration (line 92)**

```lean
lemma IsTameFor.mul {E : Type} [Field E] [CMType E] {𝔪 : Modulus E}
    {ν e χ} (h : IsTameFor 𝔪 ν e χ) {μ d} (a : μ.HasWeight d 1) :
    IsTameFor 𝔪 (ν * μ) (e + d) χ
```

## `IsTameFor.apply_det`

**Lemma**

For any type $E$, parameter of type $\mathord{\text{Modulus}}\left(E\right)$ $\mathord{\text{𝔪}}$, parameter of type $\mathord{\text{AutChar}}\left(E\right)$ $\nu$, parameter of type $\mathord{\text{InfinitePlace}}\left(E\right) \to \mathbb{Z}$ $e$, parameter of type $\mathord{\text{MulChar}}\left(\mathord{\text{𝔪.ResRing}}, \mathbb{C}\right)$ $\chi$, parameter of type $n \to \mathord{\text{\_}}$ $s$, parameter of type $\mathord{\text{IsTameFor}}\left(\mathord{\text{𝔪}}, \nu, e, \chi\right)$ $h$, parameter $k$, assuming $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available, $\mathord{\text{ν.1}}\left(\mathord{\text{detFin}}\left(s, \mathord{\text{k.1}}\right)\right)$ equals $\chi\left(\mathord{\text{𝔪.reductionK₀}}\left(k\right).1.\mathord{\text{det}}\right)$.

$$
\begin{gathered}
\forall\, E : \mathord{\text{Type}},\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; \mathord{\text{𝔪}} : \mathord{\text{Modulus}}\left(E\right),\; \nu : \mathord{\text{AutChar}}\left(E\right),\; e : \mathord{\text{InfinitePlace}}\left(E\right) \to \mathbb{Z},\; \chi : \mathord{\text{MulChar}}\left(\mathord{\text{𝔪.ResRing}}, \mathbb{C}\right),\; s : n \to \mathord{\text{\_}},\; h : \mathord{\text{IsTameFor}}\left(\mathord{\text{𝔪}}, \nu, e, \chi\right),\; k, \\
\mathord{\text{ν.1}}\left(\mathord{\text{detFin}}\left(s, \mathord{\text{k.1}}\right)\right) = \chi\left(\mathord{\text{𝔪.reductionK₀}}\left(k\right).1.\mathord{\text{det}}\right)
\end{gathered}
$$

**Lean declaration (line 96)**

```lean
lemma IsTameFor.apply_det {E : Type} [Field E] [CMType E] {𝔪 : Modulus E}
    {ν : AutChar E} {e : InfinitePlace E → ℤ} {χ :
  MulChar 𝔪.ResRing ℂ} {s : n → _} (h : IsTameFor 𝔪 ν e χ) k : ν.1 (detFin s k.1) =
  χ (𝔪.reductionK₀ k).1.det
```

## `pairedDetProd`

> The element ∏_τ ∏_k det(η_{τk} Y_τ) of the ℂ-algebra S, for n×a matrices Y_τ over S and
> complex a×n matrices η_{τk}.

**Definition**

define $\mathord{\text{pairedDetProd}}$ as $\prod_{\tau} \prod_{k} \left(\eta\left(\tau, k\right).\mathord{\text{map}}\left(\mathord{\text{algebraMap}}\left(\mathbb{C}, S\right)\right) \cdot \mathord{\text{of}}\left(Y\left(\tau\right)\right)\right).\mathord{\text{det}}$.

$$
\mathord{\text{pairedDetProd}} = \prod_{\tau} \prod_{k} \left(\eta\left(\tau, k\right).\mathord{\text{map}}\left(\mathord{\text{algebraMap}}\left(\mathbb{C}, S\right)\right) \cdot \mathord{\text{of}}\left(Y\left(\tau\right)\right)\right).\mathord{\text{det}}
$$

**Lean declaration (line 106)**

```lean
noncomputable def pairedDetProd := ∏ τ, ∏ k, ((η τ k).map (algebraMap ℂ S) * of (Y τ)).det
```

## `fockPairing_polarisation`

> Polarisation: suppose M(q(uᵀY)) = K(u) for all tuples u of unitary n×n matrices. Then ⟨q,
> ∏_τ det(rows r)^{#ι_τ}⟩·M(∏ det(η_{τk}Y_τ)) = ⟨K, ∏ det(η_{τk}X_τ)⟩ in the Fock pairing, X_τ
> being the columns r of the generic n×n matrix.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 111)**

```lean
lemma fockPairing_polarisation (M : S →ₗ[ℂ] ℂ) {r} q K (h : ∀ u : Φ → USign 1, M (aeval (fun (τ, j,
  k) ↦ ∑ i, (u τ).1.1 i j • Y τ i k) q) = eval (fun (τ, i, j) ↦ (u τ).1.1 i j) K) : fockPairing ℂ q
  (∏ τ, letterMinor τ r id ^ Fintype.card (ι τ)) * M (pairedDetProd Y η) =
  fockPairing ℂ K (pairedDetProd (X ⟨·, ·, r ·⟩) η) := by
  choose t e using (algebraTensorAlgEquiv ℂ S).surjective (linSubst (of fun (σ, j, k)
    (τ, c, i) ↦ ite (σ = τ ∧ j = i) (Y τ c k) 0)ᵀ (MvPolynomial.map (algebraMap ..) q))
  obtain ⟨s, rfl⟩ := t.exists_finset
  have e P x := congr((M (fockPairing S $e (MvPolynomial.map (algebraMap ℂ S) P)),
    M (aeval (algebraMap ℂ S ∘ x) $e)))
  simp [← eval₂_comp, ← map_fockPairing, ↓← fockPairing_linSubst, linSubst, Fintype.sum_prod_type,
    ite_and, aeval_bind₁, Algebra.algebraMap_eq_smul_one, forall_and] at *
  rw [← (sub_eq_zero.1 (funext fun x ↦ .trans ((eval_rename (Prod.rec .mk) ..).symm.trans
    (PolyRep.zariski_dense_unitary (x ⟨·, ·, ·⟩) _ fun u hu ↦ ?_) :) ?_) : ∑ i ∈ s, M i.1 • i.2 =
    K)] <;> simp [*, mul_comm (M _), eval_rename]
  rw [← smul_eq_mul, ← map_smul, Algebra.smul_def, map_fockPairing, mul_comm,
    ← (fockPairing S).smul_right]
  simp only [letterMinor, pairedDetProd, map_prod, ← card_univ, ← prod_const, ← C_mul',
    RingHom.map_det, ← prod_mul_distrib, ← det_mul, ← (of _).det_transpose]
  simp [det_apply', Matrix.mul_apply]
  exact h (U.of (by simp) _ <| by simp [hu ·])
```

## `prod_places_le_iff`

**Lemma**

For any parameter $\iota$, parameter of type $\iota \to \mathord{\text{FinPlace}}\left(E\right)$ $u$, parameter $w$, assuming $\iota$ is a finite type, $\prod_{i} u\left(i\right).1$ is less than or equal to $\mathord{\text{w.1}}$ if and only if (There exists parameter $i$ such that $u\left(i\right)$ equals $w$).

$$
\begin{gathered}
\forall\, \iota,\; \left[\mathord{\text{Fintype}}\left(\iota\right)\right],\; u : \iota \to \mathord{\text{FinPlace}}\left(E\right),\; w, \\
\prod_{i} u\left(i\right).1 \le \mathord{\text{w.1}} \iff \left(\exists\, i,\quad u\left(i\right) = w\right)
\end{gathered}
$$

**Lean declaration (line 134)**

```lean
lemma prod_places_le_iff {ι} [Fintype ι] {u : ι → FinPlace E} {w} : ∏ i, (u i).1 ≤ w.1 ↔ ∃ i, u i =
  w
```

## `LevelPlaces.levelModulus`

> The modulus M^c·Q, or M^c if b is false, where M and Q are the products of the primes in the
> two families of S.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 139)**

```lean
noncomputable def LevelPlaces.levelModulus (S : LevelPlaces E) c (b : _ := true) := Modulus.mk
    ((∏ i, (S.chosenPlace i).1) ^ c * ite b (∏ i, (S.twistPlace i).1) 1)
  (by simp [← absNorm_eq_zero_iff, prod_eq_zero_iff, ite_eq_iff]) (by rcases S.apart, c, b with ⟨⟨⟩,
  ⟨⟩, ⟨⟩⟩ <;> simp_all [IsPrime.mul_le, pow_le_iff, _root_.prod_places_le_iff, ne_top] <;> grind)
```

## `places_levelModulus`

This declaration is shown in the original Lean. Expected ), found ⊕.

**Lean declaration (line 144)**

```lean
lemma places_levelModulus [IsCMField E] {S : LevelPlaces E} {c : ℕ} [NeZero c] :
  (S.levelModulus c).places = range (S.chosenPlace ⊕ᵥ S.twistPlace) :=
  Set.ext (·.2.mul_le.trans (by simp [pow_le_iff NeZero.out, _root_.prod_places_le_iff]))
```

## `levelResidueAt`

> For a place i among the chosen and twist places, the reduction homomorphism from the residue
> ring modulo M^c·Q (c ≥ 1) to the residue field at that place.

**Abbreviation**

Given parameter of type $\mathord{\text{LevelPlaces}}\left(E\right)$ $S$, nonzero natural number $c$, parameter $i$, define $\mathord{\text{levelResidueAt}}\left(S, c, i\right)$ as $\mathord{\text{modulusResidue}}\left(\mathord{\text{S.levelModulus}}\left(c\right), \mathord{\text{places\_levelModulus.ge}}\left(\left\langle i, \mathord{\text{rfl}} \right\rangle\right)\right)$.

$$
\mathord{\text{levelResidueAt}}\left(S, c, i\right) = \mathord{\text{modulusResidue}}\left(\mathord{\text{S.levelModulus}}\left(c\right), \mathord{\text{places\_levelModulus.ge}}\left(\left\langle i, \mathord{\text{rfl}} \right\rangle\right)\right)
$$

**Lean declaration (line 150)**

```lean
noncomputable abbrev levelResidueAt {S : LevelPlaces E} {c : ℕ} [NeZero c] i :=
  modulusResidue (S.levelModulus c) (places_levelModulus.ge ⟨i, rfl⟩)
```

## `Modulus.matrix_ext_modulusResidue`

> Chinese remainder theorem: if the ideal of 𝔪 is the product of distinct primes w_i, two
> matrices over O_E/𝔪 are equal if and only if their reductions at every w_i are equal.

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 155)**

```lean
lemma Modulus.matrix_ext_modulusResidue {ι} [Fintype ι] {u : ι → FinPlace E} [IsCMField E] {𝔪 :
  Modulus E} (hu : u.Injective) {a b} {x y : Matrix a b _} (e : 𝔪.ideal = ∏ i, (u i).1 := by
  simp [LevelPlaces.levelModulus]) : x = y ↔ ∀ i, let r := modulusResidue 𝔪 (w := u i) (by simp_all
    [Modulus.places, _root_.prod_places_le_iff]); x.map r = y.map r := by
  simp [← ext_iff, @forall_comm ι]; congr!; obtain ⟨⟨⟩, ⟨⟩⟩ := x .., y ..
  erw [Ideal.Quotient.eq]; simp [*, mem_prod_finPlace_iff, ← algebraMap_ResField_eq_zero]; rfl
```

## Lean context

```lean
open Finset Ideal Set AutChar Fint MatMul Matrix Modulus MulChar MvPolynomial NumberField Subgroup
  Ideal.IsPrime

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] {𝔪 : Modulus E}

attribute [local simp] Kf.reduceAt reductionK₀ inv_apply_eq_inv finprod_eq_prod_of_fintype

variable {a : NumberField.RingOfIntegers E} in

variable {Φ n a S : Type} [Fintype Φ] [Fintype n] [CommRing S] [Algebra ℂ S] [Fintype a]
  {ι : Φ → Type} [∀ τ, Fintype (ι τ)] (Y : Φ → n → a → S) (η : ∀ τ, ι τ → Matrix a n ℂ)

omit [IsCMField E]
```
