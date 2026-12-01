# Mathematical notes on `LevelPlacesChosen.lean`

Source file `src/New/Selmer/LevelPlacesChosen.lean`

Declarations identified: 14.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: records of the data and parameters of this proof, names for its objects.
> 
> Also holds known results stated on this proof's data: ℓ-adic avatar of an algebraic Hecke character
> and its local behaviour (known result; see Lib.GaloisRep.Main.AvatarCompatibility).
> 
> This file: Avatars of algebraic characters: conjugate duality, inertia action; names for Galois
> group and places. Apt tuples sit at chosen places; distinct N-th roots of
> unity in ℚ̄_ℓ are at least ‖N‖ apart.

## `Instance 1`

> An embedding `E → ℚ(μ_cond) ⊆ ℚ̄`, fixed once and for all.

**Typeclass instance**

provide an instance of $\mathord{\text{UnramCMField}}\left(\mathord{\text{D.E}}\right)$.

$$
\mathord{\text{UnramCMField}}\left(\mathord{\text{D.E}}\right)
$$

**Lean declaration (line 17)**

```lean
noncomputable instance : UnramCMField D.E
```

## `Data.algebraMap_mem_cycloField`

**Lemma**

For any parameter $x$, $\mathord{\text{algebraMap}}\left(\mathord{\text{D.E}}, \Omega, x\right)$ belongs to $\mathord{\text{cycloField}}\left(\mathord{\text{D.cycloConductor}}\right)$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{algebraMap}}\left(\mathord{\text{D.E}}, \Omega, x\right) \in \mathord{\text{cycloField}}\left(\mathord{\text{D.cycloConductor}}\right)
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma Data.algebraMap_mem_cycloField x : algebraMap D.E Ω x ∈ cycloField D.cycloConductor
```

## `AbsGal`

> The absolute Galois group of the field E of the data D: automorphisms of an algebraic
> closure of E fixing E.

**Abbreviation**

define $\mathord{\text{AbsGal}}$ as $\mathord{\text{Gal}}\left(\frac{\Omega}{\mathord{\text{D.E}}}\right)$.

$$
\mathord{\text{AbsGal}} = \mathord{\text{Gal}}\left(\frac{\Omega}{\mathord{\text{D.E}}}\right)
$$

**Lean declaration (line 25)**

```lean
abbrev AbsGal := Gal(Ω/D.E)
```

## `placesAboveG`

> The set of finite places of E above one of the two primes g₀, g₁ of the data.

This declaration is shown in the original Lean. Expected ,, found :.

**Lean declaration (line 28)**

```lean
def placesAboveG := {v : FinPlace D.E | ∃ i, ↑(D.g i) ∈ v.1}
```

## `badPlaces`

> The finite set of places of E that divide ℓgN, where g = g₀g₁ and N is the level of the
> data.

**Definition**

define $\mathord{\text{badPlaces}}$ as $\mathord{\text{finite\_natCast\_mem}}\left(\left(K := \mathord{\text{D.E}}\right), \mathord{\text{ℓ}} \cdot \left(\mathord{\text{D.gProd}} \cdot \mathord{\text{D.N}}\right)\right).\mathord{\text{toFinset}}$.

$$
\mathord{\text{badPlaces}} = \mathord{\text{finite\_natCast\_mem}}\left(\left(K := \mathord{\text{D.E}}\right), \mathord{\text{ℓ}} \cdot \left(\mathord{\text{D.gProd}} \cdot \mathord{\text{D.N}}\right)\right).\mathord{\text{toFinset}}
$$

**Lean declaration (line 32)**

```lean
noncomputable def badPlaces := (finite_natCast_mem (K := D.E) (ℓ * (D.gProd * D.N))).toFinset
```

## `placesDividing_union_subset_badPlaces`

**Lemma**

For any parameter $w$, if $w$ belongs to $\mathord{\text{placesDividing}}\left(\mathord{\text{\_}}, \mathord{\text{ℓ}}\right) \cup \mathord{\text{placesAboveG}}\left(D\right)$, then $w$ belongs to $\mathord{\text{badPlaces}}\left(D, \mathord{\text{ℓ}}\right)$.

$$
\begin{gathered}
\forall\, w, \\
w \in \mathord{\text{placesDividing}}\left(\mathord{\text{\_}}, \mathord{\text{ℓ}}\right) \cup \mathord{\text{placesAboveG}}\left(D\right)\;\Longrightarrow \\
w \in \mathord{\text{badPlaces}}\left(D, \mathord{\text{ℓ}}\right)
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
@[grind .] lemma placesDividing_union_subset_badPlaces w : w ∈ placesDividing _ ℓ ∪ placesAboveG D →
  w ∈ badPlaces D ℓ
```

## `star_mem_placesAboveG`

**Lemma**

For any parameter $v$, $\mathord{\text{star}}\left(v\right)$ belongs to $\mathord{\text{placesAboveG}}\left(D\right)$ if and only if $v$ belongs to $\mathord{\text{placesAboveG}}\left(D\right)$.

$$
\begin{gathered}
\forall\, v, \\
\mathord{\text{star}}\left(v\right) \in \mathord{\text{placesAboveG}}\left(D\right) \iff v \in \mathord{\text{placesAboveG}}\left(D\right)
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
@[simp, grind =] lemma star_mem_placesAboveG {v} : star v ∈ placesAboveG D ↔
  v ∈ placesAboveG D
```

## `norm_natCast_le_norm_sub_of_pow_eq_one`

> If x ≠ y are N-th roots of unity in ℚ̄_ℓ, then ‖N‖ ≤ ‖x − y‖.

**Lemma**

For any parameter of type $\mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)$ $x$, $y$, natural number $N$, if $x^{N}$ equals $1$ and $y^{N}$ equals $1$ and $x$ does not equal $y$, then $\left\lVert \left(N : \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)\right) \right\rVert$ is less than or equal to $\left\lVert x - y \right\rVert$.

$$
\begin{gathered}
\forall\, x, y : \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right),\; N\in \mathbb{N}, \\
x^{N} = 1\;\Longrightarrow \\
y^{N} = 1\;\Longrightarrow \\
x \ne y\;\Longrightarrow \\
\left\lVert \left(N : \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)\right) \right\rVert \le \left\lVert x - y \right\rVert
\end{gathered}
$$

**Lean declaration (line 44)**

```lean
lemma norm_natCast_le_norm_sub_of_pow_eq_one {x y : PadicAlgCl ℓ} {N : ℕ} : x ^ N = 1 → y ^ N = 1 →
  x ≠ y → ‖(N : PadicAlgCl ℓ)‖ ≤ ‖x - y‖
```

## `continuous_cycInv`

**Lemma**

$\mathord{\text{Continuous}}\left(\mathord{\text{cycInv}}\left(\mathord{\text{ℓ}}, \mathord{\text{D.E}}, \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)\right)\right)$ holds.

$$
\mathord{\text{Continuous}}\left(\mathord{\text{cycInv}}\left(\mathord{\text{ℓ}}, \mathord{\text{D.E}}, \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)\right)\right)
$$

**Lean declaration (line 48)**

```lean
@[fun_prop] lemma continuous_cycInv : Continuous (cycInv ℓ D.E (PadicAlgCl ℓ))
```

## `cycInv_eq_of_isFrob`

**Lemma**

For any parameter of type $\mathord{\text{FrobeniusDatum}}\left(\mathord{\text{D.E}}\right)$ $x$, assuming $\uparrow \mathord{\text{ℓ}}$ does not belong to $\mathord{\text{x.w.1}}$ (denoted by $h$), $\mathord{\text{cycInv}}\left(\mathord{\text{ℓ}}, \mathord{\text{\_}}, \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right), \mathord{\text{x.frob}}\right)$ equals $\mathord{\text{x.w.q}}$.

$$
\begin{gathered}
\forall\, x : \mathord{\text{FrobeniusDatum}}\left(\mathord{\text{D.E}}\right),\; h : \uparrow \mathord{\text{ℓ}} \notin \mathord{\text{x.w.1}}, \\
\mathord{\text{cycInv}}\left(\mathord{\text{ℓ}}, \mathord{\text{\_}}, \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right), \mathord{\text{x.frob}}\right) = \mathord{\text{x.w.q}}
\end{gathered}
$$

**Lean declaration (line 51)**

```lean
lemma cycInv_eq_of_isFrob (x : FrobeniusDatum D.E) (h : ↑ℓ ∉ x.w.1) :
  cycInv ℓ _ (PadicAlgCl ℓ) x.frob = x.w.q
```

## `Data.TameChar.invAvatar`

> The ℓ-adic avatar, through ι, of the base change to E of ϑ⁻¹: a character of the absolute
> Galois group of E with values in ℚ̄_ℓ.

**Definition**

Given parameter of type $\mathord{\text{D.TameChar}}$ $\mathord{\text{ϑ}}$, define $\mathord{\text{Data.TameChar.invAvatar}}\left(\mathord{\text{ϑ}}\right)$ as $\mathord{\text{coeHom}}\left(\mathord{\text{\_}}\right).\mathord{\text{comp}}\left(\mathord{\text{ϑ.hasWeight.inv.toAlgebraic}}\left(0, 0\right).\mathord{\text{avatar}}\right)$ with values of type $\mathord{\text{AbsGal}}\left(D\right) \mathbin{\text{→*}} \mathord{\text{PadicAlgCl}}\left(\mathord{\text{ℓ}}\right)$.

$$
\mathord{\text{Data.TameChar.invAvatar}}\left(\mathord{\text{ϑ}}\right) = \mathord{\text{coeHom}}\left(\mathord{\text{\_}}\right).\mathord{\text{comp}}\left(\mathord{\text{ϑ.hasWeight.inv.toAlgebraic}}\left(0, 0\right).\mathord{\text{avatar}}\right)
$$

**Lean declaration (line 59)**

```lean
noncomputable def Data.TameChar.invAvatar (ϑ : D.TameChar) : AbsGal D →* PadicAlgCl ℓ :=
  (coeHom _).comp (ϑ.hasWeight.inv.toAlgebraic 0 0).avatar
```

## `avatar_conjGal_mul`

> The ℓ-adic avatar μ of the algebraic character bc(a)·υ^{−k}·|·|^{j−k/2} satisfies μ(g^c)
> μ(g) = cyc(g)^{2j−k} for all g.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 64)**

```lean
lemma avatar_conjGal_mul : ∀ g, let μ := (h.toAlgebraic k j).avatar
  μ (conjGal g) * μ g = cycCharIn _ Ω ℓ g ^ (2 * j - k) := (dense_of_mostFrobenii
  (eventually_mostFrobenii (eventually_notMem_star_notMem ℓ h.1.toFinset) fun x _ ↦ by
  obtain _ := upsilon_atUnif_mul_star (star x.w), x.isFrob, x.isFrob.conjPlace_conjGal,
    @h.atUnif_star
  simp_all [← val_inj, avatar_frob _ x.isPlaceOver, avatar_frob _ x.isPlaceOver.conjPlace_star,
    charUnramifiedAt_toAlgebraic, congr(ψ $(star_star x.w) = 1)]
  simp [toAlgebraic, HeckeChar.atUnif, heckeCoeff] at *
  simp [*, field, sq, ← mul_zpow, ← map_mul, ← Complex.ofReal_mul, ← cycInv_eq_of_isFrob,
    cycInv])).induction (fun _ ↦ id) (by apply isClosed_eq <;> fun_prop)
```

## `isLabelledAt_avatar`

> Let w be split, A a place over w, and the tame part ψ of a trivial at w̄. Then inertia at A
> acts on the avatar of bc(a)·υ^{−k}·|·|^{j−k/2} through the tame character given by the label
> of ψ_w.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 78)**

```lean
lemma isLabelledAt_avatar {w A f} (b : ψ (star w) = 1) (c :
  w.IsSplit) : let T := faithfulChar (ResField w); IsLabelledAt A T f (PolyKillsAt ((scalar
    (Fin 1)).comp (h.toAlgebraic k j).avatar) A) (X - C (charName T (ψ w)).1) := fun s y hy ↦ by
  choose x a b H using
    (avatarCompatAt_of_stablyUnram (h.toAlgebraic k j) hy.1).2.2 s 0 bot_le (inv_mem hy.2.2.1)
  simpa [*, hy.pow_apply_charName _ a b, toAlgebraic, baseChange_finPart_locIdele,
    charUnramifiedAt_upsilon ..] using H
```

## `isChosen_chosenPlace`

**Lemma**

For any parameter $P$, parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, parameter $\mathord{\text{ϑ}}$, $L$, parameter $i$, assuming $L$ equals $\mathord{\text{D.levelPlaces}}\left(\mathord{\text{ϑ}}\right)$ (denoted by $h$), $\mathord{\text{D.IsChosen}}\left(\mathord{\text{L.chosenPlace}}\left(i\right)\right)$ holds and ($\mathord{\text{ϑ.ψ}}\left(\mathord{\text{L.chosenPlace}}\left(i\right)\right)$ equals $1$ and $\mathord{\text{L.chosenPlace}}\left(i\right)$ belongs to $\mathord{\text{placesAboveG}}\left(D\right)$).

$$
\begin{gathered}
\forall\, P,\; D : \mathord{\text{Data}}\left(P\right),\; \mathord{\text{ϑ}}, L,\; h : L = \mathord{\text{D.levelPlaces}}\left(\mathord{\text{ϑ}}\right),\; i, \\
\mathord{\text{D.IsChosen}}\left(\mathord{\text{L.chosenPlace}}\left(i\right)\right) \land \mathord{\text{ϑ.ψ}}\left(\mathord{\text{L.chosenPlace}}\left(i\right)\right) = 1 \land \mathord{\text{L.chosenPlace}}\left(i\right) \in \mathord{\text{placesAboveG}}\left(D\right)
\end{gathered}
$$

**Lean declaration (line 86)**

```lean
lemma isChosen_chosenPlace {P} {D : Data P} {ϑ L} (h : L = D.levelPlaces ϑ) i :
  D.IsChosen (L.chosenPlace i) ∧ ϑ.ψ (L.chosenPlace i) = 1 ∧
  L.chosenPlace i ∈ placesAboveG D
```

## Lean context

```lean
open Matrix.GeneralLinearGroup Polynomial Units AlgHeckeChar WeilData AutChar.HasWeight

variable {P} (D : Data P) (ℓ) [ThePrime ℓ]

variable {D ℓ}

variable [PadicIso ℓ] {a : AutChar D.E} {e ψ} (h : a.HasWeight e ψ) (k j : ℤ)
```
