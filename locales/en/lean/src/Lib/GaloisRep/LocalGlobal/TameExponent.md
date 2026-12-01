# Mathematical notes on `TameExponent.lean`

Source file `src/Lib/GaloisRep/LocalGlobal/TameExponent.lean`

Declarations identified: 6.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Local-global compatibility at tame level, away from and at l (known result; see
> Lib.GaloisRep.LocalGlobal.LabelCompatibility).
> 
> This file: Fundamental tame characters of inertia; existence of exponents; link with local
> reciprocity.

## `exists_resField_hom`

**Lemma**

For any parameter $R$, parameter of type $\mathord{\text{\_}} \mathbin{\text{→+*}} R$ $g$, assuming $R$ is a field and $\mathord{\text{w.1}}$ is less than or equal to $\mathord{\text{ker}}\left(g\right)$ (denoted by $h$), There exists parameter of type $\mathord{\text{ResField}}\left(w\right) \mathbin{\text{→+*}} R$ $j$ such that For any parameter $x$, $j\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, x\right)\right)$ equals $g\left(x\right)$.

$$
\begin{gathered}
\forall\, R,\; \left[\mathord{\text{Field}}\left(R\right)\right],\; g : \mathord{\text{\_}} \mathbin{\text{→+*}} R,\; h : \mathord{\text{w.1}} \le \mathord{\text{ker}}\left(g\right), \\
\exists\, j : \mathord{\text{ResField}}\left(w\right) \mathbin{\text{→+*}} R,\quad \forall\, x,\quad j\left(\mathord{\text{algebraMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, x\right)\right) = g\left(x\right)
\end{gathered}
$$

**Lean declaration (line 15)**

```lean
lemma exists_resField_hom {R} [Field R] (g : _ →+* R) (h : w.1 ≤ ker g) : ∃ j : ResField w →+* R,
    ∀ x, j (algebraMap _ _ x) = g x
```

## `IsTameExponent`

> With Q = q_w^f > 1: s lies in inertia at A and T(residue in K of sz/z) = exp(2πi/(Q−1))^a,
> for some z with z^{Q−1} in E a uniformiser.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 21)**

```lean
def IsTameExponent := IsPlaceOver A w ∧ f ≠ 0 ∧ s ∈ inertiaGroup _ A ∧ ∃ (φ : 𝓞 Ω →+* K) (π : E)
  (z : Ω) (t : 𝓞 Ω), centrePrime Ω A ≤ ker φ ∧ (∀ x : 𝓞 E, φ x = (x : ResField w)) ∧ IsUniformiser A
  π ∧ z ^ (w.q ^ f - 1) = π ∧ t = s z / z ∧ T (φ t) = .exp (2 * Real.pi * .I / (w.q ^ f - 1 :)) ^ a
```

## `IsLabelledAt`

> Whenever `IsTameExponent` relates s to the exponent a, P holds for s and ∏_x (X −
> ι(T(x)^a)), over the roots x of c in K with multiplicity.

**Definition**

Given parameter $\mathord{\text{ℓ}}$, an instance of $\mathord{\text{ThePrime}}\left(\mathord{\text{ℓ}}\right)$ is available, an instance of $\mathord{\text{PadicIso}}\left(\mathord{\text{ℓ}}\right)$ is available, parameter $A$, $T$, $f$, parameter of type $\mathord{\text{\_}} \to \mathord{\text{\_}} \to \mathord{\text{Prop}}$ $P$, parameter of type $\mathord{\text{ResField}}\left(w\right)\left[X\right]$ $c$, define $\mathord{\text{IsLabelledAt}}\left(\mathord{\text{ℓ}}, A, T, f, P, c\right)$ as $\forall\, s, a,\quad \mathord{\text{IsTameExponent}}\left(w, A, T, f, s, a\right) \Longrightarrow P\left(s, \mathord{\text{c.aroots}}\left(K\right).\mathord{\text{map}}\left(x \mapsto X - C\left(\mathord{\text{ιℓ}}\left(\left(T^{a}\right)\left(x\right)\right)\right)\right).\mathord{\text{prod}}\right)$.

$$
\mathord{\text{IsLabelledAt}}\left(\mathord{\text{ℓ}}, A, T, f, P, c\right) = \forall\, s, a,\quad \mathord{\text{IsTameExponent}}\left(w, A, T, f, s, a\right) \Longrightarrow P\left(s, \mathord{\text{c.aroots}}\left(K\right).\mathord{\text{map}}\left(x \mapsto X - C\left(\mathord{\text{ιℓ}}\left(\left(T^{a}\right)\left(x\right)\right)\right)\right).\mathord{\text{prod}}\right)
$$

**Lean declaration (line 30)**

```lean
def IsLabelledAt {ℓ} [ThePrime ℓ] [PadicIso ℓ] A T f (P : _ → _ → Prop) (c : (ResField w)[X]) :=
  ∀ ⦃s a⦄, IsTameExponent w A T f s a → P s ((c.aroots K).map fun x ↦ X - C (ιℓ ((T ^ a) x))).prod
```

## `IsTameExponent.pow_apply_charName`

> Let `IsTameExponent` relate s to the exponent a at A above w, T injective, and let u be a
> local unit with local Artin image s. Then (T^a)(x_χ) = χ(residue of u) for every character χ
> of k_w^×, x_χ = `charName` T χ.

This declaration is shown in the original Lean. Unsupported term ⟦.

**Lean declaration (line 36)**

```lean
lemma IsTameExponent.pow_apply_charName {d} (h : IsTameExponent w A T f s a) {u} (hu :
  Valued.v u.1 = 1) (b : localArtin _ A w u =
  ⟦⟨s, d⟩⟧) χ : (T ^ a) ((charName T χ).1 : ResField w) = χ (residue _ ⟨u, hu.le⟩) := by
  obtain ⟨⟨c, q, _, ρ, π, z, t, o, _, p, r, _, e⟩, ⟨k, l⟩, x, g⟩ := h,
    w.q.sub_one_dvd_pow_sub_one f, algebraMap_ResField_surjective w (residue _ ⟨u, hu.le⟩)
  rw [l, pow_mul'] at r
  grind [thetaChar_charName, card_ResField, =_ (thetaChar_apply_pow T w.one_lt_q · (by simp [q,
    ne_of_gt]) l e), algebraMap_pow_card_pred_eq_one, mem_ker, @o (t ^ k - x) (by
    simpa [*, div_pow, mem_centrePrime] using!
      (c.localArtin_tame_symbol p hu b r).1 (residue_eq_iff_valuation_sub_lt_one.1 g.symm))]
```

## `IsLabel.root_pow_eq_one`

> Let c be a label of degree r over the residue field k_w and x a root of c in K. Then
> x^{q_w^{r!} − 1} = 1, and x^{q_w^d − 1} = 1 for some d with 1 ≤ d ≤ r.

**Lemma**

For any parameter of type $\mathord{\text{ResField}}\left(w\right)\left[X\right]$ $c$, parameter $r$, parameter of type $\mathord{\text{IsLabel}}\left(r, c\right)$ $h$, parameter of type $K$ $x$, assuming $\mathord{\text{aeval}}\left(x, c\right)$ equals $0$ (denoted by $\mathord{\text{hx}}$), $x^{\mathord{\text{w.q}}^{r!} - 1}$ equals $1$ and (There exists parameter $d$ such that $d$ belongs to $\mathord{\text{Set.Icc}}\left(1, r\right)$ and $x^{\mathord{\text{w.q}}^{d} - 1}$ equals $1$).

$$
\begin{gathered}
\forall\, c : \mathord{\text{ResField}}\left(w\right)\left[X\right],\; r,\; h : \mathord{\text{IsLabel}}\left(r, c\right),\; x : K,\; \mathord{\text{hx}} : \mathord{\text{aeval}}\left(x, c\right) = 0, \\
x^{\mathord{\text{w.q}}^{r!} - 1} = 1 \land \left(\exists\, d,\quad d \in \mathord{\text{Set.Icc}}\left(1, r\right) \land x^{\mathord{\text{w.q}}^{d} - 1} = 1\right)
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma IsLabel.root_pow_eq_one {c : (ResField w)[X]} {r} (h : IsLabel r c) {x : K} (hx : aeval x c =
    0) : x ^ (w.q ^ (r)! - 1) = 1 ∧ ∃ d ∈ Set.Icc 1 r, x ^ (w.q ^ d - 1) = 1
```

## `exists_isTameExponent`

> For A above w, T injective and Q = q_w^{f!}: every s in the inertia group of A has a tame
> exponent a (`IsTameExponent`), which can be taken coprime to Q − 1 for the chosen tame
> generator, and some s has exponent 1.

**Lemma**

For any parameter of type $\mathord{\text{IsPlaceOver}}\left(A, w\right)$ $\mathord{\text{hA}}$, parameter $f$, (There exists parameter of type $\mathord{\text{inertiaGroup}}\left(\mathord{\text{\_}}, A\right)$ $s$ such that $\mathord{\text{IsTameExponent}}\left(w, A, T, f!, \mathord{\text{s.1}}, 1\right)$ holds) and (For any parameter $s$, if $s$ belongs to $\mathord{\text{inertiaGroup}}\left(\mathord{\text{\_}}, A\right)$, then There exists parameter $a$ such that $\mathord{\text{IsTameExponent}}\left(w, A, T, f!, s, a\right)$ holds and (if $s$ equals $\mathord{\text{hA.tameGenerator}}$, then $\mathord{\text{a.Coprime}}\left(\mathord{\text{w.q}}^{f!} - 1\right)$ holds)).

$$
\begin{gathered}
\forall\, \mathord{\text{hA}} : \mathord{\text{IsPlaceOver}}\left(A, w\right),\; f, \\
\left(\exists\, s : \mathord{\text{inertiaGroup}}\left(\mathord{\text{\_}}, A\right),\quad \mathord{\text{IsTameExponent}}\left(w, A, T, f!, \mathord{\text{s.1}}, 1\right)\right) \land \left(\forall\, s,\quad s \in \mathord{\text{inertiaGroup}}\left(\mathord{\text{\_}}, A\right) \Longrightarrow \left(\exists\, a,\quad \mathord{\text{IsTameExponent}}\left(w, A, T, f!, s, a\right) \land \left(s = \mathord{\text{hA.tameGenerator}} \Longrightarrow \mathord{\text{a.Coprime}}\left(\mathord{\text{w.q}}^{f!} - 1\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 60)**

```lean
lemma exists_isTameExponent (hA : IsPlaceOver A w) f :
  (∃ s : inertiaGroup _ A, IsTameExponent w A T (f)! s.1 1) ∧ ∀ s ∈ inertiaGroup _ A, ∃ a,
  IsTameExponent w A T (f)! s a ∧ (s = hA.tameGenerator → a.Coprime (w.q ^ (f)! - 1))
```

## Lean context

```lean
open NumberField Polynomial Ideal Quotient IsAlgClosed Fint IsLocalRing RingHom algebraMap

variable {E : Type} [Field E] [EmbeddedNumberField E] (w : FinPlace E) (A : ClosurePlace) {K : Type}
  [Field K] [Algebra (ResField w) K] (T) [IsFaithfulMulChar K T] (f) (s : Gal(Ω/E)) (a)

variable {w A f s a}

open Nat
```
