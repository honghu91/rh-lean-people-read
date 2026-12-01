# Mathematical notes on `TestGenericFibre.lean`

Source file `src/Lib/PadicComparison/Crystalline/TestGenericFibre.lean`

Declarations identified: 16.
Declarations shown in the original Lean: 5.

See the Lean context at the end for file-level parameters and notation.

> Part of: Crystalline comparison: p-adic étale cohomology with good reduction is crystalline
> (known result; see Lib.PadicComparison.Crystalline.CrystallineClasses).
> 
> This file: Completed divided power envelope, its universal property, lifts from perfect rings and
> Witt vectors.

## `frobModPd`

> For p not a unit in S, the ring homomorphism S/𝔡(S) → S/p induced by x ↦ x^p, where 𝔡(S) is
> the ideal of elements with divided powers.

This declaration is shown in the original Lean. Unsupported symbol ¬.

**Lean declaration (line 18)**

```lean
def frobModPd [Fact ¬IsUnit (p : S)] : S ⧸ pdIdeal S →+* ModP S p := lift _ (.comp (frobenius
  ..) (mk _)) fun _ h ↦ (eq_zero_iff_dvd ..).2 ((dvd_factorial Fin.pos' .refl).natCast.trans (h p))
```

## `IsCompleteTorsionFree.p_mem_pdIdeal`

> If S is p-torsion-free and p-adically complete, then p lies in the ideal 𝔡(S) of the x such
> that n! divides x^n for every n.

**Lemma**

$\uparrow p$ belongs to $\mathord{\text{pdIdeal}}\left(S\right)$.

$$
\uparrow p \in \mathord{\text{pdIdeal}}\left(S\right)
$$

**Lean declaration (line 25)**

```lean
lemma IsCompleteTorsionFree.p_mem_pdIdeal : ↑p ∈ pdIdeal S
```

## `IsCompleteTorsionFree.isLocalHom_pdQuotientMk`

**Lemma**

$\mathord{\text{IsLocalHom}}\left(\mathord{\text{pdQuotientMk}}\left(S\right)\right)$ holds.

$$
\mathord{\text{IsLocalHom}}\left(\mathord{\text{pdQuotientMk}}\left(S\right)\right)
$$

**Lean declaration (line 30)**

```lean
lemma IsCompleteTorsionFree.isLocalHom_pdQuotientMk : IsLocalHom (pdQuotientMk S)
```

## `IsCompleteTorsionFree.monoidHom_lift_bijective`

> Let S be p-torsion-free and p-adically complete and M a commutative monoid on which x ↦ x^p
> is bijective. Then reduction modulo 𝔡(S) is a bijection from monoid homomorphisms M → S to
> monoid homomorphisms M → S/𝔡(S).

**Lemma**

$\mathord{\text{Bijective}}\left(\left(\mathord{\text{pdQuotientMk}}\left(S\right).1.\mathord{\text{comp}} : \left(M \mathbin{\text{→*}} S\right) \to \mathord{\text{\_}}\right)\right)$ holds.

$$
\mathord{\text{Bijective}}\left(\left(\mathord{\text{pdQuotientMk}}\left(S\right).1.\mathord{\text{comp}} : \left(M \mathbin{\text{→*}} S\right) \to \mathord{\text{\_}}\right)\right)
$$

**Lean declaration (line 37)**

```lean
lemma IsCompleteTorsionFree.monoidHom_lift_bijective :
  Bijective ((pdQuotientMk S).1.comp : (M →* S) → _)
```

## `IsCompleteTorsionFree.existsUnique_witt_lift`

> Let S be p-torsion-free and p-complete, 𝔡 its ideal of elements with divided powers, b a perfect
> ring with p = 0. Each ring map f: b → S/𝔡 has a unique ring map g: W(b) → S with g(x) ≡ f(x₀) mod 𝔡
> for every x in W(b), x₀ the zeroth coordinate.

**Lemma**

For any parameter $b$, parameter of type $b \mathbin{\text{→+*}} \mathord{\text{\_}}$ $f$, assuming $b$ is a commutative ring and an instance of $\mathord{\text{PerfectRing}}\left(b, p\right)$ is available and $\left(p : b\right)$ equals $0$ (denoted by $e$), There is a unique parameter of type $\mathord{\text{WittVector}}\left(p, b\right) \mathbin{\text{→+*}} S$ $g$ such that For any parameter $x$, $\mathord{\text{pdQuotientMk}}\left(S, g\left(x\right)\right)$ equals $f\left(\mathord{\text{x.coeff}}\left(0\right)\right)$.

$$
\begin{gathered}
\forall\, b,\; \left[\mathord{\text{CommRing}}\left(b\right)\right],\; \left[\mathord{\text{PerfectRing}}\left(b, p\right)\right],\; e : \left(p : b\right) = 0,\; f : b \mathbin{\text{→+*}} \mathord{\text{\_}}, \\
\exists!\, g : \mathord{\text{WittVector}}\left(p, b\right) \mathbin{\text{→+*}} S,\quad \forall\, x,\quad \mathord{\text{pdQuotientMk}}\left(S, g\left(x\right)\right) = f\left(\mathord{\text{x.coeff}}\left(0\right)\right)
\end{gathered}
$$

**Lean declaration (line 50)**

```lean
lemma IsCompleteTorsionFree.existsUnique_witt_lift {b} [CommRing b] [PerfectRing b p] (e :
  (p : b) = 0) (f : b →+* _) : ∃! g : WittVector p b →+* S, ∀ x, pdQuotientMk S (g x) =
  f (x.coeff 0)
```

## `IsBijOnCompletion.comp_bijective`

> If a map κ: C → W of S-algebras is bijective modulo every power of p and the S-algebra X is
> p-adically complete, then composition with κ is a bijection Hom(W, X) → Hom(C, X).

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 67)**

```lean
lemma IsBijOnCompletion.comp_bijective {C W X : CommAlg S} (κ : C ⟶ W) (c :
  IsBijOnCompletion p κ.hom.toLinearMap) (d : IsAdicComplete (span {(p : X)}) X) :
  Bijective (κ ≫ · : (W ⟶ X) → _) := have := isAdicComplete_over_base (S := S) d
  ⟨fun _ _ e ↦ hom_ext (toLinearMap_injective (c.linearMap_comp_bijective.1 congr($e.1))),
    (c.linearMap_comp_bijective.2 ·.1.toLinearMap |>.elim fun G
    e ↦ have m x := @c.linearMap_comp_bijective.1 (G ∘ₗ .mulLeft _ x) (G x •
    G); by simp [ext_iff] at *; use ofHom (.ofLinearMap G (by grind [e 1]) (m · fun t ↦
      by rw [mul_comm, m, mul_comm]; simp_all [← map_mul])), by bound)⟩
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{CoeSort}}\left(\mathord{\text{CrysTest}}\left(S\right), \mathord{\text{Type}}\right)$.

$$
\mathord{\text{CoeSort}}\left(\mathord{\text{CrysTest}}\left(S\right), \mathord{\text{Type}}\right)
$$

**Lean declaration (line 76)**

```lean
instance : CoeSort (CrysTest S) Type
```

## `Instance 2`

**Typeclass instance**

provide an instance of $\mathord{\text{HasUniqueDiv}}\left(E\right)$.

$$
\mathord{\text{HasUniqueDiv}}\left(E\right)
$$

**Lean declaration (line 78)**

```lean
instance : HasUniqueDiv E
```

## `CrysTest.p_eq_zero_mod_pdIdeal`

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 81)**

```lean
lemma CrysTest.p_eq_zero_mod_pdIdeal : (p : _ ⧸ pdIdeal E) = 0 :=
  eq_zero_iff_mem.2 E.2.p_mem_pdIdeal
```

## `preEnvelope`

> For a subset J of T, the T-subalgebra of T ⊗_ℤ ℚ generated by the divided powers x^n/n! with
> x in J and n ≥ 0.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 88)**

```lean
def preEnvelope := adjoin T {(x ^ n) ⊗ₜ[ℤ] (n ! : ℚ)⁻¹ | (x ∈ J) (n)}
```

## `Envelope`

> The divided power envelope of T along J: the p-adic completion of `preEnvelope`, as a
> p-torsion-free p-complete S-algebra.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 92)**

```lean
abbrev Envelope : CrysTest S := ⟨.of S (PadicCompletion (preEnvelope J) p),
  isCompleteTorsionFree_completion fun _ _ h ↦ Subtype.ext
  (((isUnit_of_invertible ↑p).map includeRight).mul_left_cancel (by simpa using congr($h.1)))⟩
```

## `Envelope.existsUnique_lift`

> Universal property of the envelope: an S-algebra map h from T to a p-torsion-free p-complete
> S-algebra B that sends J into the elements with divided powers factors uniquely through the
> canonical map from T to the envelope of J.

**Lemma**

For any parameter $B$, parameter $h$, assuming For any parameter $x$, if $x$ belongs to $J$, then $h\left(x\right)$ belongs to $\mathord{\text{pdIdeal}}\left(\mathord{\text{\_}}\right)$ (denoted by $\mathord{\text{hJ}}$), There is a unique parameter of type $\mathord{\text{Envelope}}\left(S, J\right) \longrightarrow B$ $g$ such that $\mathord{\text{g.1.hom.comp}}\left(\mathord{\text{toAlgHom}}\,\ldots\right)$ equals $h$.

$$
\begin{gathered}
\forall\, B,\; h,\; \mathord{\text{hJ}} : \forall\, x,\quad x \in J \Longrightarrow h\left(x\right) \in \mathord{\text{pdIdeal}}\left(\mathord{\text{\_}}\right), \\
\exists!\, g : \mathord{\text{Envelope}}\left(S, J\right) \longrightarrow B,\quad \mathord{\text{g.1.hom.comp}}\left(\mathord{\text{toAlgHom}}\,\ldots\right) = h
\end{gathered}
$$

**Lean declaration (line 99)**

```lean
lemma Envelope.existsUnique_lift {B} h (hJ : ∀ x ∈ J, h x ∈ pdIdeal _) : ∃! g : Envelope S J ⟶ B,
    g.1.hom.comp (toAlgHom ..) = h
```

## `Envelope.algebraMap_mem_pdIdeal`

> For a subset J of the S-algebra T and x in J, the image of x in the envelope E of T along J
> lies in 𝔡(E): n! divides its n-th power for every n.

**Lemma**

assuming $x$ belongs to $J$ (denoted by $\mathord{\text{hx}}$), $\mathord{\text{algebraMap}}\left(T, \mathord{\text{Envelope}}\left(S, J\right), x\right)$ belongs to $\mathord{\text{pdIdeal}}\left(\mathord{\text{\_}}\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hx}} : x \in J, \\
\mathord{\text{algebraMap}}\left(T, \mathord{\text{Envelope}}\left(S, J\right), x\right) \in \mathord{\text{pdIdeal}}\left(\mathord{\text{\_}}\right)
\end{gathered}
$$

**Lean declaration (line 113)**

```lean
lemma Envelope.algebraMap_mem_pdIdeal (hx : x ∈ J) : algebraMap T (Envelope S J) x ∈ pdIdeal _
```

## `powers_le_comap_powers`

**Lemma**

For any natural number $p$, parameter $A$, $B$, parameter of type $A \mathbin{\text{→+*}} B$ $f$, assuming $A$ is a commutative ring and $B$ is a commutative ring, $\mathord{\text{.powers}}\left(p\right)$ is less than or equal to $\mathord{\text{Submonoid.powers}}\left(\uparrow p\right).\mathord{\text{comap}}\left(f\right)$.

$$
\begin{gathered}
\forall\, p\in \mathbb{N},\; A, B,\; \left[\mathord{\text{CommRing}}\left(A\right)\right],\; \left[\mathord{\text{CommRing}}\left(B\right)\right],\; f : A \mathbin{\text{→+*}} B, \\
\mathord{\text{.powers}}\left(p\right) \le \mathord{\text{Submonoid.powers}}\left(\uparrow p\right).\mathord{\text{comap}}\left(f\right)
\end{gathered}
$$

**Lean declaration (line 117)**

```lean
lemma powers_le_comap_powers (p : ℕ) {A B} [CommRing A] [CommRing B] (f : A →+* B) :
    .powers p ≤ (Submonoid.powers ↑p).comap f
```

## `PadicTest.GenericRing`

> The ring S[1/p] obtained by inverting p in the ring S of a p-adic test.

**Abbreviation**

Given parameter $p$, an instance of $\mathord{\text{ThePrime}}\left(p\right)$ is available, parameter of type $\mathord{\text{PadicTest}}$ $c$, define $\mathord{\text{PadicTest.GenericRing}}\left(p, c\right)$ as $\mathord{\text{Localization.Away}}\left(\left(p : \mathord{\text{c.ProdRing}}\right)\right)$.

$$
\mathord{\text{PadicTest.GenericRing}}\left(p, c\right) = \mathord{\text{Localization.Away}}\left(\left(p : \mathord{\text{c.ProdRing}}\right)\right)
$$

**Lean declaration (line 121)**

```lean
abbrev PadicTest.GenericRing {p} [ThePrime p] (c : PadicTest) := Localization.Away (p : c.ProdRing)
```

## `PadicTest.eq_zero_of_algebraMap_genericRing`

**Lemma**

For any parameter $p$, parameter of type $\mathord{\text{PadicTest}}$ $c$, parameter $x$, assuming an instance of $\mathord{\text{ThePrime}}\left(p\right)$ is available and $\mathord{\text{algebraMap}}\left(\mathord{\text{c.ProdRing}}, \mathord{\text{c.GenericRing}}, x\right)$ equals $0$ (denoted by $e$), $x$ equals $0$.

$$
\begin{gathered}
\forall\, p,\; \left[\mathord{\text{ThePrime}}\left(p\right)\right],\; c : \mathord{\text{PadicTest}},\; x,\; e : \mathord{\text{algebraMap}}\left(\mathord{\text{c.ProdRing}}, \mathord{\text{c.GenericRing}}, x\right) = 0, \\
x = 0
\end{gathered}
$$

**Lean declaration (line 123)**

```lean
lemma PadicTest.eq_zero_of_algebraMap_genericRing {p} [ThePrime p] (c : PadicTest) x (e :
  algebraMap c.ProdRing c.GenericRing x = 0) :
  x = 0
```

## Lean context

```lean
noncomputable section

open CategoryTheory CommAlgCat Ideal Quotient Nat Function Algebra TensorProduct Perfection
  WittVector IsScalarTower nonZeroDivisors AlgHom DFunLike

variable {p} [hp : ThePrime p] {S T} [CommRing S] [CommRing T] [Algebra S T] {x M} [CommMonoid M]
  [PerfectRing M p] (h : IsCompleteTorsionFree S) (E : CrysTest S)

include h

omit h

omit [ThePrime p] in

variable (S) (J : Set T)
```
