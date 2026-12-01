# Mathematical notes on `LocalFrobenius.lean`

Source file `src/Lib/ClassField/Places/LocalFrobenius.lean`

Declarations identified: 11.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Known result: Hilbert ramification theory for infinite Galois extensions; ideles and ideal
> classes. Here places are valuation rings of an algebraic closure acted on by an abstract profinite
> group, and local fields are only henselian with finite residue field. Of tame inertia, only the
> prime-to-p quotients and the relation with Frobenius are proved. Source: J. Neukirch, Algebraic
> Number Theory, 1999, I §9, II §§7–9, VI §1; J.-P. Serre, Local Fields, 1979, I §7, IV §2; Stacks
> Project, tag 09EE.
> 
> This file: Uniformisers and the normalised rational valuation on the algebraic closure of a local
> field. Frobenius exists and, with inertia, topologically generates a local Galois group.

## `IsUniformiser.val_lt_one`

**Lemma**

For any parameter $\pi$, if $\mathord{\text{IsUniformiser}}\left(A, \pi\right)$ holds, then $\mathord{\text{valuationVia}}\left(k, A, \pi\right)$ is less than $1$.

$$
\begin{gathered}
\forall\, \pi, \\
\mathord{\text{IsUniformiser}}\left(A, \pi\right)\;\Longrightarrow \\
\mathord{\text{valuationVia}}\left(k, A, \pi\right) < 1
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma IsUniformiser.val_lt_one {π} : IsUniformiser A π → valuationVia k A π < 1
```

## `dvd_iff_valuationVia_le`

**Lemma**

$x$ divides $y$ if and only if $\mathord{\text{valuationVia}}\left(k, A, y\right)$ is less than or equal to $\mathord{\text{valuationVia}}\left(k, A, x\right)$.

$$
x \mid y \iff \mathord{\text{valuationVia}}\left(k, A, y\right) \le \mathord{\text{valuationVia}}\left(k, A, x\right)
$$

**Lean declaration (line 23)**

```lean
lemma dvd_iff_valuationVia_le : x ∣ y ↔ valuationVia k A y ≤ valuationVia k A x
```

## `isUniformiser_iff_irreducible`

> If A ∩ k is a discrete valuation ring, then π ∈ k is a uniformiser for A if and only if π
> lies in A ∩ k and is irreducible there.

**Lemma**

For any parameter $\pi$, assuming an instance of $\mathord{\text{IsDiscreteValuationRing}}\left(\mathord{\text{valRingBelow}}\left(k, A\right)\right)$ is available, $\mathord{\text{IsUniformiser}}\left(A, \pi\right)$ holds if and only if (There exists parameter $h$ such that $\mathord{\text{Irreducible}}\left(\left(\left\langle \pi, h \right\rangle : \mathord{\text{valRingBelow}}\left(k, A\right)\right)\right)$ holds).

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsDiscreteValuationRing}}\left(\mathord{\text{valRingBelow}}\left(k, A\right)\right)\right],\; \pi, \\
\mathord{\text{IsUniformiser}}\left(A, \pi\right) \iff \left(\exists\, h,\quad \mathord{\text{Irreducible}}\left(\left(\left\langle \pi, h \right\rangle : \mathord{\text{valRingBelow}}\left(k, A\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
lemma isUniformiser_iff_irreducible [IsDiscreteValuationRing (valRingBelow k A)] {π} :
    IsUniformiser A π ↔ ∃ h, Irreducible (⟨π, h⟩ : valRingBelow k A)
```

## `exists_val_eq_pow_index`

**Lemma**

For any parameter $x$, assuming an instance of $\mathord{\text{IsProGalois}}\left(\Gamma, k, \Omega\right)$ is available and For any parameter $g$, $g$ belongs to $\mathord{\text{decompGroup}}\left(\Gamma, A\right)$ (denoted by $h$), There exists parameter $c$ such that $\mathord{\text{valuationVia}}\left(k, A, c\right)$ equals $A\left(x\right)^{\mathord{\text{stabilizer}}\left(\Gamma, x\right).\mathord{\text{index}}}$.

$$
\begin{gathered}
\forall\, \left[G : \mathord{\text{IsProGalois}}\left(\Gamma, k, \Omega\right)\right],\; h : \forall\, g,\quad g \in \mathord{\text{decompGroup}}\left(\Gamma, A\right),\; x, \\
\exists\, c,\quad \mathord{\text{valuationVia}}\left(k, A, c\right) = A\left(x\right)^{\mathord{\text{stabilizer}}\left(\Gamma, x\right).\mathord{\text{index}}}
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma exists_val_eq_pow_index [G : IsProGalois Γ k Ω] (h : ∀ g, g ∈ decompGroup Γ A) x : ∃ c,
  valuationVia k A c = A x ^
  (stabilizer Γ x).index
```

## `IsUniformiser.card_quot`

This declaration is shown in the original Lean. Expected ), found ⧸.

**Lean declaration (line 42)**

```lean
lemma IsUniformiser.card_quot a (e : valuationVia k A x = valuationVia k A π ^ a) :
  .card (_ ⧸ span {x}) = residueCard k A ^ a := have := L.5; ((span _).ext
    (by simp_all [(isUniformiser_iff_irreducible.1 h).2.maximalIdeal_eq, dvd_iff_valuationVia_le,
    span_singleton_pow, mem_span_singleton, valuationVia])).substr (cardQuot_pow_of_prime this.3)
```

## `IsUniformiser.exists_val_eq_zpow`

**Lemma**

For any parameter of type $\mathord{\text{IsLocalGalois}}\left(\Gamma, k, A\right)$ $L$, parameter of type $\mathord{\text{IsUniformiser}}\left(A, \mathord{\text{π.1}}\right)$ $h$, parameter $x$, assuming $x$ does not equal $0$ (denoted by $\mathord{\text{hx}}$), There exists integer $a$ such that $\mathord{\text{valuationVia}}\left(k, A, x\right)$ equals $\mathord{\text{valuationVia}}\left(k, A, \pi\right)^{a}$.

$$
\begin{gathered}
\forall\, L : \mathord{\text{IsLocalGalois}}\left(\Gamma, k, A\right),\; h : \mathord{\text{IsUniformiser}}\left(A, \mathord{\text{π.1}}\right),\; x,\; \mathord{\text{hx}} : x \ne 0, \\
\exists\, a\in \mathbb{Z},\quad \mathord{\text{valuationVia}}\left(k, A, x\right) = \mathord{\text{valuationVia}}\left(k, A, \pi\right)^{a}
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma IsUniformiser.exists_val_eq_zpow (L : IsLocalGalois Γ k A) (h : IsUniformiser A π.1) x (hx :
  x ≠ 0) : ∃ a : ℤ, valuationVia k A x = valuationVia k A π ^ a
```

## `IsUniformiser.val_pow_eq_iff_mul_ordRat`

> Let k be a henselian local field with uniformiser π. For x ∈ Ω^×, n ∈ ℕ and a ∈ ℤ, x^n and
> π^a have equal A-valuation if and only if n·ord(x) = a, ord the order normalised on k.

**Lemma**

For any parameter of type $\mathord{\text{IsLocalGalois}}\left(\Gamma, k, A\right)$ $L$, parameter of type $\mathord{\text{kˣ}}$ $\pi$, parameter of type $\mathord{\text{IsUniformiser}}\left(A, \mathord{\text{π.1}}\right)$ $h$, parameter $x$, natural number $n$, integer $a$, $\mathord{\text{A.valuation}}\left(\mathord{\text{x.toMul}}\right)^{n}$ equals $\mathord{\text{valuationVia}}\left(k, A, \pi\right)^{a}$ if and only if $n \cdot \mathord{\text{ordRat}}\left(k, A, x\right)$ equals $a$.

$$
\begin{gathered}
\forall\, L : \mathord{\text{IsLocalGalois}}\left(\Gamma, k, A\right),\; \pi : \mathord{\text{kˣ}},\; h : \mathord{\text{IsUniformiser}}\left(A, \mathord{\text{π.1}}\right),\; x,\; n\in \mathbb{N},\; a\in \mathbb{Z}, \\
\mathord{\text{A.valuation}}\left(\mathord{\text{x.toMul}}\right)^{n} = \mathord{\text{valuationVia}}\left(k, A, \pi\right)^{a} \iff n \cdot \mathord{\text{ordRat}}\left(k, A, x\right) = a
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
lemma IsUniformiser.val_pow_eq_iff_mul_ordRat (L : IsLocalGalois Γ k A) {π : kˣ} (h :
  IsUniformiser A π.1) {x} (n : ℕ) (a : ℤ) :
  A.valuation x.toMul ^ n = valuationVia k A π ^ a ↔ n * ordRat k A x = a
```

## `IsUniformiser.ordRat_eq_one`

**Lemma**

For any parameter of type $\mathord{\text{IsUniformiser}}\left(A, \mathord{\text{π.1}}\right)$ $h$, $\mathord{\text{\_root\_.ordRat}}\left(k, A, \mathord{\text{DiscreteUnits.ofBase}}\left(\Gamma, \Omega, \mathord{\text{.ofMul}}\left(\pi\right)\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsUniformiser}}\left(A, \mathord{\text{π.1}}\right), \\
\mathord{\text{\_root\_.ordRat}}\left(k, A, \mathord{\text{DiscreteUnits.ofBase}}\left(\Gamma, \Omega, \mathord{\text{.ofMul}}\left(\pi\right)\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 66)**

```lean
lemma IsUniformiser.ordRat_eq_one (h : IsUniformiser A π.1) :
    _root_.ordRat k A (DiscreteUnits.ofBase Γ Ω (.ofMul π)) = 1
```

## `exists_isUniformiser`

**Lemma**

For any parameter of type $\mathord{\text{IsLocalGalois}}\left(\Gamma, k, A\right)$ $L$, There exists parameter of type $\mathord{\text{kˣ}}$ $\pi$ such that $\mathord{\text{IsUniformiser}}\left(A, \mathord{\text{π.1}}\right)$ holds.

$$
\begin{gathered}
\forall\, L : \mathord{\text{IsLocalGalois}}\left(\Gamma, k, A\right), \\
\exists\, \pi : \mathord{\text{kˣ}},\quad \mathord{\text{IsUniformiser}}\left(A, \mathord{\text{π.1}}\right)
\end{gathered}
$$

**Lean declaration (line 72)**

```lean
lemma exists_isUniformiser (L : IsLocalGalois Γ k A) : ∃ π : kˣ, IsUniformiser A π.1
```

## `ordRat_eq_zero`

**Lemma**

For any parameter of type $\mathord{\text{IsLocalGalois}}\left(\Gamma, k, A\right)$ $L$, parameter $x$, $\mathord{\text{ordRat}}\left(k, A, x\right)$ equals $0$ if and only if $A\left(\mathord{\text{x.toMul}}\right)$ equals $1$.

$$
\begin{gathered}
\forall\, L : \mathord{\text{IsLocalGalois}}\left(\Gamma, k, A\right),\; x, \\
\mathord{\text{ordRat}}\left(k, A, x\right) = 0 \iff A\left(\mathord{\text{x.toMul}}\right) = 1
\end{gathered}
$$

**Lean declaration (line 75)**

```lean
lemma ordRat_eq_zero (L : IsLocalGalois Γ k A) {x} : ordRat k A x = 0 ↔ A x.toMul = 1
```

## `frobenius_spec`

> Let Γ = Gal(Ω/K) be the absolute Galois group of a henselian local field, with valuation ring A
> of Ω. An arithmetic Frobenius exists; for any such φ the products φ^n·i (n ≥ 0, i in inertia) are
> dense in Γ; A is integral over A ∩ K.

**Lemma**

For any parameter $K$, assuming $K$ is a field and an instance of $\mathord{\text{Algebra}}\left(K, \Omega\right)$ is available and an instance of $\mathord{\text{IsLocalGalois}}\left(\Gamma, K, A\right)$ is available, (There exists parameter of type $\Gamma$ $\varphi$ such that $\mathord{\text{IsFrob}}\left(A, \mathord{\text{residueCard}}\left(K, A\right), \varphi\right)$ holds) and ((For any parameter $\varphi$, if $\mathord{\text{IsFrob}}\left(A, \mathord{\text{residueCard}}\left(K, A\right), \varphi\right)$ holds, then $\mathord{\text{DenseRange}}\left(p : \mathbb{N} \times \mathord{\text{inertiaGroup}}\left(\Gamma, A\right) \mapsto \varphi^{\mathord{\text{p.1}}} \cdot \mathord{\text{p.2.1}}\right)$ holds) and (For any parameter of type $\mathord{\text{valRingBelow}}\left(\Omega, A\right)$ $x$, $\mathord{\text{IsIntegral}}\left(\mathord{\text{valRingBelow}}\left(K, A\right), \mathord{\text{x.1}}\right)$ holds)).

$$
\begin{gathered}
\forall\, K,\; \left[\mathord{\text{Field}}\left(K\right)\right],\; \left[\mathord{\text{Algebra}}\left(K, \Omega\right)\right],\; \left[L : \mathord{\text{IsLocalGalois}}\left(\Gamma, K, A\right)\right], \\
\left(\exists\, \varphi : \Gamma,\quad \mathord{\text{IsFrob}}\left(A, \mathord{\text{residueCard}}\left(K, A\right), \varphi\right)\right) \land \left(\forall\, \varphi,\quad \mathord{\text{IsFrob}}\left(A, \mathord{\text{residueCard}}\left(K, A\right), \varphi\right) \Longrightarrow \mathord{\text{DenseRange}}\left(p : \mathbb{N} \times \mathord{\text{inertiaGroup}}\left(\Gamma, A\right) \mapsto \varphi^{\mathord{\text{p.1}}} \cdot \mathord{\text{p.2.1}}\right)\right) \land \left(\forall\, x : \mathord{\text{valRingBelow}}\left(\Omega, A\right),\quad \mathord{\text{IsIntegral}}\left(\mathord{\text{valRingBelow}}\left(K, A\right), \mathord{\text{x.1}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 81)**

```lean
lemma frobenius_spec {K} [Field K] [Algebra K Ω] [L : IsLocalGalois Γ K A] : (∃ φ : Γ, IsFrob A
  (residueCard K A) φ) ∧ (∀ {φ}, IsFrob A (residueCard K A) φ → DenseRange fun p : ℕ × inertiaGroup
  Γ A ↦ φ ^ p.1 * p.2.1) ∧ ∀ x : valRingBelow Ω A, IsIntegral (valRingBelow K A) x.1
```

## Lean context

```lean
open FiniteField Classical Finset Fint Ideal IsDiscreteValuationRing IsLocalRing MulAction
  MulSemiringAction Subgroup Valuation Ideal.Quotient

variable {Γ k Ω} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω] [Algebra k Ω] [MulSemiringAction
  Γ Ω] {A : ValuationSubring Ω} (L : IsLocalGalois Γ k A) {π : kˣ} (h : IsUniformiser A π.1) {x y :
  valRingBelow k A}

include L h in

namespace IsLocalGalois
```
