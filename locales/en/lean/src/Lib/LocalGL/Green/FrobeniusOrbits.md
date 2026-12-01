# Mathematical notes on `FrobeniusOrbits.lean`

Source file `src/Lib/LocalGL/Green/FrobeniusOrbits.lean`

Declarations identified: 17.
Declarations shown in the original Lean: 6.

See the Lean context at the end for file-level parameters and notation.

> Definitions for Green's characters of GL_n(k): τ_P, Ξ_c, labels, χ∘det, the reflection sum and
> the idempotents e_c. Then general lemmas on powers and Frobenius orbits of roots (textbook or
> folklore).
> 
> Part of: Green's characters of GL_n(F_q) and the parabolic-induction ring (known result; see
> Lib.LocalGL.Green.LabelDegree).
> 
> This file: Definitions: labels, cuspidal Green characters, their products, determinant characters,
> idempotents. Roots of an irreducible polynomial over a finite field form a Frobenius orbit.

## `monicsOfDegree`

> The finite set of monic polynomials of degree r over the finite field k.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 20)**

```lean
def monicsOfDegree k [Field k] [Finite k] r := @Set.toFinset k[X] {_c | _}
    (.ofEquiv _ ((monicEquivDegreeLT r).trans (degreeLTEquiv ..).toEquiv).symm)
```

## `faithfulChar`

> A chosen injective multiplicative character from the algebraic closure of k to ℂ (arbitrary
> if there is none).

**Definition**

Given parameter $k$, $k$ is a field, define $\mathord{\text{faithfulChar}}\left(k\right)$ as $\mathord{\text{epsilon}}\left(\left(\mathord{\text{Injective}}\left(\mathord{\cdot}\right)\right)\right)$ with values of type $\mathord{\text{MulChar}}\left(\mathord{\text{AlgebraicClosure}}\left(k\right), \mathbb{C}\right)$.

$$
\mathord{\text{faithfulChar}}\left(k\right) = \mathord{\text{epsilon}}\left(\left(\mathord{\text{Injective}}\left(\mathord{\cdot}\right)\right)\right)
$$

**Lean declaration (line 25)**

```lean
def faithfulChar k [Field k] : MulChar (AlgebraicClosure k) ℂ := epsilon (Injective ·)
```

## `IsFaithfulMulChar`

> The field K is algebraically closed and the multiplicative character T : K → ℂ is injective,
> so it embeds K^× in ℂ^×.

This declaration is shown in the original Lean. Typeclass declaration.

**Lean declaration (line 29)**

```lean
class IsFaithfulMulChar K [Field K] (T :
  outParam (MulChar K ℂ)) extends IsAlgClosed K where injective : Injective T
```

## `thetaChar`

> The character θ_x = T^a of K, where a is a chosen natural number with T(x) =
> exp(2πi/(Q−1))^a.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 34)**

```lean
def thetaChar x := T ^ epsilon (T x = .exp (2 * π * .I / (Q - 1 :)) ^ ·)
```

## `greenTau`

> Green's class function τ_P: (−1)^d times the rank d part of C_{θ_x}, where d = deg P, x is a
> chosen root of P in K, and θ_x is taken for Q = |k|^d.

**Definition**

define $\mathord{\text{greenTau}}$ as $\left(-1 : \mathbb{C}\right)^{\mathord{\text{P.natDegree}}} \cdot \left(\mathord{\text{Hall.greenCuspidal}}\left(k, \left(\mathord{\text{thetaChar}}\left(T, \mathord{\text{.card}}\left(k\right)^{\mathord{\text{P.natDegree}}}, \left(\mathord{\text{epsilon}}\left(\left(\mathord{\text{P.aeval}}\left(\mathord{\cdot}\right) = 0\right)\right)\right)\right)\right)\right)\right).\mathord{\text{rankPart}}\left(\mathord{\text{P.natDegree}}\right)$.

$$
\mathord{\text{greenTau}} = \left(-1 : \mathbb{C}\right)^{\mathord{\text{P.natDegree}}} \cdot \left(\mathord{\text{Hall.greenCuspidal}}\left(k, \left(\mathord{\text{thetaChar}}\left(T, \mathord{\text{.card}}\left(k\right)^{\mathord{\text{P.natDegree}}}, \left(\mathord{\text{epsilon}}\left(\left(\mathord{\text{P.aeval}}\left(\mathord{\cdot}\right) = 0\right)\right)\right)\right)\right)\right)\right).\mathord{\text{rankPart}}\left(\mathord{\text{P.natDegree}}\right)
$$

**Lean declaration (line 38)**

```lean
def greenTau := (-1 : ℂ) ^ P.natDegree • (Hall.greenCuspidal k
  (thetaChar T (.card k ^ P.natDegree) (epsilon (P.aeval · = 0)))).rankPart P.natDegree
```

## `labelChar`

> The multiplicative map c ↦ Ξ_c: the product, by parabolic induction, of τ_P over the monic
> irreducible factors P of c with multiplicity; Ξ_0 = 0.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 43)**

```lean
def labelChar : k[X] →* Hall k :=
    ⟨⟨fun c ↦ ite (c = 0) 0 ((normalizedFactors c).map (greenTau T)).prod, by simp⟩, by aesop⟩
```

## `IsLabel`

> c is a label of degree r: a monic squarefree polynomial over k of degree r with nonzero
> constant term.

**Definition of the proposition**

$\mathord{\text{c.Monic}}$ holds and ($\mathord{\text{Squarefree}}\left(c\right)$ holds and ($\mathord{\text{c.natDegree}}$ equals $r$ and $\mathord{\text{c.coeff}}\left(0\right)$ does not equal $0$)).

$$
\mathord{\text{c.Monic}} \land \mathord{\text{Squarefree}}\left(c\right) \land \mathord{\text{c.natDegree}} = r \land \mathord{\text{c.coeff}}\left(0\right) \ne 0
$$

**Lean declaration (line 48)**

```lean
def IsLabel := c.Monic ∧ Squarefree c ∧ c.natDegree = r ∧ c.coeff 0 ≠ 0
```

## `detChar`

> The class function χ∘det on endomorphisms of every dimension, written through the constant
> term of the characteristic polynomial.

**Definition**

define $\mathord{\text{detChar}}$ as $c \mapsto \chi\left(\left(-1\right)^{\mathord{\text{c.dim}}} \cdot \mathord{\text{c.charpoly.coeff}}\left(0\right)\right)$ with values of type $\mathord{\text{Hall}}\left(k\right)$.

$$
\mathord{\text{detChar}} = c \mapsto \chi\left(\left(-1\right)^{\mathord{\text{c.dim}}} \cdot \mathord{\text{c.charpoly.coeff}}\left(0\right)\right)
$$

**Lean declaration (line 52)**

```lean
def detChar : Hall k := fun c ↦ χ ((-1) ^ c.dim * c.charpoly.coeff 0)
```

## `reflectionSum`

> The element ∑ χ(det h)⁻¹ h of ℂ[GL_n(k)], summed over the invertible h of the form 1 + u lᵀ,
> u a column vector.

**Definition**

Given parameter $l$, define $\mathord{\text{reflectionSum}}\left(l\right)$ as $\mathord{\text{groupAlgElem}}\left(h : \mathord{\text{GL}}\left(n, k\right) \mapsto \mathord{\text{ite}}\left(\exists\, u,\quad \mathord{\text{h.1}} = 1 + \mathord{\text{.vecMulVec}}\left(u, l\right), \chi^{-1}\left(\mathord{\text{h.1.det}}\right), 0\right)\right)$.

$$
\mathord{\text{reflectionSum}}\left(l\right) = \mathord{\text{groupAlgElem}}\left(h : \mathord{\text{GL}}\left(n, k\right) \mapsto \mathord{\text{ite}}\left(\exists\, u,\quad \mathord{\text{h.1}} = 1 + \mathord{\text{.vecMulVec}}\left(u, l\right), \chi^{-1}\left(\mathord{\text{h.1.det}}\right), 0\right)\right)
$$

**Lean declaration (line 56)**

```lean
def reflectionSum l := groupAlgElem fun h : GL n k ↦
  ite (∃ u, h.1 = 1 + .vecMulVec u l) (χ⁻¹ h.1.det) 0
```

## `labelIdem`

> The element e_c = ∑ (Ξ_c(1)/|G|)·conj Ξ_c(g)·g of ℂ[G], G = GL_n(k), Ξ_c formed with
> `faithfulChar`, if c is a label of degree |n|; zero otherwise.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 61)**

```lean
def labelIdem n [Fintype n] (c : k[X]) := let Ξ := (labelChar (faithfulChar k) c).evalGL (n := n)
  ite (IsLabel (Fintype.card n) c) (groupAlgElem fun g ↦
    Ξ 1 / Nat.card (GL n k) * starRingEnd ℂ (Ξ g)) 0
```

## `pow_pred_eq_one_iff`

**Lemma**

For any parameter $Q$, assuming $2$ is less than or equal to $Q$ (denoted by $\mathord{\text{hQ}}$), $x^{Q - 1}$ equals $1$ if and only if ($x$ does not equal $0$ and $x^{Q}$ equals $x$).

$$
\begin{gathered}
\forall\, Q,\; \mathord{\text{hQ}} : 2 \le Q, \\
x^{Q - 1} = 1 \iff x \ne 0 \land x^{Q} = x
\end{gathered}
$$

**Lean declaration (line 68)**

```lean
@[simp] lemma pow_pred_eq_one_iff {Q} (hQ : 2 ≤ Q) : x ^ (Q - 1) = 1 ↔ x ≠ 0 ∧ x ^ Q = x
```

## `algebraMap_pow_card_pred_eq_one`

**Lemma**

For any parameter of type $\mathord{\text{kˣ}}$ $a$, $\mathord{\text{algebraMap}}\left(k, K, a\right)^{\mathord{\text{.card}}\left(k\right) - 1}$ equals $1$.

$$
\begin{gathered}
\forall\, a : \mathord{\text{kˣ}}, \\
\mathord{\text{algebraMap}}\left(k, K, a\right)^{\mathord{\text{.card}}\left(k\right) - 1} = 1
\end{gathered}
$$

**Lean declaration (line 71)**

```lean
@[simp] lemma algebraMap_pow_card_pred_eq_one (a : kˣ) : algebraMap k K a ^ (.card k - 1) = 1
```

## `root_pow_card_pow_eq_self_iff`

**Lemma**

For any parameter $n$, $x^{\mathord{\text{.card}}\left(k\right)^{n}}$ equals $x$ if and only if $\mathord{\text{P.natDegree}}$ divides $n$.

$$
\begin{gathered}
\forall\, n, \\
x^{\mathord{\text{.card}}\left(k\right)^{n}} = x \iff \mathord{\text{P.natDegree}} \mid n
\end{gathered}
$$

**Lean declaration (line 76)**

```lean
lemma root_pow_card_pow_eq_self_iff {n} : x ^ .card k ^ n = x ↔ P.natDegree ∣ n
```

## `root_pow_card_pow_eq_iff_modEq`

This declaration is shown in the original Lean. Unsupported symbol ≡.

**Lean declaration (line 79)**

```lean
lemma root_pow_card_pow_eq_iff_modEq {a b} : x ^ .card k ^ a = x ^ .card k ^ b ↔
  a ≡ b [MOD P.natDegree] := by
  have := @(frobeniusAlgHom k K).injective.eq_iff
  induction a, b using Nat.recDiagAux <;> simp_all [pow_succ, pow_mul, eq_comm, modEq_iff_dvd',
    ← root_pow_card_pow_eq_self_iff hP hx, modEq_zero_iff_dvd]
```

## `aroots_eq_frobenius_orbit`

**Lemma**

$\mathord{\text{P.aroots}}\left(K\right)$ equals $\mathord{\text{.map}}\left(\left(x^{\mathord{\text{.card}}\left(k\right)^{\mathord{\cdot}}}\right), \mathord{\text{range}}\left(\mathord{\text{P.natDegree}}\right)\right)$.

$$
\mathord{\text{P.aroots}}\left(K\right) = \mathord{\text{.map}}\left(\left(x^{\mathord{\text{.card}}\left(k\right)^{\mathord{\cdot}}}\right), \mathord{\text{range}}\left(\mathord{\text{P.natDegree}}\right)\right)
$$

**Lean declaration (line 85)**

```lean
lemma aroots_eq_frobenius_orbit : P.aroots K = .map (x ^ .card k ^ ·) (range P.natDegree)
```

## `aroots_pow_eq_frobenius_orbit`

**Lemma**

For any parameter $j$, $\left(P^{j}\right).\mathord{\text{aroots}}\left(K\right)$ equals $\mathord{\text{.map}}\left(\left(x^{\mathord{\text{.card}}\left(k\right)^{\mathord{\cdot}}}\right), \mathord{\text{range}}\left(\left(P^{j}\right).\mathord{\text{natDegree}}\right)\right)$ and $x^{\mathord{\text{.card}}\left(k\right)^{\left(P^{j}\right).\mathord{\text{natDegree}}}}$ equals $x$.

$$
\begin{gathered}
\forall\, j, \\
\left(P^{j}\right).\mathord{\text{aroots}}\left(K\right) = \mathord{\text{.map}}\left(\left(x^{\mathord{\text{.card}}\left(k\right)^{\mathord{\cdot}}}\right), \mathord{\text{range}}\left(\left(P^{j}\right).\mathord{\text{natDegree}}\right)\right) \land x^{\mathord{\text{.card}}\left(k\right)^{\left(P^{j}\right).\mathord{\text{natDegree}}}} = x
\end{gathered}
$$

**Lean declaration (line 90)**

```lean
lemma aroots_pow_eq_frobenius_orbit {j} : (P ^ j).aroots K =
  .map (x ^ .card k ^ ·) (range (P ^ j).natDegree) ∧ x ^ .card k ^ (P ^ j).natDegree =
  x
```

## `exists_pow_card_pow_eq_of_root`

**Lemma**

For any parameter $y$, if $\mathord{\text{aeval}}\left(y, P\right)$ equals $0$, then There exists parameter $i$ such that $i$ is less than $\mathord{\text{P.natDegree}}$ and $x^{\mathord{\text{.card}}\left(k\right)^{i}}$ equals $y$.

$$
\begin{gathered}
\forall\, y, \\
\mathord{\text{aeval}}\left(y, P\right) = 0\;\Longrightarrow \\
\exists\, i,\quad i < \mathord{\text{P.natDegree}} \land x^{\mathord{\text{.card}}\left(k\right)^{i}} = y
\end{gathered}
$$

**Lean declaration (line 95)**

```lean
lemma exists_pow_card_pow_eq_of_root {y} : aeval y P = 0 → ∃ i < P.natDegree, x ^ .card k ^ i = y
```

## Lean context

```lean
noncomputable section

open Polynomial Classical Fint Function Real UniqueFactorizationMonoid FiniteField Nat Multiset

variable {k} [Field k] [Finite k] {K} [Field K] [Algebra k K] (T : MulChar K ℂ) {n} [Fintype n]
  (Q r : ℕ) (P c : k[X]) (χ : MulChar k ℂ)

variable {k K : _} [Field k] [Finite k] [Field K] [Algebra k K] {P : k[X]} (hP : Irreducible P) {x :
  K} (hx : aeval x P = 0)

include hP hx
```
