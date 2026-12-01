# Mathematical notes on `RatModInt.lean`

Source file `src/Lib/General/Groups/RatModInt.lean`

Declarations identified: 14.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of group theory (textbook or folklore).
> 
> This file: Basic facts on Q/Z; character group of a finite abelian group.

## `Continuous.of_isOpen_ker`

**Lemma**

For any parameter of type $G \mathbin{\text{→*}} H$ $f$, parameter of type $\mathord{\text{f.ker.IsOpen}}$ $h$, $\mathord{\text{Continuous}}\left(f\right)$ holds.

$$
\begin{gathered}
\forall\, f : G \mathbin{\text{→*}} H,\; h : \mathord{\text{f.ker.IsOpen}}, \\
\mathord{\text{Continuous}}\left(f\right)
\end{gathered}
$$

**Lean declaration (line 12)**

```lean
lemma Continuous.of_isOpen_ker (f : G →* H) (h : f.ker.IsOpen) : Continuous f
```

## `QZ.isAddTorsion`

**Lemma**

$\mathord{\text{IsAddTorsion}}\left(\mathord{\text{QZ}}\right)$ holds.

$$
\mathord{\text{IsAddTorsion}}\left(\mathord{\text{QZ}}\right)
$$

**Lean declaration (line 15)**

```lean
lemma QZ.isAddTorsion : IsAddTorsion QZ
```

## `QZ.addOrderOf_mk_inv`

**Lemma**

if $0$ is less than $n$, then $\mathord{\text{addOrderOf}}\left(\mathord{\text{mk}}\left(n^{-1}\right)\right)$ equals $n$.

$$
\begin{gathered}
0 < n\;\Longrightarrow \\
\mathord{\text{addOrderOf}}\left(\mathord{\text{mk}}\left(n^{-1}\right)\right) = n
\end{gathered}
$$

**Lean declaration (line 18)**

```lean
lemma QZ.addOrderOf_mk_inv : 0 < n → addOrderOf (mk n⁻¹) = n
```

## `QZ.expUnit`

> The group homomorphism from Q/Z, written multiplicatively, to C^× sending the class of x to
> e^{2πix}.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 23)**

```lean
noncomputable def QZ.expUnit : Multiplicative QZ →* ℂˣ := Circle.toUnits.comp
  (toCircle_addChar.compAddMonoidHom (map _ (.zmultiples 1) (Rat.castHom ℝ) (by simp))).toMonoidHom
```

## `QZ.expUnit_eq_one_iff`

**Lemma**

For any parameter $a$, $\mathord{\text{expUnit}}\left(a\right)$ equals $1$ if and only if $a$ equals $1$.

$$
\begin{gathered}
\forall\, a, \\
\mathord{\text{expUnit}}\left(a\right) = 1 \iff a = 1
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
lemma QZ.expUnit_eq_one_iff {a} : expUnit a = 1 ↔ a = 1
```

## `QZ.exists_extend`

**Lemma**

For any parameter $f$, parameter of type $A \mathbin{\text{→+}} W$ $u$, assuming $\mathord{\text{ker}}\left(f\right)$ is less than or equal to $\mathord{\text{u.ker}}$ (denoted by $h$), There exists parameter of type $B \mathbin{\text{→+}} W$ $v$ such that For any parameter $a$, $v\left(f\left(a\right)\right)$ equals $u\left(a\right)$.

$$
\begin{gathered}
\forall\, f,\; u : A \mathbin{\text{→+}} W,\; h : \mathord{\text{ker}}\left(f\right) \le \mathord{\text{u.ker}}, \\
\exists\, v : B \mathbin{\text{→+}} W,\quad \forall\, a,\quad v\left(f\left(a\right)\right) = u\left(a\right)
\end{gathered}
$$

**Lean declaration (line 31)**

```lean
lemma QZ.exists_extend f (u : A →+ W) (h : ker f ≤ u.ker) : ∃ v :
    B →+ W, ∀ a, v (f a) = u a
```

## `QZ.eq_zero_of_forall_hom_eq_zero`

**Lemma**

if (For any parameter of type $A \mathbin{\text{→+}} \mathord{\text{QZ}}$ $u$, $u\left(a\right)$ equals $0$), then $a$ equals $0$.

$$
\begin{gathered}
\left(\forall\, u : A \mathbin{\text{→+}} \mathord{\text{QZ}},\quad u\left(a\right) = 0\right)\;\Longrightarrow \\
a = 0
\end{gathered}
$$

**Lean declaration (line 35)**

```lean
lemma QZ.eq_zero_of_forall_hom_eq_zero : (∀ u : A →+ QZ, u a = 0) → a = 0
```

## `QZ.ofZMod`

> For n nonzero, the additive homomorphism Z/n → Q/Z sending the class of k to the class of
> k/n.

**Definition**

Given nonzero natural number $n$, define $\mathord{\text{QZ.ofZMod}}\left(n\right)$ as $\mathord{\text{ZMod.lift}}\left(n, \left\langle \mathord{\text{zmultiplesHom}}\left(\mathord{\text{\_}}, \mathord{\text{mk}}\left(\mathord{\text{\_}}\right)\right), \mathord{\text{CharacterModule.int.divByNat\_self}}\left(n\right) \right\rangle\right)$.

$$
\mathord{\text{QZ.ofZMod}}\left(n\right) = \mathord{\text{ZMod.lift}}\left(n, \left\langle \mathord{\text{zmultiplesHom}}\left(\mathord{\text{\_}}, \mathord{\text{mk}}\left(\mathord{\text{\_}}\right)\right), \mathord{\text{CharacterModule.int.divByNat\_self}}\left(n\right) \right\rangle\right)
$$

**Lean declaration (line 40)**

```lean
noncomputable def QZ.ofZMod (n : ℕ) [NeZero n] := ZMod.lift n
    ⟨zmultiplesHom _ (mk _), CharacterModule.int.divByNat_self n⟩
```

## `QZ.ofZMod_apply`

**Lemma**

For any parameter $b$, $\mathord{\text{ofZMod}}\left(n, b\right)$ equals $\mathord{\text{mk}}\left(\frac{\mathord{\text{b.val}}}{n}\right)$.

$$
\begin{gathered}
\forall\, b, \\
\mathord{\text{ofZMod}}\left(n, b\right) = \mathord{\text{mk}}\left(\frac{\mathord{\text{b.val}}}{n}\right)
\end{gathered}
$$

**Lean declaration (line 43)**

```lean
lemma QZ.ofZMod_apply b : ofZMod n b = mk (b.val / n)
```

## `QZ.ofZMod_injective`

**Lemma**

$\mathord{\text{Injective}}\left(\mathord{\text{ofZMod}}\left(n\right)\right)$ holds.

$$
\mathord{\text{Injective}}\left(\mathord{\text{ofZMod}}\left(n\right)\right)
$$

**Lean declaration (line 45)**

```lean
@[simp] lemma QZ.ofZMod_injective : Injective (ofZMod n)
```

## `QZ.exists_ofZMod`

**Lemma**

For any parameter $a$, if $n \cdot a$ equals $0$, then There exists parameter $b$ such that $\mathord{\text{ofZMod}}\left(n, b\right)$ equals $a$.

$$
\begin{gathered}
\forall\, a, \\
n \cdot a = 0\;\Longrightarrow \\
\exists\, b,\quad \mathord{\text{ofZMod}}\left(n, b\right) = a
\end{gathered}
$$

**Lean declaration (line 48)**

```lean
lemma QZ.exists_ofZMod {a} : n • a = 0 → ∃ b, ofZMod n b = a
```

## `QZ.bijective_ofZMod_comp`

**Lemma**

assuming For any parameter of type $A$ $a$, $n \cdot a$ equals $0$ (denoted by $h$), $\mathord{\text{Bijective}}\left(\mathord{\text{ofZMod}}\left(n\right).\mathord{\text{comp}}\left(\left(M := A\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, h : \forall\, a : A,\quad n \cdot a = 0, \\
\mathord{\text{Bijective}}\left(\mathord{\text{ofZMod}}\left(n\right).\mathord{\text{comp}}\left(\left(M := A\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 51)**

```lean
lemma QZ.bijective_ofZMod_comp (h : ∀ a : A, n • a = 0) : Bijective ((ofZMod n).comp (M := A))
```

## `card_hom_QZ`

> A finite abelian group A has exactly #A homomorphisms to ℚ/ℤ: its Pontryagin dual has the
> same order as A.

**Lemma**

$\mathord{\text{Nat.card}}\left(A \mathbin{\text{→+}} \mathord{\text{QZ}}\right)$ equals $\mathord{\text{.card}}\left(A\right)$.

$$
\mathord{\text{Nat.card}}\left(A \mathbin{\text{→+}} \mathord{\text{QZ}}\right) = \mathord{\text{.card}}\left(A\right)
$$

**Lean declaration (line 59)**

```lean
@[simp] lemma card_hom_QZ : Nat.card (A →+ QZ) = .card A
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{Finite}}\left(A \mathbin{\text{→+}} \mathord{\text{QZ}}\right)$.

$$
\mathord{\text{Finite}}\left(A \mathbin{\text{→+}} \mathord{\text{QZ}}\right)
$$

**Lean declaration (line 65)**

```lean
instance : Finite (A →+ QZ)
```

## Lean context

```lean
open Nat AddCircle AddMonoidHom Function NeZero QuotientAddGroup ZMod

variable {n : ℕ} {G H A B W} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Monoid H]
  [TopologicalSpace H] [ContinuousMul H] [AddCommGroup A] [AddCommGroup B] [AddCommGroup W]

variable [DivisibleBy W ℤ] {a : A} [NeZero n]

variable (A) [Finite A]
```
