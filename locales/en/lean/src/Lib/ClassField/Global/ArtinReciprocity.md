# Mathematical notes on `ArtinReciprocity.lean`

Source file `src/Lib/ClassField/Global/ArtinReciprocity.lean`

Declarations identified: 5.

See the Lean context at the end for file-level parameters and notation.

> Part of: Global class field theory: Albert–Brauer–Hasse–Noether, reciprocity, existence, norms
> (known result; see Lib.ClassField.Global.AlbertBrauerHasseNoether).
> 
> This file: Artin reciprocity law on principal finite ideles, via cyclotomic characters; sign law.

## `artin_reciprocity_cyclotomic`

> Artin reciprocity for K(μ_q), q an odd prime: some continuous character χ has the same
> kernel as the cyclotomic character modulo q, and for x ∈ K^×, χ(Art x) = 0 exactly when
> N_{K/ℚ} x > 0.

**Lemma**

For any natural number $q$, parameter of type $\mathord{\text{Fact}}\left(2 < q\right)$ $\mathord{\text{hq}}$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{q.Prime}}\right)$ is available, There exists parameter $\chi$ such that $\mathord{\text{ker}}\left(\chi\right)$ equals $\mathord{\text{cycCharMod}}\left(\Omega, q\right).\mathord{\text{ker}}$ and (For any parameter $x$, $\mathord{\text{abelianLift}}\left(\chi, \mathord{\text{artinMap}}\left(\Gamma, \mathord{\text{principalIdele}}\left(x\right)\right)\right)$ equals $1$ if and only if $0$ is less than $\mathord{\text{Algebra.norm}}\left(\mathbb{Q}, \mathord{\text{x.1}}\right)$).

$$
\begin{gathered}
\forall\, q\in \mathbb{N},\; \left[P : \mathord{\text{Fact}}\left(\mathord{\text{q.Prime}}\right)\right],\; \mathord{\text{hq}} : \mathord{\text{Fact}}\left(2 < q\right), \\
\exists\, \chi,\quad \mathord{\text{ker}}\left(\chi\right) = \mathord{\text{cycCharMod}}\left(\Omega, q\right).\mathord{\text{ker}} \land \left(\forall\, x,\quad \mathord{\text{abelianLift}}\left(\chi, \mathord{\text{artinMap}}\left(\Gamma, \mathord{\text{principalIdele}}\left(x\right)\right)\right) = 1 \iff 0 < \mathord{\text{Algebra.norm}}\left(\mathbb{Q}, \mathord{\text{x.1}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 16)**

```lean
lemma artin_reciprocity_cyclotomic {q : ℕ} [P : Fact q.Prime] (hq : Fact (2 < q)) :
    ∃ χ, ker χ = (cycCharMod Ω q).ker ∧ ∀ x,
  abelianLift χ (artinMap Γ (principalIdele x)) = 1 ↔ 0 < Algebra.norm ℚ x.1
```

## `artin_reciprocity`

> Artin's reciprocity law: if the symbol (ξ, x), x ∈ K^×, restricts to zero on some open
> subgroup containing all complex conjugations, then ξ kills the Artin image of the principal
> finite idele of x.

**Lemma**

For any parameter $\xi$, $x$, parameter of type $\mathord{\text{OpenSubgroup}}\left(\Gamma\right)$ $U$, assuming For any parameter $c$, if $\mathord{\text{IsComplexConj}}\left(c\right)$ holds, then $c$ belongs to $U$ (denoted by $c$) and $\mathord{\text{unitsModule}}\left(\Gamma\right).\mathord{\text{resH2}}\left(U, \mathord{\text{cyclicClass}}\left(\mathord{\text{\_}}, \xi, \mathord{\text{DiscreteUnits.ofBase}}\left(\Gamma, \Omega, \mathord{\text{.ofMul}}\left(x\right)\right)\right)\right)$ equals $0$ (denoted by $e$), $\mathord{\text{abelianLift}}\left(\xi, \mathord{\text{artinMap}}\left(\Gamma, \mathord{\text{principalIdele}}\left(x\right)\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, \xi, x,\; U : \mathord{\text{OpenSubgroup}}\left(\Gamma\right),\; c : \forall\, c,\quad \mathord{\text{IsComplexConj}}\left(c\right) \Longrightarrow c \in U,\; e : \mathord{\text{unitsModule}}\left(\Gamma\right).\mathord{\text{resH2}}\left(U, \mathord{\text{cyclicClass}}\left(\mathord{\text{\_}}, \xi, \mathord{\text{DiscreteUnits.ofBase}}\left(\Gamma, \Omega, \mathord{\text{.ofMul}}\left(x\right)\right)\right)\right) = 0, \\
\mathord{\text{abelianLift}}\left(\xi, \mathord{\text{artinMap}}\left(\Gamma, \mathord{\text{principalIdele}}\left(x\right)\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 66)**

```lean
lemma artin_reciprocity {ξ x} (U : OpenSubgroup Γ) (c : ∀ c, IsComplexConj c → c ∈ U)
    (e : (unitsModule Γ).resH2 U (cyclicClass _ ξ (DiscreteUnits.ofBase Γ Ω (.ofMul x))) = 0) :
  abelianLift ξ (artinMap Γ (principalIdele x)) = 1
```

## `char_artinMap_principalIdele_eq_one`

> Artin reciprocity: if χ kills all complex conjugations, then χ kills the Artin image of the
> principal finite idele of every x ∈ K^×.
> 
> Known result: Global class field theory: Albert–Brauer–Hasse–Noether, reciprocity, existence,
> norms.

**Lemma**

For any parameter $\chi$, $x$, assuming For any parameter $c$, if $\mathord{\text{IsComplexConj}}\left(c\right)$ holds, then $\mathord{\text{χ.1}}\left(c\right)$ equals $0$ (denoted by $h$), $\mathord{\text{abelianLift}}\left(\chi, \mathord{\text{artinMap}}\left(\Gamma, \mathord{\text{principalIdele}}\left(x\right)\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, \chi, x,\; h : \forall\, c,\quad \mathord{\text{IsComplexConj}}\left(c\right) \Longrightarrow \mathord{\text{χ.1}}\left(c\right) = 0, \\
\mathord{\text{abelianLift}}\left(\chi, \mathord{\text{artinMap}}\left(\Gamma, \mathord{\text{principalIdele}}\left(x\right)\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 122)**

```lean
lemma char_artinMap_principalIdele_eq_one χ x (h : ∀ c, IsComplexConj c → χ.1 c = 0) :
    abelianLift χ (artinMap Γ (principalIdele x)) = 1
```

## `artinMap_principalIdele`

> The global Artin map kills the principal finite idele of every totally positive x ∈ K^×.

**Lemma**

For any parameter $x$, parameter of type $\mathord{\text{IsTotallyPositive}}\left(\mathord{\text{x.1}}\right)$ $h$, $\mathord{\text{artinMap}}\left(\Gamma, \mathord{\text{principalIdele}}\left(x\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, x,\; h : \mathord{\text{IsTotallyPositive}}\left(\mathord{\text{x.1}}\right), \\
\mathord{\text{artinMap}}\left(\Gamma, \mathord{\text{principalIdele}}\left(x\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 127)**

```lean
lemma artinMap_principalIdele {x} (h : IsTotallyPositive x.1) :
    artinMap Γ (principalIdele x) = 1
```

## `char_artinMap_principalIdele_eq_one_iff`

> Sign law: let K be a number field and χ a continuous character of its Galois group Γ
> non-trivial on every complex conjugation in Γ. Then for b in K^×, χ(Art b) is trivial
> exactly when the norm of b to ℚ is positive.

**Lemma**

For any parameter $\chi$, parameter $b$, assuming For any parameter $c$, if $\mathord{\text{IsComplexConj}}\left(c\right)$ holds, then $\mathord{\text{χ.1}}\left(c\right)$ does not equal $0$ (denoted by $h$), $\mathord{\text{abelianLift}}\left(\chi, \mathord{\text{artinMap}}\left(\Gamma, \mathord{\text{principalIdele}}\left(b\right)\right)\right)$ equals $1$ if and only if $0$ is less than $\mathord{\text{Algebra.norm}}\left(\mathbb{Q}, \mathord{\text{b.1}}\right)$.

$$
\begin{gathered}
\forall\, \chi,\; h : \forall\, c,\quad \mathord{\text{IsComplexConj}}\left(c\right) \Longrightarrow \mathord{\text{χ.1}}\left(c\right) \ne 0,\; b, \\
\mathord{\text{abelianLift}}\left(\chi, \mathord{\text{artinMap}}\left(\Gamma, \mathord{\text{principalIdele}}\left(b\right)\right)\right) = 1 \iff 0 < \mathord{\text{Algebra.norm}}\left(\mathbb{Q}, \mathord{\text{b.1}}\right)
\end{gathered}
$$

**Lean declaration (line 134)**

```lean
lemma char_artinMap_principalIdele_eq_one_iff {χ} (h : ∀ c, IsComplexConj c → χ.1 c ≠ 0) b :
  abelianLift χ (artinMap Γ (principalIdele b)) = 1 ↔ 0 < Algebra.norm ℚ b.1
```

## Lean context

```lean
open Nat Set QZChar IsCyclotomicExtension MulSemiringAction NumberField Polynomial QZ Valuation ZMod

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
```
