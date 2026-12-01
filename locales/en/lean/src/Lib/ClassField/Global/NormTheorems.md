# Mathematical notes on `NormTheorems.lean`

Source file `src/Lib/ClassField/Global/NormTheorems.lean`

Declarations identified: 5.

See the Lean context at the end for file-level parameters and notation.

> Part of: Global class field theory: Albert–Brauer–Hasse–Noether, reciprocity, existence, norms
> (known result; see Lib.ClassField.Global.AlbertBrauerHasseNoether).
> 
> This file: Surjectivity of Artin map, cyclic norm group, Hasse norm theorem for totally positive
> elements.

## `artinMap_surjective`

> The global Artin map from the finite ideles of the number field K to the abelianisation of
> its absolute Galois group Γ is surjective.

**Lemma**

$\mathord{\text{Surjective}}\left(\mathord{\text{artinMap}}\left(\Gamma\right)\right)$ holds.

$$
\mathord{\text{Surjective}}\left(\mathord{\text{artinMap}}\left(\Gamma\right)\right)
$$

**Lean declaration (line 17)**

```lean
lemma artinMap_surjective : Surjective (artinMap Γ)
```

## `exists_char_of_isCyclic`

> Let L/K be a cyclic extension of number fields inside an algebraic closure Ω of ℚ. There is
> a continuous character χ : Gal(Ω/K) → ℚ/ℤ whose kernel acts on Ω as the Galois group of Ω/L.

**Lemma**

For any parameter of type $\mathord{\text{IsCyclic}}\left(\mathord{\text{Gal}}, \frac{L}{K}\right)$ $c$, There exists parameter of type $\mathord{\text{QZChar}}\left(\mathord{\text{Gal}}, \frac{\Omega}{K}\right)$ $\chi$ such that $\mathord{\text{IsProGalois}}\left(\mathord{\text{ker}}\left(\chi\right), L, \Omega\right)$ holds.

$$
\begin{gathered}
\forall\, c : \mathord{\text{IsCyclic}}\left(\mathord{\text{Gal}}, \frac{L}{K}\right), \\
\exists\, \chi : \mathord{\text{QZChar}}\left(\mathord{\text{Gal}}, \frac{\Omega}{K}\right),\quad \mathord{\text{IsProGalois}}\left(\mathord{\text{ker}}\left(\chi\right), L, \Omega\right)
\end{gathered}
$$

**Lean declaration (line 37)**

```lean
lemma exists_char_of_isCyclic (c : IsCyclic Gal(L/K)) : ∃ χ : QZChar Gal(Ω/K), IsProGalois (ker χ) L
  Ω
```

## `hasse_norm`

> Hasse's norm theorem. Let `L / K` be a cyclic extension of number fields. A totally positive
> `x` in `K` that is a local norm (a limit of norms from `L`) at every finite place is a norm.

**Lemma**

For any parameter of type $\mathord{\text{Kˣ}}$ $x$, parameter of type $\mathord{\text{IsTotallyPositive}}\left(\mathord{\text{x.1}}\right)$ $h$, assuming an instance of $\mathord{\text{IsCyclic}}\left(\mathord{\text{Gal}}, \frac{L}{K}\right)$ is available and For any parameter of type $\mathord{\text{FinPlace}}\left(K\right)$ $v$, $\mathord{\text{algebraMap}}\left(K, \mathord{\text{\_}}, x\right)$ belongs to $\mathord{\text{closure}}\left(\mathord{\text{range}}\left(y : L \mapsto \mathord{\text{algebraMap}}\left(K, \mathord{\text{LocField}}\left(v\right), \mathord{\text{norm}}\left(K, y\right)\right)\right)\right)$ (denoted by $H$), There exists parameter of type $\mathord{\text{Lˣ}}$ $z$ such that $\mathord{\text{z.map}}\left(\mathord{\text{norm}}\left(K\right)\right)$ equals $x$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsCyclic}}\left(\mathord{\text{Gal}}, \frac{L}{K}\right)\right],\; x : \mathord{\text{Kˣ}},\; H : \forall\, v : \mathord{\text{FinPlace}}\left(K\right),\quad \mathord{\text{algebraMap}}\left(K, \mathord{\text{\_}}, x\right) \in \mathord{\text{closure}}\left(\mathord{\text{range}}\left(y : L \mapsto \mathord{\text{algebraMap}}\left(K, \mathord{\text{LocField}}\left(v\right), \mathord{\text{norm}}\left(K, y\right)\right)\right)\right),\; h : \mathord{\text{IsTotallyPositive}}\left(\mathord{\text{x.1}}\right), \\
\exists\, z : \mathord{\text{Lˣ}},\quad \mathord{\text{z.map}}\left(\mathord{\text{norm}}\left(K\right)\right) = x
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma hasse_norm [IsCyclic Gal(L/K)] (x : Kˣ) (H : ∀ v : FinPlace K,
  algebraMap K _ x ∈ closure (range fun y : L ↦ algebraMap K (LocField v) (norm K y))) (h :
  IsTotallyPositive x.1) : ∃ z : Lˣ, z.map (norm K) = x
```

## `index_ker_char_artinMap`

**Lemma**

$\mathord{\text{abelianLift}}\left(\chi\right).\mathord{\text{comp}}\left(\mathord{\text{artinMap}}\left(\Gamma\right)\right).\mathord{\text{ker.index}}$ equals $\mathord{\text{finrank}}\left(K, L\right)$.

$$
\mathord{\text{abelianLift}}\left(\chi\right).\mathord{\text{comp}}\left(\mathord{\text{artinMap}}\left(\Gamma\right)\right).\mathord{\text{ker.index}} = \mathord{\text{finrank}}\left(K, L\right)
$$

**Lean declaration (line 56)**

```lean
lemma index_ker_char_artinMap : ((abelianLift χ).comp (artinMap Γ)).ker.index = finrank K L
```

## `char_artinMap_eq_one_iff`

> Let L/K be the extension cut out by the character χ. A finite idele a has χ(Art a) trivial
> exactly when a is a totally positive element of K^× times the norm of a finite idele of L.

**Lemma**

For any parameter $a$, $\mathord{\text{abelianLift}}\left(\chi, \mathord{\text{artinMap}}\left(\Gamma, a\right)\right)$ equals $1$ if and only if (There exists parameter $x$, $y$ such that $\mathord{\text{IsTotallyPositive}}\left(\mathord{\text{x.1}}\right)$ holds and $a$ equals $\mathord{\text{principalIdele}}\left(x\right) \cdot \mathord{\text{.map}}\left(\mathord{\text{adeleNorm}}\left(K, L\right), y\right)$).

$$
\begin{gathered}
\forall\, a, \\
\mathord{\text{abelianLift}}\left(\chi, \mathord{\text{artinMap}}\left(\Gamma, a\right)\right) = 1 \iff \left(\exists\, x, y,\quad \mathord{\text{IsTotallyPositive}}\left(\mathord{\text{x.1}}\right) \land a = \mathord{\text{principalIdele}}\left(x\right) \cdot \mathord{\text{.map}}\left(\mathord{\text{adeleNorm}}\left(K, L\right), y\right)\right)
\end{gathered}
$$

**Lean declaration (line 62)**

```lean
lemma char_artinMap_eq_one_iff a : abelianLift χ (artinMap Γ a) = 1 ↔ ∃ x y, IsTotallyPositive x.1 ∧
  a = principalIdele x * .map (adeleNorm K L) y
```

## Lean context

```lean
open Subgroup QZChar QuotientGroup Set Module Function IsScalarTower Algebra

variable (Γ : Type) {K L : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω] (χ :
  QZChar Γ) [Field L] [EmbeddedNumberField L] [Algebra K L]

variable {Γ} [IsScalarTower K L Ω] [J : IsProGalois (ker χ) L Ω] [IsGalois K L]

omit [EmbeddedNumberField K] [EmbeddedNumberField L] in variable [NumberField K] [NumberField L] in

omit [IsGalois K L] in
```
