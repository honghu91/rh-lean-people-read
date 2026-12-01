# Mathematical notes on `IrreducibleCharacters.lean`

Source file `src/Lib/General/Groups/IrreducibleCharacters.lean`

Declarations identified: 3.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of group theory (textbook or folklore).
> 
> This file: Recognising irreducible and virtual characters by pairings; when a character's projector
> vanishes.

## `irreducible_criteria_of_isClassFunction`

> Let f be a class function on a finite group G. (1) f is an irreducible character if ⟨f,f⟩ =
> 1, Re f(1) ≥ 0 and some class function I has ⟨I,f⟩ ≠ 0 and ⟨χ,f⟩ ∈ ℤ for each character χ
> with ⟨χ,I⟩ ≠ 0 and χ(1)⟨χ,I(·y)⟩ = ⟨χ,I⟩χ(y) for all y. (2) f is a Z-combination of
> characters if all ⟨χ,f⟩ come from Z. (3) a ∈ ℂ[G](∑f(g)g)a if a acts as zero on every
> finite-dimensional representation on which ∑f(g)g does.

**Lemma**

For any parameter of type $\mathord{\text{IsClassFunction}}\left(f\right)$ $h$, $\left(\forall\, I,\quad \mathord{\text{IsClassFunction}}\left(I\right) \Longrightarrow \mathord{\text{classInner}}\left(I, f\right) \ne 0 \Longrightarrow \mathord{\text{classInner}}\left(f, f\right) = 1 \Longrightarrow 0 \le f\left(1\right).\mathord{\text{re}} \Longrightarrow \left(\forall\, \chi,\quad \mathord{\text{IsChar}}\left(\chi\right) \Longrightarrow \mathord{\text{classInner}}\left(\chi, I\right) \ne 0 \Longrightarrow \left(\forall\, y,\quad \chi\left(1\right) \cdot \mathord{\text{classInner}}\left(\chi, \left(I \mathbin{<\!|} \mathord{\cdot} \cdot y\right)\right) = \mathord{\text{classInner}}\left(\chi, I\right) \cdot \chi\left(y\right)\right) \Longrightarrow \left(\exists\, m\in \mathbb{Z},\quad \mathord{\text{classInner}}\left(\chi, f\right) = m\right)\right) \Longrightarrow \mathord{\text{IsIrrChar}}\left(f\right)\right)$ holds and ((if (For any parameter $\chi$, if $\mathord{\text{IsChar}}\left(\chi\right)$ holds, then There exists parameter $m$ such that $\mathord{\text{classInner}}\left(\chi, f\right)$ equals $\mathord{\text{algebraMap}}\left(Z, \mathbb{C}, m\right)$), then $f$ belongs to $\mathord{\text{virtualChars}}\left(Z, G\right)$) and (For any parameter $a$, if (For any parameter of type $\mathord{\text{FDRep}}\left(\mathbb{C}, G\right)$ $V$, if $\mathord{\text{asAlgebraHom}}\left(\mathord{\text{V.ρ}}, \mathord{\text{groupAlgElem}}\left(f\right)\right)$ equals $0$, then $\mathord{\text{asAlgebraHom}}\left(\mathord{\text{V.ρ}}, a\right)$ equals $0$), then There exists parameter $u$ such that $a$ equals $u \cdot \mathord{\text{groupAlgElem}}\left(f\right) \cdot a$)).

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsClassFunction}}\left(f\right), \\
\left(\forall\, I,\quad \mathord{\text{IsClassFunction}}\left(I\right) \Longrightarrow \mathord{\text{classInner}}\left(I, f\right) \ne 0 \Longrightarrow \mathord{\text{classInner}}\left(f, f\right) = 1 \Longrightarrow 0 \le f\left(1\right).\mathord{\text{re}} \Longrightarrow \left(\forall\, \chi,\quad \mathord{\text{IsChar}}\left(\chi\right) \Longrightarrow \mathord{\text{classInner}}\left(\chi, I\right) \ne 0 \Longrightarrow \left(\forall\, y,\quad \chi\left(1\right) \cdot \mathord{\text{classInner}}\left(\chi, \left(I \mathbin{<\!|} \mathord{\cdot} \cdot y\right)\right) = \mathord{\text{classInner}}\left(\chi, I\right) \cdot \chi\left(y\right)\right) \Longrightarrow \left(\exists\, m\in \mathbb{Z},\quad \mathord{\text{classInner}}\left(\chi, f\right) = m\right)\right) \Longrightarrow \mathord{\text{IsIrrChar}}\left(f\right)\right) \land \left(\left(\forall\, \chi,\quad \mathord{\text{IsChar}}\left(\chi\right) \Longrightarrow \left(\exists\, m,\quad \mathord{\text{classInner}}\left(\chi, f\right) = \mathord{\text{algebraMap}}\left(Z, \mathbb{C}, m\right)\right)\right) \Longrightarrow f \in \mathord{\text{virtualChars}}\left(Z, G\right)\right) \land \left(\forall\, a,\quad \left(\forall\, V : \mathord{\text{FDRep}}\left(\mathbb{C}, G\right),\quad \mathord{\text{asAlgebraHom}}\left(\mathord{\text{V.ρ}}, \mathord{\text{groupAlgElem}}\left(f\right)\right) = 0 \Longrightarrow \mathord{\text{asAlgebraHom}}\left(\mathord{\text{V.ρ}}, a\right) = 0\right) \Longrightarrow \left(\exists\, u,\quad a = u \cdot \mathord{\text{groupAlgElem}}\left(f\right) \cdot a\right)\right)
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma irreducible_criteria_of_isClassFunction (h : IsClassFunction f) : (∀ I, IsClassFunction I →
  classInner I f ≠ 0 → classInner f f = 1 → 0 ≤ (f 1).re → (∀ χ, IsChar χ → classInner χ I ≠ 0 →
  (∀ y, χ 1 * classInner χ (I <| · * y) = classInner χ I * χ y) → ∃ m : ℤ, classInner χ f = m) →
  IsIrrChar f) ∧ ((∀ χ, IsChar χ → ∃ m, classInner χ f = algebraMap Z ℂ m) → f ∈ virtualChars Z G) ∧
  ∀ a, (∀ V : FDRep ℂ G, asAlgebraHom V.ρ (groupAlgElem f) = 0 → asAlgebraHom V.ρ a = 0) → ∃ u, a =
  u * groupAlgElem f * a
```

## `IsChar.groupAlgElem_eq_zero`

> Let G be finite, i : G → H a homomorphism, χ a character of H, s ∈ H, ρ a finite-dimensional
> complex representation of G. If the average over G of χ(i(g))·tr ρ(g) vanishes, then ∑_g
> χ(i(g)s)·ρ(g) = 0.

**Lemma**

For any parameter $\chi$, parameter of type $\mathord{\text{IsChar}}\left(\chi\right)$ $h$, parameter of type $G \mathbin{\text{→*}} H$ $i$, parameter $s$, assuming $\mathord{\text{finMean}}\left(\chi \circ i \cdot \mathord{\text{ρ.character}}\right)$ equals $0$ (denoted by $z$), $\mathord{\text{ρ.asAlgebraHom}}\left(\left(\mathord{\text{groupAlgElem}}\left(\left(\chi \mathbin{<\!|} i\left(\mathord{\cdot}\right) \cdot s\right)\right)\right)\right)$ equals $0$.

$$
\begin{gathered}
\forall\, \chi,\; h : \mathord{\text{IsChar}}\left(\chi\right),\; i : G \mathbin{\text{→*}} H,\; s,\; z : \mathord{\text{finMean}}\left(\chi \circ i \cdot \mathord{\text{ρ.character}}\right) = 0, \\
\mathord{\text{ρ.asAlgebraHom}}\left(\left(\mathord{\text{groupAlgElem}}\left(\left(\chi \mathbin{<\!|} i\left(\mathord{\cdot}\right) \cdot s\right)\right)\right)\right) = 0
\end{gathered}
$$

**Lean declaration (line 56)**

```lean
lemma IsChar.groupAlgElem_eq_zero {χ} (h : IsChar χ) (i : G →* H) s (z :
  finMean (χ ∘ i * ρ.character) = 0) : ρ.asAlgebraHom (groupAlgElem (χ <| i · * s)) = 0
```

## `IsChar.groupAlgElem_eq_zero_iff`

**Lemma**

For any parameter of type $\mathord{\text{IsChar}}\left(\chi\right)$ $h$, $\mathord{\text{ρ.asAlgebraHom}}\left(\mathord{\text{groupAlgElem}}\left(\mathord{\text{conj}} \circ \chi\right)\right)$ equals $0$ if and only if $\mathord{\text{classInner}}\left(\chi, \mathord{\text{ρ.character}}\right)$ equals $0$.

$$
\begin{gathered}
\forall\, h : \mathord{\text{IsChar}}\left(\chi\right), \\
\mathord{\text{ρ.asAlgebraHom}}\left(\mathord{\text{groupAlgElem}}\left(\mathord{\text{conj}} \circ \chi\right)\right) = 0 \iff \mathord{\text{classInner}}\left(\chi, \mathord{\text{ρ.character}}\right) = 0
\end{gathered}
$$

**Lean declaration (line 63)**

```lean
lemma IsChar.groupAlgElem_eq_zero_iff (h : IsChar χ) : ρ.asAlgebraHom (groupAlgElem (conj ∘ χ)) =
  0 ↔ classInner χ ρ.character = 0
```

## Lean context

```lean
open MonoidAlgebra Finset LinearMap ComplexConjugate Fint Matrix Algebra Representation Calc

variable {G H V} [Group G] [Finite G] [Group H] {χ f : G → ℂ} [AddCommGroup V] [Module ℂ V]
  [Module.Finite ℂ V] {ρ : Representation ℂ G V} (Z) [CommSemiring Z] [Algebra Z ℂ]

attribute [local simp] basis algebraMap_eq_smul_one div_eq_inv_mul finMean FDRep.character character
  asAlgebraHom_eq_sum GroupAlgebra.average trace_tensorProduct'
```
