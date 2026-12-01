# Mathematical notes on `Interlacing.lean`

Source file `src/Lib/GLn/SchurModule/Interlacing.lean`

Declarations identified: 2.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Standard basis theorem for Schur (dual Weyl) modules over any ring, with character
> (known result; see Lib.GLn.SchurModule.MinorBasis).
> 
> This file: Leading exponent in a row interlaces; leading coefficient is again semi-invariant.

## `degree_rowExpansion_mem_interlacing`

> Interlacing: for f in ∇ of weight l, the leading exponent γ of f in the variables of row x
> (order `PolyRep.columnOrder`; γ = 0 if f = 0) satisfies γ(i) ≤ l(c x, i) − l(c x, i+1), truncated at
> 0, for all i.

**Lemma**

assuming $f$ belongs to $\mathord{\text{nabla}}\left(R, c, l\right)$ (denoted by $\mathord{\text{hf}}$), $\mathord{\text{columnOrder.degree}}\left(\mathord{\text{rowExpansion}}\left(x, f\right)\right)$ belongs to $\mathord{\text{interlacing}}\left(\mathord{\text{l.curry}}\left(c\left(x\right)\right)\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hf}} : f \in \mathord{\text{nabla}}\left(R, c, l\right), \\
\mathord{\text{columnOrder.degree}}\left(\mathord{\text{rowExpansion}}\left(x, f\right)\right) \in \mathord{\text{interlacing}}\left(\mathord{\text{l.curry}}\left(c\left(x\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma degree_rowExpansion_mem_interlacing (hf : f ∈ nabla R c l) :
  columnOrder.degree (rowExpansion x f) ∈ interlacing (l.curry (c x))
```

## `HasLeadingTerm.leadingCoeff_mem_nabla`

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 44)**

```lean
lemma HasLeadingTerm.leadingCoeff_mem_nabla (hf :
  f ∈ nabla R c ((columnOrder.degree (rowExpansion x f)).mapDomain (c x, ·) + l)) :
  columnOrder.leadingCoeff (rowExpansion x f) ∈ nabla R (c ∘ (↑)) l := by
  have H := _root_.mem_nabla.1 hf _ (C ∘ C ∘ @X R _ _) ((mapAlgHom (aeval X)).comp (rowExpansion
    x).toAlgHom ∘ @X R _ _); rw [← aeval_unique, (algHom_ext (by simp [rowExpansion]; aesop) :
    aeval _ = (aevalTower ((algHom ..).comp (aeval (borelMul (c ∘ (↑)) (C ∘ @X R _ _) X)))
    (borelMul c (C ∘ C ∘ @X R _ _) (X ·.2) ⟨x, ·⟩)).comp (rowExpansion x).toAlgHom)] at H
  refine (IsRegular.right · ((sum (fun n ↦ mul of_monomial (prod fun j ↦ by
    simpa only [pow_eq_prod_const] using! prod fun _ ↦ sum (fun _ ↦ mul of_monomial of_monomial) j
      (by grind [columnOrder_lt_of_eq_above j]))) _ ?_ ?_).2.symm.trans
      ((congrArg (AddMonoidAlgebra.coeff · _) H).trans ?_)))
    (by simpa using .monomial (.prod (by simp))) <;> simp_all [leadingCoeff, ↓prod_add_index',
    pow_add, ↓prod_mapDomain_index, ← C_mul', lt_iff_le_and_ne] <;> grind [columnOrder.le_degree]
```

## Lean context

```lean
attribute [-instance] IsAddTorsionFree.of_isDomain_charZero

open MvPolynomial Finset Finsupp Algebra MonomialOrder

namespace PolyRep

variable {Φ m R} [CommRing R] {c : m → Φ} {x l f}

attribute [local simp] borelMul coeff_map mul_assoc algHom prod single_apply mul_pow ite_apply

attribute [local simp ←] map_pow map_prod C_pow Finsupp.sum.eq_1 pow_mul
```
