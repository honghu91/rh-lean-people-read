# Mathematical notes on `GluingWithSupports.lean`

Source file `src/Lib/Cohomology/Etale/GluingWithSupports.lean`

Declarations identified: 3.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
> result; see Lib.Cohomology.Etale.ContinuityAtlas).
> 
> This file: Compatible classes with supports glue when lower degrees vanish.

## `relFreeAb.restrict`

> For subfunctors U and W' ⊂ W of V, the map ℤ[W']/ℤ[U ∩ W'] → ℤ[W]/ℤ[U ∩ W].

**Abbreviation**

define $\mathord{\text{relFreeAb.restrict}}$ as $\mathord{\text{map}}\left(\mathord{\text{homOfLe}}\left(h\right), \mathord{\text{id}}\left(\mathord{\text{le\_rfl}}\right)\right)$ with values of type $\mathord{\text{relFreeAb}}\left(\mathord{\text{U.preimage}}\left(\mathord{\text{A.ι}}\right)\right) \longrightarrow \mathord{\text{relFreeAb}}\left(\mathord{\text{U.preimage}}\left(\mathord{\text{B.ι}}\right)\right)$.

$$
\mathord{\text{relFreeAb.restrict}} = \mathord{\text{map}}\left(\mathord{\text{homOfLe}}\left(h\right), \mathord{\text{id}}\left(\mathord{\text{le\_rfl}}\right)\right)
$$

**Lean declaration (line 14)**

```lean
abbrev relFreeAb.restrict : relFreeAb (U.preimage A.ι) ⟶ relFreeAb (U.preimage B.ι) :=
  map (homOfLe h) (id le_rfl)
```

## `relFreeAb.exists_glued_class`

> Gluing: let finitely many W_i ⊂ V lie in an intersection-closed class whose members A have
> H^n(A, U ∩ A) = 0 for n < d, with U ∪ ⋃ W_i dense. Then classes in H^d(W_i, U ∩ W_i)
> agreeing on overlaps come from H^d(V,U).

**Lemma**

For any parameter $r$, $F$, $d$, parameter $S$, parameter of type $\mathord{\text{InfClosed}}\left(S\right)$ $\mathord{\text{hS}}$, parameter of type $\forall\, A,\quad A \in S \Longrightarrow \left(\forall\, n,\quad n < d \Longrightarrow \mathord{\text{Subsingleton}}\left(H\left(\mathord{\text{relFreeAb}}\left(\mathord{\text{U.preimage}}\left(\mathord{\text{A.ι}}\right)\right), F, n\right)\right)\right)$ $h$, parameter of type $\mathord{\text{Fin}}\left(r\right) \to \mathord{\text{\_}}$ $W$, parameter of type $\mathord{\text{IsCohomDense}}\left(F, \mathord{\text{iSup}}\left(W\right) \sqcup U\right)$ $\mathord{\text{hd}}$, parameter of type $\forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}}$ $x$, assuming For any parameter $i$, $W\left(i\right)$ belongs to $S$ (denoted by $\mathord{\text{hW}}$) and For any parameter $i$, $j$, $\mathord{\text{.map}}\left(F, \mathord{\text{restrict}}\left(U, \mathord{\text{inf\_le\_left}}\right), d, x\left(i\right)\right)$ equals $\mathord{\text{H.map}}\left(F, \mathord{\text{restrict}}\left(U, \mathord{\text{inf\_le\_right}}\right), d, x\left(j\right)\right)$ (denoted by $\mathord{\text{hx}}$), There exists parameter $y$ such that For any parameter $i$, $\mathord{\text{.map}}\left(F, \mathord{\text{map}}\left(W\left(i\right).\iota, \mathord{\text{le\_rfl}}\right), d, y\right)$ equals $x\left(i\right)$.

$$
\begin{gathered}
\forall\, r, F, d,\; S,\; \mathord{\text{hS}} : \mathord{\text{InfClosed}}\left(S\right),\; h : \forall\, A,\quad A \in S \Longrightarrow \left(\forall\, n,\quad n < d \Longrightarrow \mathord{\text{Subsingleton}}\left(H\left(\mathord{\text{relFreeAb}}\left(\mathord{\text{U.preimage}}\left(\mathord{\text{A.ι}}\right)\right), F, n\right)\right)\right),\; W : \mathord{\text{Fin}}\left(r\right) \to \mathord{\text{\_}},\; \mathord{\text{hW}} : \forall\, i,\quad W\left(i\right) \in S,\; \mathord{\text{hd}} : \mathord{\text{IsCohomDense}}\left(F, \mathord{\text{iSup}}\left(W\right) \sqcup U\right),\; x : \forall\, \mathord{\text{\_}},\quad \mathord{\text{\_}},\; \mathord{\text{hx}} : \forall\, i, j,\quad \mathord{\text{.map}}\left(F, \mathord{\text{restrict}}\left(U, \mathord{\text{inf\_le\_left}}\right), d, x\left(i\right)\right) = \mathord{\text{H.map}}\left(F, \mathord{\text{restrict}}\left(U, \mathord{\text{inf\_le\_right}}\right), d, x\left(j\right)\right), \\
\exists\, y,\quad \forall\, i,\quad \mathord{\text{.map}}\left(F, \mathord{\text{map}}\left(W\left(i\right).\iota, \mathord{\text{le\_rfl}}\right), d, y\right) = x\left(i\right)
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma relFreeAb.exists_glued_class {r F d} S (hS : InfClosed S) (h : ∀ A ∈ S, ∀ n < d,
  Subsingleton (H (relFreeAb (U.preimage A.ι)) F n)) (W : Fin r → _) (hW : ∀ i, W i ∈ S) (hd :
  IsCohomDense F (iSup W ⊔ U)) (x : ∀ _, _) (hx : ∀ i j, .map F (restrict U inf_le_left) d (x i) =
  H.map F (restrict U inf_le_right) d (x j)) : ∃ y, ∀ i, .map F (map (W i).ι le_rfl) d y = x i
```

## `relFreeAb.prod`

> For subfunctors U ⊂ V and W ⊂ X, the map ℤ[V × X]/ℤ[U × X ∪ V × W] → ℤ[V]/ℤ[U] ⊗ ℤ[X]/ℤ[W]
> sending [(x,y)] to [x] ⊗ [y].

This declaration is shown in the original Lean. Unsupported term show.

**Lean declaration (line 51)**

```lean
def relFreeAb.prod W : relFreeAb (U.preimage (fst _ X) ⊔ preimage W (snd ..)) ⟶ abTensor
  (relFreeAb U) (relFreeAb W) := abCoker.desc
  (freeAb.prod .. ≫ abTensor.map (π U) _ ≫ (abTensor _).map (π W)) (freeAb.hom_ext fun _ x ↦
  show mk .. ⊗ₜ mk .. = 0 by cases x.2 <;> [rw [mk_eq_zero]; nth_rw 2 [mk_eq_zero]] <;> aesop)
```

## Lean context

```lean
open CategoryTheory Subfunctor CartesianMonoidalCategory Fin Comparison LongExactSeq

variable {C} [Category C] {V X : C ⥤ Type 1} (U : Subfunctor V) {A B : Subfunctor V} (h : A ≤ B)

attribute [local simp ←] H.map_comp

attribute [local simp] contravariant exists_fin_succ
```
