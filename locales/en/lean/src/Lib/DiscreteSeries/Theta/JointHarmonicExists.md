# Mathematical notes on `JointHarmonicExists.lean`

Source file `src/Lib/DiscreteSeries/Theta/JointHarmonicExists.lean`

Declarations identified: 6.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> One general lemma (a derivation applied to a product of determinants), then joint harmonics for
> `FockDualPair`.
> 
> Part of: Theta correspondence of discrete series for real unitary dual pairs; joint harmonics (known
> result; see Lib.DiscreteSeries.Theta.LocalThetaCorrespondence).
> 
> This file: Products of minors are joint harmonics; existence for matched parameters.

## `derivation_prod_det`

**Lemma**

For any parameter of type $\mathord{\text{Derivation}}\left(\mathbb{C}, \mathord{\text{MvPolynomial}}\left(R, \mathbb{C}\right), \mathord{\text{\_}}\right)$ $D$, parameter of type $\forall\, t,\quad \mathord{\text{Matrix}}\left(I\left(t\right), \mathord{\text{\_}}, \mathord{\text{\_}}\right)$ $N$, $M$, assuming For any parameter $t$, $i$, $k$, $D\left(M\left(t, k, i\right)\right)$ equals $\sum_{j} N\left(t, i, j\right) \cdot M\left(t, k, j\right)$ (denoted by $h$), $D\left(\prod_{t} \mathord{\text{det}}\left(M\left(t\right)\right)\right)$ equals $\left(\sum_{t} \sum_{i} N\left(t, i, i\right)\right) \cdot \left(\prod_{t} \mathord{\text{det}}\left(M\left(t\right)\right)\right)$.

$$
\begin{gathered}
\forall\, D : \mathord{\text{Derivation}}\left(\mathbb{C}, \mathord{\text{MvPolynomial}}\left(R, \mathbb{C}\right), \mathord{\text{\_}}\right),\; N, M : \forall\, t,\quad \mathord{\text{Matrix}}\left(I\left(t\right), \mathord{\text{\_}}, \mathord{\text{\_}}\right),\; h : \forall\, t, i, k,\quad D\left(M\left(t, k, i\right)\right) = \sum_{j} N\left(t, i, j\right) \cdot M\left(t, k, j\right), \\
D\left(\prod_{t} \mathord{\text{det}}\left(M\left(t\right)\right)\right) = \left(\sum_{t} \sum_{i} N\left(t, i, i\right)\right) \cdot \left(\prod_{t} \mathord{\text{det}}\left(M\left(t\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 18)**

```lean
lemma derivation_prod_det (D : Derivation ℂ (MvPolynomial R ℂ) _) (N M : ∀ t, Matrix (I t) _ _)
    (h : ∀ t i k, D (M t k i) = ∑ j, N t i j • M t k j) :
    D (∏ t, det (M t)) = (∑ t, ∑ i, N t i i) * ∏ t, det (M t)
```

## `IsLayering`

> Finitely many layers of paired rows ρ_t (distinct) and columns κ_t, with one column sign on
> layers sharing a row, rows closed under moving outwards in l, and total weight ν.

This declaration is shown in the original Lean. Structure declaration.

**Lean declaration (line 30)**

```lean
structure IsLayering where
  injective t : Injective (ρ t)
  sign_eq t u i j k m : ρ t i = ρ u j → ε' (κ t k) = ε' (κ u m)
  closed t i r : ε r = ε (ρ t i) → 0 < T.varSign (ρ t i, κ t i) * (l r - l (ρ t i)) → ∃ j, ρ t j = r
  weight_eq r : ν r = T.vacuumWeight (ε r) + ∑ t, ∑ i with ρ t i = r, (T.varSign (r, κ t i)).1
```

## `IsLayering.isKHighest_and_isHarmonic`

**Lemma**

For any parameter $P$, assuming $P$ equals $\prod_{t} \mathord{\text{det}}\left(\mathord{\text{of}}\left(i, j \mapsto X\left(\mathord{\text{T.varEquiv}}\left(\left(\rho\left(t, i\right), \kappa\left(t, j\right)\right)\right)\right)\right), \mathord{\text{ᵀ}}\right)$ (denoted by $\mathord{\text{hP}}$), $\mathord{\text{l.IsKHighest}}\left(\mathord{\text{T.oscRows}}, \nu, P\right)$ holds and $\mathord{\text{T.swap.IsHarmonic}}\left(P\right)$ holds.

$$
\begin{gathered}
\forall\, P,\; \mathord{\text{hP}} : P = \prod_{t} \mathord{\text{det}}\left(\mathord{\text{of}}\left(i, j \mapsto X\left(\mathord{\text{T.varEquiv}}\left(\left(\rho\left(t, i\right), \kappa\left(t, j\right)\right)\right)\right)\right), \mathord{\text{ᵀ}}\right), \\
\mathord{\text{l.IsKHighest}}\left(\mathord{\text{T.oscRows}}, \nu, P\right) \land \mathord{\text{T.swap.IsHarmonic}}\left(P\right)
\end{gathered}
$$

**Lean declaration (line 42)**

```lean
lemma IsLayering.isKHighest_and_isHarmonic {P} (hP : P = ∏ t, det (of fun i j ↦
  X (T.varEquiv (ρ t i, κ t j)))ᵀ) : l.IsKHighest T.oscRows ν P ∧ T.swap.IsHarmonic P
```

## `IsLayering.joint_highest_prod_det`

> If (ρ, κ) are layers as in `IsLayering` for the rows and (κ, ρ) for the columns, the product of
> the minors on (ρ_t, κ_t) is nonzero, highest of weight ν for rows and ν' for columns, and
> satisfies `IsHarmonic` both ways.

**Lemma**

For any parameter $\mathord{\text{ν'}}$, parameter of type $\mathord{\text{IsLayering}}\left(\mathord{\text{T.swap}}, l', \mathord{\text{ν'}}, \kappa, \rho\right)$ $H'$, parameter $P$, assuming $P$ equals $\prod_{t} \mathord{\text{det}}\left(\mathord{\text{of}}\left(i, j \mapsto X\left(\mathord{\text{T.varEquiv}}\left(\left(\rho\left(t, i\right), \kappa\left(t, j\right)\right)\right)\right)\right)\right)$ (denoted by $\mathord{\text{hP}}$), $\mathord{\text{T.IsJointHighest}}\left(l, l', P, \nu, \mathord{\text{ν'}}\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{ν'}},\; H' : \mathord{\text{IsLayering}}\left(\mathord{\text{T.swap}}, l', \mathord{\text{ν'}}, \kappa, \rho\right),\; P,\; \mathord{\text{hP}} : P = \prod_{t} \mathord{\text{det}}\left(\mathord{\text{of}}\left(i, j \mapsto X\left(\mathord{\text{T.varEquiv}}\left(\left(\rho\left(t, i\right), \kappa\left(t, j\right)\right)\right)\right)\right)\right), \\
\mathord{\text{T.IsJointHighest}}\left(l, l', P, \nu, \mathord{\text{ν'}}\right)
\end{gathered}
$$

**Lean declaration (line 60)**

```lean
lemma IsLayering.joint_highest_prod_det {ν'} (H' : IsLayering T.swap l' ν' κ ρ) {P} (hP : P =
  ∏ t, det (of fun i j ↦ X (T.varEquiv (ρ t i, κ t j)))) : T.IsJointHighest l l' P ν ν'
```

## `IsMatch.isLayering`

> For matching parameters λ, λ', rows and columns of the matched pairs (r, c) form layers
> (`IsLayering`) of total weight Λ, one layer for each m < |Λ_r − v_r| (v the vacuum weight) and
> each pair of signs, relabelled by the permutation s.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 72)**

```lean
lemma IsMatch.isLayering (s : Equiv.Perm _) {w} (hw : w = (fun (r, c) ↦ ite (T.IsMatchedPair l l' r
  c) (T.relWeight l r).natAbs 0) ∘ T.varEquiv.symm) : IsLayering T l l.lowestKType (fun (t :
  Fin (univ.sup w) × _) (x : {x // t.1 < w x ∧ s ((T.varEquiv.symm x).map ε ε') = t.2}) ↦
  (T.varEquiv.symm x).1) fun _ x ↦ (T.varEquiv.symm x).2 := by
  have := hm.1.isKDominant_lowestKType; simp_all [IsKDominant]
  have {r} : T.relWeight l r ≠ 0 → ∃ c, T.IsMatchedPair l l' r c ∧ T.varSign (r, c) = (T.relWeight l
    r).sign := by grind [by simpa using And.intro (hm.sign_mul_lowestKType_sub_nonneg r 1)
                              (hm.sign_mul_lowestKType_sub_nonneg r (-1))]
  constructor; rotate_right; intro r
  rw [sum_sigma', sum_of_injOn (·.1.1.1), sum_const (T.relWeight l r).sign,
    card_range (T.relWeight l r).natAbs]
  all_goals simp [*, reindex_equiv T.varEquiv, Injective, Set.InjOn, Set.MapsTo,
    Fin.exists_iff, Sigma.forall, Sigma.subtype_ext_iff]; grind [Units.ext, s.injective]
```

## `IsMatch.exists_isJointHarmonic`

> If the parameters l, l' match for T (`IsMatch`), then there is a joint harmonic polynomial Φ in
> the sense of `IsJointHarmonic`: nonzero and highest for both lowest K-types Λ and Λ'.
> 
> Known result: Theta correspondence of discrete series for real unitary dual pairs; joint
> harmonics.

**Lemma**

There exists parameter $\Phi$ such that $\mathord{\text{IsJointHarmonic}}\left(T, l, l', \Phi\right)$ holds.

$$
\exists\, \Phi,\quad \mathord{\text{IsJointHarmonic}}\left(T, l, l', \Phi\right)
$$

**Lean declaration (line 91)**

```lean
lemma IsMatch.exists_isJointHarmonic : ∃ Φ, IsJointHarmonic T l l' Φ
```

## Lean context

```lean
open Matrix MvPolynomial Finset Units Function Fischer

variable {L} [Fintype L] {I : L → Type} [∀ t, Fintype (I t)] {R C} [Fintype R] [Fintype C] {ε ε' ι}
  [Fintype ι] (T : @FockDualPair R C ε ε' ι) (l ν : HCParam ε) {l' ν'} (ρ κ : ∀ t, I t → _)

omit [Fintype R] in

attribute [local grind] pairSign IsLayering int_unit_val_eq_one_or_neg_one IsMatch HasGap
  sum_eq_zero val_mul Units.val_neg

variable {T l ν ρ κ} (H : IsLayering T l ν ρ κ) (hm : IsMatch T l l')

include H

omit [Fintype ι] in

omit [Fintype ι] in

omit H

include hm
```
