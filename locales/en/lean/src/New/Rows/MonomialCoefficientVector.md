# Mathematical notes on `MonomialCoefficientVector.lean`

Source file `src/New/Rows/MonomialCoefficientVector.lean`

Declarations identified: 5.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: general results applied to the objects of this proof.
> 
> Set-up for this proof: size bookkeeping for the data of this proof.
> 
> Part of: Each ratio of Hecke values repays one direction (see New.Rows.HeckeValueHeight).
> 
> This file: Crude exponential bounds for conjugates of cleared L-values. Integrality and size bounds
> pass through translation and projection to good types. Integral invariant vector that reads the
> coefficient of a monomial in given rows.

## `Data.Pair.norm_conj_intAlgPart_le`

> Let all c_τ = z and |n| = 2z ≥ 4 (`Data.Pair.IsFlat`). Then every conjugate under Aut ℂ of the
> normalised value `Data.Pair.intAlgPart` at the trivial twist has modulus at most exp(x^34).

**Lemma**

For any parameter $P$, parameter $D$, parameter of type $\mathord{@}\mathord{\text{Pair}}\left(P, D\right)$ $p$, parameter $n$, parameter of type $\mathord{\text{p.IsFlat}}\left(n\right)$ $H$, parameter of type $\mathbb{C} \mathbin{\text{≃+*}} \mathbb{C}$ $\sigma$, assuming $n$ is a finite type, $\left\lVert \sigma\left(\mathord{\text{intAlgPart}}\left(\mathord{\text{H.2}}, \mathord{\text{.one}}\right)\right) \right\rVert$ is less than or equal to $\mathord{\text{exp}}\left(\mathord{\text{D.x}}^{34}\right)$.

$$
\begin{gathered}
\forall\, P,\; D,\; p : \mathord{@}\mathord{\text{Pair}}\left(P, D\right),\; n,\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; H : \mathord{\text{p.IsFlat}}\left(n\right),\; \sigma : \mathbb{C} \mathbin{\text{≃+*}} \mathbb{C}, \\
\left\lVert \sigma\left(\mathord{\text{intAlgPart}}\left(\mathord{\text{H.2}}, \mathord{\text{.one}}\right)\right) \right\rVert \le \mathord{\text{exp}}\left(\mathord{\text{D.x}}^{34}\right)
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma Data.Pair.norm_conj_intAlgPart_le {P} {D} {p : @Pair P D} {n} [Fintype n] (H :
  p.IsFlat n) (σ : ℂ ≃+* ℂ) : ‖σ (intAlgPart H.2 .one)‖ ≤ exp (D.x ^ 34)
```

## `Data.iota_goodProjTranslate_apply`

**Lemma**

For any parameter $P$, parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, parameter $\mathord{\text{ϑ}}$, $s$, $z$, $g$, $\iota\left(\mathord{\text{ϑ}}, \mathord{\text{D.goodProjTranslate}}\left(s, z\right).1\right).1\left(g\right)$ equals $\sum_{t} \left(\mathord{\text{Nat.card}}\left(\mathord{\text{D.G}}\right) \cdot \mathord{\text{D.e₀.coeff}}\left(t\right)\right) \cdot \iota\left(\mathord{\text{ϑ}}, z\right).1\left(g \cdot \mathord{\text{groupLift}}\left(\mathord{\text{ϑ}}, t \cdot s\right)\right)$.

$$
\begin{gathered}
\forall\, P,\; D : \mathord{\text{Data}}\left(P\right),\; \mathord{\text{ϑ}}, s, z, g, \\
\iota\left(\mathord{\text{ϑ}}, \mathord{\text{D.goodProjTranslate}}\left(s, z\right).1\right).1\left(g\right) = \sum_{t} \left(\mathord{\text{Nat.card}}\left(\mathord{\text{D.G}}\right) \cdot \mathord{\text{D.e₀.coeff}}\left(t\right)\right) \cdot \iota\left(\mathord{\text{ϑ}}, z\right).1\left(g \cdot \mathord{\text{groupLift}}\left(\mathord{\text{ϑ}}, t \cdot s\right)\right)
\end{gathered}
$$

**Lean declaration (line 38)**

```lean
lemma Data.iota_goodProjTranslate_apply {P} {D : Data P} ϑ s z g : (ι ϑ (D.goodProjTranslate s
  z).1).1 g = ∑ t, (Nat.card D.G * D.e₀.coeff t) • (ι ϑ z).1 (g * groupLift ϑ (t * s))
```

## `Data.goodProjTranslate_mem_integralForms`

> Passage to the good part keeps integrality: for j : ℂ → ℂ_l, a twist ϑ, a in ℂ, s in 𝖦 =
> `Data.G` and z in `Data.principalForms` on Y₀, if a·ι(z) is integral at j (ι = `iotaAtLevel` ϑ),
> so is a·ι(|𝖦|e₀sz), with e₀ =
> `Data.e₀`.

**Lemma**

For any parameter $P$, parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, parameter $l$, parameter of type $\mathord{\text{PadicPlace}}\left(l\right)$ $j$, parameter $\mathord{\text{ϑ}}$, complex number $a$, parameter $z$, parameter $s$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{l.Prime}}\right)$ is available and $a \cdot \mathord{\text{iotaAtLevel}}\left(\mathord{\text{ϑ}}, z\right)$ belongs to $\mathord{\text{LevelForm.integralForms}}\left(j\right)$ (denoted by $h$), $a \cdot \mathord{\text{iotaAtLevel}}\left(\mathord{\text{ϑ}}, \mathord{\text{D.goodProjTranslate}}\left(s, z\right).1\right)$ belongs to $\mathord{\text{LevelForm.integralForms}}\left(j\right)$.

$$
\begin{gathered}
\forall\, P,\; D : \mathord{\text{Data}}\left(P\right),\; l,\; \left[\mathord{\text{Fact}}\left(\mathord{\text{l.Prime}}\right)\right],\; j : \mathord{\text{PadicPlace}}\left(l\right),\; \mathord{\text{ϑ}},\; a\in \mathbb{C},\; z,\; h : a \cdot \mathord{\text{iotaAtLevel}}\left(\mathord{\text{ϑ}}, z\right) \in \mathord{\text{LevelForm.integralForms}}\left(j\right),\; s, \\
a \cdot \mathord{\text{iotaAtLevel}}\left(\mathord{\text{ϑ}}, \mathord{\text{D.goodProjTranslate}}\left(s, z\right).1\right) \in \mathord{\text{LevelForm.integralForms}}\left(j\right)
\end{gathered}
$$

**Lean declaration (line 47)**

```lean
lemma Data.goodProjTranslate_mem_integralForms {P} {D : Data P} {l} [Fact l.Prime] (j :
  PadicPlace l) {ϑ} {a : ℂ} {z} (h : a • iotaAtLevel ϑ z ∈ LevelForm.integralForms j) s :
  a • iotaAtLevel ϑ (D.goodProjTranslate s z).1 ∈ LevelForm.integralForms j
```

## `Data.normSqAt_goodProjTranslate_le`

> For the trivial twist, σ in Aut ℂ and s in 𝖦: if all values of σι_μ(z) have squared norm at
> most e^B, then σι_μ(|𝖦|e₀sz) has squared class-sum norm at most exp(x^99 + B).

**Lemma**

For any parameter $P$, parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$, parameter of type $\mathbb{C} \mathbin{\text{≃+*}} \mathbb{C}$ $\sigma$, parameter $z$, $s$, $B$, assuming For any parameter $g$, $\mathord{\text{weylNormSq}}\left(\sigma \circ \mathord{\text{D.ι}}\left(\mathord{\text{.one}}, z\right).1\left(g\right)\right)$ is less than or equal to $\mathord{\text{exp}}\left(B\right)$ (denoted by $h$), $\mathord{\text{D.iotaAtLevel}}\left(\mathord{\text{.one}}, \mathord{\text{D.goodProjTranslate}}\left(s, z\right).1\right).\mathord{\text{normSqAt}}\left(\sigma\right)$ is less than or equal to $\mathord{\text{exp}}\left(\mathord{\text{D.x}}^{99} + B\right)$.

$$
\begin{gathered}
\forall\, P,\; D : \mathord{\text{Data}}\left(P\right),\; \sigma : \mathbb{C} \mathbin{\text{≃+*}} \mathbb{C},\; z, s, B,\; h : \forall\, g,\quad \mathord{\text{weylNormSq}}\left(\sigma \circ \mathord{\text{D.ι}}\left(\mathord{\text{.one}}, z\right).1\left(g\right)\right) \le \mathord{\text{exp}}\left(B\right), \\
\mathord{\text{D.iotaAtLevel}}\left(\mathord{\text{.one}}, \mathord{\text{D.goodProjTranslate}}\left(s, z\right).1\right).\mathord{\text{normSqAt}}\left(\sigma\right) \le \mathord{\text{exp}}\left(\mathord{\text{D.x}}^{99} + B\right)
\end{gathered}
$$

**Lean declaration (line 58)**

```lean
lemma Data.normSqAt_goodProjTranslate_le {P} {D : Data P} {σ : ℂ ≃+* ℂ} {z s B} (h : ∀ g,
  weylNormSq (σ ∘ (D.ι .one z).1 g)
  ≤ exp B) : (D.iotaAtLevel .one (D.goodProjTranslate s z).1).normSqAt σ ≤ exp (D.x ^ 99 + B)
```

## `exists_int_vector_harmonicPoly_eq`

> For a monomial α in rows e of degree dg_τ at each τ, some integral vector has Fock
> polynomial (∏_τ dg_τ!/α!) times that monomial and is fixed, over any characteristic 0 field,
> by all g whose columns e are those of 1.

This declaration is shown in the original Lean. Unsupported symbol ↪.

**Lean declaration (line 80)**

```lean
lemma exists_int_vector_harmonicPoly_eq {P} {D : Data P} {n} [Fintype n] (X :
  LValueData D.E n) {r} (e : Fin r ↪ n) {α : _ →₀ ℕ} (hα : ∀ τ, ∑ i, α (τ, i, ()) = X.jetDeg τ) :
  ∃ v : _ → ℤ, X.auxPair.harmonicPoly (star ((↑) ∘ v)) = ((∏ τ, (X.jetDeg τ)!) / α.prod fun _ k ↦
  (k ! : ℂ)) • renameRowsCols e id (monomial α 1) ∧ ∀ {R} [Field R] [CharZero R]
  {g : _ → GL n R} {w}, w = (↑) ∘ v → (∀ i a b, (g i).1 b (e a) = ite (b = e a) 1 0) →
  weylRep _ X.auxPair.detExp g *ᵥ w = w := ⟨fun k ↦ (nablaBasis ℤ _ _ k).coeff ?δ,
  rename_injective _ (by simp) ((X.toPoly_eq_rename_harmonicPoly _).symm.trans ((range_toPoly.ge
  (by simp [aeval_monomial, X.one_lt_card, mixedWeight, ← hα, ← Finsupp.prod_finsetSum_index,
  prod_prod_type, ← Finset.prod_pow_eq_pow_sum]; intros; ring)).elim fun ξ m ↦ .trans (congrArg _
  (funext (by simpa [m, field, ← map_nablaBasis (algebraMap ℤ ℂ), X.hookNumber_eq_prod_factorial,
  Finset.prod_eq_zero_iff] using fockPairing_toPoly_nablaBasis ξ))) m)), fun {R _ _ g w} k h ↦ by
  simpa [k, funext_iff, ↓← sum_schur_smul_nablaBasis, weylRep, coeff_sum, mulVec_eq_sum,
    ← map_nablaBasis (algebraMap ℤ R)]
    using congr(fockPairing R $(show IsFixedPt (rowSubst (g · |>.1.transpose)) (monomial ?δ 1) by
    simp [IsFixedPt, rowSubst, h, monomial_eq]) ∘ nablaBasis R _ _)⟩
```

## Lean context

```lean
open Nat Fint Fintype Function PolyRep Ideal LValueData Matrix MvPolynomial AuxPair LevelPlaces Real

attribute [-simp] map_nablaBasis

attribute [local simp↓] Finsupp.prod_mapDomain_index_inj Injective.eq_1 coeff_map rename_monomial
  fockPairing_monomial fockPairing_rowSubst diagramWeight mem_nabla mul_pow pow_add borelMul
```
