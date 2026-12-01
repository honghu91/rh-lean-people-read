# Mathematical notes on `CostOfSquares.lean`

Source file `src/New/Exchange/CostOfSquares.lean`

Declarations identified: 7.
Declarations shown in the original Lean: 4.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: general results applied to the objects of this proof.
> 
> This file: Cost in squares bookkeeping; exchange constants on the data cost one square.

## `CostsSquares`

> c costs n squares: for each family θ of fit twists (`Data.IsFitFamily`), the family
> |c(θ_ι)/c(1)|⁻² has height (`HeightLe`) at most 2n t x^999.

This declaration is shown in the original Lean. Unsupported term ).

**Lean declaration (line 17)**

```lean
def CostsSquares := ∀ θ, D.IsFitFamily θ → HeightLe (n * (2 * D.t * D.x ^ 999)) fun ι ↦
  (‖c (θ ι) / c 1‖ ^ 2 :)⁻¹
```

## `CostsSquares.mul`

> Costs add in products: if the functions c, c′ on twists cost n and n′ squares in the sense
> of `Data.CostsSquares`, and n + n′ ≤ N, then the pointwise product c·c′ costs N squares.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 22)**

```lean
lemma CostsSquares.mul (h : D.CostsSquares n c) (h' : D.CostsSquares n' c') (e : n + n' ≤ N) :
  D.CostsSquares N (c * c')
  | θ, o => ((h θ o).mul (h' θ o)).mono (by grw [← e]; grind) (by simp [field])
```

## `card_𝔪`

> The residue ring of `Data.𝔪` = M^e·Q attached to ϑ has order (∏ N w)^e · ∏_{w ∈ Q} N w, the
> first product running over the chosen places w above g.

**Lemma**

For any parameter $e$, $\mathord{\text{ϑ}}$, $\mathord{\text{card}}\left(\mathord{\text{D.𝔪}}\left(\mathord{\text{ϑ}}, e\right).\mathord{\text{ResRing}}\right)$ equals $\left(\prod_{i} \mathord{\text{D.chosen}}\left(i\right).q\right)^{e} \cdot \mathord{\text{ϑ.levelNorm}}$.

$$
\begin{gathered}
\forall\, e, \mathord{\text{ϑ}}, \\
\mathord{\text{card}}\left(\mathord{\text{D.𝔪}}\left(\mathord{\text{ϑ}}, e\right).\mathord{\text{ResRing}}\right) = \left(\prod_{i} \mathord{\text{D.chosen}}\left(i\right).q\right)^{e} \cdot \mathord{\text{ϑ.levelNorm}}
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
lemma card_𝔪 e ϑ : card (D.𝔪 ϑ e).ResRing = (∏ i, (D.chosen i).q) ^ e * ϑ.levelNorm
```

## `CostsSquares.of_norm_sq_eq_mul_card_zpow`

> If |c(ϑ)|² = C·|O_E/𝔪_ϑ|^k for all ϑ, with C real and k an integer independent of ϑ, and 𝔪_ϑ
> = M^e Q(ϑ) the modulus `Data.𝔪`, then c costs 0 squares (`Data.CostsSquares`).

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 33)**

```lean
lemma CostsSquares.of_norm_sq_eq_mul_card_zpow e C (k : ℤ) (h : ∀ ϑ, ‖c ϑ‖ ^ 2 =
  C * card (D.𝔪 ϑ e).ResRing ^ k) : D.CostsSquares 0 c
  | _, o => o.heightLe_of_eq_zpow_mul (@.prod _ ∅ id 1 nofun) (by simp) fun _ _ ↦
    ⟨-k, by simp_all [div_pow, card_𝔪, mul_zpow, field, twist_one_spec]⟩
```

## `CostsSquares.one`

**Lemma**

$\mathord{\text{D.CostsSquares}}\left(0, 1\right)$ holds.

$$
\mathord{\text{D.CostsSquares}}\left(0, 1\right)
$$

**Lean declaration (line 38)**

```lean
lemma CostsSquares.one : D.CostsSquares 0 1
```

## `isPrimitiveMulChar_of_isTameFor`

> If ν is tame for the squarefree modulus 𝔪 (exponent e = 1) with character χ, then χ is
> primitive: for each a ≠ 0 in O_E/𝔪 some χ(1 + ca) is neither 0 nor 1.

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 42)**

```lean
lemma isPrimitiveMulChar_of_isTameFor {ϑ ν γ χ} : IsTameFor (D.𝔪 ϑ 1) ν γ χ → IsPrimitiveMulChar χ
  | ⟨_, ψ, _, hψ, H⟩, a,
    n => have := matrix_ext_modulusResidue (x := !![a]) (y := 0) (D.levelPlaces ϑ).apart.1
    have ⟨w, m, _⟩ : ∃ w m, modulusResidue _ m a ≠ 0 := by by_contra!; simp_all [← Matrix.ext_iff]
    (ne_one_iff.1 ((hψ w).2 m)).elim fun x _ ↦
      (algebraMap_ResField_surjective w ((x - 1) / modulusResidue _ m a)).elim fun b (_ :
      modulusResidue _ m b = _) ↦ ⟨Modulus.reduction _ ⟨_, idem_mem_Ô {w}⟩ * ↑b, by
      simp_all [finprod_eq_single _ (Subtype.mk w m), apply_eq_zero_iff, charOfTamePart_apply]⟩
```

## `exists_isTameFor_costsSquares_one`

> Let (ν, z) be a pair ramified exactly at the chosen places, e ≥ 1, 1 ≤ n ≤ m. Each (νϑⁿ)⁻¹
> is tame for the modulus 𝔪 = M^e Q(ϑ) (`Data.𝔪`), and every c with |c(ϑ)|² = C·Π(z) (`lValueProd`)
> costs one square (`Data.CostsSquares`).

**Lemma**

For any parameter of type $\mathord{\text{D.Pair}}$ $p$, parameter of type $\mathord{\text{p.IsRamified}}$ $r$, parameter $e$, parameter of type $\mathord{\text{D.LiftIndex}}$ $n$, assuming $e$ is nonzero, $\left(\forall\, \mathord{\text{ϑ}} : \mathord{\text{D.MFoldTwist}},\quad \mathord{\text{IsTameFor}}\left(\mathord{\text{D.𝔪}}\left(\mathord{\text{ϑ}}, e\right), \left(\mathord{\text{p.ν}} \cdot \mathord{\text{ϑ.toAutChar}}^{\mathord{\text{n.1}}}\right)^{-1}, \left(\mathord{\text{p.c}}\left(\mathord{\cdot}\right)\right), \mathord{\text{charOfTamePart}}\left(\mathord{\text{\_}}, \mathord{\text{p.ψ}} \cdot \mathord{\text{ϑ.ψ}}^{\mathord{\text{n.1}}}\right)^{-1}\right)\right)$ holds and (For any parameter $c$, $C$, if (For any parameter of type $\mathord{\text{D.MFoldTwist}}$ $\mathord{\text{ϑ}}$, $\left\lVert c\left(\mathord{\text{ϑ}}\right) \right\rVert^{2}$ equals $C \cdot \mathord{\text{lValueProd}}\left(\mathord{\text{D.𝔪}}\left(\mathord{\text{ϑ}}, e\right).\mathord{\text{places}}, \left(\mathord{\text{p.ν}} \cdot \mathord{\text{ϑ.toAutChar}}^{\mathord{\text{n.1}}}\right)^{-1}, \mathord{\text{p.z}}\right)$), then $\mathord{\text{D.CostsSquares}}\left(1, c\right)$ holds).

$$
\begin{gathered}
\forall\, p : \mathord{\text{D.Pair}},\; r : \mathord{\text{p.IsRamified}},\; e,\; \left[e\ne 0\right],\; n : \mathord{\text{D.LiftIndex}}, \\
\left(\forall\, \mathord{\text{ϑ}} : \mathord{\text{D.MFoldTwist}},\quad \mathord{\text{IsTameFor}}\left(\mathord{\text{D.𝔪}}\left(\mathord{\text{ϑ}}, e\right), \left(\mathord{\text{p.ν}} \cdot \mathord{\text{ϑ.toAutChar}}^{\mathord{\text{n.1}}}\right)^{-1}, \left(\mathord{\text{p.c}}\left(\mathord{\cdot}\right)\right), \mathord{\text{charOfTamePart}}\left(\mathord{\text{\_}}, \mathord{\text{p.ψ}} \cdot \mathord{\text{ϑ.ψ}}^{\mathord{\text{n.1}}}\right)^{-1}\right)\right) \land \left(\forall\, c, C,\quad \left(\forall\, \mathord{\text{ϑ}} : \mathord{\text{D.MFoldTwist}},\quad \left\lVert c\left(\mathord{\text{ϑ}}\right) \right\rVert^{2} = C \cdot \mathord{\text{lValueProd}}\left(\mathord{\text{D.𝔪}}\left(\mathord{\text{ϑ}}, e\right).\mathord{\text{places}}, \left(\mathord{\text{p.ν}} \cdot \mathord{\text{ϑ.toAutChar}}^{\mathord{\text{n.1}}}\right)^{-1}, \mathord{\text{p.z}}\right)\right) \Longrightarrow \mathord{\text{D.CostsSquares}}\left(1, c\right)\right)
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
lemma exists_isTameFor_costsSquares_one (p : D.Pair) (r : p.IsRamified) e [NeZero e] (n :
  D.LiftIndex) : (∀ ϑ : D.MFoldTwist, IsTameFor (D.𝔪 ϑ e)
  (p.ν * ϑ.toAutChar ^ n.1)⁻¹ (p.c ·) (charOfTamePart _ (p.ψ * ϑ.ψ ^ n.1))⁻¹) ∧ ∀ {c C}, (∀ ϑ :
  D.MFoldTwist, ‖c ϑ‖ ^ 2 = C * lValueProd (D.𝔪 ϑ e).places (p.ν * ϑ.toAutChar ^ n.1)⁻¹ p.z) →
  D.CostsSquares 1 c
```

## Lean context

```lean
namespace Data

open Finset Fintype Modulus MulChar

variable {P} {D : Data P} {n n' N : ℕ} {c c' : D.MFoldTwist → ℂ}

variable (D n c) in
```
