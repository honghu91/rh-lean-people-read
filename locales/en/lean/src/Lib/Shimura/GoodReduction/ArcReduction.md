# Mathematical notes on `ArcReduction.lean`

Source file `src/Lib/Shimura/GoodReduction/ArcReduction.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> Known result: Good reduction of unitary PEL abelian varieties, in analytic form (no toric
> degeneration). Here a torus with polarisation prime to p is assumed to have arbitrarily expanding
> non-unit multipliers dividing a power of p, prime to their conjugates, whose conjugates have unit
> determinant on the Lie algebra. Then the sup of a valuation of theta values at torsion points is
> multiplicative. Source: K.-W. Lan, Elevators for degenerations of PEL structures, Math. Res. Lett.
> 18 (2011); R. Kottwitz, Points on some Shimura varieties over finite fields, J. Amer. Math. Soc. 5
> (1992), §5 (division algebra case); for the CM case B. Conrad, Semistable reduction for abelian
> varieties (notes), Prop. 6.3, after Serre and Tate, Ann. of Math. 88 (1968).
> 
> This file: Theta tori over good places have multiplicative sup norm; degree and level are units.

## `ThetaTorus.hasGoodReduction_and_val_card_eq_one`

> Good reduction of a theta torus x: if Φ_{v₀} maps O_E into the valuation ring of v, over a
> prime good for D, then the v-adic sup norm on torsion points is multiplicative
> (`HasGoodReduction`), and r and |T| are v-units.
> 
> Known result: Good reduction of unitary PEL abelian varieties, in analytic form (no toric
> degeneration).

**Lemma**

For any parameter $E$, parameter $V$, parameter $D$, $g$, $\mathord{\text{ℓ}}$, parameter of type $\mathord{\text{ThetaTorus}}\left(D, g, \mathord{\text{ℓ}}, V\right)$ $x$, parameter $v$, parameter of type $\mathord{\text{𝓞}}\left(E\right) \mathbin{\text{→+*}} \mathord{\text{v.valuationSubring}}$ $\rho$, parameter of type $\mathord{\text{D.IsGoodAt}}\left(\mathord{\text{comap}}\left(\rho, \mathord{\text{maximalIdeal}}\left(\mathord{\text{\_}}\right)\right)\right)$ $\mathord{\text{hw}}$, assuming $E$ is a field and an instance of $\mathord{\text{CMBase}}\left(E\right)$ is available and an instance of $\mathord{\text{FinComplexSpace}}\left(V\right)$ is available and For any parameter $c$, $\rho\left(c\right)$ equals $\Phi\left(\mathord{\text{v₀}}, \mathord{\text{c.val}}\right)$ (denoted by $B$), $\mathord{\text{HasGoodReduction}}\left(\mathord{\text{x.B}}, \mathord{\text{x.multiplier}}, v, \mathord{\text{D.r}}\right)$ holds and $v\left(\mathord{\text{Nat.card}}\left(\mathord{\text{D.T}}\right)\right)$ equals $1$.

$$
\begin{gathered}
\forall\, E,\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMBase}}\left(E\right)\right],\; V,\; \left[\mathord{\text{FinComplexSpace}}\left(V\right)\right],\; D, g, \mathord{\text{ℓ}},\; x : \mathord{\text{ThetaTorus}}\left(D, g, \mathord{\text{ℓ}}, V\right),\; v,\; \rho : \mathord{\text{𝓞}}\left(E\right) \mathbin{\text{→+*}} \mathord{\text{v.valuationSubring}},\; B : \forall\, c,\quad \rho\left(c\right) = \Phi\left(\mathord{\text{v₀}}, \mathord{\text{c.val}}\right),\; \mathord{\text{hw}} : \mathord{\text{D.IsGoodAt}}\left(\mathord{\text{comap}}\left(\rho, \mathord{\text{maximalIdeal}}\left(\mathord{\text{\_}}\right)\right)\right), \\
\mathord{\text{HasGoodReduction}}\left(\mathord{\text{x.B}}, \mathord{\text{x.multiplier}}, v, \mathord{\text{D.r}}\right) \land v\left(\mathord{\text{Nat.card}}\left(\mathord{\text{D.T}}\right)\right) = 1
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma ThetaTorus.hasGoodReduction_and_val_card_eq_one {E} [Field E] [CMBase E] {V}
  [FinComplexSpace V] {D g ℓ} (x : ThetaTorus D g ℓ V)
  {v} {ρ : 𝓞 E →+* v.valuationSubring} (B : ∀ c, ρ c = Φ v₀ c.val) (hw : D.IsGoodAt
  (comap ρ (maximalIdeal _))) : HasGoodReduction x.B x.multiplier v D.r ∧ v (Nat.card D.T) = 1
```

## Lean context

```lean
open NumberField IsLocalRing Valuation LinearMap Ideal IsPrime valuationSubring PeriodMap
```
