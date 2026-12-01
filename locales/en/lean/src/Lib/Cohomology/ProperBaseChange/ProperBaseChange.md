# Mathematical notes on `ProperBaseChange.lean`

Source file `src/Lib/Cohomology/ProperBaseChange/ProperBaseChange.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> Known result: Proper base change and invariance under extension of algebraically closed fields.
> Here the coefficients are constant F_ℓ, the base is an absolutely integrally closed valuation ring,
> and properness of a functor is expressed by valuative lifting. The proof reduces to spaces of places
> of a field, then uses Zorn's lemma on subrings with a Mayer–Vietoris splitting and Kummer theory.
> Source: Artin, SGA 4 Exp. XII 5.1, 5.4, 5.5 (1973); Stacks Project Tag 095S; reduction to spaces of
> places as in Scholze, Étale cohomology of diamonds (2017), Thm 19.2 and Lemma 19.4, after Huber,
> Math. Ann. 295 (1993).
> 
> This file: Proper base change: closed fibre over an absolutely integrally closed valuation ring, F_l
> coefficients.

## `IsProperOver.proper_base_change`

> Proper base change: for a functor Y proper over an absolutely integrally closed valuation
> ring A and ℓ a prime invertible in A, restriction from Y to its closed fibre is bijective on
> all cohomology groups with coefficients ℤ/ℓ.
> 
> Known result: Proper base change; invariance under extension of algebraically closed fields.

**Lemma**

For any parameter $\mathord{\text{ℓ}}$, parameter $Y$, $A$, parameter $s$, parameter of type $\mathord{@}\mathord{\text{IsProperOver}}\left(Y, \left\langle A \right\rangle, s\right)$ $h$, parameter of type $\mathord{\text{IsUnit}}\left(\left(\mathord{\text{ℓ}} : A\right)\right)$ $u$, assuming an instance of $\mathord{\text{ThePrime}}\left(\mathord{\text{ℓ}}\right)$ is available and $A$ is a commutative ring and an instance of $\mathord{\text{IsAICLocal}}\left(A\right)$ is available and an instance of $\mathord{\text{PreValuationRing}}\left(A\right)$ is available, $\mathord{\text{Components}}\left(\left\langle \mathord{\text{ZMod}}\left(\mathord{\text{ℓ}}\right) \right\rangle, \mathord{\text{zeroPoints}}\left(s, \mathord{\text{maximalIdeal}}\left(A\right)\right).\iota\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{ℓ}},\; \left[\mathord{\text{ThePrime}}\left(\mathord{\text{ℓ}}\right)\right],\; Y, A,\; \left[\mathord{\text{CommRing}}\left(A\right)\right],\; \left[\mathord{\text{IsAICLocal}}\left(A\right)\right],\; \left[\mathord{\text{PreValuationRing}}\left(A\right)\right],\; s,\; h : \mathord{@}\mathord{\text{IsProperOver}}\left(Y, \left\langle A \right\rangle, s\right),\; u : \mathord{\text{IsUnit}}\left(\left(\mathord{\text{ℓ}} : A\right)\right), \\
\mathord{\text{Components}}\left(\left\langle \mathord{\text{ZMod}}\left(\mathord{\text{ℓ}}\right) \right\rangle, \mathord{\text{zeroPoints}}\left(s, \mathord{\text{maximalIdeal}}\left(A\right)\right).\iota\right)
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
lemma IsProperOver.proper_base_change {ℓ} [ThePrime ℓ] {Y A} [CommRing A] [IsAICLocal A]
  [PreValuationRing A] {s} (h : @IsProperOver Y ⟨A⟩ s) (u : IsUnit (ℓ : A)) :
  Components ⟨ZMod ℓ⟩ (zeroPoints s (maximalIdeal A)).ι
```

## Lean context

```lean
open CategoryTheory CommRingCat Subfunctor IsLocalRing Ideal Quotient ResiduePlace aicSubrings
  Filter Comparison ULift Functor Subring RingHom
```
