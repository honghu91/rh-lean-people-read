# Mathematical notes on `NonnegativeVanishing.lean`

Source file `src/New/Exchange/NonnegativeVanishing.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Exchange theorem for theta integrals of complementary rank (see
> New.Exchange.ExchangeTheorem).
> 
> This file: Theta integral coefficient vanishes at forms not negative definite, by circle weights.

## `centreCoeff_eq_zero_of_not_negative`

> Let X split over Z along b lines, Y have a positive sign and b more negative signs than Z,
> and weights of ν be below the number of positive signs of Z. For integrable terms, the theta
> integral with characters νυ^b has coefficient 0 at invertible T with ȷ⁻¹T not totally
> negative.

**Lemma**

For any parameter $E$, parameter $a$, $b$, $m$, $n$, parameter $r$, $\nu$, parameter of type $\mathord{\text{Space}}\left(E, m, r\right)$ $X$, parameter $s$, parameter of type $\mathord{\text{Space}}\left(E, n, s\right)$ $Y$, parameter $t$, parameter of type $\mathord{\text{Space}}\left(E, a, t\right)$ $Z$, parameter of type $\mathord{\text{X.Splitting}}\left(Z, b\right)$ $D$, parameter $\mu$, $\psi$, $\delta$, $f$, $g$, $T$, parameter $i$, parameter of type $\mathord{\text{IsUnit}}\left(T\right)$ $\mathord{\text{h₀}}$, parameter of type $\mathord{\text{D.HasIntegrableTerms}}\left(Y, \delta, \delta, f, g\right)$ $\mathord{\text{hi}}$, assuming $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available and an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available and $a$ is a finite type and $b$ is a finite type and $m$ is a finite type and $n$ is a finite type and an instance of $\mathord{\text{AutChar.HasWeight}}\left(\nu, \mu, \psi\right)$ is available and For any parameter $\tau$, $\mu\left(\tau\right)$ is less than $\mathord{\text{negCount}}\left(-t\right)$ (denoted by $\mathord{\text{hγ}}$) and $s\left(i\right)$ equals $1$ (denoted by $\mathord{\text{ht'}}$) and $\mathord{\text{card}}\left(b\right) + \mathord{\text{negCount}}\left(t\right)$ equals $\mathord{\text{negCount}}\left(s\right)$ (denoted by $\mathord{\text{ht}}$) and $\delta$ equals $\nu \cdot \mathord{\text{H.upsilonU1}}^{\mathord{\text{card}}\left(b\right)}$ (denoted by $d$) and it is not the case that $\mathord{\text{RepresentedBy}}\left(-1, \mathord{\text{T.map}}\left(\mathord{\text{toAdele}}\right)\right)$ holds (denoted by $\mathord{\text{hR}}$), $\mathord{\text{D.centreCoeff}}\left(\mathord{\text{H.j}} \cdot T, \mathord{\text{thetaIntegral}}\left(X, Y, \delta, \delta, f\right), g\right)$ equals $0$.

$$
\begin{gathered}
\forall\, E,\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; \left[H : \mathord{\text{WeilData}}\left(E\right)\right],\; a, b, m, n,\; \left[\mathord{\text{Fintype}}\left(a\right)\right],\; \left[\mathord{\text{Fintype}}\left(b\right)\right],\; \left[\mathord{\text{Fintype}}\left(m\right)\right],\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; r, \nu,\; X : \mathord{\text{Space}}\left(E, m, r\right),\; s,\; Y : \mathord{\text{Space}}\left(E, n, s\right),\; t,\; Z : \mathord{\text{Space}}\left(E, a, t\right),\; D : \mathord{\text{X.Splitting}}\left(Z, b\right),\; \mu, \psi, \delta, f, g, T,\; \left[\mathord{\text{AutChar.HasWeight}}\left(\nu, \mu, \psi\right)\right],\; i,\; \mathord{\text{hγ}} : \forall\, \tau,\quad \mu\left(\tau\right) < \mathord{\text{negCount}}\left(-t\right),\; \mathord{\text{ht'}} : s\left(i\right) = 1,\; \mathord{\text{ht}} : \mathord{\text{card}}\left(b\right) + \mathord{\text{negCount}}\left(t\right) = \mathord{\text{negCount}}\left(s\right),\; d : \delta = \nu \cdot \mathord{\text{H.upsilonU1}}^{\mathord{\text{card}}\left(b\right)},\; \mathord{\text{h₀}} : \mathord{\text{IsUnit}}\left(T\right),\; \mathord{\text{hR}} : \neg \mathord{\text{RepresentedBy}}\left(-1, \mathord{\text{T.map}}\left(\mathord{\text{toAdele}}\right)\right),\; \mathord{\text{hi}} : \mathord{\text{D.HasIntegrableTerms}}\left(Y, \delta, \delta, f, g\right), \\
\mathord{\text{D.centreCoeff}}\left(\mathord{\text{H.j}} \cdot T, \mathord{\text{thetaIntegral}}\left(X, Y, \delta, \delta, f\right), g\right) = 0
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma centreCoeff_eq_zero_of_not_negative {E} [Field E] [CMType E] [H : WeilData E] {a b m n}
  [Fintype a] [Fintype b] [Fintype m] [Fintype n] {r ν} {X : Space E m r} {s} {Y : Space E n s} {t}
  {Z : Space E a t} {D : X.Splitting Z b} {μ ψ δ f g T} [AutChar.HasWeight ν μ ψ] i (hγ : ∀ τ,
  μ τ < negCount (-t)) (ht' : s i = 1) (ht : card b + negCount t = negCount s) (d : δ =
  ν * H.upsilonU1 ^ card b) (h₀ : IsUnit T) (hR : ¬RepresentedBy (-1) (T.map toAdele)) (hi :
  D.HasIntegrableTerms Y δ δ f g) : D.centreCoeff (H.j • T) (thetaIntegral X Y δ δ f) g = 0
```

## Lean context

```lean
attribute [-simp] map_zero map_neg

open Matrix MatMul MeasureTheory Measure Space Pointwise Pi Fintype MulAction ComplexConjugate
  ComplexOrder MatrixOrder Heisenberg.IsVacuum Finset CStarAlgebra Kronecker

attribute [local simp] neg_eq_iff_eq_neg vecMulVec_mulVec card_subtype_le vecMulVec_apply
  blockDiagonal pairSign sum_prod_type mul_vecMulVec vecMulVec_mul neg_mulVec commute_iff_eq
  star_mulVec rep_apply_apply mulVec Matrix.single_apply negCount RCLike.mul_conj mul_assoc add_mul
  ite_and vecMul mem_blockDiagAlg_iff_commute pairHomInf pairHom holCoord_eq

attribute [local simp ←] dotProduct_mulVec replicateCol_mulVec
```
