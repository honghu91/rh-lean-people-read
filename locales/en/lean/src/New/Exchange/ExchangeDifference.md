# Mathematical notes on `ExchangeDifference.lean`

Source file `src/New/Exchange/ExchangeDifference.lean`

Declarations identified: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Exchange theorem for theta integrals of complementary rank (see
> New.Exchange.ExchangeTheorem).
> 
> This file: Difference of both theta integrals is an equivariant functional of one partner datum.

## `thetaSmall`

> The theta integral over [U(V)], characters νυ^⌊rk W/2⌋ and υ^{rk V}, of the datum with real
> part v and y ↦ Ψ(yᵀ), read through conjugation at the places conjugate to 𝔠.S;
> υ = `WeilData.upsilonU1`.

**Abbreviation**

Given parameter $v$, parameter of type $\mathord{\text{\_}} \to \mathbb{C}$ $\Psi$, define $\mathord{\text{thetaSmall}}\left(v, \Psi\right)$ as $\mathord{\text{thetaIntegral}}\left(W, V, \mathord{\text{rankTwist}}\left(\mathord{\text{𝔠.ν}}, n\right), \mathord{\text{upsilonU1}}^{\mathord{\text{card}}\left(a\right)}, \left(\mathord{\text{localDatum}}\left(W, V, v, \left(\Psi\left(\mathord{\cdot}, \mathord{\text{ᵀ}}\right)\right), \mathord{\text{𝔠.readsAt.star}}\right)\right)\right)$.

$$
\mathord{\text{thetaSmall}}\left(v, \Psi\right) = \mathord{\text{thetaIntegral}}\left(W, V, \mathord{\text{rankTwist}}\left(\mathord{\text{𝔠.ν}}, n\right), \mathord{\text{upsilonU1}}^{\mathord{\text{card}}\left(a\right)}, \left(\mathord{\text{localDatum}}\left(W, V, v, \left(\Psi\left(\mathord{\cdot}, \mathord{\text{ᵀ}}\right)\right), \mathord{\text{𝔠.readsAt.star}}\right)\right)\right)
$$

**Lean declaration (line 17)**

```lean
noncomputable abbrev thetaSmall v (Ψ : _ → ℂ) :=
  thetaIntegral W V (rankTwist 𝔠.ν n) (upsilonU1 ^ card a) (localDatum W V v (Ψ ·ᵀ) 𝔠.readsAt.star)
```

## `exists_isEquivariantLift`

> For W of even rank, rapid v, v′ and c ∈ ℂ, there are a space M of data and a linear 𝒟
> satisfying `IsEquivariantLift` such that for integral partners Φ, Ψ with Ψ locally constant, Ψ
> ∈ M and 𝒟Ψ = `thetaLarge` Φ − c·`thetaSmall` Ψ.

**Lemma**

For any parameter $\sigma$, parameter $v$, $v'$, parameter of type $\mathord{\text{IsRapidDatum}}\left(v\right)$ $\mathord{\text{hv}}$, parameter of type $\mathord{\text{IsRapidDatum}}\left(v'\right)$ $\mathord{\text{hv'}}$, complex number $c$, assuming $2$ divides $\mathord{\text{card}}\left(n\right)$ (denoted by $\mathord{\text{hn}}$), There exists parameter $M$, $\mathord{\text{𝒟}}$ such that $\mathord{\text{IsEquivariantLift}}\left(\mathord{\text{𝔠}}, W, \mathord{\text{localChar}}\left(\mathord{\text{\_}}, \mathord{\text{υ}}^{\mathord{\text{card}}\left(b\right)}, \mathord{\text{card}}\left(b\right)\right)^{-1}, M, \mathord{\text{𝒟}}\right)$ holds and (For any parameter $\Phi$, $\Psi$, if $\mathord{\text{IsLocallyConstant}}\left(\Psi\right)$ holds and $\mathord{\text{IsPartner}}\left(O, \sigma, \mathord{\text{𝔠.χ}}, \Phi, \Psi\right)$ holds, then $\Psi$ belongs to $M$ and $\mathord{\text{𝒟}}\left(\Psi\right)$ equals $\mathord{\text{thetaLarge}}\left(W, V, \mathord{\text{𝔠}}, v, \Phi\right) - c \cdot \mathord{\text{thetaSmall}}\left(W, V', \mathord{\text{𝔠}}, v', \Psi\right)$).

$$
\begin{gathered}
\forall\, \sigma,\; \mathord{\text{hn}} : 2 \mid \mathord{\text{card}}\left(n\right),\; v, v',\; \mathord{\text{hv}} : \mathord{\text{IsRapidDatum}}\left(v\right),\; \mathord{\text{hv'}} : \mathord{\text{IsRapidDatum}}\left(v'\right),\; c\in \mathbb{C}, \\
\exists\, M, \mathord{\text{𝒟}},\quad \mathord{\text{IsEquivariantLift}}\left(\mathord{\text{𝔠}}, W, \mathord{\text{localChar}}\left(\mathord{\text{\_}}, \mathord{\text{υ}}^{\mathord{\text{card}}\left(b\right)}, \mathord{\text{card}}\left(b\right)\right)^{-1}, M, \mathord{\text{𝒟}}\right) \land \left(\forall\, \Phi, \Psi,\quad \mathord{\text{IsLocallyConstant}}\left(\Psi\right) \Longrightarrow \mathord{\text{IsPartner}}\left(O, \sigma, \mathord{\text{𝔠.χ}}, \Phi, \Psi\right) \Longrightarrow \Psi \in M \land \mathord{\text{𝒟}}\left(\Psi\right) = \mathord{\text{thetaLarge}}\left(W, V, \mathord{\text{𝔠}}, v, \Phi\right) - c \cdot \mathord{\text{thetaSmall}}\left(W, V', \mathord{\text{𝔠}}, v', \Psi\right)\right)
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
lemma exists_isEquivariantLift σ (hn : 2 ∣ card n) {v v'} (hv : IsRapidDatum v) (hv' :
  IsRapidDatum v') (c : ℂ) : ∃ M 𝒟, IsEquivariantLift
  𝔠 W (localChar _ (υ ^ card b) (card b))⁻¹ M 𝒟 ∧ ∀ {Φ Ψ}, IsLocallyConstant Ψ →
  IsPartner O σ 𝔠.χ Φ Ψ → Ψ ∈ M ∧ 𝒟 Ψ = thetaLarge W V 𝔠 v Φ - c • thetaSmall W V' 𝔠 v' Ψ
```

## Lean context

```lean
open RingHom Matrix Pi WeilData SemilocalField Fintype SplitTameChar GeneralLinearGroup

variable {E} [Field E] [CMType E] [WeilData E] {n a b} [Fintype n] [Fintype a] [Fintype b]
  {s t t' μ} (W : Space E n s) (V : Space E a t) (V' : Space E b t') (𝔠 : SplitTameChar E μ)

attribute [local simp] atPlaces_star atPlaces_of_mem_trivialOn nu_det_of_mem_Kf
  MulChar.inv_apply_eq_inv'
```
