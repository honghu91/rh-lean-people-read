# Mathematical notes on `PartnersMatch.lean`

Source file `src/New/Exchange/PartnersMatch.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> Part of: Exchange theorem for theta integrals of complementary rank (see
> New.Exchange.ExchangeTheorem).
> 
> This file: Locally constant partner data are matched pairs.

## `IsPartner.mem_matchingPairs`

> For tame χ, partners Φ, Ψ (`IsPartner`) with Ψ locally constant form a pair in
> `matchingPairs`.

**Lemma**

For any parameter $a$, $b$, $n$, parameter $F$, parameter $\chi$, $e$, $\Phi$, $\Psi$, parameter of type $\mathord{\text{TameLocalChar}}\left(\chi\right)$ $\mathord{\text{hχ}}$, parameter of type $\mathord{@}\mathord{\text{IsPartner}}\left(F, a, b, n, \mathord{\text{\_}}, \mathord{\text{\_}}, O, e, \chi, \Phi, \Psi\right)$ $h$, parameter of type $\mathord{\text{IsLocallyConstant}}\left(\Psi\right)$ $\mathord{\text{hΨ}}$, assuming $a$ is a finite type and $b$ is a finite type and $n$ is a finite type and an instance of $\mathord{\text{SemilocalField}}\left(F\right)$ is available, $\left(\Phi, \Psi\right)$ belongs to $\mathord{\text{matchingPairs}}\left(\chi, e\right)$.

$$
\begin{gathered}
\forall\, a, b, n,\; \left[\mathord{\text{Fintype}}\left(a\right)\right],\; \left[\mathord{\text{Fintype}}\left(b\right)\right],\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; F,\; \left[\mathord{\text{SemilocalField}}\left(F\right)\right],\; \chi, e, \Phi, \Psi,\; \mathord{\text{hχ}} : \mathord{\text{TameLocalChar}}\left(\chi\right),\; h : \mathord{@}\mathord{\text{IsPartner}}\left(F, a, b, n, \mathord{\text{\_}}, \mathord{\text{\_}}, O, e, \chi, \Phi, \Psi\right),\; \mathord{\text{hΨ}} : \mathord{\text{IsLocallyConstant}}\left(\Psi\right), \\
\left(\Phi, \Psi\right) \in \mathord{\text{matchingPairs}}\left(\chi, e\right)
\end{gathered}
$$

**Lean declaration (line 14)**

```lean
lemma IsPartner.mem_matchingPairs {a b n} [Fintype a] [Fintype b] [Fintype n] {F} [SemilocalField F] {χ e Φ Ψ} (hχ : TameLocalChar χ)
    (h : @IsPartner F a b n _ _ O e χ Φ Ψ) (hΨ : IsLocallyConstant Ψ) : (Φ, Ψ) ∈ matchingPairs χ e
```

## Lean context

```lean
open SemilocalField

attribute [-simp] submatrix_id_mul
```
