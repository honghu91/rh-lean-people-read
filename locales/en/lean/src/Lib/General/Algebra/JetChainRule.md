# Mathematical notes on `JetChainRule.lean`

Source file `src/Lib/General/Algebra/JetChainRule.lean`

Declarations identified: 6.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of commutative and general algebra (textbook or folklore).
> 
> Chain rule for power series substitution; jets under linear substitution.

## `mem_range_seriesToCp`

This declaration is shown in the original Lean. Unsupported symbol ⟦.

**Lean declaration (line 14)**

```lean
lemma mem_range_seriesToCp {f : ℂ_[p]⟦X⟧} : f ∈ seriesToCp.range ↔ ∀ n, ‖f.coeff n‖ ≤ 1 :=
    ⟨fun ⟨g, e⟩ _ ↦ e ▸ (g _).2, (⟨fun d ↦ ⟨_, d.unique_single ▸ · _⟩, rfl⟩)⟩
```

## `map_pderiv`

**Lemma**

For any parameter of type $R \mathbin{\text{→+*}} S$ $\Psi$, parameter of type $\sigma$ $i$, parameter $f$, $\mathord{\text{MvPowerSeries.map}}\left(\Psi, \mathord{\text{pderiv}}\left(i, f\right)\right)$ equals $\mathord{\text{pderiv}}\left(i, \mathord{\text{MvPowerSeries.map}}\left(\Psi, f\right)\right)$.

$$
\begin{gathered}
\forall\, \Psi : R \mathbin{\text{→+*}} S,\; i : \sigma,\; f, \\
\mathord{\text{MvPowerSeries.map}}\left(\Psi, \mathord{\text{pderiv}}\left(i, f\right)\right) = \mathord{\text{pderiv}}\left(i, \mathord{\text{MvPowerSeries.map}}\left(\Psi, f\right)\right)
\end{gathered}
$$

**Lean declaration (line 17)**

```lean
lemma map_pderiv (Ψ : R →+* S) (i : σ) f : MvPowerSeries.map Ψ (pderiv i f) = pderiv i
    (MvPowerSeries.map Ψ f)
```

## `isUnit_integer_iff_norm_eq_one`

**Lemma**

For any parameter of type $\mathord{\text{valRingCp}}\left(p\right)$ $c$, $\mathord{\text{IsUnit}}\left(c\right)$ holds if and only if $\left\lVert \mathord{\text{c.1}} \right\rVert$ equals $1$.

$$
\begin{gathered}
\forall\, c : \mathord{\text{valRingCp}}\left(p\right), \\
\mathord{\text{IsUnit}}\left(c\right) \iff \left\lVert \mathord{\text{c.1}} \right\rVert = 1
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
@[simp] lemma isUnit_integer_iff_norm_eq_one {c : valRingCp p} : IsUnit c ↔ ‖c.1‖ = 1
```

## `constantCoeff_linearSeries`

**Lemma**

For any parameter of type $\sigma \to R$ $c$, assuming $\sigma$ is a finite type, $\mathord{\text{constantCoeff}}\left(\mathord{\text{linearSeries}}\left(c\right)\right)$ equals $0$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Fintype}}\left(\sigma\right)\right],\; c : \sigma \to R, \\
\mathord{\text{constantCoeff}}\left(\mathord{\text{linearSeries}}\left(c\right)\right) = 0
\end{gathered}
$$

**Lean declaration (line 23)**

```lean
@[simp] lemma constantCoeff_linearSeries [Fintype σ] (c : σ → R) :
  constantCoeff (linearSeries c) = 0
```

## `pderiv_subst`

**Lemma**

For any parameter $a$, parameter of type $\mathord{@}\mathord{\text{HasSubst}}\left(\iota, \sigma, R, \mathord{\text{\_}}, a\right)$ $\mathord{\text{ha}}$, parameter $k$, parameter of type $\mathord{\text{MvPowerSeries}}\left(\iota, R\right)$ $F$, $\mathord{\text{pderiv}}\left(k, \mathord{\text{subst}}\left(a, F\right)\right)$ equals $\sum_{i} \mathord{\text{pderiv}}\left(i, F\right).\mathord{\text{subst}}\left(a\right) \cdot \mathord{\text{pderiv}}\left(k, a\left(i\right)\right)$.

$$
\begin{gathered}
\forall\, a,\; \mathord{\text{ha}} : \mathord{@}\mathord{\text{HasSubst}}\left(\iota, \sigma, R, \mathord{\text{\_}}, a\right),\; k,\; F : \mathord{\text{MvPowerSeries}}\left(\iota, R\right), \\
\mathord{\text{pderiv}}\left(k, \mathord{\text{subst}}\left(a, F\right)\right) = \sum_{i} \mathord{\text{pderiv}}\left(i, F\right).\mathord{\text{subst}}\left(a\right) \cdot \mathord{\text{pderiv}}\left(k, a\left(i\right)\right)
\end{gathered}
$$

**Lean declaration (line 28)**

```lean
@[simp] lemma pderiv_subst {a} (ha : @HasSubst ι σ R _ a) k (F : MvPowerSeries ι R) :
  pderiv k (subst a F) = ∑ i,
  (pderiv i F).subst a * pderiv k (a i)
```

## `jet_subst_linearSeries`

> Chain rule for a linear substitution: for a matrix M, the jet along P of F(Mz) equals the
> jet of F along the polynomial P(Mᵀx).

**Lemma**

For any parameter of type $\mathord{\text{Matrix}}\left(\iota, \kappa, R\right)$ $M$, parameter $P$, assuming $\kappa$ is a finite type, For any parameter $F$, $\mathord{\text{jet}}\left(R, P, \left(\mathord{\text{subst}}\left(\left(\mathord{\text{linearSeries}} \mathbin{<\!|} M\left(\mathord{\cdot}\right)\right), F\right)\right)\right)$ equals $\mathord{\text{jet}}\left(R, \mathord{\text{linSubst}}\left(M, P\right), F\right)$.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Fintype}}\left(\kappa\right)\right],\; M : \mathord{\text{Matrix}}\left(\iota, \kappa, R\right),\; P, \\
\forall\, F, \\
\mathord{\text{jet}}\left(R, P, \left(\mathord{\text{subst}}\left(\left(\mathord{\text{linearSeries}} \mathbin{<\!|} M\left(\mathord{\cdot}\right)\right), F\right)\right)\right) = \mathord{\text{jet}}\left(R, \mathord{\text{linSubst}}\left(M, P\right), F\right)
\end{gathered}
$$

**Lean declaration (line 40)**

```lean
lemma jet_subst_linearSeries [Fintype κ] (M : Matrix ι κ R) P : ∀ F,
  jet R P (subst (linearSeries <| M ·) F) = jet R (linSubst M P) F
```

## Lean context

```lean
open Finset MvPowerSeries WithPiTopology

open scoped PowerSeries

variable {p : ℕ} [Fact p.Prime] {σ R S} [CommRing R] [CommRing S] {ι} [Fintype ι]

attribute [simp] jet_monomial hasSubst_of_constantCoeff_zero

variable {ι : Type} {κ} {R : Type} [CommRing R] [Fintype ι]
```
