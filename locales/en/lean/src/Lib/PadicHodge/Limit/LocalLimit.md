# Mathematical notes on `LocalLimit.lean`

Source file `src/Lib/PadicHodge/Limit/LocalLimit.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> Limits of crystalline representations with bounded weights are crystalline. The hypothesis here
> is a uniform limit of traces with unbounded coefficients and ranks, and crystallinity is Liu's
> theorem for the image of the group ring. Limit formulas for weight multiplicities and killing
> polynomials are also proved. Source: T. Liu, Torsion p-adic Galois representations and a conjecture
> of Fontaine, Ann. Sci. ENS 40 (2007) 633–674; L. Berger, Limites de représentations cristallines,
> Compositio Math. 140 (2004) 1473–1498; for the passage from traces to the image of the group ring P.
> Wake, C. Wang-Erickson, Deformation conditions for pseudorepresentations, Forum Math. Sigma 7
> (2019).
> 
> This file: Uniform limits of traces keep crystallinity, Hodge-Tate weights and killing
> polynomials.

## `local_clauses_of_trace_limit`

> Let tr r (r continuous, with `IsTraceNondeg`) be a uniform limit of combinations of traces of
> continuous representations unramified or crystalline at A, finitely many in all or all with jumps J.
> So is r; jump multiplicities and, under coefficientwise uniform convergence, killing polynomials of
> bounded degree pass to r.
> 
> Known result: Limits of crystalline representations with bounded weights are crystalline.

**Lemma**

For any parameter $\mathord{\text{ℓ}}$, type $E$, $m$, $I$, parameter of type $\mathord{\text{GalRep}}\left(\mathord{\text{ℓ}}, E, m\right)$ $r$, parameter $A$, parameter of type $\mathord{\text{Continuous}}\left(r\right)$ $\mathord{\text{hr}}$, parameter of type $\mathord{\text{IsTraceNondeg}}\left(r\right)$ $\mathord{\text{hn}}$, parameter $R$, parameter $R'$, $J$, parameter of type $I \to \mathord{\text{Type}}$ $\iota$, parameter $F$, parameter of type $\forall\, \mathord{\text{\_}}, \mathord{\text{\_}},\quad \mathord{\text{\_}}$ $a$, $J'$, parameter of type $\forall\, \eta,\quad \iota\left(\eta\right) \Longrightarrow \mathord{\text{PadicRep}}\left(\mathord{\text{\_}}, \mathord{\text{ℓ}}\right)$ $\rho$, parameter of type $\forall\, \eta, i,\quad \mathord{\text{Continuous}}\left(\rho\left(\eta, i\right).\mathord{\text{rep}}\right)$ $\mathord{\text{hc}}$, parameter of type $\forall\, \eta, i,\quad \mathord{\text{IsGoodAt}}\left(\rho\left(\eta, i\right).\mathord{\text{rep}}, A\right)$ $\mathord{\text{hU}}$, parameter of type $\forall\, \eta, i,\quad \mathord{\text{JumpsRelAt}}\left(\rho\left(\eta, i\right).\mathord{\text{rep}}, A, R', J'\left(\eta, i\right)\right)$ $\mathord{\text{hJ}}$, parameter of type $\mathord{\text{TendstoUniformly}}\left(\eta, g \mapsto \sum_{i} a\left(\eta, i\right) \cdot \rho\left(\eta, i\right).\mathord{\text{rep}}\left(g\right).1.\mathord{\text{trace}}, \left(r\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}.\mathord{\text{trace}}\right), F\right)$ $T$, parameter of type $\forall\, \tau, u,\;x : \forall\, \mathord{\text{\_}}, \mathord{\text{\_}},\quad \mathbb{N},\;n\in \mathbb{N},\quad \left(\forall\, \eta, i,\quad R'\left(J'\left(\eta, i, \tau\right).\mathord{\text{count}}\left(u\right), x\left(\eta, i\right)\right)\right) \Longrightarrow \mathord{\text{F.Tendsto}}\left(\eta \mapsto \sum_{i} a\left(\eta, i\right) \cdot x\left(\eta, i\right), \mathord{\text{nhds}}\left(n\right)\right) \Longrightarrow R\left(J\left(\tau\right).\mathord{\text{count}}\left(u\right), n\right)$ $h'$, assuming an instance of $\mathord{\text{ThePrime}}\left(\mathord{\text{ℓ}}\right)$ is available and an instance of $\mathord{\text{PadicIso}}\left(\mathord{\text{ℓ}}\right)$ is available and $E$ is a field and an instance of $\mathord{\text{EmbeddedNumberField}}\left(E\right)$ is available and $m$ is a finite type and an instance of $\forall\, \eta,\quad \mathord{\text{Fintype}}\left(\iota\left(\eta\right)\right)$ is available and an instance of $\mathord{\text{NeBot}}\left(F\right)$ is available and $\mathord{\text{Finite}}\left(I\right)$ holds or (For any parameter $\eta$, $i$, $\mathord{\text{HasJumpsAt}}\left(\rho\left(\eta, i\right).\mathord{\text{rep}}, A, J\right)$ holds) (denoted by $\mathord{\text{hS}}$), $\mathord{\text{IsGoodAt}}\left(r, A\right)$ holds and ($\mathord{\text{JumpsRelAt}}\left(r, A, R, J\right)$ holds and (For any parameter $s$, $N$, $P$, parameter of type $\forall\, \mathord{\text{\_}}, \mathord{\text{\_}},\quad \mathord{\text{\_}}$ $Q$, if $\mathord{\text{natDegree}}\left(P\right)$ is less than $N$ and (For any parameter $\eta$, $i$, $\mathord{\text{natDegree}}\left(Q\left(\eta, i\right)\right)$ is less than $N$ and $\mathord{\text{PolyKillsAt}}\left(\rho\left(\eta, i\right).\mathord{\text{rep}}, A, s, Q\left(\eta, i\right)\right)$ holds) and (For any parameter $l$, $\mathord{\text{TendstoUniformly}}\left(\eta, g \mapsto \sum_{i} a\left(\eta, i\right) \cdot Q\left(\eta, i\right).\mathord{\text{coeff}}\left(l\right) \cdot \rho\left(\eta, i\right).\mathord{\text{rep}}\left(g\right).1.\mathord{\text{trace}}, g \mapsto \mathord{\text{P.coeff}}\left(l\right) \cdot r\left(g\right).1.\mathord{\text{trace}}, F\right)$ holds), then $\mathord{\text{PolyKillsAt}}\left(r, A, s, P\right)$ holds)).

$$
\begin{gathered}
\forall\, \mathord{\text{ℓ}},\; \left[\mathord{\text{ThePrime}}\left(\mathord{\text{ℓ}}\right)\right],\; \left[\mathord{\text{PadicIso}}\left(\mathord{\text{ℓ}}\right)\right],\; E, m, I : \mathord{\text{Type}},\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{EmbeddedNumberField}}\left(E\right)\right],\; \left[\mathord{\text{Fintype}}\left(m\right)\right],\; r : \mathord{\text{GalRep}}\left(\mathord{\text{ℓ}}, E, m\right),\; A,\; \mathord{\text{hr}} : \mathord{\text{Continuous}}\left(r\right),\; \mathord{\text{hn}} : \mathord{\text{IsTraceNondeg}}\left(r\right),\; R,\; R', J,\; \iota : I \to \mathord{\text{Type}},\; \left[\forall\, \eta,\quad \mathord{\text{Fintype}}\left(\iota\left(\eta\right)\right)\right],\; F,\; \left[\mathord{\text{NeBot}}\left(F\right)\right],\; a, J' : \forall\, \mathord{\text{\_}}, \mathord{\text{\_}},\quad \mathord{\text{\_}},\; \rho : \forall\, \eta,\quad \iota\left(\eta\right) \Longrightarrow \mathord{\text{PadicRep}}\left(\mathord{\text{\_}}, \mathord{\text{ℓ}}\right),\; \mathord{\text{hc}} : \forall\, \eta, i,\quad \mathord{\text{Continuous}}\left(\rho\left(\eta, i\right).\mathord{\text{rep}}\right),\; \mathord{\text{hU}} : \forall\, \eta, i,\quad \mathord{\text{IsGoodAt}}\left(\rho\left(\eta, i\right).\mathord{\text{rep}}, A\right),\; \mathord{\text{hJ}} : \forall\, \eta, i,\quad \mathord{\text{JumpsRelAt}}\left(\rho\left(\eta, i\right).\mathord{\text{rep}}, A, R', J'\left(\eta, i\right)\right),\; \mathord{\text{hS}} : \mathord{\text{Finite}}\left(I\right) \lor \left(\forall\, \eta, i,\quad \mathord{\text{HasJumpsAt}}\left(\rho\left(\eta, i\right).\mathord{\text{rep}}, A, J\right)\right),\; T : \mathord{\text{TendstoUniformly}}\left(\eta, g \mapsto \sum_{i} a\left(\eta, i\right) \cdot \rho\left(\eta, i\right).\mathord{\text{rep}}\left(g\right).1.\mathord{\text{trace}}, \left(r\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.1}}.\mathord{\text{trace}}\right), F\right),\; h' : \forall\, \tau, u,\;x : \forall\, \mathord{\text{\_}}, \mathord{\text{\_}},\quad \mathbb{N},\;n\in \mathbb{N},\quad \left(\forall\, \eta, i,\quad R'\left(J'\left(\eta, i, \tau\right).\mathord{\text{count}}\left(u\right), x\left(\eta, i\right)\right)\right) \Longrightarrow \mathord{\text{F.Tendsto}}\left(\eta \mapsto \sum_{i} a\left(\eta, i\right) \cdot x\left(\eta, i\right), \mathord{\text{nhds}}\left(n\right)\right) \Longrightarrow R\left(J\left(\tau\right).\mathord{\text{count}}\left(u\right), n\right), \\
\mathord{\text{IsGoodAt}}\left(r, A\right) \land \mathord{\text{JumpsRelAt}}\left(r, A, R, J\right) \land \left(\forall\, s, N, P,\;Q : \forall\, \mathord{\text{\_}}, \mathord{\text{\_}},\quad \mathord{\text{\_}},\quad \mathord{\text{natDegree}}\left(P\right) < N \Longrightarrow \left(\forall\, \eta, i,\quad \mathord{\text{natDegree}}\left(Q\left(\eta, i\right)\right) < N \land \mathord{\text{PolyKillsAt}}\left(\rho\left(\eta, i\right).\mathord{\text{rep}}, A, s, Q\left(\eta, i\right)\right)\right) \Longrightarrow \left(\forall\, l,\quad \mathord{\text{TendstoUniformly}}\left(\eta, g \mapsto \sum_{i} a\left(\eta, i\right) \cdot Q\left(\eta, i\right).\mathord{\text{coeff}}\left(l\right) \cdot \rho\left(\eta, i\right).\mathord{\text{rep}}\left(g\right).1.\mathord{\text{trace}}, g \mapsto \mathord{\text{P.coeff}}\left(l\right) \cdot r\left(g\right).1.\mathord{\text{trace}}, F\right)\right) \Longrightarrow \mathord{\text{PolyKillsAt}}\left(r, A, s, P\right)\right)
\end{gathered}
$$

**Lean declaration (line 25)**

```lean
lemma local_clauses_of_trace_limit {ℓ} [ThePrime ℓ] [PadicIso ℓ] {E m I : Type} [Field E]
  [EmbeddedNumberField E] [Fintype m] {r : GalRep ℓ E m} {A} (hr : Continuous r) (hn : IsTraceNondeg
  r) R {R' J} {ι : I → Type} [∀ η, Fintype (ι η)] F [NeBot F] (a J' : ∀ _ _, _) (ρ : ∀ η, ι η →
  PadicRep _ ℓ) (hc : ∀ η i, Continuous (ρ η i).rep) (hU : ∀ η i, IsGoodAt (ρ η i).rep A) (hJ :
  ∀ η i, JumpsRelAt (ρ η i).rep A R' (J' η i)) (hS : Finite I ∨ ∀ η i, HasJumpsAt (ρ η i).rep A J)
  (T : TendstoUniformly (fun η g ↦ ∑ i, a η i * ((ρ η i).rep g).1.trace) (r · |>.1.trace) F) (h' :
  ∀ τ u (x : ∀ _ _, ℕ) (n : ℕ), (∀ η i, R' ((J' η i τ).count u) (x η i)) → F.Tendsto (fun η ↦ ∑ i,
  a η i * x η i) (nhds n) → R ((J τ).count u) n) : IsGoodAt r A ∧ JumpsRelAt r A R J ∧
  ∀ ⦃s N P⦄ ⦃Q : ∀ _ _, _⦄, natDegree P < N → (∀ η i, natDegree (Q η i) < N ∧ PolyKillsAt
  (ρ η i).rep A s (Q η i)) → (∀ l, TendstoUniformly (fun η g ↦ ∑ i, a η i * (Q η i).coeff l *
  ((ρ η i).rep g).1.trace) (fun g ↦ P.coeff l * (r g).1.trace) F) → PolyKillsAt r A s P
```

## Lean context

```lean
attribute [-simp] map_eq_zero isUnit_map_iff

open Matrix Polynomial MonoidAlgebra Finset Module Metric IsUltrametricDist Submodule Set
  hodgeTateMaps TensorProduct Function LinearMap Amax Classical Filter
```
