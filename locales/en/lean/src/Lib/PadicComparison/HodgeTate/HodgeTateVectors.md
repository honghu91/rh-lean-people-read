# Mathematical notes on `HodgeTateVectors.lean`

Source file `src/Lib/PadicComparison/HodgeTate/HodgeTateVectors.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> Known result: The Hodge–Tate map from Hodge cohomology to p-adic étale cohomology. Only the
> natural multiplicative map into the part of weight h is built here, from the torsor of lifts modulo
> the square of the kernel of Fontaine's map. Bijectivity is not proved. Source: Scholze, p-adic Hodge
> theory for rigid-analytic varieties, Forum Math. Pi 1 (2013), Cor. 1.8; construction as in Bhatt,
> The Hodge–Tate decomposition via perfectoid spaces, Arizona Winter School 2017, §3.4.
> 
> This file: Hodge classes map naturally to vectors of Hodge–Tate weight h in étale cohomology.

## `exists_hasHodgeTateWeight`

> Let Y (smooth, charted over Ω) and W be proper over R, A a place of Ω above p containing R,
> k ≅ Q̄_p compatibly over E. For x ∈ Hdg^q(Y_E), some v ∈ ℂ_p ⊗ V^{q+h}(Y) of Hodge–Tate
> weight h for the decomposition group of A over E and semilinear Θ satisfy λ_h(u^*x) =
> Θ(u^*v) for all u: W → Y.
> 
> Known result: Hodge–Tate map from Hodge cohomology to p-adic étale cohomology.

**Lemma**

For any natural number $p$, $h$, parameter of type $\mathord{\text{CommRingCat}}$ $R$, type $E$, $k$, parameter $Y$, parameter $A$, parameter $d$, parameter $\varepsilon$, parameter $W$, parameter $q$, parameter of type $\mathord{\text{HodgeH}}\left(\mathord{\text{\_}}, q\right)$ $x$, assuming $k$ is a field and $E$ is a field and an instance of $\mathord{\text{EmbeddedInQpBar}}\left(p, k\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(R, \Omega\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(R, E\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(E, k\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(E, \Omega\right)$ is available and an instance of $\mathord{\text{IsScalarTower}}\left(R, E, \Omega\right)$ is available and an instance of $\mathord{\text{IsCharted}}\left(Y, \Omega\right)$ is available and an instance of $\mathord{\text{IsProper}}\left(\mathord{\text{Y.hom}}\right)$ is available and an instance of $\mathord{\text{PadicPlaceEmbedding}}\left(E, A, p\right)$ is available and For any parameter $r$, $\mathord{\text{algebraMap}}\left(R, \Omega, r\right)$ belongs to $A$ (denoted by $\mathord{\text{hR}}$) and For any parameter $x$, $\mathord{\text{algebraMap}}\left(k, \mathord{\text{\_}}, \mathord{\text{algebraMap}}\left(E, k, x\right)\right)$ equals $\mathord{\text{I.e}}\left(\mathord{\text{algebraMap}}\left(E, \Omega, x\right)\right)$ (denoted by $\mathord{\text{he}}$) and an instance of $\mathord{\text{SmoothOfRelativeDimension}}\left(d, \mathord{\text{Y.hom}}\right)$ is available and For any parameter $z$, $\mathord{\text{algebraMap}}\left(k, \mathord{\text{PadicAlgCl}}\left(p\right), \varepsilon\left(z\right)\right)$ equals $z$ (denoted by $\mathord{\text{hk}}$) and an instance of $\mathord{\text{IsProper}}\left(\mathord{\text{W.hom}}\right)$ is available, There exists parameter $v$ such that There exists parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₛₗ}_{\varepsilon}} \mathord{\text{\_}}$ $\Theta$ such that $\mathord{\text{HasHodgeTateWeight}}\left(\mathord{\text{ellAdicCohom.galoisAction}}\left(R, \Omega, \mathord{\text{decompGroup}}\left(\mathord{\text{Gal}}, \frac{\Omega}{E}, A\right), Y, q + h\right), h, v\right)$ holds and (For any parameter of type $W \longrightarrow Y$ $u$, $\mathord{\text{hodgeTateMap}}\left(h, \mathord{\text{x.map}}\left(\mathord{\text{freeAb.map}}\left(\mathord{\text{algPoints}}\left(E, R\right).\mathord{\text{map}}\left(u\right)\right)\right).\mathord{\text{baseChange}}\right)$ equals $\Theta\left(\mathord{\text{ellAdicCohom}}\,\ldots.\mathord{\text{map}}\left(\mathord{\text{u.op}}\right).\mathord{\text{hom.restrictScalars}}\left(\mathord{\text{\_}}\right).\mathord{\text{baseChange}}\left(\mathord{\text{\_}}, v\right)\right)$).

$$
\begin{gathered}
\forall\, p, h\in \mathbb{N},\; R : \mathord{\text{CommRingCat}},\; E, k : \mathord{\text{Type}},\; \left[\mathord{\text{Field}}\left(k\right)\right],\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{EmbeddedInQpBar}}\left(p, k\right)\right],\; \left[\mathord{\text{Algebra}}\left(R, \Omega\right)\right],\; \left[\mathord{\text{Algebra}}\left(R, E\right)\right],\; \left[\mathord{\text{Algebra}}\left(E, k\right)\right],\; \left[\mathord{\text{Algebra}}\left(E, \Omega\right)\right],\; \left[\mathord{\text{IsScalarTower}}\left(R, E, \Omega\right)\right],\; Y,\; \left[\mathord{\text{IsCharted}}\left(Y, \Omega\right)\right],\; \left[\mathord{\text{IsProper}}\left(\mathord{\text{Y.hom}}\right)\right],\; A,\; \left[I : \mathord{\text{PadicPlaceEmbedding}}\left(E, A, p\right)\right],\; \mathord{\text{hR}} : \forall\, r,\quad \mathord{\text{algebraMap}}\left(R, \Omega, r\right) \in A,\; \mathord{\text{he}} : \forall\, x,\quad \mathord{\text{algebraMap}}\left(k, \mathord{\text{\_}}, \mathord{\text{algebraMap}}\left(E, k, x\right)\right) = \mathord{\text{I.e}}\left(\mathord{\text{algebraMap}}\left(E, \Omega, x\right)\right),\; d,\; \left[\mathord{\text{SmoothOfRelativeDimension}}\left(d, \mathord{\text{Y.hom}}\right)\right],\; \varepsilon,\; \mathord{\text{hk}} : \forall\, z,\quad \mathord{\text{algebraMap}}\left(k, \mathord{\text{PadicAlgCl}}\left(p\right), \varepsilon\left(z\right)\right) = z,\; W,\; \left[\mathord{\text{IsProper}}\left(\mathord{\text{W.hom}}\right)\right],\; q,\; x : \mathord{\text{HodgeH}}\left(\mathord{\text{\_}}, q\right), \\
\exists\, v,\quad \exists\, \Theta : \mathord{\text{\_}} \mathbin{\text{→ₛₗ}_{\varepsilon}} \mathord{\text{\_}},\quad \mathord{\text{HasHodgeTateWeight}}\left(\mathord{\text{ellAdicCohom.galoisAction}}\left(R, \Omega, \mathord{\text{decompGroup}}\left(\mathord{\text{Gal}}, \frac{\Omega}{E}, A\right), Y, q + h\right), h, v\right) \land \left(\forall\, u : W \longrightarrow Y,\quad \mathord{\text{hodgeTateMap}}\left(h, \mathord{\text{x.map}}\left(\mathord{\text{freeAb.map}}\left(\mathord{\text{algPoints}}\left(E, R\right).\mathord{\text{map}}\left(u\right)\right)\right).\mathord{\text{baseChange}}\right) = \Theta\left(\mathord{\text{ellAdicCohom}}\,\ldots.\mathord{\text{map}}\left(\mathord{\text{u.op}}\right).\mathord{\text{hom.restrictScalars}}\left(\mathord{\text{\_}}\right).\mathord{\text{baseChange}}\left(\mathord{\text{\_}}, v\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
lemma exists_hasHodgeTateWeight {p h : ℕ} {R :
  CommRingCat} {E k : Type} [Field k] [Field E] [EmbeddedInQpBar p k] [Algebra R Ω] [Algebra R E]
  [Algebra E k] [Algebra E Ω] [IsScalarTower R E Ω] {Y} [IsCharted Y Ω] [IsProper Y.hom] {A} [I :
  PadicPlaceEmbedding E A p] (hR : ∀ r, algebraMap R Ω r ∈ A) (he : ∀ x, algebraMap k
  _ (algebraMap E k x) = I.e (algebraMap E Ω x)) d [SmoothOfRelativeDimension d Y.hom] ε (hk :
  ∀ z, algebraMap k (PadicAlgCl p) (ε z) = z) {W} [IsProper W.hom] {q} (x : HodgeH _ q) : ∃ v, ∃ Θ :
  _ →ₛₗ[ε] _, HasHodgeTateWeight (ellAdicCohom.galoisAction R Ω (decompGroup Gal(Ω/E) A) Y (q + h))
  h v ∧ ∀ u : W ⟶ Y, hodgeTateMap h (x.map (freeAb.map ((algPoints E R).map u))).baseChange =
  Θ ((((ellAdicCohom ..).map u.op).hom.restrictScalars _).baseChange _ v)
```

## Lean context

```lean
open AlgebraicGeometry CategoryTheory PairRestrictBijective H freeAb ModuleCat.Algebra
```
