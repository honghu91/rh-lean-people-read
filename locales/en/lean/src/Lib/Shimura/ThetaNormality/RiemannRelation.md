# Mathematical notes on `RiemannRelation.lean`

Source file `src/Lib/Shimura/ThetaNormality/RiemannRelation.lean`

Declarations identified: 9.
Declarations shown in the original Lean: 1.

See the Lean context at the end for file-level parameters and notation.

> Known result: Normal generation of sections on abelian varieties, kept under good reduction.
> Only degrees that are powers of one integer r are treated here, over a rank-one valuation ring of
> the complex numbers. Powers of the sup-norm ball of theta functions are the balls, reduction keeps
> the ranks, and no cohomology or vanishing theorem is used. Source: S. Koizumi, Theta relations and
> projective normality of abelian varieties, Amer. J. Math. 98 (1976); T. Sekiguchi, J. Math. Soc.
> Japan 29 (1977) for characteristic p; G. Kempf, Multiplication over abelian varieties, Amer. J.
> Math. 110 (1988).
> 
> Known result: Riemann's theta relations. They are stated here in one variable for the theta
> coordinates of a PEL torus, with multipliers in the ring of integers of a CM field in place of the
> matrix with entries ±1/2. The proof uses Schur orthogonality for the theta group. Source: C.-L.
> Chai, Riemann's theta formula (2014), Theorem 1.2; A. Nagano, On Riemann type relations for theta
> functions on bounded symmetric domains of type I, arXiv 2301.09243 (2023), Theorem 1.1; D. Mumford,
> On the equations defining abelian varieties I, Invent. Math. 1 (1966) §3; G. Kempf, Linear systems
> on abelian varieties, Amer. J. Math. 111 (1989) 65–94.
> 
> This file: Riemann's theta relation; largest theta constants; reduction cut out by level points.

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{Module}}\left(\mathord{\text{𝓞}}\left(E\right), \mathord{\text{D.T}}\right)$.

$$
\mathord{\text{Module}}\left(\mathord{\text{𝓞}}\left(E\right), \mathord{\text{D.T}}\right)
$$

**Lean declaration (line 32)**

```lean
noncomputable instance : Module (𝓞 E) D.T
```

## `IsRiemannTuple`

> For pairs p_l = (a_l, b_l) in O_E: ∑ ā_l a_l = r and ∑ ā_l b_l = 0, with r the degree in the
> data D.

**Definition of the proposition**

For any parameter of type $\mathord{\text{PEL}}\left(E\right)$ $D$, $\sum_{l} \mathord{\text{star}}\left(p\left(l\right).1\right) \cdot p\left(l\right).1$ equals $\mathord{\text{D.r}}$ and $\sum_{l} \mathord{\text{star}}\left(p\left(l\right).1\right) \cdot p\left(l\right).2$ equals $0$.

$$
\begin{gathered}
\forall\, D : \mathord{\text{PEL}}\left(E\right), \\
\sum_{l} \mathord{\text{star}}\left(p\left(l\right).1\right) \cdot p\left(l\right).1 = \mathord{\text{D.r}} \land \sum_{l} \mathord{\text{star}}\left(p\left(l\right).1\right) \cdot p\left(l\right).2 = 0
\end{gathered}
$$

**Lean declaration (line 38)**

```lean
def IsRiemannTuple (D : PEL E) := ∑ l, star (p l).1 * (p l).1 = D.r ∧ ∑ l,
  star (p l).1 * (p l).2 = 0
```

## `doubledCoeffs`

> The family of coefficient pairs, on two copies of the index set, made of (0, second entry of
> k_l) on the first copy and of p_l on the second.

**Definition**

Given parameter of type $K \to \mathord{\text{𝓞}}\left(E\right) \times \mathord{\text{\_}}$ $k$, define $\mathord{\text{doubledCoeffs}}\left(k\right)$ as $\mathord{\text{Sum.elim}}\left(\left(0, k\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.2}}\right), p\right)$.

$$
\mathord{\text{doubledCoeffs}}\left(k\right) = \mathord{\text{Sum.elim}}\left(\left(0, k\left(\mathord{\cdot}\right) \mathbin{|\!>} \mathord{\text{.2}}\right), p\right)
$$

**Lean declaration (line 43)**

```lean
def doubledCoeffs (k : K → 𝓞 E × _) := Sum.elim (0, k · |>.2) p
```

## `thetaProduct`

> For pairs p_k = (a_k, b_k) in O_E, μ_k in T and w in V, the function z ↦ ∏_k θ_{μ_k}(a_k z +
> b_k w) on V.

**Definition**

Given parameter of type $K \to \mathord{\text{\_}}$ $\mu$, parameter $w$, $z$, define $\mathord{\text{thetaProduct}}\left(\mu, w, z\right)$ as $\prod_{k} \mathord{\text{x.thetaCoord}}\left(\mu\left(k\right), \mathord{\text{x.intAction}}\left(p\left(k\right).1, z\right) + \mathord{\text{x.intAction}}\left(p\left(k\right).2, w\right)\right)$.

$$
\mathord{\text{thetaProduct}}\left(\mu, w, z\right) = \prod_{k} \mathord{\text{x.thetaCoord}}\left(\mu\left(k\right), \mathord{\text{x.intAction}}\left(p\left(k\right).1, z\right) + \mathord{\text{x.intAction}}\left(p\left(k\right).2, w\right)\right)
$$

**Lean declaration (line 47)**

```lean
noncomputable def thetaProduct (μ : K → _) w z := ∏ k,
  x.thetaCoord (μ k) (x.intAction (p k).1 z + x.intAction (p k).2 w)
```

## `thetaShift_thetaProduct`

> Let ∑ ā_k a_k = r, ∑ ā_k b_k = 0, ∑ ā_k μ_k = t, y over T. If U_{a_k u} θ_{μ_k} = χ(a_k u)
> e(⟨a_k y, μ_k⟩) θ_{μ'_k} for all k, then U_u P_μ = χ(u)^r e(⟨y, t⟩) P_{μ'} in degree rB, P =
> `ThetaTorus.thetaProduct`.

**Lemma**

For any parameter $p$, parameter of type $\mathord{\text{IsRiemannTuple}}\left(p, D\right)$ $\mathord{\text{hp}}$, parameter $u$, $y$, parameter $z$, assuming $\sum_{k} \mathord{\text{star}}\left(p\left(k\right).1\right) \cdot \mu\left(k\right)$ equals $t$ (denoted by $\mathord{\text{ht}}$) and $y$ belongs to $\mathord{\text{x.latticeOver}}\left(\mathord{\text{D.T}}\right)$ (denoted by $k$) and For any parameter $k$, $\mathord{\text{x.B.thetaShift}}\left(\mathord{\text{x.intAction}}\left(p\left(k\right).1, u\right), \mathord{\text{x.thetaCoord}}\left(\mu\left(k\right)\right)\right)$ equals $\left(\mathord{\text{x.multiplier}}\left(\mathord{\text{x.intAction}}\left(p\left(k\right).1, u\right)\right) \cdot \mathord{\text{x.B.riemannPhase}}\left(\mathord{\text{x.intAction}}\left(p\left(k\right).1, y\right), \mathord{\text{x.torsionLift}}\left(\mu\left(k\right)\right)\right)\right) \cdot \mathord{\text{x.thetaCoord}}\left(\mathord{\text{μ'}}\left(k\right)\right)$ (denoted by $h$), $\left(\mathord{\text{D.r}} \cdot \mathord{\text{x.B}}\right).\mathord{\text{thetaShift}}\left(u, \mathord{\text{x.thetaProduct}}\left(p, \mu, w\right), z\right)$ equals $\mathord{\text{x.multiplier}}\left(u\right)^{\mathord{\text{D.r}}} \cdot \mathord{\text{x.B.riemannPhase}}\left(y, \mathord{\text{x.torsionLift}}\left(t\right)\right) \cdot \mathord{\text{x.thetaProduct}}\left(p, \mathord{\text{μ'}}, w, z\right)$.

$$
\begin{gathered}
\forall\, p,\; \mathord{\text{hp}} : \mathord{\text{IsRiemannTuple}}\left(p, D\right),\; \mathord{\text{ht}} : \sum_{k} \mathord{\text{star}}\left(p\left(k\right).1\right) \cdot \mu\left(k\right) = t,\; u, y,\; k : y \in \mathord{\text{x.latticeOver}}\left(\mathord{\text{D.T}}\right),\; h : \forall\, k,\quad \mathord{\text{x.B.thetaShift}}\left(\mathord{\text{x.intAction}}\left(p\left(k\right).1, u\right), \mathord{\text{x.thetaCoord}}\left(\mu\left(k\right)\right)\right) = \left(\mathord{\text{x.multiplier}}\left(\mathord{\text{x.intAction}}\left(p\left(k\right).1, u\right)\right) \cdot \mathord{\text{x.B.riemannPhase}}\left(\mathord{\text{x.intAction}}\left(p\left(k\right).1, y\right), \mathord{\text{x.torsionLift}}\left(\mu\left(k\right)\right)\right)\right) \cdot \mathord{\text{x.thetaCoord}}\left(\mathord{\text{μ'}}\left(k\right)\right),\; z, \\
\left(\mathord{\text{D.r}} \cdot \mathord{\text{x.B}}\right).\mathord{\text{thetaShift}}\left(u, \mathord{\text{x.thetaProduct}}\left(p, \mu, w\right), z\right) = \mathord{\text{x.multiplier}}\left(u\right)^{\mathord{\text{D.r}}} \cdot \mathord{\text{x.B.riemannPhase}}\left(y, \mathord{\text{x.torsionLift}}\left(t\right)\right) \cdot \mathord{\text{x.thetaProduct}}\left(p, \mathord{\text{μ'}}, w, z\right)
\end{gathered}
$$

**Lean declaration (line 58)**

```lean
lemma thetaShift_thetaProduct {p} (hp : IsRiemannTuple p D) (ht : ∑ k, star (p k).1 • μ k = t) {u y}
    (k : y ∈ x.latticeOver D.T) (h : ∀ k, x.B.thetaShift (x.intAction (p k).1 u) (x.thetaCoord
  (μ k)) = (x.multiplier (x.intAction (p k).1 u) * x.B.riemannPhase (x.intAction (p k).1 y)
  (x.torsionLift (μ k))) • x.thetaCoord (μ' k)) z : (D.r • x.B).thetaShift u (x.thetaProduct p μ w)
  z = x.multiplier u ^ D.r * x.B.riemannPhase y (x.torsionLift t) * x.thetaProduct p μ' w z
```

## `riemann_relation`

> Riemann's theta relation. For P, P' the products `ThetaTorus.thetaProduct` of pairs p, q
> satisfying `ThetaTorus.IsRiemannTuple`, with one w and ∑ āμ = ∑ ā'μ': |T| P'_{μ'}(0) P_μ(z) = ⌊√[T :
> T[r]]⌋ ∑_{s∈T} P_{μ−as}(0) P'_{μ'+a's}(z).
> 
> Known result: Riemann's theta relations.

**Lemma**

For any parameter $p$, parameter of type $\mathord{\text{IsRiemannTuple}}\left(p, D\right)$ $\mathord{\text{hp}}$, parameter $q$, parameter of type $\mathord{\text{IsRiemannTuple}}\left(q, D\right)$ $\mathord{\text{hq}}$, parameter $z$, assuming $\sum_{k} \mathord{\text{star}}\left(p\left(k\right).1\right) \cdot \mu\left(k\right)$ equals $t$ (denoted by $\mathord{\text{ht}}$) and $\sum_{k} \mathord{\text{star}}\left(q\left(k\right).1\right) \cdot \mathord{\text{μ'}}\left(k\right)$ equals $t$ (denoted by $h$) and $\mathord{\text{D.T}}$ is a finite type, $\mathord{\text{Fintype.card}}\left(\mathord{\text{D.T}}\right) \cdot \mathord{\text{x.thetaProduct}}\left(q, \mathord{\text{μ'}}, w, 0\right) \cdot \mathord{\text{x.thetaProduct}}\left(p, \mu, w, z\right)$ equals $\mathord{\text{D.rTorsion.relIndex}}\left(\mathord{\text{D.T}}\right).\mathord{\text{sqrt}} \cdot \left(\sum_{s} \mathord{\text{x.thetaProduct}}\left(p, \left(\mu - \left(\mathord{\cdot}.1 \cdot s\right) \circ p\right), w, 0\right) \cdot \mathord{\text{x.thetaProduct}}\left(q, \left(\mathord{\text{μ'}} + \left(\mathord{\cdot}.1 \cdot s\right) \circ q\right), w, z\right)\right)$.

$$
\begin{gathered}
\forall\, p,\; \mathord{\text{hp}} : \mathord{\text{IsRiemannTuple}}\left(p, D\right),\; \mathord{\text{ht}} : \sum_{k} \mathord{\text{star}}\left(p\left(k\right).1\right) \cdot \mu\left(k\right) = t,\; q,\; \mathord{\text{hq}} : \mathord{\text{IsRiemannTuple}}\left(q, D\right),\; h : \sum_{k} \mathord{\text{star}}\left(q\left(k\right).1\right) \cdot \mathord{\text{μ'}}\left(k\right) = t,\; \left[\mathord{\text{Fintype}}\left(\mathord{\text{D.T}}\right)\right],\; z, \\
\mathord{\text{Fintype.card}}\left(\mathord{\text{D.T}}\right) \cdot \mathord{\text{x.thetaProduct}}\left(q, \mathord{\text{μ'}}, w, 0\right) \cdot \mathord{\text{x.thetaProduct}}\left(p, \mu, w, z\right) = \mathord{\text{D.rTorsion.relIndex}}\left(\mathord{\text{D.T}}\right).\mathord{\text{sqrt}} \cdot \left(\sum_{s} \mathord{\text{x.thetaProduct}}\left(p, \left(\mu - \left(\mathord{\cdot}.1 \cdot s\right) \circ p\right), w, 0\right) \cdot \mathord{\text{x.thetaProduct}}\left(q, \left(\mathord{\text{μ'}} + \left(\mathord{\cdot}.1 \cdot s\right) \circ q\right), w, z\right)\right)
\end{gathered}
$$

**Lean declaration (line 78)**

```lean
lemma riemann_relation {p} (hp : IsRiemannTuple p D) (ht : ∑ k, star (p k).1 • μ k = t) {q} (hq :
  IsRiemannTuple q D) (h : ∑ k, star (q k).1 • μ' k = t) [Fintype D.T] z : Fintype.card D.T *
  x.thetaProduct q μ' w 0 * x.thetaProduct p μ w z = (D.rTorsion.relIndex D.T).sqrt * ∑ s,
  x.thetaProduct p (μ - (·.1 • s) ∘ p) w 0 * x.thetaProduct q (μ' + (·.1 • s) ∘ q) w z
```

## `exists_peak`

> Under good reduction and v(|T|) = 1, every s in T is u + (s − u) with v(θ_u(0))
> v(θ_{s−u}(0)) ≥ v(θ_t(0))² for all t: both theta constants have the largest valuation.

This declaration is shown in the original Lean. Unsupported term [.

**Lean declaration (line 106)**

```lean
lemma exists_peak (G : HasGoodReduction x.B x.multiplier v D.r) (hv : v (Nat.card D.T) = 1) s :
    ∃ u, ∀ w ∈ [u, -u, s - u], ∀ t, v (x.thetaCoord t 0) ≤ v (x.thetaCoord w 0) := by
  obtain ⟨T, ⟨o, ho⟩, ⟨η, H⟩, ⟨r, e⟩, u, hu⟩ :=
    (sizes.of_mem_thetaSpace G.1 <| x.thetaCoord_mem_thetaSpace ·), exists_max (v <|
    x.thetaCoord · 0), x.exists_thetaCoord_sign_smul (-1), Nat.exists_eq_add_of_lt D.three_le_r,
    exists_max fun u ↦ v (x.thetaCoord (s - u) 0) ⊓ _
  obtain ⟨N, le⟩ := G.hasMultiplicativeNorm (φ :=
    _ * _) (by simpa using! mul_shift_mem_sizes (T s) (T (D.r • o - s)) 0)
    ⟨G.nsmul r.succ_ne_zero, pow (x.thetaCoord_mem_thetaSpace 0) _⟩, (size_le_iSup <| T ·)
  simp [-Subtype.forall, sizeAt, field, thetaNorm_thetaCoord,
    G.hasMultiplicativeNorm (T _) (T _)] at le N hv H
  have A := not_lt.1 fun q ↦ q.not_ge ((le_of_mul_le_mul_right (congr(v (x.thetaCoord
    o 0) * $N).ge.trans (mul_iSup_le fun z ↦ ?_)) (by simp [G.thetaNorm_pos])).trans (hu u))
  · use u, List.forall_mem_cons.2 ⟨fun _ ↦ by grw [← neg_zero, H, H, map_mul, ho, map_mul, A,
      inf_le_right], by simp [(ho _).trans, A.trans]⟩
  have := congr(v $(x.riemann_relation (w := 0) (p := const _ (1, 0)) (μ' := const _ o) (μ :=
    Option.elim'
    (D.r • o - s) (Sum.elim ![s, 0] (0 : Fin r → _))) ?S ?_ ?S rfl z)).trans_le ((v.leSubmodule
    _).smul_mem (Nat.cast _) (sum_mem fun t ↦ by simp; grw [ho, ← min_mul_max _ (v _), hu, ho (s -
    t), ho (-t), le])) <;> simp [IsRiemannTuple, ↓sizeAt_pow, sizeAt, *, field, pow_add, q.pos] at *
  linarith
```

## `isCutOutAt_reduction`

> Let the theta torus x satisfy `HasGoodReduction` for v, with residue field k. If the N_l have at
> t the reduced theta vectors of the level points as coordinates, then `IsCutOutAt`
> holds at t for the reductions of all theta vectors (θ_s(z))_s.

**Lemma**

For any parameter of type $\mathord{\text{v.valuationSubring}} \mathbin{\text{→+*}} k$ $\varphi$, parameter of type $\mathord{\text{Surjective}}\left(\varphi\right)$ $\mathord{\text{hφ}}$, parameter of type $\mathord{\text{HasGoodReduction}}\left(\mathord{\text{x.B}}, \mathord{\text{x.multiplier}}, v, \mathord{\text{D.r}}\right)$ $G$, parameter of type $\mathord{\text{\_}} \to \mathord{\text{\_}}$ $q$, $p$, parameter of type $\forall\, z,\quad \mathord{\text{IsIntegralCoords}}\left(\left(\mathord{\text{x.thetaCoord}}\left(\mathord{\cdot}, z\right)\right), q\left(z\right)\right)$ $\mathord{\text{hq}}$, parameter of type $\forall\, l : \mathord{\text{D.levelTorsion}},\quad \mathord{\text{IsIntegralCoords}}\left(\left(\mathord{\text{x.thetaCoord}}\left(\mathord{\cdot}, \mathord{\text{x.torsionLift}}\left(l\right)\right)\right), p\left(l\right)\right)$ $\mathord{\text{hp}}$, parameter $S$, $t$, parameter of type $\mathord{\text{\_}} \to \mathord{\text{LineBundle}}\left(S, \mathord{\text{\_}}\right)$ $N$, parameter of type $\forall\, l,\quad N\left(l\right).\mathord{\text{IsHomogCoords}}\left(t, \left(\varphi \mathbin{<\!|} p\left(l, \mathord{\cdot}\right)\right)\right)$ $\mathord{\text{hx}}$, assuming $k$ is a field, $\mathord{\text{IsCutOutAt}}\left(\mathord{\text{D.r}}, \mathord{\text{D.i}}, \mathord{\text{thetaRanks}}\left(\mathord{\text{D.T}}, \mathord{\text{D.r}}\right), N, t, \left(\mathord{\text{.range}}\left(\left(\varphi \circ q\left(\mathord{\cdot}\right)\right)\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Field}}\left(k\right)\right],\; \varphi : \mathord{\text{v.valuationSubring}} \mathbin{\text{→+*}} k,\; \mathord{\text{hφ}} : \mathord{\text{Surjective}}\left(\varphi\right),\; G : \mathord{\text{HasGoodReduction}}\left(\mathord{\text{x.B}}, \mathord{\text{x.multiplier}}, v, \mathord{\text{D.r}}\right),\; q, p : \mathord{\text{\_}} \to \mathord{\text{\_}},\; \mathord{\text{hq}} : \forall\, z,\quad \mathord{\text{IsIntegralCoords}}\left(\left(\mathord{\text{x.thetaCoord}}\left(\mathord{\cdot}, z\right)\right), q\left(z\right)\right),\; \mathord{\text{hp}} : \forall\, l : \mathord{\text{D.levelTorsion}},\quad \mathord{\text{IsIntegralCoords}}\left(\left(\mathord{\text{x.thetaCoord}}\left(\mathord{\cdot}, \mathord{\text{x.torsionLift}}\left(l\right)\right)\right), p\left(l\right)\right),\; S, t,\; N : \mathord{\text{\_}} \to \mathord{\text{LineBundle}}\left(S, \mathord{\text{\_}}\right),\; \mathord{\text{hx}} : \forall\, l,\quad N\left(l\right).\mathord{\text{IsHomogCoords}}\left(t, \left(\varphi \mathbin{<\!|} p\left(l, \mathord{\cdot}\right)\right)\right), \\
\mathord{\text{IsCutOutAt}}\left(\mathord{\text{D.r}}, \mathord{\text{D.i}}, \mathord{\text{thetaRanks}}\left(\mathord{\text{D.T}}, \mathord{\text{D.r}}\right), N, t, \left(\mathord{\text{.range}}\left(\left(\varphi \circ q\left(\mathord{\cdot}\right)\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 131)**

```lean
lemma isCutOutAt_reduction [Field k] {φ : v.valuationSubring →+* k} (hφ : Surjective φ) (G :
  HasGoodReduction x.B x.multiplier v D.r) {q p : _ → _} (hq : ∀ z, IsIntegralCoords (x.thetaCoord
  · z) (q z)) (hp : ∀ l : D.levelTorsion, IsIntegralCoords (x.thetaCoord · (x.torsionLift l)) (p l))
  {S t} {N : _ → LineBundle S _} (hx : ∀ l, (N l).IsHomogCoords t (φ <| p l ·)) :
  IsCutOutAt D.r D.i (thetaRanks D.T D.r) N t (.range (φ ∘ q ·))
```

## `_root_.paddingTuple`

> The family of pairs in O_E consisting of (1, 0) twice, (c, 1), (1, −c̄), and (a_l, 0) for
> every l.

**Definition**

Given parameter $\mathord{\text{bicharacter}}$, define $\mathord{\text{\_root\_.paddingTuple}}\left(\mathord{\text{bicharacter}}\right)$ as $\mathord{@}\mathord{\text{Sum.elim}}\left(\mathord{\text{Bool}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}} \mapsto \left(1, 0\right), \left(\mathord{\text{Sum.elim}}\left(\left(\mathord{\text{cond}}\left(\mathord{\cdot}, \left(\mathord{\text{bicharacter}}, 1\right), \left(1, -\mathord{\text{star}}\left(\mathord{\text{bicharacter}}\right)\right)\right)\right), \left(a\left(\mathord{\cdot}\right), 0\right)\right)\right)\right)$.

$$
\mathord{\text{\_root\_.paddingTuple}}\left(\mathord{\text{bicharacter}}\right) = \mathord{@}\mathord{\text{Sum.elim}}\left(\mathord{\text{Bool}}, \mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{\_}} \mapsto \left(1, 0\right), \left(\mathord{\text{Sum.elim}}\left(\left(\mathord{\text{cond}}\left(\mathord{\cdot}, \left(\mathord{\text{bicharacter}}, 1\right), \left(1, -\mathord{\text{star}}\left(\mathord{\text{bicharacter}}\right)\right)\right)\right), \left(a\left(\mathord{\cdot}\right), 0\right)\right)\right)\right)
$$

**Lean declaration (line 166)**

```lean
noncomputable def _root_.paddingTuple bicharacter := @Sum.elim Bool _ _ (fun _ ↦ (1, 0))
    (Sum.elim (cond · (bicharacter, 1) (1, -star bicharacter)) (a ·, 0))
```

## Lean context

```lean
open Complex Finite LatticeForm Finset Fint Function Module MvPolynomial NNReal NumberField
  PeriodMap Submodule thetaSpace

variable {V E k K : Type} [FinComplexSpace V] {v} [Field E] [CMBase E] {D : PEL E} {g ℓ} (x :
  ThetaTorus D g ℓ V) [Fintype K] (a : K → 𝓞 E) {μ μ' : K → D.T} {w t} (p : K → 𝓞 E × 𝓞 E)

namespace ThetaTorus

attribute [-simp] iInf_neg map_eq_zero map_smul nsmul_eq_mul

attribute [local simp] thetaShift_apply exp_add exp_neg Ideal.Quotient.eq_zero_iff_mem map_eval
  PeriodMap.torsionLift bicharacter thetaCoord_ne_zero periodPoint
  PeriodMap.sub_mem_periodLattice_iff adjoint thetaProduct Valuation.pos_iff canonicalMultiplier
  div_eq_inv_mul mul_pow thetaNorm_pow thetaRanks
```
