# Mathematical notes on `NormalizationPullback.lean`

Source file `src/Lib/Cohomology/ProjectiveLine/NormalizationPullback.lean`

Declarations identified: 35.
Declarations shown in the original Lean: 11.

See the Lean context at the end for file-level parameters and notation.

> Known result: The Kummer sequence, the Chern class of O(1) and the projective line formula
> (tilted O/p coefficients). Here the formula H(P¹×S) = H(S) ⊕ H(S)·η is given in Leray–Hirsch form
> for a coefficient theory on test rings. For tilted O/p coefficients it comes from the perfected
> projective line, glued from two perfect discs. Source: SGA 4½; SGA 5 VII (Jouanolou); Milne, Étale
> Cohomology VI.10; Scholze, p-adic Hodge theory for rigid-analytic varieties.
> 
> Comparison of cohomology theories by duality, using a diagonal kernel on products of P¹. For torsion
> coefficient theories in which the projective line is computed, a class supported on the diagonal of
> (P¹)^d carries finiteness and comparison from the point to standard étale charts over affine space.
> Source: for the known theorems, SGA 4, SGA 4½ Finitude/Dualité; Faltings, Scholze primitive
> comparison; the route is in the spirit of Dold–Puppe dualisability.
> 
> Part of: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles (known
> result; see Lib.Cohomology.PointClass.GaloisRep).
> 
> This file: Projective line formula for tilted O/p coefficients via a left inverse of cup with η.
> Projective line formula for mod-l cohomology over bases mapping to fields or C_p. Loci keeping
> coincidences among finitely many maps to a proper functor form a cover. Comparison property for
> opens of affine space in (P¹)^d and standard étale charts. Pull-back along a finite linear
> projection to projective space is injective (transfer).

## `TotalH.bijective_of_two_triangles`

> Take two exact triangles of additive groups through I: W → I → B → W (maps b, c, a) and K →
> I → P → K (maps f, d, e). If d∘b is bijective, so is c∘f.

**Lemma**

For any parameter $K$, $P$, $I$, $W$, $B$, $a$, $e$, parameter of type $W \mathbin{\text{→+}} I$ $b$, parameter of type $I \mathbin{\text{→+}} B$ $c$, parameter of type $I \mathbin{\text{→+}} P$ $d$, parameter of type $K \mathbin{\text{→+}} I$ $f$, parameter of type $\mathord{\text{Function.Bijective}}\left(\mathord{\text{d.comp}}\left(b\right)\right)$ $t$, assuming an instance of $\mathord{\text{AddGroup}}\left(K\right)$ is available and an instance of $\mathord{\text{AddGroup}}\left(P\right)$ is available and an instance of $\mathord{\text{AddGroup}}\left(I\right)$ is available and an instance of $\mathord{\text{AddGroup}}\left(W\right)$ is available and an instance of $\mathord{\text{AddGroup}}\left(B\right)$ is available and $\mathord{\text{Function.Exact}}\left(a, b\right)$ holds and ($\mathord{\text{Function.Exact}}\left(b, c\right)$ holds and $\mathord{\text{Function.Exact}}\left(c, a\right)$ holds) (denoted by $h$) and $\mathord{\text{Function.Exact}}\left(d, e\right)$ holds and ($\mathord{\text{Function.Exact}}\left(e, f\right)$ holds and $\mathord{\text{Function.Exact}}\left(f, d\right)$ holds) (denoted by $k$), $\mathord{\text{Function.Bijective}}\left(\mathord{\text{c.comp}}\left(f\right)\right)$ holds.

$$
\begin{gathered}
\forall\, K, P, I, W, B, a, e,\; \left[\mathord{\text{AddGroup}}\left(K\right)\right],\; \left[\mathord{\text{AddGroup}}\left(P\right)\right],\; \left[\mathord{\text{AddGroup}}\left(I\right)\right],\; \left[\mathord{\text{AddGroup}}\left(W\right)\right],\; \left[\mathord{\text{AddGroup}}\left(B\right)\right],\; b : W \mathbin{\text{→+}} I,\; c : I \mathbin{\text{→+}} B,\; d : I \mathbin{\text{→+}} P,\; f : K \mathbin{\text{→+}} I,\; h : \mathord{\text{Function.Exact}}\left(a, b\right) \land \mathord{\text{Function.Exact}}\left(b, c\right) \land \mathord{\text{Function.Exact}}\left(c, a\right),\; k : \mathord{\text{Function.Exact}}\left(d, e\right) \land \mathord{\text{Function.Exact}}\left(e, f\right) \land \mathord{\text{Function.Exact}}\left(f, d\right),\; t : \mathord{\text{Function.Bijective}}\left(\mathord{\text{d.comp}}\left(b\right)\right), \\
\mathord{\text{Function.Bijective}}\left(\mathord{\text{c.comp}}\left(f\right)\right)
\end{gathered}
$$

**Lean declaration (line 46)**

```lean
lemma TotalH.bijective_of_two_triangles {K P I W B a e} [AddGroup K] [AddGroup P] [AddGroup I]
  [AddGroup W] [AddGroup B] {b : W →+ I} {c : I →+ B} {d : I →+ P} {f : K →+ I} (h : Function.Exact
  a b ∧ Function.Exact b c ∧ Function.Exact c a) (k : Function.Exact d e ∧ Function.Exact e f ∧
  Function.Exact f d) (t : Function.Bijective (d.comp b)) : Function.Bijective (c.comp f)
```

## `toda_squares`

> Let i be injective, iδ' = δi, δz = 0, with f, α, α₁, κ compatible with S, T, and η ∈
> Ext²(S₃, T₁) the product of their classes along n. There are j: B → S₃, y: Z₀ → K, ω ∈
> Ext(B, K) such that sj lifts along r whenever gi = gδ = 0 and rg is f followed by S₂ → S₃
> and s; and, after any exact Φ with Φ(coker i) acyclic for F, s ↦ ωs is onto and j^*(ηm) = ωs
> implies (κz)^*m = y^*s.

**Lemma**

For any parameter of type $W' \longrightarrow W$ $i$, parameter $\mathord{\text{δ'}}$, $\delta$, parameter of type $\mathord{\text{\_}} \longrightarrow W$ $z$, parameter of type $\mathord{\text{S.ShortExact}}$ $\mathord{\text{k₁}}$, parameter of type $\mathord{\text{T.ShortExact}}$ $\mathord{\text{k₂}}$, parameter $f$, $\alpha$, $\kappa$, $n$, $\mathord{\text{α₁}}$, assuming an instance of $\mathord{\text{Mono}}\left(i\right)$ is available and $\mathord{\text{δ'}} \gg i$ equals $i \gg \delta$ (denoted by $w$) and $z \gg \delta$ equals $0$ (denoted by $o$) and $\mathord{\text{α₁}} \gg \mathord{\text{S.f}}$ equals $i \gg f$ (denoted by $\mathord{\text{e₁}}$) and $\delta \gg f$ equals $0$ (denoted by $\mathord{\text{e₂}}$) and $\mathord{\text{δ'}} \gg \alpha$ equals $i \gg \kappa \gg \mathord{\text{T.f}}$ (denoted by $\mathord{\text{e₃}}$) and $\mathord{\text{α₁}} \gg n$ equals $\alpha \gg \mathord{\text{T.g}}$ (denoted by $\mathord{\text{n₁}}$), There exists parameter $B$, $K$ such that There exists parameter of type $B \longrightarrow \mathord{\text{S.X₃}}$ $j$, parameter of type $\mathord{\text{Z₀}} \longrightarrow K$ $y$ such that There exists parameter $\omega$ such that (For any parameter $Q$, $R$, $g$, parameter of type $Q \longrightarrow R$ $r$, parameter $s$, if $i \gg g$ equals $0$ and $\delta \gg g$ equals $0$ and $g \gg r$ equals $f \gg \mathord{\text{S.g}} \gg s$, then There exists parameter $t$ such that $t \gg r$ equals $j \gg s$) and (For any parameter $E$, parameter of type $\mathord{\text{\_}} \mathbin{\text{⥤}} \mathord{\text{AbFunctor}}\left(E\right)$ $\Phi$, parameter $F$, assuming an instance of $\mathord{\text{Category}}\left(E\right)$ is available and an instance of $\mathord{\text{IsExactFunctor}}\left(\Phi\right)$ is available, if (For any parameter $n$, $\mathord{\text{Subsingleton}}\left(H\left(\Phi\left(\mathord{\text{cokernel}}\left(i\right)\right), F, n\right)\right)$ holds), then (For any parameter $N$, parameter of type $N \longrightarrow \mathord{\text{\_}}$ $\tau$, parameter $m$, $s$, if $\mathord{\text{comp}}\left(\left(F := F\right), \mathord{\text{.homClass}}\left(\mathord{\text{Φ.map}}\left(j\right)\right), \mathord{\text{comp}}\left(\mathord{\text{.map}}\left(\Phi, \mathord{\text{k₁.extClass.comp}}\left(\mathord{\text{H.map}}\left(\mathord{\text{\_}}, n, 1, \mathord{\text{k₂.extClass}}\right), \mathord{\text{rfl}}\right).\mathord{\text{toTotalH}}\right), m\right)\right)$ equals $\mathord{\text{comp}}\left(\mathord{\text{.map}}\left(\Phi, \omega\right), s\right)$, then $\mathord{\text{comp}}\left(\mathord{\text{.homClass}}\left(\tau \gg \mathord{\text{Φ.map}}\left(z \gg \kappa\right)\right), m\right)$ equals $\mathord{\text{comp}}\left(\mathord{\text{.homClass}}\left(\tau \gg \mathord{\text{Φ.map}}\left(y\right)\right), s\right)$) and $\mathord{\text{Function.Surjective}}\left(\mathord{\text{comp}}\left(\left(F := F\right), \mathord{\text{.map}}\left(\Phi, \omega\right)\right)\right)$ holds).

$$
\begin{gathered}
\forall\, i : W' \longrightarrow W,\; \left[\mathord{\text{Mono}}\left(i\right)\right],\; \mathord{\text{δ'}}, \delta,\; w : \mathord{\text{δ'}} \gg i = i \gg \delta,\; z : \mathord{\text{\_}} \longrightarrow W,\; o : z \gg \delta = 0,\; \mathord{\text{k₁}} : \mathord{\text{S.ShortExact}},\; \mathord{\text{k₂}} : \mathord{\text{T.ShortExact}},\; f, \alpha, \kappa, n, \mathord{\text{α₁}},\; \mathord{\text{e₁}} : \mathord{\text{α₁}} \gg \mathord{\text{S.f}} = i \gg f,\; \mathord{\text{e₂}} : \delta \gg f = 0,\; \mathord{\text{e₃}} : \mathord{\text{δ'}} \gg \alpha = i \gg \kappa \gg \mathord{\text{T.f}},\; \mathord{\text{n₁}} : \mathord{\text{α₁}} \gg n = \alpha \gg \mathord{\text{T.g}}, \\
\exists\, B, K,\quad \exists\, j : B \longrightarrow \mathord{\text{S.X₃}},\;y : \mathord{\text{Z₀}} \longrightarrow K,\quad \exists\, \omega,\quad \left(\forall\, Q, R, g,\;r : Q \longrightarrow R,\;s,\quad i \gg g = 0 \Longrightarrow \delta \gg g = 0 \Longrightarrow g \gg r = f \gg \mathord{\text{S.g}} \gg s \Longrightarrow \left(\exists\, t,\quad t \gg r = j \gg s\right)\right) \land \left(\forall\, E,\;\left[\mathord{\text{Category}}\left(E\right)\right],\;\Phi : \mathord{\text{\_}} \mathbin{\text{⥤}} \mathord{\text{AbFunctor}}\left(E\right),\;\left[\mathord{\text{IsExactFunctor}}\left(\Phi\right)\right],\;F,\quad \left(\forall\, n,\quad \mathord{\text{Subsingleton}}\left(H\left(\Phi\left(\mathord{\text{cokernel}}\left(i\right)\right), F, n\right)\right)\right) \Longrightarrow \left(\forall\, N,\;\tau : N \longrightarrow \mathord{\text{\_}},\;m, s,\quad \mathord{\text{comp}}\left(\left(F := F\right), \mathord{\text{.homClass}}\left(\mathord{\text{Φ.map}}\left(j\right)\right), \mathord{\text{comp}}\left(\mathord{\text{.map}}\left(\Phi, \mathord{\text{k₁.extClass.comp}}\left(\mathord{\text{H.map}}\left(\mathord{\text{\_}}, n, 1, \mathord{\text{k₂.extClass}}\right), \mathord{\text{rfl}}\right).\mathord{\text{toTotalH}}\right), m\right)\right) = \mathord{\text{comp}}\left(\mathord{\text{.map}}\left(\Phi, \omega\right), s\right) \Longrightarrow \mathord{\text{comp}}\left(\mathord{\text{.homClass}}\left(\tau \gg \mathord{\text{Φ.map}}\left(z \gg \kappa\right)\right), m\right) = \mathord{\text{comp}}\left(\mathord{\text{.homClass}}\left(\tau \gg \mathord{\text{Φ.map}}\left(y\right)\right), s\right)\right) \land \mathord{\text{Function.Surjective}}\left(\mathord{\text{comp}}\left(\left(F := F\right), \mathord{\text{.map}}\left(\Phi, \omega\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 61)**

```lean
lemma toda_squares {i : W' ⟶ W} [Mono i] {δ' δ} (w : δ' ≫ i = i ≫ δ) (z : _ ⟶ W) (o : z ≫ δ = 0)
  (k₁ : S.ShortExact) (k₂ : T.ShortExact) f α κ n α₁ (e₁ : α₁ ≫ S.f = i ≫ f) (e₂ : δ ≫ f = 0) (e₃ :
  δ' ≫ α = i ≫ κ ≫ T.f) (n₁ : α₁ ≫ n = α ≫ T.g) : ∃ B K, ∃ (j : B ⟶ S.X₃) (y : Z₀ ⟶ K), ∃ ω,
  (∀ Q R g (r : Q ⟶ R) s, i ≫ g = 0 → δ ≫ g = 0 → g ≫ r = f ≫ S.g ≫ s → ∃ t, t ≫ r = j ≫ s) ∧ ∀ E
  [Category E] (Φ : _ ⥤ AbFunctor E) [IsExactFunctor Φ] F, (∀ n, Subsingleton (H (Φ (cokernel i)) F
  n)) → (∀ N (τ : N ⟶ _) m s, comp (F := F) (.homClass (Φ.map j)) (comp (.map Φ (k₁.extClass.comp
  (H.map _ n 1 k₂.extClass) rfl).toTotalH) m) = comp (.map Φ ω) s → comp (.homClass (τ ≫ Φ.map (z ≫
  κ))) m = comp (.homClass (τ ≫ Φ.map y)) s) ∧ Function.Surjective (comp (F := F) (.map Φ ω))
```

## `TorsionCoeff.sliceEquiv_mulClass`

**Lemma**

For any parameter of type $\mathord{\text{TotalH}}\left(S, \mathord{\text{\_}}\right)$ $v$, $\mathord{\text{sliceEquiv}}\left(\mathord{\text{M.mulClass}}\left(\mathord{\text{etaClass}}\left(g\right).\mathord{\text{toTotalH}}, v\right)\right)$ equals $\mathord{\text{comp}}\left(\mathord{\text{.map}}\left(\mathord{\text{restrictAlong}}\left(\mathord{\text{\_}}\right), v\right), \mathord{\text{M.cupClass.toTotalH}}\right)$.

$$
\begin{gathered}
\forall\, v : \mathord{\text{TotalH}}\left(S, \mathord{\text{\_}}\right), \\
\mathord{\text{sliceEquiv}}\left(\mathord{\text{M.mulClass}}\left(\mathord{\text{etaClass}}\left(g\right).\mathord{\text{toTotalH}}, v\right)\right) = \mathord{\text{comp}}\left(\mathord{\text{.map}}\left(\mathord{\text{restrictAlong}}\left(\mathord{\text{\_}}\right), v\right), \mathord{\text{M.cupClass.toTotalH}}\right)
\end{gathered}
$$

**Lean declaration (line 95)**

```lean
lemma TorsionCoeff.sliceEquiv_mulClass (v : TotalH S _) : sliceEquiv
  (M.mulClass (etaClass g).toTotalH v) = comp (.map (restrictAlong _) v) M.cupClass.toTotalH
```

## `etaAt_swap`

> Let S be flat and x a class on S ⊗ ℤ[P¹] with coefficients in the theory Θ whose pull-back
> along the base point (1:1) vanishes. Then (q^*x)·η_r = (r^*x)·η_q for all sections q, r of
> P¹, η_r the pull-back of `etaClass` along r.

This declaration is shown in the original Lean. Unsupported term let.

**Lean declaration (line 103)**

```lean
lemma etaAt_swap x : let t q : S ⟶ abTensor S _ := tensorPoint (freeAbSectionMap q) S
  let o q r := comp (pullbackAlong (t q) x) (Θ.etaAt (freeAbSectionMap r)).toTotalH
  pullbackAlong (t (basePt g)) x = 0 → ∀ q r, o q r = o r q := by
  intro t o k
  have D q r := (exists_etaClass_supported_diagonal ..).elim fun J ⟨z, ξ, e⟩ ↦ have c a :=
      (Θ.mulClass_congr_of_eq_on_zeros J ξ (a := t a) (a' := t r) · x ▸ Θ.mulClass_eq_comp_etaAt _ _
      e _); c q (by ext; exact congr(_ ⊗ₜ .of $(z · ·))) ▸ c r (by simp)
  simpa [by simpa [k, Θ.comp_etaAt_basePt] using (D · (basePt _))] using D
```

## `line_formula_of_mulClass_injective`

> Let S be flat. Suppose v ↦ v·η (`TorsionCoeff.mulClass`) is injective on total Ext(S, Θ), and
> its image contains every x for which, over the points of P¹, (`sliceEquiv` x)·η is x
> followed by `TorsionCoeff.cupClass`. Then the projective line formula holds at S.

**Lemma**

For any parameter of type $\mathord{\text{Function.Injective}}\left(\mathord{\text{Θ.mulClass}}\left(\left(S := S\right), \mathord{\text{etaClass}}\left(g\right).\mathord{\text{toTotalH}}\right)\right)$ $i$, assuming For any parameter $x$, if $\mathord{\text{Θ.onElements.mulClass}}\left(\left(S := \mathord{\text{\_}} \mathbin{\text{⋙}} S\right), \mathord{\text{etaClass}}\left(\mathord{\text{\_}}\right).\mathord{\text{toTotalH}}, \mathord{\text{sliceEquiv}}\left(x\right)\right)$ equals $\mathord{\text{comp}}\left(\mathord{\text{.map}}\left(\mathord{\text{restrictAlong}}\left(\mathord{\text{\_}}\right), x\right), \mathord{\text{Θ.cupClass.toTotalH}}\right)$, then $x$ belongs to $\mathord{\text{Θ.mulClass}}\left(\mathord{\text{etaClass}}\left(g\right).\mathord{\text{toTotalH}}\right).\mathord{\text{range}}$ (denoted by $s$), $\mathord{\text{IsLerayHirschBasis}}\left(\mathord{\text{Θ.lineBasis}}, S\right)$ holds.

$$
\begin{gathered}
\forall\, i : \mathord{\text{Function.Injective}}\left(\mathord{\text{Θ.mulClass}}\left(\left(S := S\right), \mathord{\text{etaClass}}\left(g\right).\mathord{\text{toTotalH}}\right)\right),\; s : \forall\, x,\quad \mathord{\text{Θ.onElements.mulClass}}\left(\left(S := \mathord{\text{\_}} \mathbin{\text{⋙}} S\right), \mathord{\text{etaClass}}\left(\mathord{\text{\_}}\right).\mathord{\text{toTotalH}}, \mathord{\text{sliceEquiv}}\left(x\right)\right) = \mathord{\text{comp}}\left(\mathord{\text{.map}}\left(\mathord{\text{restrictAlong}}\left(\mathord{\text{\_}}\right), x\right), \mathord{\text{Θ.cupClass.toTotalH}}\right) \Longrightarrow x \in \mathord{\text{Θ.mulClass}}\left(\mathord{\text{etaClass}}\left(g\right).\mathord{\text{toTotalH}}\right).\mathord{\text{range}}, \\
\mathord{\text{IsLerayHirschBasis}}\left(\mathord{\text{Θ.lineBasis}}, S\right)
\end{gathered}
$$

**Lean declaration (line 115)**

```lean
lemma line_formula_of_mulClass_injective (i : Function.Injective (Θ.mulClass (S :=
  S) (etaClass g).toTotalH)) (s : ∀ x, Θ.onElements.mulClass (S := _ ⋙
  S) (etaClass _).toTotalH (sliceEquiv x) = comp (.map (restrictAlong _) x) Θ.cupClass.toTotalH →
  x ∈ (Θ.mulClass (etaClass g).toTotalH).range) : IsLerayHirschBasis Θ.lineBasis
  S
```

## `hasLineFormula_tiltTheory`

> Projective line formula H(P¹ × N) = H(N) ⊕ ηH(N), for all N, in the theory `tiltTheory`
> of ℓ-adic tests S with coefficients S^♭ ⊗ M; here A maps to ℂ_ℓ, and M is an O^♭-module
> satisfying the acyclicity hypothesis of that theory.
> 
> Known result: Kummer sequence, Chern class of O(1), projective line formula (tilted O/p
> coefficients).

**Lemma**

For any parameter $M$, parameter $\mathord{\text{ac}}$, assuming an instance of $\mathord{\text{Algebra}}\left(A, \mathord{\text{ℂ\_}}\left[\mathord{\text{ℓ}}\right]\right)$ is available, $\mathord{\text{tiltTheory}}\left(A, M, \mathord{\text{ac}}\right).\mathord{\text{HasLineFormula}}$ holds.

$$
\begin{gathered}
\forall\, M,\; \left[\mathord{\text{Algebra}}\left(A, \mathord{\text{ℂ\_}}\left[\mathord{\text{ℓ}}\right]\right)\right],\; \mathord{\text{ac}}, \\
\mathord{\text{tiltTheory}}\left(A, M, \mathord{\text{ac}}\right).\mathord{\text{HasLineFormula}}
\end{gathered}
$$

**Lean declaration (line 143)**

```lean
lemma hasLineFormula_tiltTheory M [Algebra A ℂ_[ℓ]] ac : (tiltTheory A M ac).HasLineFormula
```

## `line_formula_of_basis`

> Let θ be a family of self-extension classes of the coefficient of Θ over the points of P¹,
> one of them `TorsionCoeff.cupClass`. If `lerayHirsch` for θ is bijective at ℤ[pt] and at
> ℤ[P¹], the projective line formula holds at ℤ[pt].

**Lemma**

For any parameter of type $\mathord{\text{Theory}}\left(g\right)$ $\Theta$, parameter $I$, parameter of type $I \to \mathbb{N}$ $d$, parameter of type $\forall\, i,\quad H\left(\mathord{\text{restrictAlong}}\left(\mathord{\text{\_}}, \mathord{\text{Θ.F}}\right), \mathord{\text{\_}}, d\left(i\right)\right)$ $\theta$, parameter $i$, parameter of type $\mathord{\text{IsLerayHirschBasis}}\left(\theta, \mathord{\text{freeAb}}\left(\mathord{\text{pointFunctor}}\left(\mathord{\text{\_}}\right)\right)\right)$ $h$, parameter of type $\mathord{\text{IsLerayHirschBasis}}\left(\theta, \mathord{\text{freeAb}}\left(\mathord{\text{projLineAlong}}\left(g\right)\right)\right)$ $h'$, assuming $\theta\left(i\right).\mathord{\text{toTotalH}}$ equals $\mathord{\text{Θ.cupClass.toTotalH}}$ (denoted by $\mathord{\text{hi}}$), $\mathord{\text{IsLerayHirschBasis}}\left(\mathord{\text{Θ.lineBasis}}, \mathord{\text{freeAb}}\left(\mathord{\text{pointFunctor}}\left(\mathord{\text{\_}}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \Theta : \mathord{\text{Theory}}\left(g\right),\; I,\; d : I \to \mathbb{N},\; \theta : \forall\, i,\quad H\left(\mathord{\text{restrictAlong}}\left(\mathord{\text{\_}}, \mathord{\text{Θ.F}}\right), \mathord{\text{\_}}, d\left(i\right)\right),\; i,\; \mathord{\text{hi}} : \theta\left(i\right).\mathord{\text{toTotalH}} = \mathord{\text{Θ.cupClass.toTotalH}},\; h : \mathord{\text{IsLerayHirschBasis}}\left(\theta, \mathord{\text{freeAb}}\left(\mathord{\text{pointFunctor}}\left(\mathord{\text{\_}}\right)\right)\right),\; h' : \mathord{\text{IsLerayHirschBasis}}\left(\theta, \mathord{\text{freeAb}}\left(\mathord{\text{projLineAlong}}\left(g\right)\right)\right), \\
\mathord{\text{IsLerayHirschBasis}}\left(\mathord{\text{Θ.lineBasis}}, \mathord{\text{freeAb}}\left(\mathord{\text{pointFunctor}}\left(\mathord{\text{\_}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 207)**

```lean
lemma line_formula_of_basis (Θ : Theory g) {I} {d : I → ℕ} (θ : ∀ i, H (restrictAlong _ Θ.F) _ (d
  i)) i (hi : (θ i).toTotalH = Θ.cupClass.toTotalH) (h : IsLerayHirschBasis θ (freeAb (pointFunctor
  _))) (h' : IsLerayHirschBasis θ (freeAb (projLineAlong g))) : IsLerayHirschBasis Θ.lineBasis
  (freeAb (pointFunctor _))
```

## `etaOneClass`

> For a test c over A, the class η·1 in H² with locally constant ℤ/ℓ coefficients, pulled back
> to the functor (B, x ∈ P¹(B)) ↦ Hom(c, B).

**Definition**

Given parameter $c$, define $\mathord{\text{etaOneClass}}\left(c\right)$ as $\mathord{\text{H.map}}\left(\mathord{\text{\_}}, \mathord{\text{freeAb.map}}\left(\mathord{\text{toUnit}}\left(\mathord{\text{testOfPoint}}\left(A, \mathord{\text{\_}}\right) \mathbin{\text{⋙}} \mathord{\text{reprBy}}\left(c\right)\right)\right), 2, \mathord{\text{.map}}\left(\mathord{\text{\_}}, \mathord{\text{oneLocConst}}, 2, \mathord{\text{Theory.locallyConstant.cupClass}}\right)\right)$.

$$
\mathord{\text{etaOneClass}}\left(c\right) = \mathord{\text{H.map}}\left(\mathord{\text{\_}}, \mathord{\text{freeAb.map}}\left(\mathord{\text{toUnit}}\left(\mathord{\text{testOfPoint}}\left(A, \mathord{\text{\_}}\right) \mathbin{\text{⋙}} \mathord{\text{reprBy}}\left(c\right)\right)\right), 2, \mathord{\text{.map}}\left(\mathord{\text{\_}}, \mathord{\text{oneLocConst}}, 2, \mathord{\text{Theory.locallyConstant.cupClass}}\right)\right)
$$

**Lean declaration (line 219)**

```lean
def etaOneClass c := H.map _ (freeAb.map (toUnit (testOfPoint A _ ⋙ reprBy c))) 2
  (.map _ oneLocConst 2 Theory.locallyConstant.cupClass)
```

## `pull_etaOneClass`

**Lemma**

For any parameter $T$, $c$, parameter of type $\mathord{\text{pointFunctor}}\left(C\right) \longrightarrow g \mathbin{\text{⋙}} \mathord{\text{reprBy}}\left(c\right)$ $u$, $\mathord{\text{comp}}\left(\mathord{\text{Comparison.restrict}}\left(\mathord{\text{Functor.Elements.precomp}}\left(g, \mathord{\text{\_}}\right), \mathord{\text{\_}}\right).\mathord{\text{pull}}\left(\mathord{\text{freeAbMap}}\left(\mathord{\text{elementsProj}}\left(\mathord{\text{\_}}\right).\mathord{\text{whiskerLeft}}\left(u\right)\right), 2, \mathord{\text{etaOneClass}}\left(c\right)\right).\mathord{\text{toTotalH}}, T\right)$ equals $\mathord{\text{pullbackAlong}}\left(\mathord{\text{oneLocConst}}\left(\left(g := \mathord{\text{elementsProj}}\left(\mathord{\text{\_}}\right) \mathbin{\text{⋙}} g\right)\right), \mathord{\text{comp}}\left(T, \mathord{\text{M.cupClass.toTotalH}}\right)\right)$.

$$
\begin{gathered}
\forall\, T, c,\; u : \mathord{\text{pointFunctor}}\left(C\right) \longrightarrow g \mathbin{\text{⋙}} \mathord{\text{reprBy}}\left(c\right), \\
\mathord{\text{comp}}\left(\mathord{\text{Comparison.restrict}}\left(\mathord{\text{Functor.Elements.precomp}}\left(g, \mathord{\text{\_}}\right), \mathord{\text{\_}}\right).\mathord{\text{pull}}\left(\mathord{\text{freeAbMap}}\left(\mathord{\text{elementsProj}}\left(\mathord{\text{\_}}\right).\mathord{\text{whiskerLeft}}\left(u\right)\right), 2, \mathord{\text{etaOneClass}}\left(c\right)\right).\mathord{\text{toTotalH}}, T\right) = \mathord{\text{pullbackAlong}}\left(\mathord{\text{oneLocConst}}\left(\left(g := \mathord{\text{elementsProj}}\left(\mathord{\text{\_}}\right) \mathbin{\text{⋙}} g\right)\right), \mathord{\text{comp}}\left(T, \mathord{\text{M.cupClass.toTotalH}}\right)\right)
\end{gathered}
$$

**Lean declaration (line 222)**

```lean
lemma pull_etaOneClass {T c} (u : pointFunctor C ⟶ g ⋙ reprBy c) :
  comp ((Comparison.restrict (Functor.Elements.precomp g _) _).pull
  (freeAbMap ((elementsProj _).whiskerLeft u)) 2 (etaOneClass c)).toTotalH T =
  pullbackAlong (oneLocConst (g := elementsProj _ ⋙ g)) (comp T M.cupClass.toTotalH)
```

## `TestOver.resScalars`

> For an A-algebra k that is a field, the restriction of scalars functor from test k-algebras to
> test A-algebras.

**Definition**

define $\mathord{\text{TestOver.resScalars}}$ as $\mathord{\text{ObjectProperty.lift}}\left(\mathord{\text{\_}}, \mathord{\text{ObjectProperty.ι}}\left(\mathord{\text{\_}}\right) \mathbin{\text{⋙}} \mathord{\text{restrictAlg}}\,\ldots, \left(\mathord{\cdot}.2\right)\right)$ with values of type $\mathord{\text{TestOver}}\left(k\right) \mathbin{\text{⥤}} \mathord{\text{TestOver}}\left(A\right)$.

$$
\mathord{\text{TestOver.resScalars}} = \mathord{\text{ObjectProperty.lift}}\left(\mathord{\text{\_}}, \mathord{\text{ObjectProperty.ι}}\left(\mathord{\text{\_}}\right) \mathbin{\text{⋙}} \mathord{\text{restrictAlg}}\,\ldots, \left(\mathord{\cdot}.2\right)\right)
$$

**Lean declaration (line 235)**

```lean
def TestOver.resScalars : TestOver k ⥤ TestOver A :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ restrictAlg ..) (·.2)
```

## `TestOver.structurePt`

> On test k-algebras B, the map from the point to the functor B ↦ Hom_A(k, B) that picks the
> structure map k → B.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 240)**

```lean
def TestOver.structurePt [IsAlgClosed k] :
  pointFunctor _ ⟶ resScalars A k ⋙ reprBy ⟨of A k, isTest_of_preValuationRing⟩ := sectionMap
  ⟨fun B ↦ ⟨⟨CommAlg.homOfRingHom _ (by tauto)⟩⟩, (congr(⟨⟨$(by ext; apply ·.1.1.2)⟩⟩))⟩
```

## `hasUnivPoints_structurePt`

**Lemma**

assuming an instance of $\mathord{\text{IsAlgClosed}}\left(k\right)$ is available, $\mathord{\text{Comparison.restrict}}\left(\mathord{\text{TestOver.resScalars}}\left(A, k\right), \mathord{\text{Theory.locallyConstant.F}}\right).\mathord{\text{HasUnivPoints}}\left(\mathord{\text{TestOver.structurePt}}\left(A, k\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{IsAlgClosed}}\left(k\right)\right], \\
\mathord{\text{Comparison.restrict}}\left(\mathord{\text{TestOver.resScalars}}\left(A, k\right), \mathord{\text{Theory.locallyConstant.F}}\right).\mathord{\text{HasUnivPoints}}\left(\mathord{\text{TestOver.structurePt}}\left(A, k\right)\right)
\end{gathered}
$$

**Lean declaration (line 244)**

```lean
lemma hasUnivPoints_structurePt [IsAlgClosed k] : (Comparison.restrict (TestOver.resScalars A k)
  Theory.locallyConstant.F).HasUnivPoints (TestOver.structurePt A k)
```

## `TestOver.ofSelf`

> The absolutely integrally closed valuation ring A, viewed as a test over itself.

**Abbreviation**

Given parameter $A$, $A$ is a commutative ring, an instance of $\mathord{\text{IsAICLocal}}\left(A\right)$ is available, an instance of $\mathord{\text{PreValuationRing}}\left(A\right)$ is available, define $\mathord{\text{TestOver.ofSelf}}\left(A\right)$ as $\left\langle \mathord{\text{of}}\left(A, A\right), \mathord{\text{isTest\_of\_preValuationRing}} \right\rangle$ with values of type $\mathord{\text{TestOver}}\left(A\right)$.

$$
\mathord{\text{TestOver.ofSelf}}\left(A\right) = \left\langle \mathord{\text{of}}\left(A, A\right), \mathord{\text{isTest\_of\_preValuationRing}} \right\rangle
$$

**Lean declaration (line 251)**

```lean
abbrev TestOver.ofSelf (A) [CommRing A] [IsAICLocal A] [PreValuationRing A] : TestOver A :=
  ⟨of A A, isTest_of_preValuationRing⟩
```

## `pointMap_ofSelf_bijective`

**Lemma**

For any parameter $A$, assuming $A$ is a commutative ring and an instance of $\mathord{\text{IsAICLocal}}\left(A\right)$ is available and an instance of $\mathord{\text{PreValuationRing}}\left(A\right)$ is available, $\mathord{\text{AllBijective}}\left(\left(\mathord{@}\mathord{\text{pointMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{pointFunctor}}\left(\mathord{\text{\_}}\right), \mathord{\text{TestOver.ofSelf}}\left(A\right), \left\langle  \right\rangle, \mathord{\cdot}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, A,\; \left[\mathord{\text{CommRing}}\left(A\right)\right],\; \left[\mathord{\text{IsAICLocal}}\left(A\right)\right],\; \left[\mathord{\text{PreValuationRing}}\left(A\right)\right], \\
\mathord{\text{AllBijective}}\left(\left(\mathord{@}\mathord{\text{pointMap}}\left(\mathord{\text{\_}}, \mathord{\text{\_}}, \mathord{\text{pointFunctor}}\left(\mathord{\text{\_}}\right), \mathord{\text{TestOver.ofSelf}}\left(A\right), \left\langle  \right\rangle, \mathord{\cdot}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 254)**

```lean
lemma pointMap_ofSelf_bijective {A} [CommRing A] [IsAICLocal A] [PreValuationRing A] :
  AllBijective (@pointMap _ _ (pointFunctor _) (TestOver.ofSelf A) ⟨⟩
  ·)
```

## `hasLineFormula_of_cupClass_ne_zero`

> Let A be a valuation ring whose non-zero elements are units in all g(d), and M a coefficient
> along g with multiplication by η non-zero on the cohomology of the point. Then the
> projective line formula holds for locally constant ℤ/ℓ-valued functions on tests over A.

**Lemma**

For any parameter of type $\forall\, d,\quad \forall\, a,\quad a \ne 0 \Longrightarrow \mathord{\text{IsUnit}}\left(\mathord{\text{algebraMap}}\left(A, g\left(d\right).1, a\right)\right)$ $\mathord{\text{hg}}$, parameter of type $\mathord{\text{TorsionCoeff}}\left(g\right)$ $M$, assuming it is not the case that (For any parameter $y$, $\mathord{\text{lerayHirsch}}\left(\mathord{\text{M.lineBasis}}, \mathord{\text{freeAb}}\left(\mathord{\text{pointFunctor}}\left(C\right)\right), \mathord{\text{.single}}\left(\mathord{\text{false}}, y\right)\right)$ equals $0$) (denoted by $\mathord{\text{ne}}$), $\mathord{\text{Theory.locallyConstant}}\left(\left(A := A\right).\mathord{\text{HasLineFormula}}\right)$ holds.

$$
\begin{gathered}
\forall\, \mathord{\text{hg}} : \forall\, d,\quad \forall\, a,\quad a \ne 0 \Longrightarrow \mathord{\text{IsUnit}}\left(\mathord{\text{algebraMap}}\left(A, g\left(d\right).1, a\right)\right),\; M : \mathord{\text{TorsionCoeff}}\left(g\right),\; \mathord{\text{ne}} : \neg \left(\forall\, y,\quad \mathord{\text{lerayHirsch}}\left(\mathord{\text{M.lineBasis}}, \mathord{\text{freeAb}}\left(\mathord{\text{pointFunctor}}\left(C\right)\right), \mathord{\text{.single}}\left(\mathord{\text{false}}, y\right)\right) = 0\right), \\
\mathord{\text{Theory.locallyConstant}}\left(\left(A := A\right).\mathord{\text{HasLineFormula}}\right)
\end{gathered}
$$

**Lean declaration (line 263)**

```lean
lemma hasLineFormula_of_cupClass_ne_zero (hg : ∀ d, ∀ a ≠ 0, IsUnit (algebraMap A (g d).1 a)) (M :
  TorsionCoeff g) (ne : ¬∀ y, lerayHirsch M.lineBasis (freeAb (pointFunctor C)) (.single false
  y) = 0) : Theory.locallyConstant (A := A).HasLineFormula
```

## `hasLineFormula_locallyConstant`

> Known result: projective line formula, here for locally constant coefficients.

**Lemma**

assuming an instance of $\mathord{\text{Algebra}}\left(A, \mathord{\text{ℂ\_}}\left[\mathord{\text{ℓ}}\right]\right)$ is available and an instance of $\mathord{\text{FaithfulSMul}}\left(A, \mathord{\text{ℂ\_}}\left[\mathord{\text{ℓ}}\right]\right)$ is available, $\mathord{\text{Theory.locallyConstant}}\left(\left(A := A\right).\mathord{\text{HasLineFormula}}\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Algebra}}\left(A, \mathord{\text{ℂ\_}}\left[\mathord{\text{ℓ}}\right]\right)\right],\; \left[\mathord{\text{FaithfulSMul}}\left(A, \mathord{\text{ℂ\_}}\left[\mathord{\text{ℓ}}\right]\right)\right], \\
\mathord{\text{Theory.locallyConstant}}\left(\left(A := A\right).\mathord{\text{HasLineFormula}}\right)
\end{gathered}
$$

**Lean declaration (line 293)**

```lean
lemma hasLineFormula_locallyConstant [Algebra A ℂ_[ℓ]] [FaithfulSMul A ℂ_[ℓ]] :
  Theory.locallyConstant (A := A).HasLineFormula
```

## `IsProperOver.isCohomDense_of_coincidences`

> Let P_i: Y → Z be finitely many maps, Z proper. U ⊂ Y is dense for Λ if it contains each
> point x in a test ring for which some geometric point z has P_i(z) = P_j(z) ⇒ P_i(x) =
> P_j(x) for all i, j.

**Lemma**

For any parameter $\Lambda$, $Y$, $Z$, $D$, $s$, parameter of type $\mathord{@}\mathord{\text{IsProperOver}}\left(Z, D, s\right)$ $h$, parameter $U$, $J$, parameter of type $J \to \left(Y \longrightarrow Z\right)$ $P$, assuming an instance of $\mathord{\text{Finite}}.\{\text{1}\}\left(J\right)$ is available and For any parameter $k$, parameter $z$, $B$, $x$, assuming $k$ is a field and an instance of $\mathord{\text{IsAlgClosed}}\left(k\right)$ is available, if $\left(P\left(\mathord{\cdot}, \mathord{\text{B.1}}, x\right)\right).\mathord{\text{FactorsThrough}}\left(\left(P\left(\mathord{\cdot}, \left\langle k \right\rangle, z\right)\right)\right)$ holds, then $x$ belongs to $U\left(B\right)$ (denoted by $H$), $\mathord{\text{IsCohomDense}}\left(\left(Y := \mathord{\text{testIncl.comp}}\left(Y\right)\right), \mathord{\text{locConstCoeff}}\left(\Lambda\right), U\right)$ holds.

$$
\begin{gathered}
\forall\, \Lambda, Y, Z, D, s,\; h : \mathord{@}\mathord{\text{IsProperOver}}\left(Z, D, s\right),\; U, J,\; \left[\mathord{\text{Finite}}.\{\text{1}\}\left(J\right)\right],\; P : J \to \left(Y \longrightarrow Z\right),\; H : \forall\, k,\;\left[\mathord{\text{Field}}\left(k\right)\right],\;\left[\mathord{\text{IsAlgClosed}}\left(k\right)\right],\;z, B, x,\quad \left(P\left(\mathord{\cdot}, \mathord{\text{B.1}}, x\right)\right).\mathord{\text{FactorsThrough}}\left(\left(P\left(\mathord{\cdot}, \left\langle k \right\rangle, z\right)\right)\right) \Longrightarrow x \in U\left(B\right), \\
\mathord{\text{IsCohomDense}}\left(\left(Y := \mathord{\text{testIncl.comp}}\left(Y\right)\right), \mathord{\text{locConstCoeff}}\left(\Lambda\right), U\right)
\end{gathered}
$$

**Lean declaration (line 308)**

```lean
lemma IsProperOver.isCohomDense_of_coincidences {Λ Y Z D s} (h : @IsProperOver Z D s) {U J}
  [Finite.{1} J] (P : J → (Y ⟶ Z)) (H : ∀ {k} [Field k] [IsAlgClosed k] z B x,
  (P · B.1 x).FactorsThrough (P · ⟨k⟩ z) → x ∈ U B) : IsCohomDense (Y := testIncl.comp Y)
  (locConstCoeff Λ) U
```

## `multihomIdeal`

> For rows r_i = (a_i, b_i), the ideal of B generated by φ(J) and (∏ b_i)·Σ_m φ(Φ_m) ∏
> a_i^{m_i} b_i^{deg_i Φ − m_i}, the multihomogenised Φ times all b_i.

This declaration is shown in the original Lean. Unsupported symbol {.

**Lean declaration (line 331)**

```lean
def multihomIdeal (Φ : MvPolynomial _ A) J (φ : A →+* B) (r : Fin d → B × B) :=
  span {(∑ m ∈ Φ.support, φ
  (Φ.coeff m) * ∏ i, (r i).1 ^ m i * (r i).2 ^ (Φ.degreeOf i - m i)) * ∏ i, (r i).2} ⊔ .map φ J
```

## `map_multihomIdeal`

**Lemma**

For any parameter $\Phi$, parameter $J$, parameter of type $A \mathbin{\text{→+*}} \mathord{\text{\_}}$ $\varphi$, parameter of type $B \mathbin{\text{→+*}} R$ $f$, parameter $r$, $r'$, parameter of type $\mathord{\text{Fin}}\left(d\right) \to \mathord{\text{Rˣ}}$ $l$, assuming For any parameter $i$, $\mathord{\text{.map}}\left(f, f, r\left(i\right)\right)$ equals $l\left(i\right).1 \cdot r'\left(i\right)$ (denoted by $h$), $\mathord{\text{multihomIdeal}}\left(\Phi, J, \varphi, r\right).\mathord{\text{map}}\left(f\right)$ equals $\mathord{\text{multihomIdeal}}\left(\Phi, J, \mathord{\text{f.comp}}\left(\varphi\right), r'\right)$.

$$
\begin{gathered}
\forall\, \Phi,\; J,\; \varphi : A \mathbin{\text{→+*}} \mathord{\text{\_}},\; f : B \mathbin{\text{→+*}} R,\; r, r',\; l : \mathord{\text{Fin}}\left(d\right) \to \mathord{\text{Rˣ}},\; h : \forall\, i,\quad \mathord{\text{.map}}\left(f, f, r\left(i\right)\right) = l\left(i\right).1 \cdot r'\left(i\right), \\
\mathord{\text{multihomIdeal}}\left(\Phi, J, \varphi, r\right).\mathord{\text{map}}\left(f\right) = \mathord{\text{multihomIdeal}}\left(\Phi, J, \mathord{\text{f.comp}}\left(\varphi\right), r'\right)
\end{gathered}
$$

**Lean declaration (line 335)**

```lean
lemma map_multihomIdeal Φ {J} {φ : A →+* _} (f : B →+* R) {r r'} {l : Fin d → Rˣ} (h : ∀ i, .map f f
  (r i) = (l i).1 • r' i) : (multihomIdeal Φ J φ r).map f = multihomIdeal Φ J (f.comp φ) r'
```

## `testSpec`

> For an A-algebra T, its functor of points c ↦ Hom_A(T, c) on tests over A.

**Abbreviation**

define $\mathord{\text{testSpec}}$ as $\left(\mathord{\text{ObjectProperty.ι}}\left(\mathord{\text{\_}}\right) : \mathord{\text{TestOver}}\left(A\right) \mathbin{\text{⥤}} \mathord{\text{\_}}\right) \mathbin{\text{⋙}} \mathord{\text{reprBy}}\left(\mathord{\text{of}}\left(A, T\right)\right)$.

$$
\mathord{\text{testSpec}} = \left(\mathord{\text{ObjectProperty.ι}}\left(\mathord{\text{\_}}\right) : \mathord{\text{TestOver}}\left(A\right) \mathbin{\text{⥤}} \mathord{\text{\_}}\right) \mathbin{\text{⋙}} \mathord{\text{reprBy}}\left(\mathord{\text{of}}\left(A, T\right)\right)
$$

**Lean declaration (line 344)**

```lean
abbrev testSpec := (ObjectProperty.ι _ : TestOver A ⥤ _) ⋙ reprBy (of A T)
```

## `testSpec.asAlgHom`

> A point ψ of Spec T with values in a test A-algebra c, viewed as an A-algebra homomorphism T
> → c.

**Abbreviation**

Given parameter $c$, parameter of type $\mathord{\text{testSpec}}\left(A, T, c\right)$ $\psi$, define $\mathord{\text{testSpec.asAlgHom}}\left(c, \psi\right)$ as $\mathord{\text{ψ.1.hom}}$ with values of type $T \mathbin{\text{→ₐ}_{A}} \mathord{\text{c.1}}$.

$$
\mathord{\text{testSpec.asAlgHom}}\left(c, \psi\right) = \mathord{\text{ψ.1.hom}}
$$

**Lean declaration (line 348)**

```lean
abbrev testSpec.asAlgHom {c} (ψ : testSpec A T c) : T →ₐ[A] c.1 := ψ.1.hom
```

## `testUnitLocus`

> For a in T, the subfunctor of Spec T (on tests over A) of the points ψ at which ψ(a) is a
> unit.

**Definition**

Given parameter of type $T$ $a$, define $\mathord{\text{testUnitLocus}}\left(a\right)$ as $\left\langle \mathord{\text{\_}} \mapsto \left\{ \psi \;\middle|\; \mathord{\text{IsUnit}}\left(\mathord{\text{testSpec.asAlgHom}}\left(\psi, a\right)\right) \right\}, f, \mathord{\text{\_}} \mapsto \mathord{\text{.map}}\left(\mathord{\text{f.1.1}}\right) \right\rangle$ with values of type $\mathord{\text{Subfunctor}}\left(\mathord{\text{testSpec}}\left(A, T\right)\right)$.

$$
\mathord{\text{testUnitLocus}}\left(a\right) = \left\langle \mathord{\text{\_}} \mapsto \left\{ \psi \;\middle|\; \mathord{\text{IsUnit}}\left(\mathord{\text{testSpec.asAlgHom}}\left(\psi, a\right)\right) \right\}, f, \mathord{\text{\_}} \mapsto \mathord{\text{.map}}\left(\mathord{\text{f.1.1}}\right) \right\rangle
$$

**Lean declaration (line 352)**

```lean
def testUnitLocus (a : T) : Subfunctor (testSpec A T) :=
  ⟨fun _ ↦ {ψ | IsUnit (testSpec.asAlgHom ψ a)}, fun f _ ↦ .map f.1.1⟩
```

## `testUnitLocus.nonempty_iso_away`

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 356)**

```lean
lemma testUnitLocus.nonempty_iso_away (a : T) (L :=
  Localization.Away a) [CommRing L] [Algebra A L] [Algebra T L] [IsScalarTower A T L] [Away a L] :
  Nonempty (testSpec A L ≅ (testUnitLocus a).toFunctor) := by refine' ⟨
  NatIso.ofComponents fun _ ↦ Equiv.toIso ⟨(⟨⟨ofHom (algHom ..) ≫ _⟩, (algebraMap_isUnit a).map
  ·.1.1⟩), (⟨ofHom <| liftAlgHom a ·.2⟩), fun _ ↦ congr(⟨ofHom $(algHom_ext (.powers a) _)⟩), fun _
  ↦ congr(⟨⟨ofHom $_⟩, _⟩)⟩⟩ <;> ext <;> apply IsLocalization.lift_eq
```

## `affineToLines`

> For e: A[X_1,…,X_d] ≅ T, the map from Spec T to (P¹)^d on tests over A sending ψ to the
> points (ψ(e X_i) : 1).

This declaration is shown in the original Lean. Unsupported term 𝟭.

**Lean declaration (line 365)**

```lean
def affineToLines : testSpec A T ⟶ ringOf (𝟭 _) ⋙ projLinePow (Fin d) :=
  ⟨fun _ ↦ ↾fun ψ i ↦ affinePt (testSpec.asAlgHom ψ (e (.X i))), fun _ _ _ ↦
  congr(↾fun _ _ ↦ $(.symm (map_affinePt ..)))⟩

seal Finset.sum in
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{Mono}}\left(\mathord{\text{affineToLines}}\left(e\right)\right)$.

$$
\mathord{\text{Mono}}\left(\mathord{\text{affineToLines}}\left(e\right)\right)
$$

**Lean declaration (line 370)**

```lean
instance : Mono (affineToLines e)
```

## `multihomIdeal_eq_top_iff`

**Lemma**

For any parameter $a$, $c$, $q$, $\mathord{\text{multihomIdeal}}\left(\mathord{\text{e.symm}}\left(a\right), \bot, \mathord{\text{algebraMap}}\left(A, \mathord{\text{c.1}}\right), \left(\mathord{\text{unimodularRow}} \mathbin{<\!|} q\left(\mathord{\cdot}\right)\right)\right)$ equals $\top$ if and only if $q$ belongs to $\mathord{\text{range}}\left(\mathord{\text{testUnitLocus}}\left(a\right).\iota \gg \mathord{\text{affineToLines}}\left(e\right), c\right)$.

$$
\begin{gathered}
\forall\, a, c, q, \\
\mathord{\text{multihomIdeal}}\left(\mathord{\text{e.symm}}\left(a\right), \bot, \mathord{\text{algebraMap}}\left(A, \mathord{\text{c.1}}\right), \left(\mathord{\text{unimodularRow}} \mathbin{<\!|} q\left(\mathord{\cdot}\right)\right)\right) = \top \iff q \in \mathord{\text{range}}\left(\mathord{\text{testUnitLocus}}\left(a\right).\iota \gg \mathord{\text{affineToLines}}\left(e\right), c\right)
\end{gathered}
$$

**Lean declaration (line 373)**

```lean
lemma multihomIdeal_eq_top_iff {a c q} : multihomIdeal (e.symm a) ⊥ (algebraMap A c.1)
  (unimodularRow <| q ·) = ⊤ ↔ q ∈ range ((testUnitLocus a).ι ≫ affineToLines e) c
```

## `offClosedFibre`

> For a local ring A, the subfunctor of Y of all points over those tests c in which the
> maximal ideal of A generates the unit ideal.

**Abbreviation**

Given parameter $Y$, define $\mathord{\text{offClosedFibre}}\left(Y\right)$ as $\mathord{@}\mathord{\text{IdealFamily.ofMaximalIdeal}}\left(A, \mathord{\text{\_}}, \mathord{\text{\_}}\right).\mathord{\text{topLocus.preimage}}\left(\mathord{\text{toUnit}}\left(Y\right)\right)$.

$$
\mathord{\text{offClosedFibre}}\left(Y\right) = \mathord{@}\mathord{\text{IdealFamily.ofMaximalIdeal}}\left(A, \mathord{\text{\_}}, \mathord{\text{\_}}\right).\mathord{\text{topLocus.preimage}}\left(\mathord{\text{toUnit}}\left(Y\right)\right)
$$

**Lean declaration (line 389)**

```lean
abbrev offClosedFibre Y := (@IdealFamily.ofMaximalIdeal A _ _).topLocus.preimage (toUnit Y)
```

## `isGood_iff_of_locally_bijective`

> Excision: suppose that, Zariski locally, every point of Y lies in U or the image of u: E →
> Y, and points with equal image agree or lie in u⁻¹U. Then `ComparedTheory.IsGood` holds for
> ℤ[E]/ℤ[u⁻¹U] exactly when it holds for ℤ[Y]/ℤ[U].

This declaration is shown in the original Lean. Unsupported term 𝟭.

**Lean declaration (line 396)**

```lean
lemma isGood_iff_of_locally_bijective (u : E ⟶ Y) (s : IsLocallyEverything (ringOf (𝟭 _)) (.range
  u ⊔ U)) (i : IsLocallyEverything (ringOf (𝟭 _)) (Y := fibreProd u u) ⟨fun _ x ↦ relFreeAb.mk _
  x.1.1 = relFreeAb.mk _ x.1.2, fun f _ ↦ congrArg ((relFreeAb (U.preimage u)).map f)⟩ := by
  exact fun _ ⟨(a, b), e⟩ m _ ↦ ⟨1, m.one_notMem, by cases (by apply_rules [Subtype.ext] : a = b)
    <;> tauto⟩) : D.IsGood (relFreeAb (U.preimage u)) ↔ D.IsGood (relFreeAb U) :=
  D.isGood_iff_of_isCohomEquiv (map u le_rfl) fun g z ↦
  LocalIso.isCohomEquiv ⟨fun c ↦ Quot.ind (mem_of_map_eq_zero u (π _) _ (fun x y e ↦ (z (i.whisker
  g)).of_preimage_le (pointMap ⟨(_, _), e⟩) fun _ _ ↦ sub_eq_zero.2) (by simp_all [mk_eq_zero])),
  fun c ↦ mem_of_mk_mem (U := .whisker ..) (.comap _ (locallyZero ..)) fun y ↦ (z
  (s.whisker g)).of_preimage_le (pointMap y) fun _ _ ↦ (QuotientAddGroup.eq_zero_iff _).2 ∘ Or.rec
  (.imp' (relFreeAb.mk _) fun _ ↦ congrArg (relFreeAb.mk U)) (⟨0, mk_eq_zero · |>.symm⟩)⟩
```

## `mulClassOp`

> For N flat and ξ in total Ext(P, T), T the Tate module, the operation y ↦ p^*((π^*y)·ξ) from
> Ext(K∘g, Θ) to Ext(N'∘g, Θ), natural in the theory Θ.

This declaration is shown in the original Lean. Unsupported term 𝟭.

**Lean declaration (line 410)**

```lean
def mulClassOp {N N' K P : AbFunctor (TestOver A)} [HasFlatValues N] (ξ :
  TotalH P (tateModule (𝟭 _))) (p : N' ⟶ abTensor N P) (π : N ⟶ K) : NaturalOp 0 K N' :=
  ⟨fun t ↦ (pullbackAlong (t.g.whiskerLeft p)).comp ((t.Θ.mulClass (.map (restrictAlong _) ξ)).comp
  (pullbackAlong (t.g.whiskerLeft π))), by
  intros; erw [mapThenComp_comp map_homClass, TorsionCoeff.mulClass_naturality (S := _ ⋙ N) (P :=
    _ ⋙ P), map_restrictAlong_restrictAlong _ _ ξ, map_comp_assoc, map_homClass]; rfl⟩
```

## `isGood_of_prod_projLine`

> Let V ⊂ Y and S ⊂ P¹ the complement of (0 : 1). If `ComparedTheory.IsGood` holds for the pair (Y
> × P¹, V × P¹ ∪ Y × S), it holds for the pair (Y, V).

This declaration is shown in the original Lean. Unsupported term 𝟭.

**Lean declaration (line 419)**

```lean
lemma isGood_of_prod_projLine : D.IsGood (relFreeAb (V.preimage (fst ..) ⊔ (affineChart.whisker
  (ringOf (𝟭 _))).preimage (snd ..))) → D.IsGood (relFreeAb V) := (((TotalH.exact_triangle
  (shortExact _).2 _).1 _).1 (comp_etaClass_eq_zero_of_isUnit (affineChart.whisker _).ι fun _ ↦
  (·.2))).elim fun ξ e ↦ D.isGood_of_retract ![mulClassOp ξ (relFreeAb.prod ..) _] ![.integrate
  ⟨fun t ↦ pullbackAlong (map (U := .whisker (_ ⊔ _) _) (U' := .whisker ..)
  (CartesianMonoidalCategory.lift (𝟙 _) (toUnit _ ≫ sectionMap (projLinePow.component t.points 0)))
  (by tauto)), by intros; apply mapThenComp_comp map_homClass⟩] fun t x ↦ (Fin.sum_univ_one _).trans
  (.trans (congrArg t.line_formula.integrate ((congrArg _ map_homClass_comp).trans (by
  conv_rhs => erw [map_zero, add_zero, ← TorsionCoeff.sliceEquiv_mulClass,
    ← map_restrictAlong_etaClass (g := 𝟭 _), ← e, map_homClass_comp, map_comp_assoc, map_homClass]
  exact (comp_assoc_of_sq (by simpa [← homClass_comp] using congrArg _ (hom_ext (U := .whisker ..)))
    _).trans (congrArg _ map_homClass_comp).symm))) (t.line_formula.integrate_mul_cupClass _ 0))
```

## `rootPairs`

> For a standard étale pair (f, g) over R: the pairs (y, x) over one point of R with f(y) = 0,
> g(y) and g(x) units, and f(x) an associate of x − y.

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 439)**

```lean
def rootPairs : Subfunctor ((testUnitLocus (A := A) (AdjoinRoot.mk P.f P.g)).toFunctor ⊗
  (testUnitLocus P.g).toFunctor) := ⟨fun _ (w, ψ) ↦ Associated (asAlgHom ψ P.f)
  (asAlgHom ψ.1 X - asAlgHom w.1 (root _)) ∧ ∀ r, asAlgHom w.1 (.of _ r) = asAlgHom ψ
  (C r), fun f _ ↦ .imp (by simpa using! ·.map f.1.1) (congr(f.1 $(· ·)))⟩
```

## `exists_notMem_of_rootPairs`

This declaration is shown in the original Lean. Unsupported symbol :=.

**Lean declaration (line 444)**

```lean
lemma exists_notMem_of_rootPairs {P} {c : TestOver A} {t m ε} (w : _ →ₐ[A] _) (ψ :
  _ →ₐ[A] c.1) [IsPrime m] (n : IsUnit (w (.mk _ P.g)) ∨ IsUnit (ψ P.g)) {S : ∀ d, (c ⟶ d) → _} (o :
  ε ∉ m) (k : t ∈ m) (s : ∀ d f h i, IsUnit (f.1.hom ε) → (⟨⟨ofHom w ≫ f.1⟩, h⟩,
  ⟨⟨ofHom ψ ≫ f.1⟩, i⟩) ∈ rootPairs P d → S d f) (j : ψ X = w (root
  _) + t ∧ ∀ r : R, w r = ψ (C r) := by simp_all) : ∃ a ∉ m, ∀ d f, IsUnit (f.1.hom a) → S d f := by
  have T p : ∃ r, ψ p = w (.mk _ p) + r * t ∧ r - ψ p.derivative ∈ m := p.recOnHorner ⟨0, by simp⟩
    (by simp; grind) fun p _ ↦ .imp' (· * w (root _) + ψ p) (by simp_all [← eq_zero_iff_mem]; grind)
  obtain ⟨⟨r⟩, ⟨⟩, ⟨_, _, _, e⟩⟩ := T P.f, T P.g, P.4, n.imp m.notMem_of_isUnit m.notMem_of_isUnit
  replace e := congr(Ideal.Quotient.mk m (ψ $e.symm))
  use w (.mk _ P.g) * ψ P.g * ε * r, fun _ ↦ by simp_all [← eq_zero_iff_mem]
  simpa using! (s · · · · · ∘ fun _ ↦ by
    constructor <;> simp [asAlgHom, *, associated_unit_mul_left])
```

## `isGood_principal_open`

> Let O be the locus where 𝔪_A generates the unit ideal, and a ∈ T ≅ A[X_1,…,X_d]. If
> `ComparedTheory.IsGood` holds for ℤ[pt]/ℤ[O], it holds for ℤ[(P¹)^d]/ℤ[U], U the union of (P¹)^d × O
> and the locus in Spec T ⊂ (P¹)^d where a is a unit.

**Lemma**

For any parameter $a$, $\mathord{\text{D.IsGood}}\left(\mathord{\text{relFreeAb}}\left(\mathord{\text{.range}}\left(\mathord{\text{testUnitLocus}}\left(a\right).\iota \gg \mathord{\text{affineToLines}}\left(e\right)\right) \sqcup \mathord{\text{offClosedFibre}}\left(\mathord{\text{\_}}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, a, \\
\mathord{\text{D.IsGood}}\left(\mathord{\text{relFreeAb}}\left(\mathord{\text{.range}}\left(\mathord{\text{testUnitLocus}}\left(a\right).\iota \gg \mathord{\text{affineToLines}}\left(e\right)\right) \sqcup \mathord{\text{offClosedFibre}}\left(\mathord{\text{\_}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 462)**

```lean
lemma isGood_principal_open a :
  D.IsGood (relFreeAb (.range ((testUnitLocus a).ι ≫ affineToLines e) ⊔ offClosedFibre _))
```

## `isGood_standard_etale`

> Let O be the locus where 𝔪_A generates the unit ideal, R[X] ≅ A[X_1,…,X_d], and (f, g) a
> standard étale pair over R. If `ComparedTheory.IsGood` holds for ℤ[pt]/ℤ[O], it holds for
> ℤ[Y]/ℤ[Y × O], Y = Spec (R[X]/f)[1/g].
> 
> Step in comparing cohomology theories by duality, using a diagonal kernel on products of P¹.

**Lemma**

For any parameter of type $\mathord{\text{MvPolynomial}}\left(\mathord{\text{Fin}}\left(d\right), A\right) \mathbin{\text{≃ₐ}_{A}} R\left[X\right]$ $e$, $\mathord{\text{D.IsGood}}\left(\mathord{\text{relFreeAb}}\left(\mathord{\text{offClosedFibre}}\left(\mathord{\text{testUnitLocus}}\left(\mathord{\text{AdjoinRoot.mk}}\left(\mathord{\text{P.f}}, \mathord{\text{P.g}}\right)\right).\mathord{\text{toFunctor}}\right)\right)\right)$ holds.

$$
\begin{gathered}
\forall\, e : \mathord{\text{MvPolynomial}}\left(\mathord{\text{Fin}}\left(d\right), A\right) \mathbin{\text{≃ₐ}_{A}} R\left[X\right], \\
\mathord{\text{D.IsGood}}\left(\mathord{\text{relFreeAb}}\left(\mathord{\text{offClosedFibre}}\left(\mathord{\text{testUnitLocus}}\left(\mathord{\text{AdjoinRoot.mk}}\left(\mathord{\text{P.f}}, \mathord{\text{P.g}}\right)\right).\mathord{\text{toFunctor}}\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 510)**

```lean
lemma isGood_standard_etale (e : MvPolynomial (Fin d) A ≃ₐ[A] R[X]) :
  D.IsGood (relFreeAb (offClosedFibre (testUnitLocus (AdjoinRoot.mk P.f P.g)).toFunctor))
```

## `CutsOutLocus.IsNoetherNormalization.pullback_injective`

> Let L embed Y, g be coordinates of a field point, Λ a Noether normalisation of g. If O ⊂ Γ ⊂
> Y × P^d contains (x,[Λ(v)]) whenever coordinates v of x satisfy the homogeneous equations of
> g, pull-back along O → P^d is injective on H^n on p-adic tests with coefficient
> `genericCoeff`.

This declaration is shown in the original Lean. Expected ), found ⊗.

**Lean declaration (line 553)**

```lean
lemma CutsOutLocus.IsNoetherNormalization.pullback_injective {p k ι F} [Field k] [EmbeddedInQpBar p
  k] [Field F] {R} [Algebra R.1 k] [Finite ι] [Algebra k F] {g d n Y Λ} {L : LineBundle _ ι}
  [Fact (L.IsProjEmbedding Y.hom)] {ξ : PointsIn Y (.of k F)} (hξ : IsUnimodCoords L ξ g) (h :
  IsNoetherNormalization (k := k) Λ g) {Γ : Subfunctor (algPointsOf k R Y ⊗ projSpace k d)} {O :
  Subfunctor _} (E : ∀ {A x v h}, IsHomogSolution k g v → IsUnimodCoords L x v → ∃ a,
  ⟨(x, projSpace.mk (evalForms Λ v) h), a⟩ ∈ O A) :
  Injective (H.map genericCoeff (genericOver.whiskerLeft (freeAb.map (O.ι ≫ Γ.ι ≫ snd ..))) n) := by
  choose G B _ f b N i₁ i₂ M using h.exists_galois_closure
  let W := genericOver ⋙ .mk (fun A ↦ {x : (G → _) × (B ⟶ A) // (∀ σ,
    IsUnimodCoords L (x.1 σ) (x.2 ∘ b σ)) ∧ span (.range (x.2 ∘ f ∘ X)) = ⊤}) fun φ ↦ ↾fun x ↦
    ⟨(_, _ ≫ φ), (x.2.1 · |>.comp φ), unimodular.2 φ (a := ⟨_⟩) x.2.2⟩
  let t σ : W ⟶ genericOver ⋙ O.toFunctor := .mk fun _ ↦ ↾fun x ↦ ⟨_, show ∃ a, ⟨(x.1.1 σ,
    projSpace.mk _ x.2.2), a⟩ ∈ _ by convert E ((N _).1.map _) (x.2.1 σ) <;> simp [*, x.2].2⟩
  let π := genericOver.whiskerLeft (O.ι ≫ Γ.ι ≫ snd ..)
  choose _ _ _ _ _ _ e D using exists_transfer_map (by tauto : ∀ i, t i ≫ π = t 1 ≫ π)
  refine .of_comp ((funext (congr($(e ▸ map_nsmul (H.mapHom ..) ..) ·).symm.trans (H.map_comp
    ..))).subst (((HasUniqueDiv.of_isTorsionFree k _).1 (by simp)).comp (D _ ?_ ?_ n).1))
  all_goals
    refine hasZariskiDescent_genericOver (𝟭 _) (hasPartitions_periodAlg _
      exists_periodAlg_iso_genericAlg.choose) fun c x (m : Ideal (genericOver c)) hm ↦ ?_
    have I : IsTest (genericOver c) := c.isTest.localization
    choose _ _ _ _ _ O i _ using I.exists_valuationSubring_atPrime m
    algebraize [(O.subtype.comp i.2).comp (algebraMap k _)]
    let κ : _ →ₐ[k] _ := ⟨O.subtype.comp i.2, fun _ ↦ rfl⟩
    have P {σ} [Finite σ] {r s : σ → _} (h : ∀ i, κ (r i) = κ (s i)) := (IsLocalizedModule.pi
      m.primeCompl fun _ ↦ Algebra.linearMap ..).3 (funext (Subtype.ext <| h ·))
  · obtain ⟨⟨w⟩, hw⟩ := x
    obtain ⟨⟨_, π, S, s, hs⟩, φ, E⟩ := RingHom.FinitePresentation.of_finiteType.1 i₁.finiteType,
      exists_algHom_comp_eq_of_integral f (κ.comp (aeval w)) i₁.to_isIntegral
      (comap_bot_le_of_injective _ i₂)
    algebraize [f.1]
    rw [aeval_unique π] at *
    choose r H using fun i ↦ I.mem_range_of_isIntegralElem (.of_comp
      (congr(($E).IsIntegralElem _).mp ((i₁.to_isIntegral _).map _)))
    obtain ⟨⟨g, n⟩, e⟩ := @P s _ _ 0 fun x ↦ ((hom_eval₂ ..).trans (eval₂Hom_congr congr($E.symm.1)
      (funext H) rfl)).trans ((hom_eval₂ ..).symm.trans (congr(φ $(hs.le (subset_span x.2))).trans
      (by simp)))
    let H {A : CommAlg k} (ψ : _ →ₐ[k] A) (h : IsUnit (ψ g)) : {v : B ⟶ A // v ∘ f ∘ X = ψ ∘ w} :=
      ⟨_, by
      ext; simpa using! (aevalTower f _).liftOfSurjective_apply S (ψ.comp (aevalTower (aeval w) r))
       (hs ▸ span_le.2 (by simpa [h.mul_right_eq_zero, funext_iff] using! congr(ψ ∘ $e))) (C (X _))⟩
    let v := @H (.of k m.ResidueField) (IsScalarTower.toAlgHom ..) (by simpa)
    choose i hi using fun σ ↦ ne_iff.1 fun H : v.1 ∘ b σ = 0 ↦ hm.ne_top (eq_top_mono (span_le.2 (by
      simpa [funext_iff, ← H, N, v.2] using evalForms_smul Λ (u := v.1 0) (v := 0))) hw)
    choose _ _ _ _ _ _ _ S using (hξ.exists_universal_chart ((N _).1.map _) <| hi ·)
    refine ⟨_, mul_mem n (prod_mem (t := ⊤) fun σ _ ↦
      hi σ ∘ algebraMap_residueField_eq_zero.2), fun _ φ h ↦ ?_⟩
    simp at h; let v := H _ h.1
    use ⟨(_, v), (S · ((N _).1.map v.1.1) (h.2 _)),
      v.2.substr (unimodular.2 _ hw)⟩, congr(projSpace.mk $(v.2) _)
  choose u e using projSpace.mk_eq_mk_iff_exists_unit.1 (x.2 0 1)
  choose τ q using M (κ.comp _) (κ.comp _) _ (by simpa [funext_iff, u.smul_def] using congr(κ ∘ $e))
  obtain ⟨⟨g, n⟩, e⟩ := P fun l : G × ι ↦ congr($(q l.1) l.2).trans (map_mul ..).symm
  use g, n, fun _ f h ↦ ⟨.mulLeft τ, fun ρ ↦ congr(⟨⟨($(IsUnimodCoords.ext ((funext fun l ↦
    h.mul_left_cancel (by simpa using! congr(genericOver.map f ($e (ρ, l))))).subst (((x.1 1).2.1
    ρ).comp _)) (((x.1 0).2.1 _).map_unit_smul _ (u.map _))), $(((cech ..).map f x).2 ..)), _⟩, _⟩)⟩
```

## Lean context

```lean
noncomputable section

section

open AddMonoidAlgebra CategoryTheory projLine TotalH TensorProduct Limits ShortComplex

set_option backward.isDefEq.respectTransparency false

attribute [-simp] Bool.cond_eq_ite

attribute [local simp] Bool.cond_true Bool.cond_false

variable {C} [Category C] {W' W Z₀ : AbFunctor C} {S T : ShortComplex (AbFunctor C)}

variable {ℓ A} [CommRing A] [InvertsPrime A ℓ] {g : C ⥤ TestOver A} (M : TorsionCoeff g) (Θ :
  Theory g) {S : AbFunctor C} [HasFlatValues S]

end

section

open CategoryTheory CommAlgCat Finsupp Ideal TotalH MonoidalCategory

section

seal locConstCoeff projLine

set_option backward.isDefEq.respectTransparency false

variable {C} [Category C] {ℓ A} [CommRing A] [InvertsPrime A ℓ] {g : C ⥤ TestOver A}
  {M : TorsionCoeff g}

variable (A) (k : Type) [Field k] [Algebra A k]

variable [PreValuationRing A]

end

open CartesianMonoidalCategory Finset IsLocalRing projLine Subfunctor relFreeAb

open Polynomial hiding comp

set_option backward.isDefEq.respectTransparency false

variable {Γ} [Category Γ] {ℓ d} {A B R T : Type} [CommRing A] {g : Γ ⥤ TestOver A} [CommRing B]
  [CommRing R] {E Y : TestOver A ⥤ Type 1} {U V : Subfunctor Y} [CommRing T] [Algebra A T]
  (e : MvPolynomial (Fin d) A ≃ₐ[A] T)

variable (A T) in

open IsLocalization Away Algebra in

variable [InvertsPrime A ℓ] (D : ComparedTheory g)

namespace ComparedTheory

variable (L : D.IsGood (relFreeAb IdealFamily.ofMaximalIdeal.topLocus)) [Algebra A R] (P :
  StandardEtalePair R)

open AdjoinRoot Ideal.Quotient testSpec Finsupp

include L

end ComparedTheory

end

open MvPolynomial CategoryTheory Ideal Function MonoidalCategory CartesianMonoidalCategory
```
