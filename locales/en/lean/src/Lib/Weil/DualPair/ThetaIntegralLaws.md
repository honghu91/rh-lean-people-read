# Mathematical notes on `ThetaIntegralLaws.lean`

Source file `src/Lib/Weil/DualPair/ThetaIntegralLaws.lean`

Declarations identified: 12.
Declarations shown in the original Lean: 3.

See the Lean context at the end for file-level parameters and notation.

> Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
> result; see Lib.Weil.DualPair.KernelDecay).
> 
> Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
> (known result; see Lib.Weil.MixedModel.ZeroTermLaw).
> 
> This file: Name for the real slice of a datum in the mixed model. Real part of the slice at an
> isotropic line in the constant term. Basic laws of theta integrals: equivariance, linearity,
> automorphy, boundedness for full-rank data.

## `realSlice`

> The slice of a real datum for (X,V) at the real part of the adelic matrix x: its value in the
> mixed model of D, a real datum for (W₁,V).

**Definition**

Given parameter $E$, $E$ is a field, an instance of $\mathord{\text{CMType}}\left(E\right)$ is available, an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available, parameter $n$, $a$, $b$, $m$, $n$ is a finite type, $a$ is a finite type, $b$ is a finite type, $m$ is a finite type, parameter $s$, $t$, $r$, parameter of type $\mathord{\text{Space}}\left(E, m, r\right)$ $X$, parameter of type $\mathord{\text{Space}}\left(E, n, s\right)$ $\mathord{\text{W₁}}$, parameter of type $\mathord{\text{X.Splitting}}\left(\mathord{\text{W₁}}, b\right)$ $D$, parameter of type $\mathord{\text{Space}}\left(E, a, t\right)$ $V$, an instance of $\mathord{\text{IsBaseAdapted}}\left(D\right)$ is available, parameter of type $\mathord{\text{Matrix}}\left(a, b, \mathord{\text{𝔸}}\left(E\right)\right)$ $x$, define $\mathord{\text{realSlice}}\left(E, n, a, b, m, s, t, r, X, \mathord{\text{W₁}}, D, V, x\right)$ as $\mathord{\text{isAdapted\_homSource}}\left(D, V\right).\mathord{\text{mixedModel.slice}}\left(p \mapsto \mathord{\text{matToVec}}\left(x, \mathord{\text{p.2}}\right).1\left(\mathord{\text{p.1}}\right)\right)$ with values of type $\mathord{\text{PairFock}}\left(E, r, t\right) \mathbin{\text{→L}_{\mathbb{C}}} \mathord{\text{PairFock}}\left(E, s, t\right)$.

$$
\mathord{\text{realSlice}}\left(E, n, a, b, m, s, t, r, X, \mathord{\text{W₁}}, D, V, x\right) = \mathord{\text{isAdapted\_homSource}}\left(D, V\right).\mathord{\text{mixedModel.slice}}\left(p \mapsto \mathord{\text{matToVec}}\left(x, \mathord{\text{p.2}}\right).1\left(\mathord{\text{p.1}}\right)\right)
$$

**Lean declaration (line 16)**

```lean
noncomputable def realSlice {E} [Field E] [CMType E] [WeilData E] {n a b m} [Fintype n]
  [Fintype a] [Fintype b] [Fintype m] {s t r} {X : Space E m r} {W₁ : Space E n s}
  (D : X.Splitting W₁ b) (V : Space E a t) [IsBaseAdapted D] (x : Matrix a b (𝔸 E)) : PairFock E r t
  →L[ℂ] PairFock E s t := (isAdapted_homSource D V).mixedModel.slice fun p ↦ (matToVec x p.2).1 p.1
```

## `lineTermReal`

> The real counterpart of `lineTerm`: the slice, in the mixed model of the adapted
> splitting chosen from `tsum_lineTerm`, at the point with last coordinates a ∈ ℂ^f and
> others 0.

This declaration is shown in the original Lean. Complex binder syntax.

**Lean declaration (line 24)**

```lean
@[irreducible] noncomputable def lineTermReal {E} [Field E] [CMType E] [WeilData E] {n n' r r'}
  [Fintype n] [Fintype n'] [Fintype r] [Fintype r'] {s s' t t'} {W : Space E n s} {W' :
  Space E n' s'} {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit) (X :
  V'.Splitting V Unit) [IsBaseAdapted A] [IsBaseAdapted X] β (a : _ → ℂ) := (tsum_lineTerm A X
  β).2.choose_spec.choose_spec.2.1.mixedModel.slice fun (x, y) ↦ a x * y.isRight.toNat
```

## `atPlaces_star`

**Lemma**

For any parameter $P$, parameter of type $\mathord{\text{Gf}}\left(E, n\right)$ $g$, $\mathord{\text{g.1.1.map}}\left(\mathord{\text{evalPlaces}}\left(P\right).\mathord{\text{comp}}\left(\mathord{\text{starRingEnd}}\left(\mathord{\text{\_}}\right)\right), \mathord{\text{ᵀ}}\right)$ equals $\mathord{\text{atPlaces}}\left(P, g^{-1}\right).1$ and $\mathord{\text{g.1.1.map}}\left(\mathord{\text{evalPlaces}}\left(P\right)\right)$ equals $\mathord{\text{atPlaces}}\left(P, g\right).1$.

$$
\begin{gathered}
\forall\, P,\; g : \mathord{\text{Gf}}\left(E, n\right), \\
\mathord{\text{g.1.1.map}}\left(\mathord{\text{evalPlaces}}\left(P\right).\mathord{\text{comp}}\left(\mathord{\text{starRingEnd}}\left(\mathord{\text{\_}}\right)\right), \mathord{\text{ᵀ}}\right) = \mathord{\text{atPlaces}}\left(P, g^{-1}\right).1 \land \mathord{\text{g.1.1.map}}\left(\mathord{\text{evalPlaces}}\left(P\right)\right) = \mathord{\text{atPlaces}}\left(P, g\right).1
\end{gathered}
$$

**Lean declaration (line 37)**

```lean
lemma atPlaces_star {P} (g : Gf E n) : (g.1.1.map ((evalPlaces P).comp (starRingEnd _)))ᵀ =
  (atPlaces P g⁻¹).1 ∧ g.1.1.map (evalPlaces P) = (atPlaces P g).1
```

## `ReadsAt.isSchwartzBruhat`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 42)**

```lean
lemma ReadsAt.isSchwartzBruhat : ReadsAt A π → φ ∈ schwartzBruhat U →
  IsSchwartzBruhat A (φ <| vecToMat · |>.map π) | ⟨_, _, _, σ, _, k, h⟩, hφ => ⟨by
  simp [vecToMat, Matrix.map, ← h, k], hφ.1.comp_continuous (by continuity), (σ ∘ matToVec ·) '' _,
  hφ.2.1.image (by fun_prop [matToVec]), fun _ ↦ (⟨_, subset_closure ·, funext (by tauto)⟩)⟩
```

## `thetaLarge`

> The theta integral over [U(T)] of the datum v ⊗ Φ at the ramified places of 𝔠, both
> characters being ν⁻¹υ^⌊n/2⌋, n = rk S.

**Abbreviation**

Given parameter $v$, $\Phi$, define $\mathord{\text{thetaLarge}}\left(v, \Phi\right)$ as $\mathord{\text{thetaIntegral}}\left(S, T, \mathord{\text{rankTwist}}\left(\mathord{\text{𝔠.ν}}^{-1}, n\right), \mathord{\text{rankTwist}}\left(\mathord{\text{𝔠.ν}}^{-1}, n\right), \mathord{\text{localDatum}}\left(S, T, v, \Phi, \mathord{\text{𝔠.readsAt}}\right)\right)$.

$$
\mathord{\text{thetaLarge}}\left(v, \Phi\right) = \mathord{\text{thetaIntegral}}\left(S, T, \mathord{\text{rankTwist}}\left(\mathord{\text{𝔠.ν}}^{-1}, n\right), \mathord{\text{rankTwist}}\left(\mathord{\text{𝔠.ν}}^{-1}, n\right), \mathord{\text{localDatum}}\left(S, T, v, \Phi, \mathord{\text{𝔠.readsAt}}\right)\right)
$$

**Lean declaration (line 49)**

```lean
noncomputable abbrev thetaLarge v Φ :=
  thetaIntegral S T (rankTwist 𝔠.ν⁻¹ n) (rankTwist 𝔠.ν⁻¹ n) (localDatum S T v Φ 𝔠.readsAt)
```

## `IsTargetBounded`

> There are B and C with |θ^{S,T}_{α,β}(f)(g,h)| ≤ C·ht(g)^B for all characters α, β and all
> g, h: polynomial growth in g, uniformly in h.

**Definition of the proposition**

For any parameter $f$, There exists parameter $B$, $C$ such that For any parameter $\alpha$, $\beta$, $g$, $h$, $\left\lVert \mathord{\text{pairTheta}}\left(S, T, \alpha, \beta, f, \left(g, h\right)\right) \right\rVert$ is less than or equal to $C \cdot \mathord{\text{S.height}}\left(g\right)^{B}$.

$$
\begin{gathered}
\forall\, f, \\
\exists\, B, C,\quad \forall\, \alpha, \beta, g, h,\quad \left\lVert \mathord{\text{pairTheta}}\left(S, T, \alpha, \beta, f, \left(g, h\right)\right) \right\rVert \le C \cdot \mathord{\text{S.height}}\left(g\right)^{B}
\end{gathered}
$$

**Lean declaration (line 54)**

```lean
def IsTargetBounded f := ∃ B C, ∀ α β g h, ‖pairTheta S T α β f (g, h)‖ ≤ C * S.height g ^ B
```

## `exists_linear_thetaIntegral`

**Lemma**

For any parameter $\alpha$, $\beta$, There exists parameter of type $\mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{\_}}$ $\Lambda$ such that For any parameter $f$, if $\mathord{\text{IsTargetBounded}}\left(S, T, f\right)$ holds, then $\Lambda\left(f\right)$ equals $\mathord{\text{thetaIntegral}}\left(S, T, \alpha, \beta, f\right)$.

$$
\begin{gathered}
\forall\, \alpha, \beta, \\
\exists\, \Lambda : \mathord{\text{\_}} \mathbin{\text{→ₗ}_{\mathbb{C}}} \mathord{\text{\_}},\quad \forall\, f,\quad \mathord{\text{IsTargetBounded}}\left(S, T, f\right) \Longrightarrow \Lambda\left(f\right) = \mathord{\text{thetaIntegral}}\left(S, T, \alpha, \beta, f\right)
\end{gathered}
$$

**Lean declaration (line 56)**

```lean
lemma exists_linear_thetaIntegral α β : ∃ Λ : _ →ₗ[ℂ] _, ∀ {f}, IsTargetBounded S T f → Λ f =
  thetaIntegral S T α β f
```

## `Instance 1`

**Typeclass instance**

provide an instance of $\mathord{\text{Nontrivial}}\left(\mathord{\text{LocProd}}\left(\mathord{\text{𝔠.S}}\right)\right)$.

$$
\mathord{\text{Nontrivial}}\left(\mathord{\text{LocProd}}\left(\mathord{\text{𝔠.S}}\right)\right)
$$

**Lean declaration (line 62)**

```lean
instance : Nontrivial (LocProd 𝔠.S)
```

## `ReadsAt.pairWeil_localDatum_of_mem_Kf`

**Lemma**

assuming $\varphi$ belongs to $\mathord{\text{schwartzBruhat}}\left(U\right)$ (denoted by $\mathord{\text{hφ}}$) and $g$ belongs to $\mathord{\text{\_root\_.Kf}}\,\ldots$ (denoted by $\mathord{\text{hg}}$) and $h$ belongs to $\mathord{\text{\_root\_.Kf}}\,\ldots$ (denoted by $\mathord{\text{hh}}$), $\mathord{\text{pairWeil}}\left(S, T, \alpha, \beta, \left(g, h\right), \mathord{\text{localDatum}}\left(S, T, v, \varphi, r\right)\right)$ equals $\left(\mathord{\text{α.1}}\left(\mathord{\text{detFin}}\left(s', h\right)\right) \cdot \mathord{\text{β.1}}\left(\mathord{\text{detFin}}\left(s, g\right)\right)^{-1}\right).1 \cdot \mathord{\text{localDatum}}\left(S, T, v, \left(\varphi \mathbin{<\!|} h^{-1}.1.1.\mathord{\text{map}}\left(\pi\right) \cdot \mathord{\cdot} \cdot \mathord{\text{g.1.1.map}}\left(\pi\right)\right), r\right)$.

$$
\begin{gathered}
\forall\, \mathord{\text{hφ}} : \varphi \in \mathord{\text{schwartzBruhat}}\left(U\right),\; \mathord{\text{hg}} : g \in \mathord{\text{\_root\_.Kf}}\,\ldots,\; \mathord{\text{hh}} : h \in \mathord{\text{\_root\_.Kf}}\,\ldots, \\
\mathord{\text{pairWeil}}\left(S, T, \alpha, \beta, \left(g, h\right), \mathord{\text{localDatum}}\left(S, T, v, \varphi, r\right)\right) = \left(\mathord{\text{α.1}}\left(\mathord{\text{detFin}}\left(s', h\right)\right) \cdot \mathord{\text{β.1}}\left(\mathord{\text{detFin}}\left(s, g\right)\right)^{-1}\right).1 \cdot \mathord{\text{localDatum}}\left(S, T, v, \left(\varphi \mathbin{<\!|} h^{-1}.1.1.\mathord{\text{map}}\left(\pi\right) \cdot \mathord{\cdot} \cdot \mathord{\text{g.1.1.map}}\left(\pi\right)\right), r\right)
\end{gathered}
$$

**Lean declaration (line 66)**

```lean
lemma ReadsAt.pairWeil_localDatum_of_mem_Kf (hφ : φ ∈ schwartzBruhat U) (hg : g ∈ _root_.Kf ..)
  (hh : h ∈ _root_.Kf ..) : pairWeil S T α β (g, h) (localDatum S T v φ r) = (α.1 (detFin s' h) *
  (β.1 (detFin s g))⁻¹).1 • localDatum S T v (φ <| h⁻¹.1.1.map π * · * g.1.1.map π) r
```

## `thetaIntegral_pairWeil`

**Lemma**

For any parameter $p$, $g$, $\mathord{\text{thetaIntegral}}\left(S, T, \alpha, \beta, \mathord{\text{pairWeil}}\left(S, T, \alpha, \beta, p, f\right), g\right)$ equals $\mathord{\text{thetaIntegral}}\left(S, T, \alpha, \beta, f, g \cdot \mathord{\text{p.1}}\right)$.

$$
\begin{gathered}
\forall\, p, g, \\
\mathord{\text{thetaIntegral}}\left(S, T, \alpha, \beta, \mathord{\text{pairWeil}}\left(S, T, \alpha, \beta, p, f\right), g\right) = \mathord{\text{thetaIntegral}}\left(S, T, \alpha, \beta, f, g \cdot \mathord{\text{p.1}}\right)
\end{gathered}
$$

**Lean declaration (line 71)**

```lean
lemma thetaIntegral_pairWeil p g : thetaIntegral S T α β (pairWeil S T α β p f) g =
  thetaIntegral S T α β f (g * p.1)
```

## `IsTargetBounded.isAutFunction_thetaIntegral`

This declaration is shown in the original Lean. Unsupported symbol |.

**Lean declaration (line 75)**

```lean
lemma IsTargetBounded.isAutFunction_thetaIntegral : IsTargetBounded S T f → _root_.IsAutFunction S
  (thetaIntegral S T α β f) | ⟨_, C, h⟩ => ⟨isCoherentWith.continuous_iff.2 fun _ a ↦
  continuousOn_of_dominated (by fun_prop) (fun _ _ ↦ .of_forall fun _ ↦ by grw [h,
  (exists_mul_height_pow_le a _).choose_spec _ 1] <;> simp [*]) (by simp) (.of_forall
  (by fun_prop)), by simp_all [thetaIntegral, pairTheta, (pairThetaKer ..).theta_rat_mul]⟩
```

## `ReadsAt.isTargetBounded`

**Lemma**

For any parameter of type $\mathord{\text{IsRapidDatum}}\left(v\right)$ $\mathord{\text{hv}}$, assuming an instance of $\mathord{\text{Nontrivial}}\left(F\right)$ is available and $\varphi$ belongs to $\mathord{\text{schwartzBruhat}}\left(\left(\mathord{\text{HasLeftInv}}\left(\mathord{\cdot}, \mathord{\text{ᵀ}}\right)\right)\right)$ (denoted by $\mathord{\text{hφ}}$), $\mathord{\text{IsTargetBounded}}\left(S, T, \mathord{\text{localDatum}}\left(S, T, v, \varphi, r\right)\right)$ holds.

$$
\begin{gathered}
\forall\, \left[\mathord{\text{Nontrivial}}\left(F\right)\right],\; \mathord{\text{hv}} : \mathord{\text{IsRapidDatum}}\left(v\right),\; \mathord{\text{hφ}} : \varphi \in \mathord{\text{schwartzBruhat}}\left(\left(\mathord{\text{HasLeftInv}}\left(\mathord{\cdot}, \mathord{\text{ᵀ}}\right)\right)\right), \\
\mathord{\text{IsTargetBounded}}\left(S, T, \mathord{\text{localDatum}}\left(S, T, v, \varphi, r\right)\right)
\end{gathered}
$$

**Lean declaration (line 81)**

```lean
lemma ReadsAt.isTargetBounded [Nontrivial F] (hv : IsRapidDatum v) (hφ :
  φ ∈ schwartzBruhat (HasLeftInv ·ᵀ)) : IsTargetBounded S T (localDatum S T v φ r)
```

## Lean context

```lean
open Matrix MeasureTheory Space CompactlyCoherentSpace

variable {E : Type} {n} {n'} {F : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {μ : NumberField.InfinitePlace E → ℤ} (S : Space E n s)
  (T : Space E n' s') {v} [SemilocalField F] {A : Set (FinPlace E)} {φ : Matrix n' n F → ℂ}
  {π : 𝔸f E →+* F} {U : Set (Matrix n' n F)} (r : ReadsAt A π) (𝔠 : SplitTameChar E μ)

omit [WeilData E] in

omit [WeilData E] [Fintype n] [Fintype n'] in

variable {S} {T} {α : AutChar E} {β : AutChar E} {f : 𝒮 (S.hom T)} {g : Gf E n} {h : Gf E n'}
```
