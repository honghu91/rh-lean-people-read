# Mathematical notes on `NormalGeneration.lean`

Source file `src/Lib/Shimura/ThetaNormality/NormalGeneration.lean`

Declarations identified: 21.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic geometry (textbook or folklore).
> 
> Part of: Normal generation of sections on abelian varieties, kept under good reduction (known
> result; see Lib.Shimura.ThetaNormality.RiemannRelation).
> 
> This file: Every point is centre of a rank-one valuation at a dense complex point. Finite products
> of proper schemes over a base are proper. Sup-norm balls of theta functions: powers of balls are
> balls, rank of reduction.

## `exists_arc`

> Let S be a locally Noetherian scheme, with finitely many complex points η_i of dense image.
> Every point s of S is the image of the closed point under some Spec V → S extending an η_i, V the
> ring of a real-valued valuation on ℂ.

**Lemma**

For any parameter $S$, $\iota$, parameter $\eta$, parameter of type $\mathord{@}\mathord{\text{IsDenseFamily}}\left(\iota, S, \eta\right)$ $\mathord{\text{hη}}$, parameter $s$, assuming an instance of $\mathord{\text{IsLocallyNoetherian}}\left(S\right)$ is available and an instance of $\mathord{\text{Finite}}\left(\iota\right)$ is available, There exists parameter $\mathord{\text{ᵉ}}$, parameter $i$, parameter of type $\mathord{\text{Valuation}}\left(\mathbb{C}, \mathord{\text{NNReal}}\right)$ $v$, parameter $a$ such that $\mathord{\text{specMap}}\left(\mathord{\text{v.valuationSubring.subtype}}\right) \gg a$ equals $\eta\left(i\right)$ and $a\left(\mathord{\text{closedPoint}}\left(\mathord{\text{\_}}\right)\right)$ equals $s$.

$$
\begin{gathered}
\forall\, S, \iota,\; \left[\mathord{\text{IsLocallyNoetherian}}\left(S\right)\right],\; \left[\mathord{\text{Finite}}\left(\iota\right)\right],\; \eta,\; \mathord{\text{hη}} : \mathord{@}\mathord{\text{IsDenseFamily}}\left(\iota, S, \eta\right),\; s, \\
\exists\, \mathord{\text{ᵉ}},\;i,\;v : \mathord{\text{Valuation}}\left(\mathbb{C}, \mathord{\text{NNReal}}\right),\;a,\quad \mathord{\text{specMap}}\left(\mathord{\text{v.valuationSubring.subtype}}\right) \gg a = \eta\left(i\right) \land a\left(\mathord{\text{closedPoint}}\left(\mathord{\text{\_}}\right)\right) = s
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma exists_arc {S ι} [IsLocallyNoetherian S] [Finite ι] η (hη :
  @IsDenseFamily ι S η) s : ∃ᵉ (i) (v : Valuation ℂ NNReal) (a),
  specMap v.valuationSubring.subtype ≫ a = η i ∧ a (closedPoint _) = s
```

## `isProper_pi`

> A finite product of proper schemes over S is proper over S.

This declaration is shown in the original Lean. The quantifier or function is missing arguments or a delimiter.

**Lean declaration (line 72)**

```lean
instance isProper_pi {S J} [Finite J] {A : J → Over S} [h : ∀ l, IsProper (A l).hom] :
    IsProper (∏ᶜ A).hom := let P : MorphismProperty _ := @IsProper
  have := MorphismProperty.HasOfPostcompProperty.of_le P _ @IsProper.toIsSeparated
  (P.over_iso_iff (Limits.PreservesProduct.iso (MorphismProperty.Over.forget P ⊤ S) (⟨_, h ·⟩))).1
    (MorphismProperty.Comma.prop _)
```

## `formSpan`

> The m-th power of the R-span of the x_i in A, that is, the values at x of the forms of
> degree m over R.

**Abbreviation**

define $\mathord{\text{formSpan}}$ as $\mathord{\text{Submodule.span}}\left(R, \mathord{\text{range}}\left(x\right)\right)^{m}$.

$$
\mathord{\text{formSpan}} = \mathord{\text{Submodule.span}}\left(R, \mathord{\text{range}}\left(x\right)\right)^{m}
$$

**Lean declaration (line 89)**

```lean
abbrev formSpan := Submodule.span R (range x) ^ m
```

## `map_homogeneousSubmodule_eq_formSpan`

**Lemma**

$\mathord{\text{homogeneousSubmodule}}\left(\iota, R, m\right).\mathord{\text{map}}\left(\mathord{\text{aeval}}\left(x\right).\mathord{\text{toLinearMap}}\right)$ equals $\mathord{\text{\_root\_.formSpan}}\left(R, x, m\right)$.

$$
\mathord{\text{homogeneousSubmodule}}\left(\iota, R, m\right).\mathord{\text{map}}\left(\mathord{\text{aeval}}\left(x\right).\mathord{\text{toLinearMap}}\right) = \mathord{\text{\_root\_.formSpan}}\left(R, x, m\right)
$$

**Lean declaration (line 91)**

```lean
lemma map_homogeneousSubmodule_eq_formSpan : (homogeneousSubmodule ι R m).map (aeval x).toLinearMap
  = _root_.formSpan R x m
```

## `IsIntegralCoords`

> p is a primitive integral scaling of w: p_j = w_j/s for one complex s and all j, and some
> coordinate p_c is a unit of the valuation ring.

**Definition of the proposition**

For any parameter of type $V \to \mathbb{C}$ $w$, parameter of type $V \to \mathord{\text{v.valuationSubring}}$ $p$, There exists parameter $s$ such that (For any parameter $j$, $p\left(j\right)$ equals $\frac{w\left(j\right)}{s}$) and (There exists parameter $c$ such that $v\left(p\left(c\right)\right)$ equals $1$).

$$
\begin{gathered}
\forall\, w : V \to \mathbb{C},\; p : V \to \mathord{\text{v.valuationSubring}}, \\
\exists\, s,\quad \left(\forall\, j,\quad p\left(j\right) = \frac{w\left(j\right)}{s}\right) \land \left(\exists\, c,\quad v\left(p\left(c\right)\right) = 1\right)
\end{gathered}
$$

**Lean declaration (line 97)**

```lean
def IsIntegralCoords (w : V → ℂ) (p : V → v.valuationSubring) := ∃ s, (∀ j, p j = w j / s) ∧ ∃ c,
  v (p c) = 1
```

## `thetaNorm_smul`

**Lemma**

For any parameter $c$, $\mathord{\text{B.thetaNorm}}\left(v, c \cdot f\right)$ equals $v\left(c\right) \cdot \mathord{\text{B.thetaNorm}}\left(v, f\right)$.

$$
\begin{gathered}
\forall\, c, \\
\mathord{\text{B.thetaNorm}}\left(v, c \cdot f\right) = v\left(c\right) \cdot \mathord{\text{B.thetaNorm}}\left(v, f\right)
\end{gathered}
$$

**Lean declaration (line 100)**

```lean
lemma thetaNorm_smul c : B.thetaNorm v (c • f) =
  v c * B.thetaNorm v f
```

## `thetaNorm_zero`

**Lemma**

$\mathord{\text{B.thetaNorm}}\left(v, 0\right)$ equals $0$.

$$
\mathord{\text{B.thetaNorm}}\left(v, 0\right) = 0
$$

**Lean declaration (line 103)**

```lean
@[simp] lemma thetaNorm_zero : B.thetaNorm v 0 = 0
```

## `thetaNorm_pow`

**Lemma**

$\left(a \cdot B\right).\mathord{\text{thetaNorm}}\left(v, f^{a}\right)$ equals $\mathord{\text{B.thetaNorm}}\left(v, f\right)^{a}$.

$$
\left(a \cdot B\right).\mathord{\text{thetaNorm}}\left(v, f^{a}\right) = \mathord{\text{B.thetaNorm}}\left(v, f\right)^{a}
$$

**Lean declaration (line 105)**

```lean
lemma thetaNorm_pow : (a • B).thetaNorm v (f ^ a) =
  B.thetaNorm v f ^ a
```

## `dualLattice_nsmul_le`

**Lemma**

For any parameter $\mathord{\text{L₀}}$, assuming $r$ does not equal $0$ (denoted by $\mathord{\text{hr}}$) and For any parameter $u$, if $r \cdot u$ belongs to $L$, then $u$ belongs to $\mathord{\text{L₀}}$ (denoted by $h$), $\left(r \cdot B\right).\mathord{\text{dualLattice}}\left(\left(L := \mathord{\text{L₀}}\right)\right)$ is less than or equal to $\mathord{\text{B.dualLattice}}$.

$$
\begin{gathered}
\forall\, \mathord{\text{L₀}},\; \mathord{\text{hr}} : r \ne 0,\; h : \forall\, u,\quad r \cdot u \in L \Longrightarrow u \in \mathord{\text{L₀}}, \\
\left(r \cdot B\right).\mathord{\text{dualLattice}}\left(\left(L := \mathord{\text{L₀}}\right)\right) \le \mathord{\text{B.dualLattice}}
\end{gathered}
$$

**Lean declaration (line 108)**

```lean
lemma dualLattice_nsmul_le {L₀} (hr : r ≠ 0) (h : ∀ u, r • u ∈ L → u ∈ L₀) : (r • B).dualLattice
  (L := L₀) ≤ B.dualLattice
```

## `IsAmpleType.thetaNorm_thetaShift`

**Lemma**

For any parameter of type $\mathord{\text{IsAmpleType}}\left(B, \chi\right)$ $G$, assuming $u$ belongs to $\mathord{\text{B.dualLattice}}$ (denoted by $\mathord{\text{hu}}$), $\mathord{\text{B.thetaNorm}}\left(v, \mathord{\text{B.thetaShift}}\left(u, f\right)\right)$ equals $\mathord{\text{B.thetaNorm}}\left(v, f\right)$.

$$
\begin{gathered}
\forall\, G : \mathord{\text{IsAmpleType}}\left(B, \chi\right),\; \mathord{\text{hu}} : u \in \mathord{\text{B.dualLattice}}, \\
\mathord{\text{B.thetaNorm}}\left(v, \mathord{\text{B.thetaShift}}\left(u, f\right)\right) = \mathord{\text{B.thetaNorm}}\left(v, f\right)
\end{gathered}
$$

**Lean declaration (line 113)**

```lean
lemma IsAmpleType.thetaNorm_thetaShift (G : IsAmpleType B χ) (hu : u ∈ B.dualLattice) :
  B.thetaNorm v (B.thetaShift u f) = B.thetaNorm v f
```

## `HasGoodReduction.normBall`

> The ball of radius ‖f‖: the module, over the valuation ring of v, of theta functions in
> `RealComplexForm.thetaSpace` whose size `LatticeForm.sizeAt` is at most ‖f‖ at every torsion
> point.

This declaration is shown in the original Lean. Unsupported term ⨅.

**Lean declaration (line 121)**

```lean
noncomputable def HasGoodReduction.normBall (_ : HasGoodReduction B χ v r) f :=
  (B.thetaSpace χ).restrictScalars v.valuationSubring ⊓ ⨅ x : torsionPoints L,
  Submodule.comap ((.proj 0 ∘ₗ B.thetaShift x).restrictScalars _) (v.leSubmodule (B.thetaNorm v f))
```

## `HasGoodReduction.mem_normBall`

**Lemma**

$f$ belongs to $\mathord{\text{G.normBall}}\left(g\right)$ if and only if ($f$ belongs to $\mathord{\text{B.thetaSpace}}\left(\chi\right)$ and $\mathord{\text{B.thetaNorm}}\left(v, f\right)$ is less than or equal to $\mathord{\text{B.thetaNorm}}\left(v, g\right)$).

$$
f \in \mathord{\text{G.normBall}}\left(g\right) \iff f \in \mathord{\text{B.thetaSpace}}\left(\chi\right) \land \mathord{\text{B.thetaNorm}}\left(v, f\right) \le \mathord{\text{B.thetaNorm}}\left(v, g\right)
$$

**Lean declaration (line 125)**

```lean
@[local simp, local grind =] lemma HasGoodReduction.mem_normBall : f ∈ G.normBall g ↔
  f ∈ B.thetaSpace χ ∧ B.thetaNorm v f ≤ B.thetaNorm v
  g
```

## `HasGoodReduction.thetaShift_mem_normBall`

**Lemma**

if $u$ belongs to $\mathord{\text{B.dualLattice}}$ and $f$ belongs to $\mathord{\text{G.normBall}}\left(g\right)$, then $\mathord{\text{B.thetaShift}}\left(u, f\right)$ belongs to $\mathord{\text{G.normBall}}\left(g\right)$.

$$
\begin{gathered}
u \in \mathord{\text{B.dualLattice}}\;\Longrightarrow \\
f \in \mathord{\text{G.normBall}}\left(g\right)\;\Longrightarrow \\
\mathord{\text{B.thetaShift}}\left(u, f\right) \in \mathord{\text{G.normBall}}\left(g\right)
\end{gathered}
$$

**Lean declaration (line 129)**

```lean
@[local grind .] lemma HasGoodReduction.thetaShift_mem_normBall : u ∈ B.dualLattice → f ∈ G.normBall
  g → B.thetaShift u f ∈ G.normBall g
```

## `HasGoodReduction.pow`

**Lemma**

For any parameter $j$, $\mathord{\text{HasGoodReduction}}\left(r^{j} \cdot B, \chi^{r^{j}}, v, r\right)$ holds.

$$
\begin{gathered}
\forall\, j, \\
\mathord{\text{HasGoodReduction}}\left(r^{j} \cdot B, \chi^{r^{j}}, v, r\right)
\end{gathered}
$$

**Lean declaration (line 134)**

```lean
lemma HasGoodReduction.pow j : HasGoodReduction (r ^ j • B) (χ ^ r ^ j) v r
```

## `HasGoodReduction.exists_smul_thetaNorm_eq`

> Assume good reduction; let f ≠ 0 and g be theta functions for (L, χ) and for (L₀, ζ), L ⊂
> L₀, and let M contain the translates of f by the dual of L₀. Then g = cx with x in M and ‖g‖
> = v(c)‖f‖.

**Lemma**

There exists parameter $c$ such that There exists parameter $x$ such that $x$ belongs to $M$ and ($g$ equals $c \cdot x$ and $\mathord{\text{B.thetaNorm}}\left(v, g\right)$ equals $v\left(c\right) \cdot \mathord{\text{B.thetaNorm}}\left(v, f\right)$).

$$
\exists\, c,\quad \exists\, x,\quad x \in M \land g = c \cdot x \land \mathord{\text{B.thetaNorm}}\left(v, g\right) = v\left(c\right) \cdot \mathord{\text{B.thetaNorm}}\left(v, f\right)
$$

**Lean declaration (line 142)**

```lean
lemma HasGoodReduction.exists_smul_thetaNorm_eq : ∃ c, ∃ x ∈ M, g = c • x ∧ B.thetaNorm v g =
  v c * B.thetaNorm v f
```

## `HasGoodReduction.mem_of_mem_normBall`

> Assume good reduction; let f and g be theta functions for (L, χ) and for (L₀, ζ), L ⊂ L₀,
> with ‖g‖ ≤ ‖f‖. Every module M over the valuation ring that contains the translates of f by
> the dual of L₀ contains g.

**Lemma**

assuming $g$ belongs to $\mathord{\text{G.normBall}}\left(f\right)$ (denoted by $k$), $g$ belongs to $M$.

$$
\begin{gathered}
\forall\, k : g \in \mathord{\text{G.normBall}}\left(f\right), \\
g \in M
\end{gathered}
$$

**Lean declaration (line 160)**

```lean
lemma HasGoodReduction.mem_of_mem_normBall (k : g ∈ G.normBall f) : g ∈ M
```

## `HasGoodReduction.normBall_pow`

> Assume good reduction, and let f be a theta function for (L, χ) and also for a lattice L₀
> containing r⁻¹L. Then the r-th power of the ball of radius ‖f‖ is the ball of radius ‖f^r‖
> in degree rB.

**Lemma**

For any parameter of type $\mathord{\text{HasGoodReduction}}\left(r \cdot B, \chi^{r}, v, r\right)$ $R$, $\mathord{\text{G.normBall}}\left(f\right)^{r}$ equals $\mathord{\text{R.normBall}}\left(f^{r}\right)$.

$$
\begin{gathered}
\forall\, R : \mathord{\text{HasGoodReduction}}\left(r \cdot B, \chi^{r}, v, r\right), \\
\mathord{\text{G.normBall}}\left(f\right)^{r} = \mathord{\text{R.normBall}}\left(f^{r}\right)
\end{gathered}
$$

**Lean declaration (line 168)**

```lean
lemma HasGoodReduction.normBall_pow (R : HasGoodReduction (r • B) (χ ^ r) v r) : G.normBall f ^ r =
  R.normBall (f ^ r)
```

## `HasGoodReduction.normBall_pow_pow`

> Integral normal generation: under good reduction, if f is a theta function for (L, χ) and
> also for a lattice containing r⁻¹L, the r^j-th power of the ball of radius ‖f‖ is the ball
> of radius ‖f^(r^j)‖ in degree r^j B.
> 
> Known result: Normal generation of sections on abelian varieties, kept under good reduction.

**Lemma**

For any parameter $j$, $\mathord{\text{G.normBall}}\left(f\right)^{r^{j}}$ equals $\mathord{\text{G.pow}}\left(j\right).\mathord{\text{normBall}}\left(f^{r^{j}}\right)$.

$$
\begin{gathered}
\forall\, j, \\
\mathord{\text{G.normBall}}\left(f\right)^{r^{j}} = \mathord{\text{G.pow}}\left(j\right).\mathord{\text{normBall}}\left(f^{r^{j}}\right)
\end{gathered}
$$

**Lean declaration (line 190)**

```lean
lemma HasGoodReduction.normBall_pow_pow j : G.normBall f ^ r ^ j =
  (G.pow j).normBall (f ^ r ^ j)
```

## `HasGoodReduction.exists_eq_smul_normBall`

**Lemma**

assuming $f$ belongs to $\mathord{\text{B.thetaSpace}}\left(\chi\right)$ (denoted by $\mathord{\text{hf}}$) and $f$ does not equal $0$ (denoted by $\mathord{\text{f0}}$) and $g$ belongs to $\mathord{\text{thetaSpace}}\left(\chi, B\right)$ (denoted by $\mathord{\text{hg}}$), There exists parameter $c$ such that There exists parameter $y$ such that $y$ belongs to $\mathord{\text{G.normBall}}\left(f\right)$ and ($g$ equals $c \cdot y$ and $\mathord{\text{B.thetaNorm}}\left(v, g\right)$ equals $v\left(c\right) \cdot \mathord{\text{B.thetaNorm}}\left(v, f\right)$).

$$
\begin{gathered}
\forall\, \mathord{\text{hf}} : f \in \mathord{\text{B.thetaSpace}}\left(\chi\right),\; \mathord{\text{f0}} : f \ne 0,\; \mathord{\text{hg}} : g \in \mathord{\text{thetaSpace}}\left(\chi, B\right), \\
\exists\, c,\quad \exists\, y,\quad y \in \mathord{\text{G.normBall}}\left(f\right) \land g = c \cdot y \land \mathord{\text{B.thetaNorm}}\left(v, g\right) = v\left(c\right) \cdot \mathord{\text{B.thetaNorm}}\left(v, f\right)
\end{gathered}
$$

**Lean declaration (line 194)**

```lean
lemma HasGoodReduction.exists_eq_smul_normBall (hf : f ∈ B.thetaSpace χ) (f0 : f ≠ 0) (hg : g ∈
  thetaSpace χ B) : ∃ c, ∃ y ∈ G.normBall f, g = c • y ∧ B.thetaNorm v g = v c * B.thetaNorm v f
```

## `HasGoodReduction.finrank_reduction_eq`

> Assume `HasGoodReduction`, f a non-zero theta function, φ onto k killing exactly the non-units.
> If x maps a finite module onto the ball of radius ‖f‖, and the φ-semilinear y kills w
> exactly when ‖x w‖ < ‖f‖, the image of y spans dimension dim Theta(L, B, χ).
> 
> Known result: Normal generation of sections on abelian varieties, kept under good reduction.

**Lemma**

For any parameter $k$, $Q$, parameter of type $\mathord{\text{v.valuationSubring}} \mathbin{\text{→+*}} k$ $\varphi$, parameter of type $\Uparrow \varphi.\mathord{\text{Surjective}}$ $\mathord{\text{hφ}}$, parameter of type $W \mathbin{\text{→ₛₗ}_{\varphi}} Q$ $y$, assuming $k$ is a field and an instance of $\mathord{\text{AddCommGroup}}\left(Q\right)$ is available and an instance of $\mathord{\text{Module}}\left(k, Q\right)$ is available and an instance of $\mathord{\text{Module.Finite}}\left(\mathord{\text{v.valuationSubring}}, W\right)$ is available and For any parameter $w$, $y\left(w\right)$ equals $0$ if and only if $\mathord{\text{B.thetaNorm}}\left(v, x\left(w\right)\right)$ is less than $\mathord{\text{B.thetaNorm}}\left(v, f\right)$ (denoted by $H$), $\mathord{\text{finrank}}\left(k, \mathord{\text{Submodule.span}}\left(k, \mathord{\text{range}}\left(y\right)\right)\right)$ equals $\mathord{\text{finrank}}\left(\mathbb{C}, \mathord{\text{B.thetaSpace}}\left(\chi\right)\right)$.

$$
\begin{gathered}
\forall\, k, Q,\; \left[\mathord{\text{Field}}\left(k\right)\right],\; \left[\mathord{\text{AddCommGroup}}\left(Q\right)\right],\; \left[\mathord{\text{Module}}\left(k, Q\right)\right],\; \left[\mathord{\text{Module.Finite}}\left(\mathord{\text{v.valuationSubring}}, W\right)\right],\; \varphi : \mathord{\text{v.valuationSubring}} \mathbin{\text{→+*}} k,\; \mathord{\text{hφ}} : \Uparrow \varphi.\mathord{\text{Surjective}},\; y : W \mathbin{\text{→ₛₗ}_{\varphi}} Q,\; H : \forall\, w,\quad y\left(w\right) = 0 \iff \mathord{\text{B.thetaNorm}}\left(v, x\left(w\right)\right) < \mathord{\text{B.thetaNorm}}\left(v, f\right), \\
\mathord{\text{finrank}}\left(k, \mathord{\text{Submodule.span}}\left(k, \mathord{\text{range}}\left(y\right)\right)\right) = \mathord{\text{finrank}}\left(\mathbb{C}, \mathord{\text{B.thetaSpace}}\left(\chi\right)\right)
\end{gathered}
$$

**Lean declaration (line 210)**

```lean
lemma HasGoodReduction.finrank_reduction_eq {k Q} [Field k] [AddCommGroup Q] [Module k Q]
  [Module.Finite v.valuationSubring W] {φ : v.valuationSubring →+* k} (hφ : (⇑φ).Surjective) {y :
  W →ₛₗ[φ] Q} (H : ∀ w, y w = 0 ↔ B.thetaNorm v (x w) < B.thetaNorm v f) :
  finrank k (Submodule.span k (range y)) = finrank ℂ (B.thetaSpace χ)
```

## `HasGoodReduction.thetaNorm_lt_iff_coords`

> Assume `HasGoodReduction`. Let (x_j) enumerate the ball of a theta function f ≠ 0, (a_b) meet
> every class of L^∨/L, and p_b primitively scale (x_j(a_b))_j. Then ‖x_j‖ < ‖f‖ iff p_{b,j}
> is a non-unit for all b.

**Lemma**

For any parameter $I$, parameter of type $I \to V$ $a$, parameter of type $I \to W \to \mathord{\text{v.valuationSubring}}$ $p$, parameter of type $\forall\, b,\quad \mathord{\text{IsIntegralCoords}}\left(\left(x\left(\mathord{\cdot}, a\left(b\right)\right)\right), p\left(b\right)\right)$ $\mathord{\text{hp}}$, parameter $j$, assuming For any parameter of type $\mathord{\text{B.dualLattice}}$ $u$, There exists parameter $b$ such that $a\left(b\right) - u$ belongs to $L$ (denoted by $\mathord{\text{ha}}$), $\mathord{\text{B.thetaNorm}}\left(v, x\left(j\right)\right)$ is less than $\mathord{\text{B.thetaNorm}}\left(v, f\right)$ if and only if (For any parameter $b$, $v\left(p\left(b, j\right)\right)$ is less than $1$).

$$
\begin{gathered}
\forall\, I,\; a : I \to V,\; \mathord{\text{ha}} : \forall\, u : \mathord{\text{B.dualLattice}},\quad \exists\, b,\quad a\left(b\right) - u \in L,\; p : I \to W \to \mathord{\text{v.valuationSubring}},\; \mathord{\text{hp}} : \forall\, b,\quad \mathord{\text{IsIntegralCoords}}\left(\left(x\left(\mathord{\cdot}, a\left(b\right)\right)\right), p\left(b\right)\right),\; j, \\
\mathord{\text{B.thetaNorm}}\left(v, x\left(j\right)\right) < \mathord{\text{B.thetaNorm}}\left(v, f\right) \iff \left(\forall\, b,\quad v\left(p\left(b, j\right)\right) < 1\right)
\end{gathered}
$$

**Lean declaration (line 234)**

```lean
lemma HasGoodReduction.thetaNorm_lt_iff_coords {I} {a : I → V} (ha : ∀ u : B.dualLattice, ∃ b,
  a b - u ∈ L) {p : I → W → v.valuationSubring} (hp : ∀ b, IsIntegralCoords (x · (a b)) (p b)) j :
  B.thetaNorm v (x j) < B.thetaNorm v f ↔ ∀ b, v (p b j) < 1
```

## Lean context

```lean
open Ideal IsLocalRing AlgebraicGeometry CategoryTheory CommRingCat IsIntegrallyClosed Module
  MvPolynomial NNReal Set Valuation ValuativeRel Scheme AlgebraicGeometry.Spec
  IsLocalization.AtPrime

set_option synthInstance.maxHeartbeats 200000 in

attribute [-simp] Subtype.forall

variable {ι V : Type} [FinComplexSpace V] {L : Submodule ℤ V} {B : LatticeForm L} {χ g u} {f :
  V → ℂ} {v : Valuation ℂ ℝ≥0} {r a : ℕ} {M : Submodule v.valuationSubring
  (V → ℂ)} (R) {A} [CommRing R] [CommRing A] [Algebra R A] (x : ι → A) (m) (G : HasGoodReduction B χ
  v r) (hf : f ∈ B.thetaSpace χ) (f0 : f ≠ 0) {L₀ ζ} (le : L ≤ L₀) [IsFullRankLattice L₀] (Z :
  IsAppellHumbert (L := L₀) B ζ) (Hf : f ∈ B.thetaSpace (L := L₀) ζ) (Hg : g ∈ B.thetaSpace (L :=
  L₀) ζ) (s : ∀ u ∈ B.dualLattice (L := L₀), B.thetaShift u f ∈ M) (dv : ∀ u, r • u ∈ L → u ∈ L₀)

variable [IsFullRankLattice L]

include G in

omit [IsFullRankLattice L] in

include G hf f0 le Z Hf Hg s in

include hf le Z Hf Hg s in

include hf Z Hf dv in

include hf Z Hf dv in

open Submodule

variable {W : Type} [AddCommGroup W] [Module v.valuationSubring W] {x : W →ₗ[_] _}
  (h : x.range = G.normBall f)

include hf f0 h
```
