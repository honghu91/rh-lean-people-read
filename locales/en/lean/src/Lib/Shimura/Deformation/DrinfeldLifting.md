# Mathematical notes on `DrinfeldLifting.lean`

Source file `src/Lib/Shimura/Deformation/DrinfeldLifting.lean`

Declarations identified: 12.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> Part of: Deformations of the PEL object have at most n-1 parameters (known result; see
> Lib.Shimura.Deformation.TangentBound).
> 
> This file: Linear functions on w-torsion with zero differential span at most n-1 dimensions.
> Absolute Frobenius of a scheme; pull-back of line bundles is a power. Drinfeld's lifting lemma for
> first-order deformations of the abelian object.

## `mem_powers_card_of_isLinearMap_pow`

> If `x ↦ x ^ i` is `F`-linear on an algebraically closed extension of a field `F`
> with `q` elements, then `i` is a power of `q`: the fixed points of
> `x ^ (q i)` form an `F`-space.

**Lemma**

For any parameter $F$, parameter $i$, parameter of type $\mathord{\text{IsLinearMap}}\left(F, \left(\left(\mathord{\cdot}^{i} : k \to k\right)\right)\right)$ $h$, assuming $F$ is a field and an instance of $\mathord{\text{Finite}}\left(F\right)$ is available and an instance of $\mathord{\text{Algebra}}\left(F, k\right)$ is available, $i$ belongs to $\mathord{\text{Submonoid.powers}}\left(\mathord{\text{.card}}\left(F\right)\right)$.

$$
\begin{gathered}
\forall\, F,\; i,\; \left[\mathord{\text{Field}}\left(F\right)\right],\; \left[\mathord{\text{Finite}}\left(F\right)\right],\; \left[\mathord{\text{Algebra}}\left(F, k\right)\right],\; h : \mathord{\text{IsLinearMap}}\left(F, \left(\left(\mathord{\cdot}^{i} : k \to k\right)\right)\right), \\
i \in \mathord{\text{Submonoid.powers}}\left(\mathord{\text{.card}}\left(F\right)\right)
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma mem_powers_card_of_isLinearMap_pow F {i} [Field F] [Finite F] [Algebra F k]
    (h : IsLinearMap F (· ^ i : k → k)) : i ∈ Submonoid.powers (.card F)
```

## `finrank_le_of_placeTorsion`

> For x reducing a full y at a good place w, let f be natural semilinear maps A_x[w](C) → Hom_k(W,
> C), C local k-algebras, vanishing on tangent vectors at 0. If no nonzero l ∈ W is killed for all
> finite C, then dim W ≤ n − 1.

**Lemma**

For any parameter of type $\mathord{\text{D.IsGoodAt}}\left(\mathord{\text{ker}}\left(\mathord{\text{x.baseHom}}\right)\right)$ $\mathord{\text{hw}}$, parameter of type $\mathord{\text{ValuationSubring}}\left(\mathbb{C}\right)$ $V$, parameter of type $V \mathbin{\text{→+*}} k$ $\varphi$, parameter $y$, parameter of type $\mathord{\text{x.IsPullbackAlong}}\left(\mathord{\text{specMap}}\left(\varphi\right), y\right)$ $\mathord{\text{hy}}$, parameter of type $\mathord{\text{y.FullStructure}}$ $e$, parameter $W$, parameter of type $\forall\, C,\;\left[\mathord{\text{CommRing}}\left(C\right)\right],\;\left[\mathord{\text{Algebra}}\left(k, C\right)\right],\;\left[\mathord{\text{IsLocalRing}}\left(C\right)\right],\quad \mathord{\text{placeTorsion}}\left(x, C\right) \mathbin{\text{→ₛₗ}_{\mathord{\text{x.baseHom}}}} W \mathbin{\text{→ₗ}_{k}} C$ $f$, assuming an instance of $\mathord{\text{AddCommGroup}}\left(W\right)$ is available and an instance of $\mathord{\text{Module}}\left(k, W\right)$ is available and For any parameter $C$, $C'$, parameter $\varphi$, $y$, $l$, assuming $C$ is a commutative ring and an instance of $\mathord{\text{Algebra}}\left(k, C\right)$ is available and $C'$ is a commutative ring and an instance of $\mathord{\text{Algebra}}\left(k, C'\right)$ is available and an instance of $\mathord{\text{IsLocalRing}}\left(C\right)$ is available and an instance of $\mathord{\text{IsLocalRing}}\left(C'\right)$ is available, $f\left(C', \mathord{\text{placeTorsionMap}}\left(\varphi, y\right), l\right)$ equals $\varphi\left(f\left(C, y, l\right)\right)$ (denoted by $\mathord{\text{hf}}$) and For any parameter $y$, if $\mathord{\text{specOver.map}}\left(\mathord{\text{fstHom}}\left(k, k, k\right)\right) \gg \mathord{\text{y.1}}$ equals $0$, then $f\left(\mathord{\text{\_}}, y\right)$ equals $0$ (denoted by $\mathord{\text{hf₂}}$) and For any parameter $l$, if (For any parameter $C$, parameter $y$, assuming $C$ is a commutative ring and an instance of $\mathord{\text{Algebra}}\left(k, C\right)$ is available and an instance of $\mathord{\text{IsLocalRing}}\left(C\right)$ is available and an instance of $\mathord{\text{Module.Finite}}\left(k, C\right)$ is available, $f\left(C, y, l\right)$ equals $0$), then $l$ equals $0$ (denoted by $H$), $\mathord{\text{finrank}}\left(k, W\right)$ is less than or equal to $\mathord{\text{card}}\left(\mathord{\text{D.Index}}\right) - 1$.

$$
\begin{gathered}
\forall\, \mathord{\text{hw}} : \mathord{\text{D.IsGoodAt}}\left(\mathord{\text{ker}}\left(\mathord{\text{x.baseHom}}\right)\right),\; V : \mathord{\text{ValuationSubring}}\left(\mathbb{C}\right),\; \varphi : V \mathbin{\text{→+*}} k,\; y,\; \mathord{\text{hy}} : \mathord{\text{x.IsPullbackAlong}}\left(\mathord{\text{specMap}}\left(\varphi\right), y\right),\; e : \mathord{\text{y.FullStructure}},\; W,\; \left[\mathord{\text{AddCommGroup}}\left(W\right)\right],\; \left[\mathord{\text{Module}}\left(k, W\right)\right],\; f : \forall\, C,\;\left[\mathord{\text{CommRing}}\left(C\right)\right],\;\left[\mathord{\text{Algebra}}\left(k, C\right)\right],\;\left[\mathord{\text{IsLocalRing}}\left(C\right)\right],\quad \mathord{\text{placeTorsion}}\left(x, C\right) \mathbin{\text{→ₛₗ}_{\mathord{\text{x.baseHom}}}} W \mathbin{\text{→ₗ}_{k}} C,\; \mathord{\text{hf}} : \forall\, C, C',\;\left[\mathord{\text{CommRing}}\left(C\right)\right],\;\left[\mathord{\text{Algebra}}\left(k, C\right)\right],\;\left[\mathord{\text{CommRing}}\left(C'\right)\right],\;\left[\mathord{\text{Algebra}}\left(k, C'\right)\right],\;\left[\mathord{\text{IsLocalRing}}\left(C\right)\right],\;\left[\mathord{\text{IsLocalRing}}\left(C'\right)\right],\;\varphi, y, l,\quad f\left(C', \mathord{\text{placeTorsionMap}}\left(\varphi, y\right), l\right) = \varphi\left(f\left(C, y, l\right)\right),\; \mathord{\text{hf₂}} : \forall\, y,\quad \mathord{\text{specOver.map}}\left(\mathord{\text{fstHom}}\left(k, k, k\right)\right) \gg \mathord{\text{y.1}} = 0 \Longrightarrow f\left(\mathord{\text{\_}}, y\right) = 0,\; H : \forall\, l,\quad \left(\forall\, C,\;\left[\mathord{\text{CommRing}}\left(C\right)\right],\;\left[\mathord{\text{Algebra}}\left(k, C\right)\right],\;\left[\mathord{\text{IsLocalRing}}\left(C\right)\right],\;\left[\mathord{\text{Module.Finite}}\left(k, C\right)\right],\;y,\quad f\left(C, y, l\right) = 0\right) \Longrightarrow l = 0, \\
\mathord{\text{finrank}}\left(k, W\right) \le \mathord{\text{card}}\left(\mathord{\text{D.Index}}\right) - 1
\end{gathered}
$$

**Lean declaration (line 34)**

```lean
lemma finrank_le_of_placeTorsion (hw : D.IsGoodAt (ker x.baseHom)) {V : ValuationSubring ℂ} {φ :
  V →+* k} {y} (hy : x.IsPullbackAlong (specMap φ) y) (e : y.FullStructure) {W} [AddCommGroup W]
  [Module k W] (f : ∀ C [CommRing C] [Algebra k C] [IsLocalRing C], placeTorsion x C →ₛₗ[x.baseHom]
  W →ₗ[k] C) (hf : ∀ {C C'} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] [IsLocalRing C]
  [IsLocalRing C'] φ y l, f C' (placeTorsionMap φ y) l = φ (f C y l)) (hf₂ : ∀ y, specOver.map
  (fstHom k k k) ≫ y.1 = 0 → f _ y = 0) (H : ∀ l, (∀ C [CommRing C] [Algebra k C] [IsLocalRing C]
  [Module.Finite k C] y, f C y l = 0) → l = 0) : finrank k W ≤ card D.Index - 1
```

## `natCast_eq_zero_of_over_charP`

> If Spec B is a scheme over a field k of prime characteristic l, then l = 0 in B.

**Lemma**

For any parameter $l$, $B$, parameter of type $\mathord{\text{Spec}}\left(B\right) \longrightarrow \mathord{\text{Spec}}\left(\left\langle k \right\rangle\right)$ $s$, assuming an instance of $\mathord{\text{CharP}}\left(k, l\right)$ is available, $\left(l : B\right)$ equals $0$.

$$
\begin{gathered}
\forall\, l, B,\; \left[\mathord{\text{CharP}}\left(k, l\right)\right],\; s : \mathord{\text{Spec}}\left(B\right) \longrightarrow \mathord{\text{Spec}}\left(\left\langle k \right\rangle\right), \\
\left(l : B\right) = 0
\end{gathered}
$$

**Lean declaration (line 115)**

```lean
lemma natCast_eq_zero_of_over_charP {l B} [CharP k l] (s : Spec B ⟶ Spec ⟨k⟩) :
  (l : B) = 0
```

## `absFrobenius`

> For a scheme X over a field k of prime characteristic l, the absolute l^f-Frobenius X → X,
> acting on B-valued points through x ↦ x^{l^f} on B.

This declaration is shown in the original Lean. Unsupported term by.

**Lean declaration (line 120)**

```lean
noncomputable def absFrobenius := (exists_hom_of_cover LineBundle.one (fun _ _ t _ ↦ specMap
  (frobPow (natCast_eq_zero_of_over_charP (t ≫ X.hom)) f) ≫ t)
  (by simp_rw [← Spec.map_comp_assoc]; congr! 2; aesop)).choose
```

## `comp_absFrobenius`

**Lemma**

For any parameter $B$, parameter $t$, $t \gg \mathord{\text{absFrobenius}}\left(f, X\right)$ equals $\mathord{\text{specMap}}\left(\mathord{\text{frobPow}}\left(\mathord{\text{natCast\_eq\_zero\_of\_over\_charP}}\left(\left(B := B\right), t \gg \mathord{\text{X.hom}}\right), f\right)\right) \gg t$.

$$
\begin{gathered}
\forall\, B,\; t, \\
t \gg \mathord{\text{absFrobenius}}\left(f, X\right) = \mathord{\text{specMap}}\left(\mathord{\text{frobPow}}\left(\mathord{\text{natCast\_eq\_zero\_of\_over\_charP}}\left(\left(B := B\right), t \gg \mathord{\text{X.hom}}\right), f\right)\right) \gg t
\end{gathered}
$$

**Lean declaration (line 124)**

```lean
lemma comp_absFrobenius {B} t : t ≫ absFrobenius f X =
  specMap (frobPow (natCast_eq_zero_of_over_charP (B := B) (t ≫ X.hom)) f) ≫ t
```

## `absFrobenius_comm`

**Lemma**

For any parameter $g$, $\mathord{\text{absFrobenius}}\left(f, X\right) \gg g$ equals $g \gg \mathord{\text{absFrobenius}}\left(f, Y\right)$.

$$
\begin{gathered}
\forall\, g, \\
\mathord{\text{absFrobenius}}\left(f, X\right) \gg g = g \gg \mathord{\text{absFrobenius}}\left(f, Y\right)
\end{gathered}
$$

**Lean declaration (line 128)**

```lean
lemma absFrobenius_comm g : absFrobenius f X ≫ g = g ≫ absFrobenius f Y
```

## `absFrobenius_apply`

**Lemma**

For any parameter $x$, $\mathord{\text{absFrobenius}}\left(f, X, x\right)$ equals $x$.

$$
\begin{gathered}
\forall\, x, \\
\mathord{\text{absFrobenius}}\left(f, X, x\right) = x
\end{gathered}
$$

**Lean declaration (line 131)**

```lean
lemma absFrobenius_apply x : absFrobenius f X x = x
```

## `picClass_pull_absFrobenius`

**Lemma**

For any parameter $\iota$, $L$, parameter of type $\mathord{@}\mathord{\text{IsLinearSystem}}\left(\mathord{\text{\_}}, \iota, L\right)$ $h$, $l^{f} \cdot \mathord{\text{L.picClass}}$ equals $\mathord{\text{L.pull}}\left(\mathord{\text{absFrobenius}}\left(f, X\right)\right).\mathord{\text{picClass}}$.

$$
\begin{gathered}
\forall\, \iota, L,\; h : \mathord{@}\mathord{\text{IsLinearSystem}}\left(\mathord{\text{\_}}, \iota, L\right), \\
l^{f} \cdot \mathord{\text{L.picClass}} = \mathord{\text{L.pull}}\left(\mathord{\text{absFrobenius}}\left(f, X\right)\right).\mathord{\text{picClass}}
\end{gathered}
$$

**Lean declaration (line 134)**

```lean
lemma picClass_pull_absFrobenius {ι L} (h : @IsLinearSystem _ ι L) : l ^ f • L.picClass =
  (L.pull (absFrobenius f X)).picClass
```

## `AgreeModEps`

> The T-points y, y' of the lifts x, x' of x₀ to k[ε] have equal images in the abelian scheme
> of Y on affine T-schemes where ε = 0.

This declaration is shown in the original Lean. Unsupported term 𝟙.

**Lean declaration (line 146)**

```lean
@[local simp] def AgreeModEps T y y' := ∀ B (b : Spec B ⟶ _) (t :
  (Over.mk b).map (sqZeroReduction ..) ⟶ T), x.isGroupBaseChange.pointEquiv (t ≫ y) =
  homMk (𝟙 (Spec B)) ≫ x'.isGroupBaseChange.pointEquiv (t ≫ y')
```

## `exists_isSqZeroExt_mod_eps`

**Lemma**

For any parameter $C$, parameter of type $\mathord{\text{Spec}}\left(C\right) \longrightarrow \mathord{\text{\_}}$ $s$, There exists parameter $B$, $\psi$, $b$ such that $\mathord{\text{Spec.map}}\left(\psi\right) \gg s$ equals $b \gg \mathord{\text{sqZeroReduction}}\left(k, k\right)$ and ($\mathord{@}\mathord{\text{IsSqZeroExt}}\left(C, B, \psi\right)$ holds and ((For any parameter $a$, $\psi\left(a\right)$ equals $0$ if and only if $\mathord{\text{preimage}}\left(s, \varepsilon\right)$ divides $a$) and (For any parameter $B$, $t$, $b$, if $t \gg s$ equals $b \gg \mathord{\text{sqZeroReduction}}\left(k, k\right)$, then There exists parameter of type $\mathord{\text{Spec}}\left(B\right) \longrightarrow \mathord{\text{\_}}$ $l$ such that $l \gg \mathord{\text{Spec.map}}\left(\psi\right)$ equals $t$))).

$$
\begin{gathered}
\forall\, C,\; s : \mathord{\text{Spec}}\left(C\right) \longrightarrow \mathord{\text{\_}}, \\
\exists\, B, \psi, b,\quad \mathord{\text{Spec.map}}\left(\psi\right) \gg s = b \gg \mathord{\text{sqZeroReduction}}\left(k, k\right) \land \mathord{@}\mathord{\text{IsSqZeroExt}}\left(C, B, \psi\right) \land \left(\forall\, a,\quad \psi\left(a\right) = 0 \iff \mathord{\text{preimage}}\left(s, \varepsilon\right) \mid a\right) \land \left(\forall\, B, t, b,\quad t \gg s = b \gg \mathord{\text{sqZeroReduction}}\left(k, k\right) \Longrightarrow \left(\exists\, l : \mathord{\text{Spec}}\left(B\right) \longrightarrow \mathord{\text{\_}},\quad l \gg \mathord{\text{Spec.map}}\left(\psi\right) = t\right)\right)
\end{gathered}
$$

**Lean declaration (line 150)**

```lean
lemma exists_isSqZeroExt_mod_eps {C} (s : Spec C ⟶ _) : ∃ B ψ b, Spec.map ψ ≫ s =
  b ≫ sqZeroReduction k k ∧ @IsSqZeroExt C B ψ ∧ (∀ a, ψ a = 0 ↔ preimage s ε ∣ a) ∧ ∀ {B t b},
  t ≫ s = b ≫ sqZeroReduction k k → ∃ l : Spec B ⟶ _, l ≫ Spec.map ψ = t
```

## `AgreeModEps.ringChar_smul_and_smul_eq_zero`

**Lemma**

For any parameter $T$, $y$, parameter of type $\mathord{\text{AgreeModEps}}\left(\mathord{\text{hq}}, \mathord{\text{hq}}, T, y, 0\right)$ $h$, $\mathord{\text{ringChar}}\left(k\right) \cdot y$ equals $0$ and (For any parameter $\psi$, if $\mathord{\text{x.baseHom}}$ equals $\mathord{\text{.comp}}\left(\psi, \mathord{\text{x₀.baseHom}}\right)$, then For any integer $b$, parameter $c$, if $\mathord{\text{x₀.baseHom}}\left(\mathord{\text{D.β}} - b\right)$ equals $0$ and $\mathord{\text{x₀.baseHom}}\left(c\right)$ equals $0$, then $\left(\left(\mathord{\text{star}}\left(\mathord{\text{D.β}}\right) - b\right) \cdot c\right) \cdot y$ equals $0$).

$$
\begin{gathered}
\forall\, T, y,\; h : \mathord{\text{AgreeModEps}}\left(\mathord{\text{hq}}, \mathord{\text{hq}}, T, y, 0\right), \\
\mathord{\text{ringChar}}\left(k\right) \cdot y = 0 \land \left(\forall\, \psi,\quad \mathord{\text{x.baseHom}} = \mathord{\text{.comp}}\left(\psi, \mathord{\text{x₀.baseHom}}\right) \Longrightarrow \left(\forall\, b\in \mathbb{Z},\;c,\quad \mathord{\text{x₀.baseHom}}\left(\mathord{\text{D.β}} - b\right) = 0 \Longrightarrow \mathord{\text{x₀.baseHom}}\left(c\right) = 0 \Longrightarrow \left(\left(\mathord{\text{star}}\left(\mathord{\text{D.β}}\right) - b\right) \cdot c\right) \cdot y = 0\right)\right)
\end{gathered}
$$

**Lean declaration (line 157)**

```lean
lemma AgreeModEps.ringChar_smul_and_smul_eq_zero {T y} (h : AgreeModEps hq hq T y 0) :
  ringChar k • y = 0 ∧ ∀ {ψ}, x.baseHom = .comp ψ x₀.baseHom →
  ∀ ⦃b : ℤ⦄ ⦃c⦄, x₀.baseHom (D.β - b) = 0 → x₀.baseHom c = 0 → ((star D.β - b) * c) • y = 0
```

## `drinfeld_lift`

> Drinfeld's lifting lemma. Let x, x' deform x₀ over k[ε], and let c in O_E kill all
> infinitesimal points of A_x'. Then some homomorphism F: A_x → A_x' reduces to c, and F(y) =
> c·y' whenever y and y' agree modulo ε.

**Lemma**

For any parameter of type $\mathord{\text{𝓞}}\left(E\right)$ $c$, assuming For any parameter $T$, $y$, if $\mathord{\text{AgreeModEps}}\left(\mathord{\text{hq'}}, \mathord{\text{hq'}}, T, y, 0\right)$ holds, then $c \cdot y$ equals $0$ (denoted by $\mathord{\text{hc}}$), There exists parameter $F$ such that $\mathord{\text{IsAdditive}}\left(F\right)$ holds and ($\mathord{\text{hq.schemeMap}} \gg F$ equals $c \cdot \mathord{\text{hq'.schemeMap}}$ and (For any parameter $T$, $y'$, $y$, if $\mathord{\text{AgreeModEps}}\left(\mathord{\text{hq'}}, \mathord{\text{hq}}, T, y', y\right)$ holds, then $y \gg F$ equals $c \cdot y'$)).

$$
\begin{gathered}
\forall\, c : \mathord{\text{𝓞}}\left(E\right),\; \mathord{\text{hc}} : \forall\, T, y,\quad \mathord{\text{AgreeModEps}}\left(\mathord{\text{hq'}}, \mathord{\text{hq'}}, T, y, 0\right) \Longrightarrow c \cdot y = 0, \\
\exists\, F,\quad \mathord{\text{IsAdditive}}\left(F\right) \land \mathord{\text{hq.schemeMap}} \gg F = c \cdot \mathord{\text{hq'.schemeMap}} \land \left(\forall\, T, y', y,\quad \mathord{\text{AgreeModEps}}\left(\mathord{\text{hq'}}, \mathord{\text{hq}}, T, y', y\right) \Longrightarrow y \gg F = c \cdot y'\right)
\end{gathered}
$$

**Lean declaration (line 171)**

```lean
lemma drinfeld_lift {c : 𝓞 E} (hc : ∀ T y, AgreeModEps hq' hq' T y 0 → c • y = 0) : ∃ F,
  IsAdditive F ∧
  hq.schemeMap ≫ F = c • hq'.schemeMap ∧ ∀ T y' y, AgreeModEps hq' hq T y' y → y ≫ F = c • y'
```

## Lean context

```lean
open Algebra Polynomial AlgebraicGeometry CategoryTheory Fintype IsAlgClosed LinearMap minpoly
  specOver Module Submodule RingHom TrivSqZeroExt Ideal Quotient FiniteField IsLocalRing
  CartesianMonoidalCategory CommRingCat LineBundle Spec

variable {E} [Field E] [CMBase E] {D : PEL E} {k} [Field k] [IsAlgClosed k] {Z σ} {Y :
  ThetaFamily D Z σ} {x : ThetaObject Y (Spec ⟨k⟩)}

open Fint in

attribute [local simp ←] torsionBySet_eq_torsionBySet_span

variable {k : _} {l} [Field k] [CharP k l] [Fact l.Prime] (f : ℕ) (X Y : Over (Spec ⟨k⟩))

open Over Ideal.Quotient Scheme DualNumber NumberField ThetaObject Obj IsGroupBaseChange

variable {E k : _} [Field E] [CMBase E] {D : PEL E} [Field k] {Z σ : _} {Y :
  ThetaFamily D Z σ} {x₀ : ThetaObject Y _} {x : _} {x'} (hq :
  IsPullbackAlong (sqZeroReduction k k) x₀ x) (hq' : IsPullbackAlong (sqZeroReduction k k) x₀ x')
```
