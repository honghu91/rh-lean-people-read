# Mathematical notes on `ConstantFunctions.lean`

Source file `src/Lib/General/Geometry/ConstantFunctions.lean`

Declarations identified: 5.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of algebraic geometry (textbook or folklore).
> 
> Part of: Abelian schemes: isogenies finite flat, [m]*L = L^{m²}, Cartier, unramified torsion (known
> result; see Lib.Shimura.AbelianScheme.ThetaFamily).
> 
> This file: Locus where a point lies in a closed subscheme is an ideal. fpqc descent: a functional
> relation total on a cover is a morphism. Global functions on a base-changed abelian variety are
> constant on fibres.

## `le_ker_iff_factors`

**Lemma**

For any parameter $S$, $B$, parameter $I$, parameter of type $S \mathbin{\text{→+*}} B$ $\gamma$, assuming $S$ is a commutative ring and $B$ is a commutative ring, $I$ is less than or equal to $\mathord{\text{ker}}\left(\gamma\right)$ if and only if (There exists parameter $l$ such that $l \gg \mathord{\text{specMap}}\left(\mathord{\text{mk}}\left(I\right)\right)$ equals $\mathord{\text{specMap}}\left(\gamma\right)$).

$$
\begin{gathered}
\forall\, S, B,\; \left[\mathord{\text{CommRing}}\left(S\right)\right],\; \left[\mathord{\text{CommRing}}\left(B\right)\right],\; I,\; \gamma : S \mathbin{\text{→+*}} B, \\
I \le \mathord{\text{ker}}\left(\gamma\right) \iff \left(\exists\, l,\quad l \gg \mathord{\text{specMap}}\left(\mathord{\text{mk}}\left(I\right)\right) = \mathord{\text{specMap}}\left(\gamma\right)\right)
\end{gathered}
$$

**Lean declaration (line 15)**

```lean
lemma le_ker_iff_factors {S B} [CommRing S] [CommRing B] {I} {γ : S →+* B} : I ≤ ker γ ↔ ∃ l,
    l ≫ specMap (mk I) = specMap γ
```

## `exists_ideal_le_ker_iff_factors`

> For a closed immersion i: Z → X and a: Spec S → X, there is an ideal I of S, finitely
> generated if i is of finite presentation, such that a∘Spec γ factors through Z exactly when
> γ: S → B kills I.

**Lemma**

For any parameter $S$, parameter $X$, $Z$, parameter $i$, parameter $a$, assuming $S$ is a commutative ring and an instance of $\mathord{@}\mathord{\text{IsClosedImmersion}}.\{\text{0}\}\left(Z, X, i\right)$ is available, There exists parameter $I$ such that (if $\mathord{\text{LocallyOfFinitePresentation}}\left(i\right)$ holds, then $\mathord{\text{I.FG}}$ holds) and (For any parameter $B$, parameter of type $S \mathbin{\text{→+*}} B$ $\gamma$, assuming $B$ is a commutative ring, $I$ is less than or equal to $\mathord{\text{ker}}\left(\gamma\right)$ if and only if (There exists parameter $l$ such that $l \gg i$ equals $\mathord{\text{map}}\left(\mathord{\text{ofHom}}\left(\gamma\right)\right) \gg a$)).

$$
\begin{gathered}
\forall\, S,\; \left[\mathord{\text{CommRing}}\left(S\right)\right],\; X, Z,\; i,\; \left[\mathord{@}\mathord{\text{IsClosedImmersion}}.\{\text{0}\}\left(Z, X, i\right)\right],\; a, \\
\exists\, I,\quad \left(\mathord{\text{LocallyOfFinitePresentation}}\left(i\right) \Longrightarrow \mathord{\text{I.FG}}\right) \land \left(\forall\, B,\;\left[\mathord{\text{CommRing}}\left(B\right)\right],\;\gamma : S \mathbin{\text{→+*}} B,\quad I \le \mathord{\text{ker}}\left(\gamma\right) \iff \left(\exists\, l,\quad l \gg i = \mathord{\text{map}}\left(\mathord{\text{ofHom}}\left(\gamma\right)\right) \gg a\right)\right)
\end{gathered}
$$

**Lean declaration (line 22)**

```lean
lemma exists_ideal_le_ker_iff_factors {S} [CommRing S] {X Z} i [@IsClosedImmersion.{0} Z X i] a :
  ∃ I, (LocallyOfFinitePresentation i → I.FG) ∧ ∀ ⦃B⦄ [CommRing B] (γ : S →+* B), I ≤ ker γ ↔ ∃ l,
  l ≫ i = map (ofHom γ) ≫ a
```

## `exists_hom_of_rel`

> Descent: let R relate T-points x of W to y of A, be stable under pull-back and subtraction,
> and total on an fpqc cover of A. A homomorphism f : W → B killing points related to 0 gives
> a homomorphism F with F(y) = f(x) whenever R(x,y).

**Lemma**

For any parameter $S$, parameter of type $\mathord{\text{Over}}\left(S\right)$ $A$, $B$, $W$, parameter of type $W \longrightarrow B$ $f$, parameter of type $\forall\, T,\quad \left(T \longrightarrow W\right) \Longrightarrow \left(T \longrightarrow A\right) \Longrightarrow \mathord{\text{\_}}$ $R$, parameter of type $\forall\, T', T, x, y,\;a,\quad \mathord{@}R\left(T, x, y\right) \Longrightarrow \mathord{@}R\left(T', a \gg x, a \gg y\right)$ $\mathord{\text{nat}}$, parameter of type $\forall\, T, x, y, x', y',\quad \mathord{@}R\left(T, x, y\right) \Longrightarrow R\left(x', y'\right) \Longrightarrow R\left(x - x', y - y'\right)$ $\mathord{\text{sub}}$, parameter $P$, assuming an instance of $\mathord{\text{AddObj}}\left(A\right)$ is available and an instance of $\mathord{\text{AddObj}}\left(B\right)$ is available and an instance of $\mathord{\text{AddObj}}\left(W\right)$ is available and an instance of $\mathord{\text{IsAdditive}}\left(f\right)$ is available and For any parameter $T$, parameter $x$, if $\mathord{@}R\left(T, x, 0\right)$ holds, then $x \gg f$ equals $0$ (denoted by $\mathord{\text{ker}}$) and $P$ belongs to $\mathord{\text{AlgebraicGeometry.Scheme.fpqcPrecoverage}}\left(\mathord{\text{A.left}}\right)$ (denoted by $\mathord{\text{hP}}$) and For any parameter $Z$, $g$, if $\mathord{@}P\left(Z, g\right)$ holds, then There exists parameter $x$ such that $R\left(x, \mathord{\text{Over.mk}}\left(g \gg \mathord{\text{\_}}\right).\mathord{\text{homMk}}\left(g\right)\right)$ holds (denoted by $h$), There exists parameter $F$ such that $\mathord{\text{IsAdditive}}\left(F\right)$ holds and (For any parameter $T$, $x$, $y$, if $\mathord{@}R\left(T, x, y\right)$ holds, then $y \gg F$ equals $x \gg f$).

$$
\begin{gathered}
\forall\, S,\; A, B, W : \mathord{\text{Over}}\left(S\right),\; \left[\mathord{\text{AddObj}}\left(A\right)\right],\; \left[\mathord{\text{AddObj}}\left(B\right)\right],\; \left[\mathord{\text{AddObj}}\left(W\right)\right],\; f : W \longrightarrow B,\; \left[\mathord{\text{IsAdditive}}\left(f\right)\right],\; R : \forall\, T,\quad \left(T \longrightarrow W\right) \Longrightarrow \left(T \longrightarrow A\right) \Longrightarrow \mathord{\text{\_}},\; \mathord{\text{nat}} : \forall\, T', T, x, y,\;a,\quad \mathord{@}R\left(T, x, y\right) \Longrightarrow \mathord{@}R\left(T', a \gg x, a \gg y\right),\; \mathord{\text{sub}} : \forall\, T, x, y, x', y',\quad \mathord{@}R\left(T, x, y\right) \Longrightarrow R\left(x', y'\right) \Longrightarrow R\left(x - x', y - y'\right),\; \mathord{\text{ker}} : \forall\, T,\;x,\quad \mathord{@}R\left(T, x, 0\right) \Longrightarrow x \gg f = 0,\; P,\; \mathord{\text{hP}} : P \in \mathord{\text{AlgebraicGeometry.Scheme.fpqcPrecoverage}}\left(\mathord{\text{A.left}}\right),\; h : \forall\, Z, g,\quad \mathord{@}P\left(Z, g\right) \Longrightarrow \left(\exists\, x,\quad R\left(x, \mathord{\text{Over.mk}}\left(g \gg \mathord{\text{\_}}\right).\mathord{\text{homMk}}\left(g\right)\right)\right), \\
\exists\, F,\quad \mathord{\text{IsAdditive}}\left(F\right) \land \left(\forall\, T, x, y,\quad \mathord{@}R\left(T, x, y\right) \Longrightarrow y \gg F = x \gg f\right)
\end{gathered}
$$

**Lean declaration (line 36)**

```lean
lemma exists_hom_of_rel {S} {A B W : Over S} [AddObj A] [AddObj B] [AddObj W] (f : W ⟶ B)
  [IsAdditive f] (R : ∀ {T}, (T ⟶ W) → (T ⟶ A) → _) (nat : ∀ {T' T x y} a, @R T x y →
  @R T' (a ≫ x) (a ≫
  y)) (sub : ∀ {T x y x' y'}, @R T x y → R x' y' → R (x - x') (y - y')) (ker : ∀ {T} x, @R T x 0 → x
  ≫ f = 0) P (hP : P ∈ AlgebraicGeometry.Scheme.fpqcPrecoverage A.left) (h : ∀ Z g, @P Z g → ∃ x,
  R x ((Over.mk (g ≫ _)).homMk g)) : ∃ F, IsAdditive F ∧ ∀ T x y, @R T x y → y ≫ F = x ≫ f
```

## `HasConstFunctions`

> For s : X → S, every function regular on all of X takes equal values at two ring-valued
> points of X with the same image under s.

**Definition of the proposition**

For any parameter of type $\mathord{\text{Scheme}}$ $X$, $S$, parameter of type $X \longrightarrow S$ $s$, For any parameter $c$, $B$, $x$, $y$, if $x \gg s$ equals $y \gg s$, then $\mathord{@}\mathord{\text{ofSection}}\left(X, \top, c, B, x\right)$ equals $\mathord{\text{ofSection}}\left(c, B, y\right)$.

$$
\begin{gathered}
\forall\, X, S : \mathord{\text{Scheme}},\; s : X \longrightarrow S, \\
\forall\, c, B, x, y, \\
x \gg s = y \gg s\;\Longrightarrow \\
\mathord{@}\mathord{\text{ofSection}}\left(X, \top, c, B, x\right) = \mathord{\text{ofSection}}\left(c, B, y\right)
\end{gathered}
$$

**Lean declaration (line 55)**

```lean
def HasConstFunctions {X S : Scheme} (s : X ⟶ S) := ∀ c B x y, x ≫ s = y ≫ s →
  @ofSection X ⊤ c B x = ofSection c B y
```

## `hasConstFunctions_of_isPullback`

> Let A be an abelian variety over a field k and X = A ×_k Spec C. A function regular on all
> of X takes equal values at any two ring-valued points with the same image in Spec C.

**Lemma**

For any parameter $k$, parameter $A$, parameter $X$, $C$, $p$, $s$, $q$, parameter of type $\mathord{\text{IsPullback}}\left(p, s, \mathord{\text{A.hom}}, \left(Y := \mathord{\text{Spec}}\left(C\right)\right), q\right)$ $H$, assuming $k$ is a field and an instance of $\mathord{@}\mathord{\text{IsAbelianScheme}}\left(\mathord{\text{Spec}}\left(\left\langle k \right\rangle\right), A\right)$ is available and an instance of $\mathord{\text{IsIntegral}}\left(\mathord{\text{A.1}}\right)$ is available, $\mathord{@}\mathord{\text{HasConstFunctions}}\left(X, \mathord{\text{\_}}, s\right)$ holds.

$$
\begin{gathered}
\forall\, k,\; \left[\mathord{\text{Field}}\left(k\right)\right],\; A,\; \left[\mathord{@}\mathord{\text{IsAbelianScheme}}\left(\mathord{\text{Spec}}\left(\left\langle k \right\rangle\right), A\right)\right],\; \left[\mathord{\text{IsIntegral}}\left(\mathord{\text{A.1}}\right)\right],\; X, C, p, s, q,\; H : \mathord{\text{IsPullback}}\left(p, s, \mathord{\text{A.hom}}, \left(Y := \mathord{\text{Spec}}\left(C\right)\right), q\right), \\
\mathord{@}\mathord{\text{HasConstFunctions}}\left(X, \mathord{\text{\_}}, s\right)
\end{gathered}
$$

**Lean declaration (line 60)**

```lean
lemma hasConstFunctions_of_isPullback {k} [Field k] {A} [@IsAbelianScheme (Spec ⟨k⟩) A]
  [IsIntegral A.1] {X C p s q} (H : IsPullback p s A.hom (Y := Spec C) q) :
  @HasConstFunctions X _ s
```

## Lean context

```lean
open CategoryTheory AlgebraicGeometry Ideal.Quotient Limits.pullback CommRingCat Spec RingHom

open GrothendieckTopology Sheaf Precoverage CartesianMonoidalCategory AddGrpObj

open PointFn Scheme.Hom AddMonObj
```
